#!/usr/bin/env python3
"""spokeops: run SpokeOps from a pipeline.

One file, standard library only, Python 3.9 or later. It speaks the versioned
/api/v1 contract (see `spokeops contract`). Each release compiles this file into
one binary per platform, and the GitHub Action and the Azure DevOps task download
that binary and check its sha256, so they run the same file.

Every command prints exactly one JSON document to stdout, except plan and apply
over more than one file, which print one JSON line per file and then one summary
line. Progress goes to stderr and `--quiet` silences it. The process exit code is the contract: see
EXIT_CODES below and the README next to this file.

    spokeops whoami
    spokeops deploy -w WORKSPACE --blueprint bp-container-app --environment dev --spoke SPOKE --wait
    spokeops run wait RUN_ID -w WORKSPACE
    spokeops outputs -w WORKSPACE --instance INSTANCE_ID --github-output
    spokeops migrate -w WORKSPACE --instance INSTANCE_ID --image REPO@sha256:DIGEST --wait
    spokeops release -w WORKSPACE --instance INSTANCE_ID --image REPO@sha256:DIGEST --wait
    spokeops release -w WORKSPACE --instance INSTANCE_ID --swap --wait
    spokeops release -w WORKSPACE --instance INSTANCE_ID --package https://example/app.zip --sha256 HEX --wait
    spokeops release -w WORKSPACE --instance INSTANCE_ID --image REPO@sha256:DIGEST --migrate-commit SHA --wait
    spokeops release rollback -w WORKSPACE --instance INSTANCE_ID --wait
    spokeops release retry RELEASE_ID -w WORKSPACE --instance INSTANCE_ID --wait
    spokeops environment promote -w WORKSPACE --instance INSTANCE_ID --to staging --spoke SPOKE --wait
    spokeops stack get orders --spoke SPOKE -w WORKSPACE
    spokeops plan -w WORKSPACE -f infra/orders.stack.yaml
    spokeops plan -w WORKSPACE -f 'infra/*.stack.yaml' --changed-only --detailed-exitcode
    spokeops apply -w WORKSPACE -f infra/orders.stack.yaml --propose-if-required --wait
    spokeops preview up -w WORKSPACE --set SET_ID --spoke SPOKE --wait
    spokeops deploy -w WORKSPACE --blueprint bp-container-app --environment dev --spoke SPOKE --commit-status
    spokeops events targets list -w WORKSPACE
    spokeops webhook verify --secret-env SPOKEOPS_WEBHOOK_SECRET --id H --timestamp H --signature H < body

Login modes (--auth, default auto): token, github-oidc, client-assertion, az.
Settings come from flags or from SPOKEOPS_* environment variables; the README
lists them. A secret (token or assertion) is never printed or logged.

`spoke.py`, next to this folder, is the operator's interactive explorer and is a
different tool. This one is for pipelines.
"""

from __future__ import annotations

import argparse
import base64
import datetime
import glob
import hashlib
import hmac
import http.client
import json
import os
import random
import re
import shlex
import signal
import socket
import ssl
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid

VERSION = "1.11.0"
CONTRACT_MAJOR = 1

DEFAULT_API_BASE = "https://api.spokeops.cloud"
DEFAULT_AUTHORITY_HOST = "https://login.microsoftonline.com"
DEFAULT_SCOPE = "api://1df7bfbd-b74a-45a8-bad9-d7690d0380a7/.default"
GITHUB_OIDC_AUDIENCE = "api://AzureADTokenExchange"
ASSERTION_TYPE = "urn:ietf:params:oauth:client-assertion-type:jwt-bearer"
USER_AGENT = "spokeops-cli/%s (+https://api.spokeops.cloud/api/v1/openapi.json)" % VERSION

IDENTITY_HEADER = "X-SpokeOps-Identity"
# The job that calls, as the pipeline describes it, sent on every /v1 request. SpokeOps
# records it on the audit row of each change the call makes, marked unverified.
PIPELINE_PROVIDER_HEADER = "X-SpokeOps-Pipeline-Provider"
PIPELINE_REPO_HEADER = "X-SpokeOps-Pipeline-Repo"
PIPELINE_REF_HEADER = "X-SpokeOps-Pipeline-Ref"
PIPELINE_SHA_HEADER = "X-SpokeOps-Pipeline-Sha"
PIPELINE_RUN_URL_HEADER = "X-SpokeOps-Pipeline-Run-Url"
# (pip P2g) The pull request the job builds, when it builds one: GitHub's number or Azure Repos' id. Declared, like the
# five above; SpokeOps names the pull request on the change and in the audit export.
PIPELINE_PULL_REQUEST_HEADER = "X-SpokeOps-Pipeline-Pull-Request"
PIPELINE_HEADER_MAX_CHARS = 512
# Proof of the job behind a call (the verified subject). The GitHub attestation is a second OIDC
# token minted for SpokeOps' own audience; Azure DevOps cannot mint one, so the build is named and
# SpokeOps reads it back. Neither header is a login, and neither is ever printed.
ATTESTATION_HEADER = "X-SpokeOps-Pipeline-Attestation"
BUILD_HEADER = "X-SpokeOps-Pipeline-Build"
# (pcb AP/WR, P5.2c(vi)) With BUILD_HEADER, an Azure DevOps job also sends its own System.AccessToken (from
# SYSTEM_ACCESSTOKEN, when the step maps it; the task always does), so SpokeOps can prove the caller is that build,
# and the deployment job's environment (ENVIRONMENT_NAME). The token is never printed or logged.
BUILD_TOKEN_HEADER = "X-SpokeOps-Pipeline-Build-Token"
ENVIRONMENT_HEADER = "X-SpokeOps-Pipeline-Environment"
ATTESTATION_AUDIENCE_SUFFIX = "/pipeline-attestation"
ATTESTATION_MARGIN_S = 60
ATTESTATION_RETRY_AFTER_FAILURE_S = 120
# The CIs that hand a job a ready ID token (GitLab, Bitbucket, CircleCI), and the two that mint one on
# request (GitHub, GitHub Enterprise Server). The provider names are the ones SpokeOps verifies by.
PROVIDER_GITHUB = "github"
PROVIDER_GHES = "github_enterprise_server"
PROVIDER_GITLAB = "gitlab"
PROVIDER_BITBUCKET = "bitbucket"
PROVIDER_CIRCLECI = "circleci"
# GitLab's ID token lives in a variable the job names under id_tokens. This is the name the README uses.
ID_TOKEN_ENV_DEFAULT = "SPOKEOPS_ID_TOKEN"
ID_TOKEN_ENV_SETTING = "SPOKEOPS_ID_TOKEN_ENV"
BITBUCKET_TOKEN_ENV = "BITBUCKET_STEP_OIDC_TOKEN"
CIRCLECI_TOKEN_ENV = "CIRCLE_OIDC_TOKEN_V2"
ENV_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]{0,63}$")
# Variables that hold a login, never an attestation.
NOT_AN_ATTESTATION_ENV = frozenset({"SPOKEOPS_TOKEN", "SPOKEOPS_CLIENT_ASSERTION"})
ADO_HOST = "dev.azure.com"
VERSION_HEADER = "SpokeOps-Api-Version"
REPLAYED_HEADER = "Idempotent-Replayed"
# (pcb WR, P6.1c) Every /v1 answer to a CLI older than the security floor carries "<newest>; security". The CLI says
# so once on stderr; the exit code does not change.
CLIENT_UPDATE_HEADER = "SpokeOps-Client-Update"
CLIENT_UPDATE_WORDS = "SpokeOps CLI %s has security fixes. Update the CLI."
# (pcb WR, P2.4) What a connection failure adds: a job behind the hub firewall reaches SpokeOps only through the
# hub's own allow rules.
HUB_FIREWALL_WORDS = ("Behind a SpokeOps hub firewall, turn on Azure DevOps agents or GitHub Actions runners on the "
                      "hub.")
CONNECTION_FAILED_WORDS = "Could not reach the SpokeOps API. Check the API base address and the network. " + HUB_FIREWALL_WORDS

# ---------------------------------------------------------------------------
# The contract: operation table (pinned against the server's OpenAPI snapshot by
# a test and by `spokeops contract`) and the exit codes.
# ---------------------------------------------------------------------------
_WS = "/api/v1/workspaces/{workspace_id}"
# BEGIN GENERATED OPERATIONS by daas/api/scripts/gen_v1_clients.py from daas/api/openapi/spokeops-v1.json; do not edit by hand.
OPERATIONS = {
    "getBlueprintAdvancedVariables": ("GET", "/api/v1/blueprints/{blueprint_id}/advanced-variables"),
    "getBlueprintOutputContract": ("GET", "/api/v1/blueprints/{blueprint_id}/output-contract"),
    "listEventTypes": ("GET", "/api/v1/event-types"),
    "getEventType": ("GET", "/api/v1/event-types/{type}"),
    "getOpenApi": ("GET", "/api/v1/openapi.json"),
    "getStackFileSchema": ("GET", "/api/v1/stack-file/schema"),
    "getWhoAmI": ("GET", "/api/v1/whoami"),
    "getCascade": ("GET", _WS + "/cascades/{cascade_id}"),
    "cancelCascade": ("POST", _WS + "/cascades/{cascade_id}/cancel"),
    "deployBlueprint": ("POST", _WS + "/deployments"),
    "redeliverEvent": ("POST", _WS + "/event-deliveries/{delivery_id}/redeliver"),
    "listEventTargets": ("GET", _WS + "/event-targets"),
    "createEventTarget": ("POST", _WS + "/event-targets"),
    "getEventTarget": ("GET", _WS + "/event-targets/{target_id}"),
    "updateEventTarget": ("PATCH", _WS + "/event-targets/{target_id}"),
    "deleteEventTarget": ("DELETE", _WS + "/event-targets/{target_id}"),
    "listEventDeliveries": ("GET", _WS + "/event-targets/{target_id}/deliveries"),
    "pingEventTarget": ("POST", _WS + "/event-targets/{target_id}/ping"),
    "rotateEventTargetSecret": ("POST", _WS + "/event-targets/{target_id}/rotate-secret"),
    "listInstances": ("GET", _WS + "/instances"),
    "getInstance": ("GET", _WS + "/instances/{instance_id}"),
    "destroyInstance": ("POST", _WS + "/instances/{instance_id}/destroy"),
    "requestInstanceDestroy": ("POST", _WS + "/instances/{instance_id}/destroy-requests"),
    "promoteToEnvironment": ("POST", _WS + "/instances/{instance_id}/environment-promotions"),
    "listInstanceMigrations": ("GET", _WS + "/instances/{instance_id}/migrations"),
    "migrateInstance": ("POST", _WS + "/instances/{instance_id}/migrations"),
    "getInstanceOutputs": ("GET", _WS + "/instances/{instance_id}/outputs"),
    "redeployInstance": ("POST", _WS + "/instances/{instance_id}/redeploy"),
    "createRelease": ("POST", _WS + "/instances/{instance_id}/releases"),
    "getRelease": ("GET", _WS + "/instances/{instance_id}/releases/{deployment_id}"),
    "promoteRelease": ("POST", _WS + "/instances/{instance_id}/releases/{deployment_id}/promote"),
    "retryRelease": ("POST", _WS + "/instances/{instance_id}/releases/{deployment_id}/retry"),
    "rollbackRelease": ("POST", _WS + "/instances/{instance_id}/releases/{deployment_id}/rollback"),
    "listInstanceRuns": ("GET", _WS + "/instances/{instance_id}/runs"),
    "getMigration": ("GET", _WS + "/migrations/{migration_id}"),
    "approveMigration": ("POST", _WS + "/migrations/{migration_id}/approve"),
    "cancelMigration": ("POST", _WS + "/migrations/{migration_id}/cancel"),
    "listMigrationEvents": ("GET", _WS + "/migrations/{migration_id}/events"),
    "rejectMigration": ("POST", _WS + "/migrations/{migration_id}/reject"),
    "listPreviewEnvironments": ("GET", _WS + "/preview-environments"),
    "getPreviewEnvironment": ("GET", _WS + "/preview-environments/{key}"),
    "upsertPreviewEnvironment": ("PUT", _WS + "/preview-environments/{key}"),
    "closePreviewEnvironment": ("POST", _WS + "/preview-environments/{key}/close"),
    "getPreviewPolicy": ("GET", _WS + "/preview-policy"),
    "putPreviewPolicy": ("PUT", _WS + "/preview-policy"),
    "createProposal": ("POST", _WS + "/proposals"),
    "getProposal": ("GET", _WS + "/proposals/{proposal_id}"),
    "approveProposal": ("POST", _WS + "/proposals/{proposal_id}/approve"),
    "rejectProposal": ("POST", _WS + "/proposals/{proposal_id}/reject"),
    "getRun": ("GET", _WS + "/runs/{run_id}"),
    "requestReplaceAcknowledgement": ("POST", _WS + "/runs/{run_id}/acknowledgement-requests"),
    "approveRun": ("POST", _WS + "/runs/{run_id}/approve"),
    "cancelRun": ("POST", _WS + "/runs/{run_id}/cancel"),
    "listRunEvents": ("GET", _WS + "/runs/{run_id}/events"),
    "streamRunEvents": ("GET", _WS + "/runs/{run_id}/events/stream"),
    "getRunOutcome": ("GET", _WS + "/runs/{run_id}/outcome"),
    "rejectRun": ("POST", _WS + "/runs/{run_id}/reject"),
    "listSpokes": ("GET", _WS + "/spokes"),
    "applyStackFile": ("POST", _WS + "/stack-files/apply"),
    "planStackFile": ("POST", _WS + "/stack-plans"),
    "getStackPlan": ("GET", _WS + "/stack-plans/{plan_id}"),
    "requestStackDestroy": ("POST", _WS + "/stacks/destroy-requests"),
    "exportStackFile": ("GET", _WS + "/stacks/export"),
    "getStack": ("GET", _WS + "/stacks/{baseName}"),
    "deployStack": ("POST", _WS + "/stacks/{set_id}/deploy"),
}
# END GENERATED OPERATIONS

# Query parameters the CLI sends. A test checks each one is declared by the server's snapshot.
QUERY_PARAMS = {
    "listRunEvents": ("cursor", "includeLogs", "limit"),
    "listInstanceRuns": ("limit", "after"),
    "listEventDeliveries": ("state", "cursor"),
    "listInstanceMigrations": ("limit",),
    "getInstanceOutputs": ("require",),
    "getBlueprintOutputContract": ("version",),
    "getBlueprintAdvancedVariables": ("version", "variant"),
    "exportStackFile": ("spoke", "baseName", "instanceId"),
    "getStack": ("spokeId",),
    "listInstances": ("name", "blueprintId", "spokeId", "state", "limit", "after"),
    "listPreviewEnvironments": ("status",),
    "getStackFileSchema": ("kind",),
}

# Operations whose request must carry an Idempotency-Key. The others honour one when given.
KEY_REQUIRED = frozenset({
    "deployBlueprint", "redeployInstance", "destroyInstance", "deployStack", "createProposal",
    "createRelease", "promoteRelease", "rollbackRelease", "retryRelease", "migrateInstance", "createEventTarget",
    "applyStackFile", "upsertPreviewEnvironment", "requestInstanceDestroy", "requestStackDestroy",
    "putPreviewPolicy", "promoteToEnvironment",
})

# Operations whose key the server does not require, but the CLI always sends one: a retry after a
# timeout must replay the first call, not make a second record. The key is new for each run of the
# command (per_invocation_key), so one pipeline step that plans the same file twice, before and after
# a deploy, gets two fresh plans, never a replay of the first.
KEY_PER_INVOCATION = frozenset({"planStackFile"})

EXIT_OK = 0
EXIT_CLI_ERROR = 1
EXIT_USAGE = 2
EXIT_AUTH = 3
EXIT_REFUSED = 4
EXIT_UNAVAILABLE = 5
EXIT_FAILED = 10
EXIT_CANCELED = 11
EXIT_HELD = 12
EXIT_HEALTH_CHECK_FAILED = 13
EXIT_REJECTED = 14
EXIT_EXPIRED = 15
# (pcb WR, P3.1d, D15) A release whose new image failed its health check and that SpokeOps put back (16), and a release
# that went through but whose health SpokeOps could not check (17, the default; --allow-unverified keeps 0).
EXIT_ROLLED_BACK = 16
EXIT_HEALTH_UNVERIFIED = 17
EXIT_AWAITING_APPROVAL = 20
EXIT_PREFLIGHT_BLOCKED = 21
EXIT_PROPOSAL_REQUIRED = 22
EXIT_TIMEOUT = 30
# `plan --detailed-exitcode`, Terraform's convention: 0 no changes, 40 changes that apply on their own,
# 41 changes that wait for a person, 42 an apply that would be refused now.
EXIT_PLAN_HAS_CHANGES = 40
EXIT_PLAN_NEEDS_A_PERSON = 41
EXIT_PLAN_WOULD_BE_REFUSED = 42

EXIT_CODES = {
    "OK": EXIT_OK,
    "CLI_ERROR": EXIT_CLI_ERROR,
    "USAGE": EXIT_USAGE,
    "AUTH_OR_ACCESS_REFUSED": EXIT_AUTH,
    "REQUEST_REFUSED": EXIT_REFUSED,
    "SERVICE_UNAVAILABLE": EXIT_UNAVAILABLE,
    "RUN_FAILED": EXIT_FAILED,
    "CANCELED": EXIT_CANCELED,
    "HELD_BY_PLATFORM": EXIT_HELD,
    "HEALTH_CHECK_FAILED": EXIT_HEALTH_CHECK_FAILED,
    "REJECTED": EXIT_REJECTED,
    "APPROVAL_EXPIRED": EXIT_EXPIRED,
    "ROLLED_BACK": EXIT_ROLLED_BACK,
    "HEALTH_UNVERIFIED": EXIT_HEALTH_UNVERIFIED,
    "AWAITING_APPROVAL": EXIT_AWAITING_APPROVAL,
    "PREFLIGHT_BLOCKED": EXIT_PREFLIGHT_BLOCKED,
    "PROPOSAL_REQUIRED": EXIT_PROPOSAL_REQUIRED,
    "TIMED_OUT": EXIT_TIMEOUT,
    "PLAN_HAS_CHANGES": EXIT_PLAN_HAS_CHANGES,
    "PLAN_NEEDS_A_PERSON": EXIT_PLAN_NEEDS_A_PERSON,
    "PLAN_WOULD_BE_REFUSED": EXIT_PLAN_WOULD_BE_REFUSED,
}

# outcome.result -> exit code, for a settled or stopped outcome.
EXIT_BY_RESULT = {
    "applied": EXIT_OK,
    "destroyed": EXIT_OK,
    # (13, 10 Nov, p51) A finished release: SpokeOps let go of it and deleted nothing in Azure.
    "released": EXIT_OK,
    "failed": EXIT_FAILED,
    "canceled": EXIT_CANCELED,
    "held": EXIT_HELD,
    "health_check_failed": EXIT_HEALTH_CHECK_FAILED,
    # (pcb WR, P3.1d) Contract 1.11.0: the new image failed its health check and SpokeOps put the one before it back.
    "rolled_back": EXIT_ROLLED_BACK,
    "rejected": EXIT_REJECTED,
    "expired": EXIT_EXPIRED,
    "awaiting_approval": EXIT_AWAITING_APPROVAL,
    "preflight_blocked": EXIT_PREFLIGHT_BLOCKED,
}
# (pcb WR, P3.1d) A release whose put-back failed after a failed health check (failureClass, result failed): the bad
# image may still serve, so it exits 13 like a health check that failed with nothing put back.
HEALTH_FAILED_RUN_CLASSES = frozenset({"release_restore_failed"})
# (pcb WR, P3.1d, D15) The caution a release that went through carries when SpokeOps could not check its health.
CAUTION_HEALTH_UNVERIFIED = "RELEASE_HEALTH_UNVERIFIED"
# (pcb PT/WR, P1.1) A trusted pipeline's run whose own plan differs from the plan its pull request showed waits for
# Approve & Apply in the portal: for the merge job that is a refusal (4), never a wait (20).
STACK_PLAN_DIFFERS = "STACK_PLAN_DIFFERS"
# (pcb PT/WR, P1.5) A run a newer commit of the same file replaced before it applied: nothing changed and the newer
# run carries on, so the job that sent the older commit ends well (0).
SUPERSEDED_BY_NEWER_COMMIT = "SUPERSEDED_BY_NEWER_COMMIT"
# (pcb RQ/WR, P1.5d, D16) A run whose state lock outlasted -lock-timeout: failed (10). The server already waited, so the
# CLI sends nothing again; it prints the run's words.
RUN_STATE_LOCKED = "RUN_STATE_LOCKED"
# (pcb RE/WR carry 2) A stack file's fire that started part of the file, then met a run already going on another of its
# resources: held, instance_busy, retryable, like PROPOSAL_NOT_STARTED_INSTANCE_BUSY, so `apply` sends the file again.
PROPOSAL_PARTLY_STARTED_INSTANCE_BUSY = "PROPOSAL_PARTLY_STARTED_INSTANCE_BUSY"
PARTLY_STARTED_WORDS = "Part of this file started, and another run was using a resource in it."
# Run outcome codes whose own words the CLI prints on stderr (not silenced by --quiet).
SAID_OUTCOME_CODES = frozenset({STACK_PLAN_DIFFERS, RUN_STATE_LOCKED, "RUN_ROLLED_BACK"})
# (pcb AP/WR, P5.1, P5.2c) Refusals whose own words the CLI prints on stderr, beside the JSON: a sign-in an expired or
# Preview-only registration may not make (3), and a door's locked setting or missing requirement (4). For
# STACK_REQUIREMENTS each issue's own sentence is printed.
SAID_REFUSAL_CODES = frozenset({
    "SERVICE_IDENTITY_EXPIRED", "SERVICE_IDENTITY_PREVIEW_ONLY", "SERVICE_IDENTITY_SECRET_NOT_ACCEPTED",
    "SETTING_IMMUTABLE", "SETTING_LOCKED", "STACK_REQUIREMENTS", "V1_REQUIRED_INPUTS_MISSING",
})
# A failed run that SpokeOps refused before it applied anything, because the change asked for something
# the platform holds back by design (outcome.failureClass, with details.nothingChanged true). Nothing
# changed and the same request is refused again, so it exits as a refusal (4), not as a failed run (10).
# A run a preflight check refused reads the same way (class preflight): Azure was never asked. A parked,
# fixable refusal has its own result, preflight_blocked, and keeps its own exit.
REFUSED_RUN_CLASSES = frozenset({"refused_before_apply", "preflight"})
# A run SpokeOps held before it started because the app's database migration was still running
# (outcome.failureClass, with details.retryable true). The server settles it held or failed, by its own
# setting; the CLI exits 12 (held) either way and prints the run's words, so a pipeline can tell
# "run it again once the migration finishes" from a run that failed (10). A run whose preflight failed only
# because the platform's checks ran out of time, also on their one retry (preflight_timeout), reads the same way:
# nothing started, and running it again is safe. Before that, a deploy or redeploy also waits and checks again,
# up to twice over a few minutes; a teardown does not.
# (pip P1d) A file apply that met another run on its member after the busy check (two applies at once) reads held with
# class instance_busy: nothing ran, and `apply` sends the file again.
HELD_RUN_CLASSES = frozenset({"migration_running", "preflight_timeout", "instance_busy"})
# The refusals a person's approve meets after the window: the CLI reads them the same way as an expired outcome.
EXPIRED_CODES = frozenset({"PROPOSAL_EXPIRED", "RUN_APPROVAL_EXPIRED", "MIGRATION_APPROVAL_EXPIRED"})
# An approved change whose start SpokeOps held back (the workspace changed since review, a freeze, a
# lock...): it reads result awaiting_approval (exit 20, a person must act) and a wait stops on it even
# with --wait-through-approval, because no run starts until a person acts in the portal.
NOT_STARTED_CODES = frozenset({"PROPOSAL_APPROVED_NOT_STARTED"})

# The inputs of the GitHub Action and of the Azure DevOps task, in kebab case. `action-run` reads each
# from INPUT_<NAME> in the environment, so no input is ever spliced into a shell line.
ACTION_INPUTS = (
    "command", "workspace", "blueprint", "instance", "environment", "spoke", "inputs", "inputs-file",
    "advanced-variables", "wait", "wait-through-approval", "timeout-minutes", "propose-if-required",
    "idempotency-key", "allow-exit-codes", "auth", "client-id", "tenant-id", "identity", "api-base", "args",
    "id", "stack-set", "base-name",
    "image", "traffic", "label", "release-id", "commit", "migration-command", "migration-args",
    "migration-env", "timeout-seconds", "commit-status", "status-context", "require-published",
    "file", "base-name-override", "plan-id", "comment", "summary", "detailed-exitcode", "review-plan",
    "approval-window", "swap", "preview-key", "stack-file", "ttl",
    "migrate-commit", "migrate-image", "package-url", "package-sha256",
    # (pcb WR, P6.2e, P3.1d, P4.3b, P1.4f) Contract 1.11.0's wrapper inputs.
    "follow-logs", "strict", "images", "changed-only", "allow-unverified", "health-timeout", "rollback-to",
)
# (pip P1e) A pipeline cannot destroy or approve (the API refuses both), so neither wrapper offers them; it asks for a
# removal with destroy-request, and a person decides.
ACTION_COMMANDS = (
    "deploy", "redeploy", "stack-deploy", "run-wait", "proposal-wait", "cascade-wait",
    "outputs", "cancel-run",
    "release", "release-promote", "migrate", "migration-wait",
    "plan", "apply", "stack-export", "preview-up", "preview-close", "stack-get",
    "environment-promote", "destroy-request",
    # (pcb WR, P3.1d, P3.2-inherit, P6.2e) Put a release back, send a failed one again, ask a person to acknowledge.
    "release-rollback", "release-retry", "request-ack",
)
# The commands the wrappers no longer offer, and where each went.
PERSON_ONLY_COMMANDS = ("destroy", "approve-run")
# The commands whose request can carry the commit that a status is reported on.
# (pcb GH/WR, P4.1) plan and preview-up post their own check (spokeops/<env>/plan, spokeops/<env>/preview).
COMMIT_STATUS_COMMANDS = ("deploy", "redeploy", "stack-deploy", "release", "release-rollback", "release-retry", "apply",
                          "migrate", "environment-promote", "plan", "preview-up")
# The commands that take an approval window.
APPROVAL_WINDOW_COMMANDS = ("deploy", "redeploy", "stack-deploy", "release", "release-promote", "release-rollback",
                            "release-retry", "migrate", "apply", "preview-up", "environment-promote", "destroy-request")
# (pcb WR, P3.1d) The wrapper commands that read a release back: allow-unverified and health-timeout go with them.
RELEASE_COMMANDS = ("release", "release-promote", "release-rollback", "release-retry")
# The release commands that take health-timeout: a promote and a retry keep the window their release asked for.
HEALTH_TIMEOUT_COMMANDS = ("release", "release-rollback")
# (pcb WR, P1.2b) A wrapper plan reads the detailed exit codes unless the step turns them off, and treats 40 and 41 as
# a green step (the exit-code output keeps them), so only an apply that would be refused (42) turns the check red.
PLAN_GREEN_EXIT_CODES = (EXIT_PLAN_HAS_CHANGES, EXIT_PLAN_NEEDS_A_PERSON)

# Token handling: renew when the token is this close to its expiry (seconds).
REFRESH_MARGIN_S = 300
#: (GH-SIGNIN-11) Entra's answers when it has no federated credential for the token's issuer and subject yet.
#: A credential added minutes ago can answer this way while it reaches every Entra region.
FEDERATED_RECORD_CODES = (70021, 700211, 700213)
FEDERATED_RECORD_RE = re.compile(r"\bAADSTS(?:70021|700211|700213)\b")
FEDERATED_RECORD_RETRY_S = (10, 20, 40, 60)
FEDERATED_RECORD_WAIT = "Entra found no federated credential for this job yet. Trying again in %d seconds."
FEDERATED_RECORD_HINT = ("Entra can take a few minutes to accept a new credential. If you added one just now, "
                         "run the job again shortly.")
SUBMIT_BUDGET_MAX_S = 900
READ_BUDGET_S = 300
HTTP_TIMEOUT_S = 60
KEY_PATTERN = re.compile(r"^[A-Za-z0-9._:/@+=-]{8,200}$")
TENANT_PATTERN = re.compile(r"^[A-Za-z0-9.\-]{1,255}$")
# A release is named by digest, so what runs is exactly what was built (REL design 4.2).
DIGEST_RE = re.compile(
    r"^(?P<repo>[a-z0-9]+([._-][a-z0-9]+)*(:[0-9]+)?(/[a-z0-9]+([._-][a-z0-9]+)*)+)"
    r"(:[A-Za-z0-9_][A-Za-z0-9_.-]{0,127})?@sha256:[a-f0-9]{64}$")
LABEL_RE = re.compile(r"^[a-z][a-z0-9-]{0,30}[a-z0-9]$")
COMMIT_SHA_RE = re.compile(r"^[0-9a-f]{40}([0-9a-f]{24})?$")
STATUS_CONTEXT_RE = re.compile(r"^[A-Za-z0-9._-]{1,40}$")
# An id an Action input may carry as a bare word. It cannot start with "-", so it is never read as a flag.
SAFE_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:@+=-]{0,199}$")
# A stack file travels as text, so the server stays the only parser. The limit is the server's.
STACK_FILE_MAX_BYTES = 262144
BASE_NAME_RE = re.compile(r"^[a-z][a-z0-9-]{1,30}[a-z0-9]$")
PLAN_DONE = ("finished", "failed", "expired")
PREVIEW_KEY_RE = re.compile(r"^[a-z0-9]([a-z0-9-]{0,14}[a-z0-9])?$")
TTL_RE = re.compile(r"^(\d{1,5})([hd]?)$")
# A pipeline may only shorten the approval window of what its call opens: 5 minutes to 90 days.
APPROVAL_WINDOW_MIN_S = 300
APPROVAL_WINDOW_MAX_S = 7776000
APPROVAL_WINDOW_RE = re.compile(r"^(\d{1,9})([smhd]?)$")
ORG_LABEL_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9-]{0,63}")
GITHUB_API_DEFAULT = "https://api.github.com"
PLAN_MARKER_PROPERTY = "SpokeOps.PlanMarker"
PREVIEW_MARKER_PROPERTY = "SpokeOps.PreviewMarker"
# The first line of a preview's pull request comment. The comment that carries it is the one that is updated.
PREVIEW_MARKER_RE = re.compile(r"^<!-- spokeops:preview v1 [^\r\n>]{1,300} -->")
# GitHub refuses a comment longer than 65,536 characters. SpokeOps cuts its own at 60,000.
COMMENT_MAX_CHARS = 65000
# A package for the Function App lane: where it is, and the digest it must have.
PACKAGE_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
PACKAGE_URL_MAX_CHARS = 2048
# A migration that SpokeOps held for its own reason is submitted again under a derived key.
MIGRATE_HELD_RESUBMITS = 5
HELD_RESUBMIT_DELAY_S = 15
RETRYABLE_HELD_CLASSES = frozenset({"instance_busy", "registry_access_pending", "migration_not_started"})
WEBHOOK_TOLERANCE_S = 300
# (pip P1d) The refusal of a file apply whose member has a run going. It is retryable: `apply` waits for that run,
# up to the command's own --timeout, and sends the file again.
INSTANCE_BUSY = "INSTANCE_BUSY"
# (pip P2d) The Terraform log steps (services/log_chunk_whole_mask.LOG_CHUNK_STEP_IDS). --follow-logs asks for them
# and prints each chunk as the block it is. A poll reads pages of FOLLOW_PAGE_LIMIT events, at most FOLLOW_MAX_PAGES.
LOG_CHUNK_STEP_IDS = ("terraform.init.log", "terraform.plan.log", "terraform.apply.log", "terraform.import.log")
FOLLOW_PAGE_LIMIT = 500
FOLLOW_MAX_PAGES = 10
# (pip P1e) A CI job that is canceled stops its CLI with SIGINT or SIGTERM, and kills it seconds later. The CLI then
# sends one cancel for what it started, within this many seconds, and exits 11.
STOP_CANCEL_BUDGET_S = 5
CANCEL_OPS = {"run": ("cancelRun", "run_id"), "cascade": ("cancelCascade", "cascade_id"),
              "migration": ("cancelMigration", "migration_id")}

# Clock and sleep are module-level so tests can drive time.
_sleep = time.sleep
_monotonic = time.monotonic
_now = time.time


def _jitter(seconds):
    return seconds * random.uniform(0.8, 1.2)


# ---------------------------------------------------------------------------
# Errors and documents
# ---------------------------------------------------------------------------
def error_body(code, message, *, retryable=False, retry_after=None, details=None, request_id=None):
    """The same shape the server's V1Error has."""
    return {
        "code": code,
        "message": message,
        "retryable": bool(retryable),
        "retryAfter": retry_after,
        "details": details,
        "requestId": request_id,
    }


class CliExit(Exception):
    """Stop with this exit code. `doc` is the one JSON document printed on the way out."""

    def __init__(self, code, error=None, doc=None):
        super().__init__(code)
        self.code = code
        self.error = error
        self.doc = doc if doc is not None else {"exitCode": code, "error": error}


def usage_error(code, message):
    return CliExit(EXIT_USAGE, error_body(code, message))


class _NoFederatedRecord(CliExit):
    """Entra found no federated credential for the token (FEDERATED_RECORD_CODES): the first sign-in tries again."""


def _no_federated_record(parsed, description):
    codes = parsed.get("error_codes") if isinstance(parsed, dict) else None
    if isinstance(codes, list) and any(isinstance(c, int) and c in FEDERATED_RECORD_CODES for c in codes):
        return True
    return bool(FEDERATED_RECORD_RE.search(description or ""))


class ApiError(Exception):
    """The service refused, or could not be reached within the retry budget."""

    def __init__(self, status, envelope, exhausted=False):
        super().__init__(envelope.get("code"))
        self.status = status
        self.envelope = envelope
        self.exhausted = exhausted


def exit_for_api_error(err):
    code = err.envelope.get("code")
    if err.status == 409 and code == "PROPOSAL_REQUIRED":
        return EXIT_PROPOSAL_REQUIRED
    if err.status == 409 and code in EXPIRED_CODES:
        return EXIT_EXPIRED
    if err.status in (401, 403):
        return EXIT_AUTH
    if err.exhausted or err.status >= 500 or err.status == 0:
        return EXIT_UNAVAILABLE
    return EXIT_REFUSED


class _Parser(argparse.ArgumentParser):
    def error(self, message):
        self.print_usage(sys.stderr)
        raise usage_error("USAGE", message)


# ---------------------------------------------------------------------------
# HTTP
# ---------------------------------------------------------------------------
class _NoRedirect(urllib.request.HTTPRedirectHandler):
    """A redirect would carry the Authorization header to another host. Refuse to follow one."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class Transport(Exception):
    pass


class Raw(object):
    def __init__(self, status, headers, body):
        self.status = status
        self.headers = headers
        self.body = body


def _is_loopback(host):
    host = (host or "").lower()
    return host in ("localhost", "127.0.0.1", "::1", "[::1]") or host.endswith(".localhost")


def require_secure(url, what):
    """Tokens only travel over https. Plain http is accepted for a loopback host (tests, local dev)."""
    parts = urllib.parse.urlsplit(url)
    if parts.scheme == "https" or (parts.scheme == "http" and _is_loopback(parts.hostname)):
        return
    raise usage_error("INSECURE_URL", "The %s must start with https://, so a token is never sent in clear text." % what)


# Where a sign-in proof or a token may go when a setting comes from the environment, which any
# pipeline variable can set. daas/integrations/sign-in-hosts.json holds these lists, and
# api/tests/test_the_cli_the_provider_and_the_task_read_one_sign_in_host_list.py holds this copy to it.
SIGN_IN_HOSTS = ("login.microsoftonline.com", "login.microsoftonline.us", "login.chinacloudapi.cn",
                 "login.partner.microsoftonline.cn")
ENV_API_HOSTS = ("api.spokeops.cloud",)
SCOPE_PATTERN = r"api://[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{12}/\.default"
# Lets a loopback sign-in host or API address from the environment through, for the test rig
# (spokeops_cli_harness.py turns it on). False in every release build.
LOOPBACK_FOR_TESTS = False


def _exact_https_host(url, hosts):
    """True when `url` is https on one of `hosts`, spelled exactly: no user, port, path, query or trailing dot."""
    if re.search(r"[\s\x00-\x1f\x7f\\]", url):
        return False
    parts = urllib.parse.urlsplit(url)
    return (parts.scheme == "https" and parts.netloc.lower() in hosts and parts.path in ("", "/")
            and not parts.query and not parts.fragment and "?" not in url and "#" not in url)


def _loopback_for_tests(url):
    if not LOOPBACK_FOR_TESTS:
        return False
    parts = urllib.parse.urlsplit(url)
    return parts.scheme in ("http", "https") and not parts.username and _is_loopback(parts.hostname)


def require_sign_in_host(url):
    """The sign-in host receives the pipeline's federated proof, so only Microsoft's own hosts get it."""
    if _exact_https_host(url, SIGN_IN_HOSTS) or _loopback_for_tests(url):
        return
    raise usage_error("AUTHORITY_HOST_NOT_ALLOWED", "SPOKEOPS_AUTHORITY_HOST must be one of Microsoft's sign-in hosts: %s."
                      % or_join(["https://" + h for h in SIGN_IN_HOSTS]))


def require_scope(scope):
    """Only a SpokeOps API scope, so the exchange cannot hand out an Azure Resource Manager or Graph token."""
    if not re.fullmatch(SCOPE_PATTERN, scope):
        raise usage_error("SCOPE_NOT_ALLOWED", "SPOKEOPS_SCOPE must be a SpokeOps API scope, like %s." % DEFAULT_SCOPE)


def require_env_api_base(url):
    """An API address from SPOKEOPS_API_BASE gets every token, so it may name only SpokeOps' own host."""
    if _exact_https_host(url, ENV_API_HOSTS) or _loopback_for_tests(url):
        return
    raise usage_error("API_BASE_NOT_ALLOWED", "SPOKEOPS_API_BASE takes only %s, so pass another address with --api-base."
                      % or_join(["https://" + h for h in ENV_API_HOSTS]))


# The usual CA bundle files, in the order they are tried. A compiled CLI carries the OpenSSL of the
# machine that built it, whose default CA file may not exist on this one.
CA_BUNDLE_FILES = (
    "/etc/ssl/certs/ca-certificates.crt",                 # Debian, Ubuntu
    "/etc/pki/tls/certs/ca-bundle.crt",                   # Fedora, RHEL
    "/etc/ssl/ca-bundle.pem",                             # openSUSE
    "/etc/pki/tls/cacert.pem",
    "/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem",  # RHEL 7 and later
    "/etc/ssl/cert.pem",                                  # Alpine, macOS
)
_SSL_CONTEXT = []


def _ca_bundle(env=None, platform=None, default_cafile=None, exists=os.path.isfile):
    """The CA file to load, or None for the default context.

    SSL_CERT_FILE or SSL_CERT_DIR, Windows (its own stores) and an OpenSSL whose default CA file
    exists keep the default. Otherwise the first usual bundle file that exists; none keeps the default.
    """
    env = os.environ if env is None else env
    platform = sys.platform if platform is None else platform
    if env.get("SSL_CERT_FILE") or env.get("SSL_CERT_DIR") or platform.startswith("win"):
        return None
    if default_cafile is not None:
        return None
    for path in CA_BUNDLE_FILES:
        if exists(path):
            return path
    return None


def _ssl_context():
    """The one TLS context of every HTTPS call, made once.

    Python 3.12's default context, built by hand without the step that reads SSLKEYLOGFILE: any pipeline
    variable can set it, and a key log next to an HTTPS_PROXY makes the sign-in readable. So no key log is
    opened or written. Certificates and host names are checked as before.
    """
    if not _SSL_CONTEXT:
        cafile = _ca_bundle(default_cafile=ssl.get_default_verify_paths().cafile)
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        if cafile:
            context.load_verify_locations(cafile)
        else:
            context.load_default_certs()
        _SSL_CONTEXT.append(context)
    return _SSL_CONTEXT[0]


def _http(method, url, headers, body, timeout=HTTP_TIMEOUT_S):
    parts = urllib.parse.urlsplit(url)
    handlers = [_NoRedirect()]
    if _is_loopback(parts.hostname):
        handlers.append(urllib.request.ProxyHandler({}))
    handlers.append(urllib.request.HTTPSHandler(context=_ssl_context()))
    opener = urllib.request.build_opener(*handlers)
    req = urllib.request.Request(url, data=body, method=method)
    for k, v in headers.items():
        req.add_header(k, v)
    try:
        with opener.open(req, timeout=timeout) as resp:
            return Raw(resp.status, {k.lower(): v for k, v in resp.headers.items()}, resp.read())
    except urllib.error.HTTPError as e:
        try:
            data = e.read()
        except Exception:
            data = b""
        return Raw(e.code, {k.lower(): v for k, v in (e.headers or {}).items()}, data)
    except (urllib.error.URLError, OSError, http.client.HTTPException, socket.timeout) as e:
        raise Transport(type(e).__name__)


def _json_or_none(raw):
    try:
        return json.loads(raw.decode("utf-8")) if raw else None
    except (ValueError, UnicodeDecodeError):
        return None


def _retry_after_of(headers, envelope):
    value = headers.get("retry-after")
    if value is not None:
        try:
            return max(0, int(float(value)))
        except ValueError:
            pass
    ra = envelope.get("retryAfter") if isinstance(envelope, dict) else None
    return int(ra) if isinstance(ra, (int, float)) else None


def envelope_of(raw):
    """The error envelope of a non-2xx answer, whatever the body held."""
    parsed = _json_or_none(raw.body)
    retry_after = None
    if isinstance(parsed, dict) and isinstance(parsed.get("code"), str):
        env = error_body(
            parsed["code"],
            str(parsed.get("message") or "The service refused the request."),
            retryable=bool(parsed.get("retryable")),
            retry_after=parsed.get("retryAfter"),
            details=parsed.get("details"),
            request_id=parsed.get("requestId"),
        )
    else:
        env = error_body(
            "HTTP_%d" % raw.status,
            "The service answered with status %d." % raw.status,
            retryable=raw.status in (429, 502, 503, 504),
        )
    retry_after = _retry_after_of(raw.headers, env)
    env["retryAfter"] = retry_after
    return env


# ---------------------------------------------------------------------------
# Tokens
# ---------------------------------------------------------------------------
def jwt_exp(token):
    """The `exp` claim of a JWT, read without verifying it (the server verifies). None if absent."""
    try:
        part = token.split(".")[1]
        part += "=" * (-len(part) % 4)
        exp = json.loads(base64.urlsafe_b64decode(part.encode("ascii"))).get("exp")
        return float(exp) if exp is not None else None
    except Exception:
        return None


def _run_command(argv, env=None, timeout=60):
    """Run a command and return (returncode, stdout, stderr). A single seam so tests can fake `az`."""
    proc = subprocess.run(argv, capture_output=True, text=True, timeout=timeout, env=env)
    return proc.returncode, proc.stdout, proc.stderr


def _expired_error():
    return CliExit(EXIT_AUTH, error_body(
        "AUTH_TOKEN_EXPIRED",
        "The access token has expired and this login mode cannot renew it. "
        "Sign in again, or use github-oidc or client-assertion so the CLI can get a new one."))


class Auth(object):
    """Holds the bearer token and renews it: on a 401, and within five minutes of its expiry."""

    def __init__(self, cfg, say):
        self.cfg = cfg
        self.say = say
        self.mode = self._pick_mode()
        self._token = None
        self._exp = None
        self._assertion_from = None

    # -- mode ---------------------------------------------------------------
    def _pick_mode(self):
        cfg = self.cfg
        if cfg.auth != "auto":
            return cfg.auth
        if cfg.env.get("SPOKEOPS_TOKEN"):
            return "token"
        have_ids = bool(cfg.client_id and cfg.tenant_id)
        if cfg.env.get("ACTIONS_ID_TOKEN_REQUEST_URL") and have_ids:
            return "github-oidc"
        if have_ids and (cfg.env.get("SPOKEOPS_ASSERTION_COMMAND") or cfg.env.get("SPOKEOPS_CLIENT_ASSERTION")):
            return "client-assertion"
        return "az"

    @property
    def app_only(self):
        """These two modes always hold an app-only token, which the API accepts only with an identity header."""
        return self.mode in ("github-oidc", "client-assertion")

    # -- token --------------------------------------------------------------
    def token(self):
        if self._token is None:
            self._set(*self._first_acquire())
            if self._exp is not None and self._exp - _now() <= 0:
                raise _expired_error()
        elif self._exp is not None and self._exp - _now() <= REFRESH_MARGIN_S:
            self._soft_renew()
        return self._token

    def _set(self, token, exp):
        self._token = token
        self._exp = exp

    def _soft_renew(self):
        """Near expiry: get a new token if the mode can. Keep the old one while it is still valid."""
        if self.mode != "token":
            try:
                tok, exp = self._acquire()
            except CliExit:
                if self._exp - _now() <= 0:
                    raise
                return
            if exp is None or exp - _now() > 0:
                self._set(tok, exp)
                return
        if self._exp - _now() <= 0:
            raise _expired_error()

    def renew_after_401(self):
        """The server refused the token. Return True when a different token is ready to retry with."""
        old = self._token
        expired = self._exp is not None and self._exp - _now() <= 0
        if self.mode == "token":
            if expired:
                raise _expired_error()
            return False
        try:
            tok, exp = self._acquire()
        except CliExit:
            if expired:
                raise
            return False
        if tok == old:
            if expired:
                raise _expired_error()
            return False
        self._set(tok, exp)
        self.say("Signed in again with a fresh token.")
        return True

    def fork_refusal(self, after_az=False):
        """The refusal for a GitHub pull request from a fork, where the job meant to sign in with GitHub's OIDC
        token; else None. A job that holds the token request address is no such run."""
        env = self.cfg.env
        if env.get("ACTIONS_ID_TOKEN_REQUEST_URL") and env.get("ACTIONS_ID_TOKEN_REQUEST_TOKEN"):
            return None
        meant = self.mode == "github-oidc" or (
            after_az and self.cfg.auth == "auto" and self.cfg.client_id and self.cfg.tenant_id)
        if not meant or not github_fork_pull_request(env):
            return None
        return CliExit(EXIT_AUTH, error_body("AUTH_GITHUB_OIDC_UNAVAILABLE", GITHUB_FORK_NO_OIDC))

    # -- modes --------------------------------------------------------------
    def _first_acquire(self):
        """The first sign-in. (GH-SIGNIN-11) Entra can take a few minutes to accept a federated credential added just
        now, so an answer that it has none is tried again after 10, 20, 40 and 60 seconds, each time with a fresh
        assertion, while the command's own time allows. Any other refusal stops at once."""
        for delay in FEDERATED_RECORD_RETRY_S + (None,):
            try:
                return self._acquire()
            except _NoFederatedRecord:
                if delay is None or self.cfg.deadline() - _monotonic() < delay:
                    raise
                self.say(FEDERATED_RECORD_WAIT % delay)
                _sleep(delay)

    def _acquire(self):
        mode = self.mode
        if mode == "token":
            tok = (self.cfg.env.get("SPOKEOPS_TOKEN") or "").strip()
            if not tok:
                raise CliExit(EXIT_AUTH, error_body(
                    "AUTH_NOT_CONFIGURED", "SPOKEOPS_TOKEN is empty. Set it to a bearer token, or choose another --auth mode."))
            return tok, jwt_exp(tok)
        if mode == "az":
            return self._acquire_az()
        if mode == "github-oidc":
            return self._exchange(self._github_jwt())
        if mode == "client-assertion":
            return self._exchange(self._assertion())
        raise usage_error("USAGE", "Unknown --auth mode.")

    def _acquire_az(self):
        argv = ["az", "account", "get-access-token", "--scope", self.cfg.scope, "--query", "accessToken", "-o", "tsv"]
        if self.cfg.tenant_id:
            argv += ["--tenant", self.cfg.tenant_id]
        try:
            rc, out, _err = _run_command(argv)
        except FileNotFoundError:
            raise self.fork_refusal(after_az=True) or CliExit(EXIT_AUTH, error_body(
                "AUTH_AZ_NOT_FOUND", "The Azure CLI (az) was not found. Install it and sign in, or choose another --auth mode."))
        except subprocess.TimeoutExpired:
            raise self.fork_refusal(after_az=True) or CliExit(EXIT_AUTH, error_body(
                "AUTH_AZ_FAILED", "The Azure CLI took too long to return a token."))
        tok = (out or "").strip()
        if rc != 0 or not tok:
            raise self.fork_refusal(after_az=True) or CliExit(EXIT_AUTH, error_body(
                "AUTH_AZ_FAILED", "The Azure CLI could not return a token. Run az login for the identity you registered, then try again."))
        return tok, jwt_exp(tok)

    def _need_ids(self):
        if not (self.cfg.client_id and self.cfg.tenant_id):
            raise self.fork_refusal() or usage_error(
                "MISSING_LOGIN_SETTINGS",
                "Set SPOKEOPS_CLIENT_ID and SPOKEOPS_TENANT_ID (or --client-id and --tenant-id) for this login mode.")
        if not TENANT_PATTERN.match(self.cfg.tenant_id):
            raise usage_error("MISSING_LOGIN_SETTINGS", "The tenant id is not valid.")

    def _github_jwt(self):
        """Ask the GitHub runner for an OIDC token for the Entra token exchange."""
        self._need_ids()
        url = self.cfg.env.get("ACTIONS_ID_TOKEN_REQUEST_URL")
        bearer = self.cfg.env.get("ACTIONS_ID_TOKEN_REQUEST_TOKEN")
        if not url or not bearer:
            raise self.fork_refusal() or CliExit(EXIT_AUTH, error_body(
                "AUTH_GITHUB_OIDC_UNAVAILABLE",
                "GitHub did not offer an OIDC token. Add 'permissions: id-token: write' to the workflow job."))
        require_secure(url, "GitHub token request address")
        url += ("&" if "?" in url else "?") + urllib.parse.urlencode({"audience": GITHUB_OIDC_AUDIENCE})
        headers = {"Authorization": "bearer " + bearer, "Accept": "application/json", "User-Agent": USER_AGENT}
        raw = self._call_with_retries("GET", url, headers, None, "AUTH_GITHUB_OIDC_UNAVAILABLE",
                                      "Could not get an OIDC token from GitHub.")
        value = (_json_or_none(raw.body) or {}).get("value") if raw.status == 200 else None
        if not value:
            # The request address and token above exist only when the job has the id-token permission,
            # so the permission is never the cause here.
            said = ("GitHub refused the request for this job's OIDC token (status %d)." % raw.status
                    if raw.status != 200 else "GitHub answered without an OIDC token.")
            raise CliExit(EXIT_AUTH, error_body(
                "AUTH_GITHUB_OIDC_UNAVAILABLE",
                said + " Try again in a moment. If it keeps failing, check GitHub's status page for Actions.",
                details={"status": raw.status}))
        return value

    def _assertion(self):
        """A federated assertion: from SPOKEOPS_ASSERTION_COMMAND (renewable) or SPOKEOPS_CLIENT_ASSERTION (fixed)."""
        self._need_ids()
        command = self.cfg.env.get("SPOKEOPS_ASSERTION_COMMAND")
        if command:
            try:
                rc, out, _err = _run_command(shlex.split(command), env=dict(self.cfg.env))
            except (OSError, ValueError, subprocess.TimeoutExpired):
                rc, out = 1, ""
            tok = (out or "").strip()
            if rc == 0 and tok:
                self._assertion_from = "command"
                return tok
            if not (self.cfg.env.get("SPOKEOPS_CLIENT_ASSERTION") or "").strip():
                raise CliExit(EXIT_AUTH, error_body(
                    "AUTH_ASSERTION_COMMAND_FAILED", "The command in SPOKEOPS_ASSERTION_COMMAND did not return an assertion."))
        tok = (self.cfg.env.get("SPOKEOPS_CLIENT_ASSERTION") or "").strip()
        if not tok:
            raise CliExit(EXIT_AUTH, error_body(
                "AUTH_NOT_CONFIGURED", "Set SPOKEOPS_CLIENT_ASSERTION or SPOKEOPS_ASSERTION_COMMAND for client-assertion login."))
        self._assertion_from = "fixed"
        return tok

    def _assertion_expired_error(self, status):
        """Entra's AADSTS700024: the federated assertion (not the access token) is outside its valid time range.
        The way out depends on where the assertion came from."""
        if self.mode == "github-oidc":
            message = ("Entra refused the OIDC token from GitHub because it has expired or is not valid yet. "
                       "The CLI asks GitHub for a new one at each sign-in, so try again in a moment.")
        elif self._assertion_from == "command":
            message = ("Entra refused the assertion from SPOKEOPS_ASSERTION_COMMAND because it has expired or is not "
                       "valid yet. Make the command print a fresh assertion each time it runs.")
        else:
            message = ("Entra refused the assertion in SPOKEOPS_CLIENT_ASSERTION because it has expired or is not valid "
                       "yet. Give a fresh one, or set SPOKEOPS_ASSERTION_COMMAND to a command that prints one, so the "
                       "CLI can renew it during a long wait.")
        return CliExit(EXIT_AUTH, error_body("AUTH_ASSERTION_EXPIRED", message, details={"status": status}))

    def _call_with_retries(self, method, url, headers, body, code, message):
        last = None
        for attempt in range(3):
            try:
                raw = _http(method, url, headers, body, timeout=30)
            except Transport:
                raw = None
            if raw is not None and raw.status < 500:
                return raw
            last = raw
            if attempt < 2:
                _sleep(2 * (attempt + 1))
        raise CliExit(EXIT_AUTH, error_body(code, message + " Try again in a moment.",
                                            details={"status": last.status} if last is not None else None))

    def _exchange(self, assertion):
        """Swap a federated assertion for an Entra v2 app-only token for the SpokeOps API."""
        self._need_ids()
        host = self.cfg.authority_host
        require_secure(host, "authority host")
        require_sign_in_host(host)
        url = "%s/%s/oauth2/v2.0/token" % (host.rstrip("/"), urllib.parse.quote(self.cfg.tenant_id, safe=""))
        form = urllib.parse.urlencode({
            "grant_type": "client_credentials",
            "client_id": self.cfg.client_id,
            "client_assertion_type": ASSERTION_TYPE,
            "client_assertion": assertion,
            "scope": self.cfg.scope,
        }).encode("ascii")
        headers = {"Content-Type": "application/x-www-form-urlencoded", "Accept": "application/json", "User-Agent": USER_AGENT}
        raw = self._call_with_retries("POST", url, headers, form, "AUTH_EXCHANGE_FAILED",
                                      "Could not reach the Entra sign-in service.")
        parsed = _json_or_none(raw.body) or {}
        if raw.status != 200 or not parsed.get("access_token"):
            description = str(parsed.get("error_description") or "").splitlines()[0][:300] if parsed.get("error_description") else ""
            if "AADSTS700024" in description:
                raise self._assertion_expired_error(raw.status)
            message = "Entra refused the sign-in (%s). %s" % (parsed.get("error") or "no reason given", description)
            if _no_federated_record(parsed, description):
                raise _NoFederatedRecord(EXIT_AUTH, error_body(
                    "AUTH_EXCHANGE_FAILED", message.rstrip() + " " + FEDERATED_RECORD_HINT, details={"status": raw.status}))
            raise CliExit(EXIT_AUTH, error_body("AUTH_EXCHANGE_FAILED", message, details={"status": raw.status}))
        token = parsed["access_token"]
        exp = jwt_exp(token)
        if exp is None and parsed.get("expires_in"):
            try:
                exp = _now() + float(parsed["expires_in"])
            except (TypeError, ValueError):
                exp = None
        return token, exp


# ---------------------------------------------------------------------------
# Proof of the job behind a call
# ---------------------------------------------------------------------------
def _jwt_claims(token):
    """The claims of a JWT, read without verifying it (the server verifies). {} if unreadable."""
    try:
        part = str(token).split(".")[1]
        part += "=" * (-len(part) % 4)
        claims = json.loads(base64.urlsafe_b64decode(part.encode("ascii")))
        return claims if isinstance(claims, dict) else {}
    except Exception:
        return {}


def ado_org_of(value):
    """The Azure DevOps organisation name (lower case) of https://dev.azure.com/<org> or
    https://<org>.visualstudio.com, or None for any other host, scheme or port."""
    text = str(value or "").strip()
    if "://" not in text:
        return None
    parts = urllib.parse.urlsplit(text)
    if parts.scheme.lower() != "https":
        return None
    try:
        port = parts.port
    except ValueError:
        return None
    if port not in (None, 443):
        return None
    host = (parts.hostname or "").lower()
    if host == ADO_HOST:
        segments = [seg for seg in parts.path.split("/") if seg]
        if segments and ORG_LABEL_RE.fullmatch(segments[0]):
            return segments[0].lower()
        return None
    suffix = ".visualstudio.com"
    if host.endswith(suffix):
        label = host[:-len(suffix)]
        if ORG_LABEL_RE.fullmatch(label):
            return label.lower()
    return None


def ado_base_url(value):
    """The one address an Azure DevOps call goes to, built from the collection address the job reports."""
    org = ado_org_of(value)
    if not org:
        return None
    if (urllib.parse.urlsplit(str(value).strip()).hostname or "").lower() == ADO_HOST:
        return "https://%s/%s" % (ADO_HOST, urllib.parse.quote(org, safe=""))
    return "https://%s.visualstudio.com" % org


def ado_build_reference(env):
    """organization/projectId/buildId of the Azure Pipelines build that runs this CLI, or None."""
    if not (_env(env, "TF_BUILD").lower() == "true" or _env(env, "BUILD_BUILDID")):
        return None
    org = ado_org_of(_env(env, "SYSTEM_COLLECTIONURI"))
    project, build = _env(env, "SYSTEM_TEAMPROJECTID"), _env(env, "BUILD_BUILDID")
    if org and project and build.isdigit():
        return "%s/%s/%s" % (org, project, build)
    return None


_JOB_TOKEN_SAFE = re.compile(r"^[A-Za-z0-9._~+/=-]{16,8192}$")


def ado_build_headers(env, build):
    """(pcb AP/WR, P5.2c(vi)) The Azure DevOps build's proof: its address, and, when the step maps it, the job's own
    System.AccessToken (SYSTEM_ACCESSTOKEN) so SpokeOps can prove the caller is that build, plus the deployment job's
    environment (ENVIRONMENT_NAME). A token that is not a plain token is not sent. The token can act as the project's
    build service until the job ends; it goes only to SpokeOps, and nothing here prints it."""
    headers = {BUILD_HEADER: _header_text(build)}
    token = _env(env, "SYSTEM_ACCESSTOKEN")
    if token and _JOB_TOKEN_SAFE.match(token):
        headers[BUILD_TOKEN_HEADER] = token
    environment = _header_text(_env(env, "ENVIRONMENT_NAME"))
    if environment:
        headers[ENVIRONMENT_HEADER] = environment
    return headers


def github_server_is_enterprise(env):
    """True for a GitHub Enterprise Server job: GitHub's own variables, a server address that is not github.com."""
    server = _env(env, "GITHUB_SERVER_URL")
    host = (urllib.parse.urlsplit(server).hostname or "").lower() if "://" in server else ""
    return bool(host) and host != "github.com"


def ready_id_token_source(env):
    """(provider, variable name) of the CI that hands its job a ready ID token, or None. GitLab: the variable
    the job names under id_tokens. Bitbucket: BITBUCKET_STEP_OIDC_TOKEN. CircleCI: CIRCLE_OIDC_TOKEN_V2."""
    if _env(env, "GITLAB_CI").lower() == "true":
        name = _env(env, ID_TOKEN_ENV_SETTING) or ID_TOKEN_ENV_DEFAULT
        if not ENV_NAME_RE.match(name):
            raise usage_error("ATTESTATION_TOKEN_ENV_INVALID",
                              "%s must be the name of the variable that holds the job's ID token." % ID_TOKEN_ENV_SETTING)
        return PROVIDER_GITLAB, name
    if _env(env, "BITBUCKET_PIPELINE_UUID") or _env(env, "BITBUCKET_BUILD_NUMBER"):
        return PROVIDER_BITBUCKET, BITBUCKET_TOKEN_ENV
    if _env(env, "CIRCLECI").lower() == "true":
        # CIRCLE_OIDC_TOKEN_V2 carries CircleCI's own audience unless the org set one. A job that mints a token
        # for SpokeOps (circleci run oidc get) puts it in a variable and names that variable here.
        name = _env(env, ID_TOKEN_ENV_SETTING) or (ID_TOKEN_ENV_DEFAULT if _env(env, ID_TOKEN_ENV_DEFAULT) else CIRCLECI_TOKEN_ENV)
        if not ENV_NAME_RE.match(name):
            raise usage_error("ATTESTATION_TOKEN_ENV_INVALID",
                              "%s must be the name of the variable that holds the job's ID token." % ID_TOKEN_ENV_SETTING)
        return PROVIDER_CIRCLECI, name
    return None


def ready_id_token_hint(kind, name):
    if kind == PROVIDER_GITLAB:
        return "Add an id_tokens entry named %s to the job, with the audience SpokeOps gave for attestations." % name
    if kind == PROVIDER_BITBUCKET:
        return "Add 'oidc: true' to the step, with the audience SpokeOps gave for attestations and no other audience."
    return ("Mint a token for the audience SpokeOps gave with 'circleci run oidc get --claims', keep it in a variable, "
            "and name that variable in %s." % ID_TOKEN_ENV_SETTING)


class Attestation(object):
    """What the CLI sends beside the sign-in so SpokeOps can tell which job made a call.

    GitHub: a second OIDC token, minted for SpokeOps' own audience, never the token that is exchanged at
    Entra. GitHub Enterprise Server asks the same way as GitHub. Azure DevOps: the build's address, which
    SpokeOps reads back. GitLab, Bitbucket and CircleCI: the ID token the CI put in the job's environment.
    All are optional proof: a job that cannot produce one still calls, and SpokeOps decides whether its
    identity may do without."""

    def __init__(self, cfg, auth, warn):
        self.cfg = cfg
        self.auth = auth
        self.warn = warn
        self.kind = None
        self._token = None
        self._until = None
        self._skip_until = None
        self._warned = False

    def audience(self):
        explicit = str(self.cfg.env.get("SPOKEOPS_ATTESTATION_AUDIENCE") or "").strip()
        if explicit:
            audience = explicit
        else:
            scope = self.cfg.scope
            audience = (scope[:-len("/.default")] if scope.endswith("/.default") else scope) + ATTESTATION_AUDIENCE_SUFFIX
        if audience == GITHUB_OIDC_AUDIENCE:
            raise usage_error(
                "ATTESTATION_AUDIENCE_INVALID",
                "The attestation audience is the one used to sign in to Entra. Use the audience SpokeOps gave for attestations.")
        return audience

    def headers(self):
        env = self.cfg.env or {}
        self.kind = None
        if _env(env, "ACTIONS_ID_TOKEN_REQUEST_URL") and _env(env, "ACTIONS_ID_TOKEN_REQUEST_TOKEN"):
            token = self._github_token()
            if token:
                self.kind = PROVIDER_GHES if github_server_is_enterprise(env) else PROVIDER_GITHUB
                return {ATTESTATION_HEADER: token}
            return {}
        build = ado_build_reference(env)
        if build:
            self.kind = "azure_devops"
            return ado_build_headers(env, build)
        ready = ready_id_token_source(env)
        if ready is not None:
            kind, name = ready
            token = self._ready_token(kind, name)
            if token:
                self.kind = kind
                return {ATTESTATION_HEADER: token}
        return {}

    def _ready_token(self, kind, name):
        """GitLab, Bitbucket and CircleCI put the job's ID token in a variable. It is read as it stands: the
        CI minted it for its own audience, so there is nothing to ask for and nothing to cache. A token
        that is missing, spent, or minted for the Entra sign-in is not sent, and the job says so once."""
        if name in NOT_AN_ATTESTATION_ENV:
            raise usage_error("ATTESTATION_TOKEN_ENV_INVALID", "%s holds a login. Name the variable that holds the job's ID token." % name)
        value = _env(self.cfg.env, name)
        problem = None
        if not value or value.count(".") != 2:
            problem = "found no ID token in %s" % name
        else:
            audiences = _jwt_claims(value).get("aud")
            audiences = audiences if isinstance(audiences, list) else [audiences]
            exp = jwt_exp(value)
            if GITHUB_OIDC_AUDIENCE in audiences:
                problem = "found a token for the Entra sign-in in %s, not one for SpokeOps" % name
            elif exp is not None and exp - _now() <= 0:
                problem = "found a token in %s that has already ended" % name
        if problem:
            if not self._warned:
                self._warned = True
                self.warn("SpokeOps %s, so the call goes without an attestation. %s A pipeline identity that lists "
                          "trusted projects will refuse the call." % (problem, ready_id_token_hint(kind, name)))
            return None
        return value

    def _github_token(self):
        now = _now()
        held = self._token if self._token is not None and self._until is not None and self._until > now else None
        if held is not None and self._until - now > ATTESTATION_MARGIN_S:
            return held
        if self._skip_until is not None and now < self._skip_until:
            # A try failed lately: no new one yet. A token still held goes on being sent until it ends.
            return held
        env = self.cfg.env
        audience = self.audience()
        url = _env(env, "ACTIONS_ID_TOKEN_REQUEST_URL")
        require_secure(url, "GitHub token request address")
        url += ("&" if "?" in url else "?") + urllib.parse.urlencode({"audience": audience})
        headers = {"Authorization": "bearer " + _env(env, "ACTIONS_ID_TOKEN_REQUEST_TOKEN"),
                   "Accept": "application/json", "User-Agent": USER_AGENT}
        value = None
        # This runs only when the job has the id-token permission (headers), so the warning names what did fail.
        try:
            raw = self.auth._call_with_retries("GET", url, headers, None, "ATTESTATION_UNAVAILABLE",
                                               "Could not get the job's attestation from GitHub.")
            value = (_json_or_none(raw.body) or {}).get("value") if raw.status == 200 else None
            reason = ("GitHub refused the request with status %d" % raw.status if raw.status != 200
                      else "GitHub's answer held no token for the SpokeOps audience")
        except CliExit as stop:
            value = None
            status = ((stop.error or {}).get("details") or {}).get("status")
            reason = ("GitHub's token service failed three times, last with status %d" % status if status
                      else "GitHub's token service did not answer after three tries")
        if value:
            audiences = _jwt_claims(value).get("aud")
            audiences = audiences if isinstance(audiences, list) else [audiences]
            if GITHUB_OIDC_AUDIENCE in audiences:
                value = None
        if not value:
            if held is not None and self._until > _now():
                # (GH-SIGNIN-9) A late renewal failed, but the token held still verifies until it ends: keep
                # sending it, and try once more when it ends (one try, not one per call).
                self._skip_until = self._until
                return held
            self._skip_until = now + ATTESTATION_RETRY_AFTER_FAILURE_S
            if not self._warned:
                self._warned = True
                self.warn("SpokeOps could not get this job's attestation from GitHub: %s. The call goes without it. "
                          "A pipeline identity that lists trusted repositories will refuse the call; if it does, "
                          "run the job again." % reason)
            return None
        exp = jwt_exp(value)
        self._token = value
        self._until = exp if exp is not None else now + 300
        return value


# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------
def _first(*values):
    for v in values:
        if v is not None and str(v).strip() != "":
            return v
    return None


def _split_codes(items):
    out = []
    for item in items or []:
        for part in re.split(r"[,\s]+", str(item)):
            if part == "":
                continue
            try:
                out.append(int(part))
            except ValueError:
                raise usage_error("USAGE", "--allow-exit-code takes whole numbers, like 20.")
    return out


class Cfg(object):
    def __init__(self, args, env):
        g = lambda name: getattr(args, name, None)
        self.env = env
        self.api_base = str(_first(g("api_base"), env.get("SPOKEOPS_API_BASE"), DEFAULT_API_BASE)).rstrip("/")
        # An address from the environment, not --api-base or the Action or task input (both in the pipeline file).
        api_base_from_env = _first(g("api_base")) is None and _first(env.get("SPOKEOPS_API_BASE")) is not None
        self.auth = str(_first(g("auth"), env.get("SPOKEOPS_AUTH"), "auto"))
        if self.auth not in ("auto", "token", "az", "github-oidc", "client-assertion"):
            raise usage_error("USAGE", "--auth must be auto, token, az, github-oidc or client-assertion.")
        self.client_id = _first(g("client_id"), env.get("SPOKEOPS_CLIENT_ID"))
        self.tenant_id = _first(g("tenant_id"), env.get("SPOKEOPS_TENANT_ID"))
        self.identity = _first(g("identity"), env.get("SPOKEOPS_IDENTITY"))
        self.workspace = _first(g("workspace"), env.get("SPOKEOPS_WORKSPACE"))
        self.environment = g("environment")
        self.scope = str(_first(env.get("SPOKEOPS_SCOPE"), DEFAULT_SCOPE))
        host = str(_first(env.get("SPOKEOPS_AUTHORITY_HOST"), DEFAULT_AUTHORITY_HOST)).strip()
        self.authority_host = host if "://" in host else "https://" + host
        self.quiet = bool(g("quiet"))
        self.wait_through_approval = bool(g("wait_through_approval"))
        self.wait_through_blocks = bool(g("wait_through_blocks"))
        self.wait = bool(g("wait")) or self.wait_through_approval or self.wait_through_blocks
        try:
            self.timeout = float(_first(g("timeout"), 3600))
            self.poll_interval = None if g("poll_interval") is None else float(g("poll_interval"))
        except (TypeError, ValueError):
            raise usage_error("USAGE", "--timeout and --poll-interval take a number of seconds.")
        if self.timeout <= 0:
            raise usage_error("USAGE", "--timeout must be more than zero.")
        self.idempotency_key = g("idempotency_key")
        if self.idempotency_key is not None and not KEY_PATTERN.match(str(self.idempotency_key)):
            raise usage_error(
                "IDEMPOTENCY_KEY_INVALID",
                "The idempotency key must be 8 to 200 characters from letters, digits and . _ : / @ + = -")
        self.allow_exit_codes = _split_codes(g("allow_exit_code"))
        self.github_output = bool(g("github_output"))
        self.ado_output = bool(g("ado_output"))
        self.propose_if_required = bool(g("propose_if_required"))
        self.follow_logs = bool(g("follow_logs"))
        # (pip P1e) True, False, or None for the default: on in a GitHub Actions or Azure Pipelines job only.
        self.cancel_on_stop = g("cancel_on_stop")
        self.strict = bool(g("strict"))
        # (pcb WR, P3.1d, D15) A release that went through unchecked exits 0 instead of 17.
        self.allow_unverified = bool(g("allow_unverified"))
        self.started = _monotonic()
        require_secure(self.api_base, "API base address")
        if api_base_from_env:
            require_env_api_base(self.api_base)
        # Before any request, so a refused host or scope receives nothing.
        require_secure(self.authority_host, "authority host")
        require_sign_in_host(self.authority_host)
        require_scope(self.scope)

    @property
    def submit_budget(self):
        return min(self.timeout, SUBMIT_BUDGET_MAX_S)

    def deadline(self):
        return self.started + self.timeout


# ---------------------------------------------------------------------------
# The API client
# ---------------------------------------------------------------------------
class Reply(object):
    def __init__(self, status, body, headers):
        self.status = status
        self.body = body
        self.headers = headers

    @property
    def replayed(self):
        return str(self.headers.get(REPLAYED_HEADER.lower(), "")).lower() == "true"


def backoff_seconds(attempt):
    return min(60, 2 * (2 ** attempt))


_HEADER_UNSAFE = re.compile(r"[\x00-\x1f\x7f]")
# Printable ASCII is sent as it is; anything else is percent-encoded, so a header never
# carries a byte HTTP/1.1 refuses.
_HEADER_SAFE_CHARS = "".join(chr(c) for c in range(0x20, 0x7f))


def _header_text(value):
    text = _HEADER_UNSAFE.sub("", str(value or "")).strip()
    text = urllib.parse.quote(text, safe=_HEADER_SAFE_CHARS)
    return text[:PIPELINE_HEADER_MAX_CHARS]


def _env(env, name):
    return str(env.get(name) or "").strip()


def pipeline_context_headers(env):
    """The X-SpokeOps-Pipeline-* headers for the job that runs this CLI: GitHub Actions or
    GitHub Enterprise Server (GITHUB_*), Azure Pipelines (BUILD_* and SYSTEM_*), GitLab CI
    (CI_*), Bitbucket Pipelines (BITBUCKET_*) or CircleCI (CIRCLE_*). Empty anywhere else. A value
    the job does not have is left out; each value loses control characters and is cut
    to PIPELINE_HEADER_MAX_CHARS. A GitHub or Azure Pipelines pull request build also names its
    pull request (PIPELINE_PULL_REQUEST_HEADER)."""
    if _env(env, "GITHUB_ACTIONS").lower() == "true" or _env(env, "GITHUB_REPOSITORY"):
        repo = _env(env, "GITHUB_REPOSITORY")
        server, run_id = _env(env, "GITHUB_SERVER_URL").rstrip("/"), _env(env, "GITHUB_RUN_ID")
        values = {
            PIPELINE_PROVIDER_HEADER: PROVIDER_GHES if github_server_is_enterprise(env) else "github-actions",
            PIPELINE_REPO_HEADER: repo,
            PIPELINE_REF_HEADER: _env(env, "GITHUB_REF"),
            PIPELINE_SHA_HEADER: _env(env, "GITHUB_SHA"),
            PIPELINE_RUN_URL_HEADER: (
                "%s/%s/actions/runs/%s" % (server, repo, run_id) if server and repo and run_id else ""),
            PIPELINE_PULL_REQUEST_HEADER: _github_pr_number(env) or "",
        }
    elif _env(env, "TF_BUILD").lower() == "true" or _env(env, "BUILD_BUILDID"):
        collection, project = _env(env, "SYSTEM_COLLECTIONURI"), _env(env, "SYSTEM_TEAMPROJECT")
        build_id = _env(env, "BUILD_BUILDID")
        if collection and not collection.endswith("/"):
            collection += "/"
        values = {
            PIPELINE_PROVIDER_HEADER: "azure-pipelines",
            PIPELINE_REPO_HEADER: _env(env, "BUILD_REPOSITORY_NAME"),
            PIPELINE_REF_HEADER: _env(env, "BUILD_SOURCEBRANCH"),
            PIPELINE_SHA_HEADER: _env(env, "BUILD_SOURCEVERSION"),
            PIPELINE_RUN_URL_HEADER: (
                "%s%s/_build/results?buildId=%s" % (collection, urllib.parse.quote(project), build_id)
                if collection and project and build_id else ""),
            PIPELINE_PULL_REQUEST_HEADER: _ado_pr_number(env) or "",
        }
    elif _env(env, "GITLAB_CI").lower() == "true":
        values = {
            PIPELINE_PROVIDER_HEADER: PROVIDER_GITLAB,
            PIPELINE_REPO_HEADER: _env(env, "CI_PROJECT_PATH"),
            PIPELINE_REF_HEADER: _env(env, "CI_COMMIT_REF_NAME"),
            PIPELINE_SHA_HEADER: _env(env, "CI_COMMIT_SHA"),
            PIPELINE_RUN_URL_HEADER: _env(env, "CI_PIPELINE_URL"),
        }
    elif _env(env, "BITBUCKET_PIPELINE_UUID") or _env(env, "BITBUCKET_BUILD_NUMBER"):
        repo, number = _env(env, "BITBUCKET_REPO_FULL_NAME"), _env(env, "BITBUCKET_BUILD_NUMBER")
        values = {
            PIPELINE_PROVIDER_HEADER: PROVIDER_BITBUCKET,
            PIPELINE_REPO_HEADER: repo,
            PIPELINE_REF_HEADER: _env(env, "BITBUCKET_BRANCH") or _env(env, "BITBUCKET_TAG"),
            PIPELINE_SHA_HEADER: _env(env, "BITBUCKET_COMMIT"),
            PIPELINE_RUN_URL_HEADER: (
                "https://bitbucket.org/%s/pipelines/results/%s" % (repo, number) if repo and number else ""),
        }
    elif _env(env, "CIRCLECI").lower() == "true":
        owner, name = _env(env, "CIRCLE_PROJECT_USERNAME"), _env(env, "CIRCLE_PROJECT_REPONAME")
        values = {
            PIPELINE_PROVIDER_HEADER: PROVIDER_CIRCLECI,
            PIPELINE_REPO_HEADER: "%s/%s" % (owner, name) if owner and name else "",
            PIPELINE_REF_HEADER: _env(env, "CIRCLE_BRANCH") or _env(env, "CIRCLE_TAG"),
            PIPELINE_SHA_HEADER: _env(env, "CIRCLE_SHA1"),
            PIPELINE_RUN_URL_HEADER: _env(env, "CIRCLE_BUILD_URL"),
        }
    else:
        return {}
    out = {}
    for name, value in values.items():
        text = _header_text(value)
        if text:
            out[name] = text
    return out


class Api(object):
    def __init__(self, cfg, auth, say, warn=None):
        self.cfg = cfg
        self.auth = auth
        self.say = say
        self.warn = warn
        self.attestation = None
        self._said_update = False
        # (pcb WR, P1.6a) Headers this command adds to the job's own context headers (a merged pull request's number).
        self.extra_headers = {}

    def _note_client_update(self, raw):
        """(pcb WR, P6.1c) The answer's SpokeOps-Client-Update ("<newest>; security"), said once on stderr as a warning.
        The value is read for its version only, so no other text the header carries reaches the log."""
        if self._said_update:
            return
        value = str((getattr(raw, "headers", None) or {}).get(CLIENT_UPDATE_HEADER.lower()) or "")
        found = re.match(r"^\s*v?(\d{1,4}\.\d{1,6}\.\d{1,6})\s*(?:;|$)", value)
        if not found:
            return
        self._said_update = True
        (self.warn or self.say)(CLIENT_UPDATE_WORDS % found.group(1))

    def _headers(self, authed, key, has_body, accept=None):
        headers = {"Accept": accept or "application/json", "User-Agent": USER_AGENT}
        headers.update(pipeline_context_headers(self.cfg.env or {}))
        headers.update(getattr(self, "extra_headers", None) or {})
        if authed:
            if self.auth.app_only and not self.cfg.identity:
                raise self.auth.fork_refusal() or usage_error(
                    "IDENTITY_MISSING",
                    "This login needs the registration id of your pipeline identity. "
                    "Set SPOKEOPS_IDENTITY (or --identity) to the id SpokeOps showed when you registered it.")
            headers["Authorization"] = "Bearer " + self.auth.token()
            if self.cfg.identity:
                headers[IDENTITY_HEADER] = str(self.cfg.identity)
            if self.attestation is not None:
                headers.update(self.attestation.headers())
        if key:
            headers["Idempotency-Key"] = key
        if has_body:
            headers["Content-Type"] = "application/json"
        return headers

    def _check_version(self, raw):
        value = raw.headers.get(VERSION_HEADER.lower())
        if not value:
            return
        try:
            major = int(str(value).split(".")[0])
        except ValueError:
            return
        if major != CONTRACT_MAJOR:
            raise CliExit(EXIT_CLI_ERROR, error_body(
                "CONTRACT_VERSION_MISMATCH",
                _contract_mismatch_words(major, str(value), [], []),
                details={"cliContractMajor": CONTRACT_MAJOR, "serverVersion": str(value)}))

    def call(self, op, params=None, *, query=None, body=None, key=None, budget=None, authed=True, text=False,
             busy_budget=None, http_timeout=None):
        """One /v1 request. With text=True the answer is read as text (the stack file export), not JSON.

        ``busy_budget`` (pip P1d): while the answer is INSTANCE_BUSY, keep trying for this long instead of ``budget``,
        and say the refusal's own words. ``http_timeout`` caps each request (a stop's one cancel)."""
        method, template = OPERATIONS[op]
        path = template.format(**{k: urllib.parse.quote(str(v), safe="") for k, v in (params or {}).items()})
        url = self.cfg.api_base + path
        if query:
            clean = {k: v for k, v in query.items() if v is not None}
            if clean:
                url += "?" + urllib.parse.urlencode(clean)
        data = None
        if method in ("POST", "PATCH", "PUT"):
            data = json.dumps(body if body is not None else {}, separators=(",", ":"), sort_keys=True).encode("utf-8")
        budget = self.cfg.submit_budget if budget is None else budget
        started = _monotonic()
        attempt = 0
        refreshed = False
        while True:
            headers = self._headers(authed, key, data is not None, accept="text/yaml, application/json;q=0.5" if text else None)
            status = 0
            try:
                raw = (_http(method, url, headers, data) if http_timeout is None
                       else _http(method, url, headers, data, timeout=http_timeout))
            except Transport:
                raw = None
            if raw is not None:
                self._check_version(raw)
                self._note_client_update(raw)
                if 200 <= raw.status < 300 and text:
                    return Reply(raw.status, raw.body.decode("utf-8", "replace"), raw.headers)
                if 200 <= raw.status < 300:
                    parsed = _json_or_none(raw.body)
                    if parsed is None and raw.body.strip():
                        raise CliExit(EXIT_CLI_ERROR, error_body(
                            "CONTRACT_BAD_JSON", "The service answered with something that is not JSON."))
                    return Reply(raw.status, parsed, raw.headers)
                if 300 <= raw.status < 400:
                    raise CliExit(EXIT_CLI_ERROR, error_body(
                        "UNEXPECTED_REDIRECT", "The service redirected the request. Check the API base address."))
                if raw.status == 401 and authed and not refreshed:
                    refreshed = True
                    if self.auth.renew_after_401():
                        continue
                envelope = envelope_of(raw)
                status = raw.status
                retryable = envelope["retryable"] or raw.status >= 500
                if not retryable:
                    raise ApiError(status, envelope)
                delay = envelope["retryAfter"]
            else:
                envelope = error_body("CONNECTION_FAILED", CONNECTION_FAILED_WORDS, retryable=True)
                delay = None
            if delay is None:
                delay = backoff_seconds(attempt)
            busy = busy_budget is not None and envelope.get("code") == INSTANCE_BUSY
            if _monotonic() - started + delay > (max(budget, busy_budget) if busy else budget):
                raise ApiError(status, envelope, exhausted=True)
            if busy and str(envelope.get("message") or "").strip():
                self.say("%s Trying again in %ds." % (str(envelope["message"]).strip(), delay))
            elif key:
                self.say("The service is busy or unreachable. Trying again in %ds with the same key." % delay)
            else:
                self.say("The service is busy or unreachable. Trying again in %ds." % delay)
            _sleep(delay)
            attempt += 1


# ---------------------------------------------------------------------------
# Idempotency keys
# ---------------------------------------------------------------------------
def _sanitise(text):
    return re.sub(r"[^A-Za-z0-9._:/@+=-]", "_", text)


def _fit(key):
    if len(key) <= 200:
        return key
    return key[:150] + ":" + hashlib.sha256(key.encode("utf-8")).hexdigest()[:40]


def scoped_key(key, scope):
    """(pcb WR, fix round) The --idempotency-key a person gave, for one file of a many-file command: the key plus the
    first 12 hex of the sha256 of the file's path in the repository, so each file keeps its own key on every run (the
    order of the files never matters). The key as given when there is no scope."""
    if not scope:
        return key
    return _fit("%s:f%s" % (key, hashlib.sha256(str(scope).encode("utf-8")).hexdigest()[:12]))


def default_idempotency_key(env, fingerprint):
    """GitHub and Azure DevOps runs get a key that is stable for one attempt of one step and new for a re-run."""
    sha12 = hashlib.sha256(fingerprint.encode("utf-8")).hexdigest()[:12]
    if str(env.get("GITHUB_ACTIONS", "")).lower() == "true":
        names = ("GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB", "GITHUB_ACTION")
        parts = [env.get(n) for n in names]
        if all(parts):
            return _fit(_sanitise("gh:" + ":".join(parts) + ":" + sha12))
    if str(env.get("TF_BUILD", "")).lower() == "true":
        names = ("SYSTEM_COLLECTIONID", "BUILD_BUILDID", "SYSTEM_JOBID", "SYSTEM_JOBATTEMPT", "SYSTEM_TASKINSTANCEID")
        parts = [env.get(n) for n in names]
        if all(parts):
            return _fit(_sanitise("ado:" + ":".join(parts) + ":" + sha12))
    return uuid.uuid4().hex


def per_invocation_key(env, fingerprint):
    """A key for one run of a command: every retry of that run sends it, and the next run gets a new one.
    In GitHub and Azure DevOps it starts with the step's own key, so the server's record names the step."""
    base = default_idempotency_key(env, fingerprint)
    if base.startswith(("gh:", "ado:")):
        return _fit(base + ":" + uuid.uuid4().hex[:16])
    return base


def request_fingerprint(op, params, body):
    return json.dumps([op, params or {}, body], sort_keys=True, separators=(",", ":"))


# ---------------------------------------------------------------------------
# Outcomes and waiting
# ---------------------------------------------------------------------------
def outcome_of(body):
    """The Outcome object of a response: the `outcome` field, or the body itself when it is one."""
    if isinstance(body, dict):
        if isinstance(body.get("outcome"), dict):
            return body["outcome"]
        if "phase" in body and "code" in body:
            return body
    return {}


def should_stop(outcome, cfg):
    if outcome.get("terminal"):
        return True
    if outcome.get("code") in NOT_STARTED_CODES or plan_differs(outcome):
        return True
    if outcome.get("phase") == "waiting":
        result = outcome.get("result")
        if result == "awaiting_approval":
            return not cfg.wait_through_approval
        if result == "preflight_blocked":
            return not cfg.wait_through_blocks
    return False


def refused_before_apply(outcome):
    """True for a run outcome that SpokeOps refused before it changed anything."""
    if not isinstance(outcome, dict):
        return False
    details = outcome.get("details") if isinstance(outcome.get("details"), dict) else {}
    return (outcome.get("result") == "failed" and outcome.get("failureClass") in REFUSED_RUN_CLASSES
            and details.get("nothingChanged") is True)


def held_before_start(outcome):
    """True for a run outcome that SpokeOps held before it started (a running migration), whether
    the server settled it held or failed. Only a run's own outcome says it is retryable."""
    if not isinstance(outcome, dict):
        return False
    details = outcome.get("details") if isinstance(outcome.get("details"), dict) else {}
    return (outcome.get("result") in ("failed", "held") and outcome.get("failureClass") in HELD_RUN_CLASSES
            and details.get("retryable") is True)


def say_held_before_start(ctx, outcome):
    """Print the words of a run held before it started (not silenced by --quiet). A held migration prints no class
    line (U0603): its State line says it, and `migrate` says why it tries again."""
    if not held_before_start(outcome) or outcome.get("code") == "MIGRATION_HELD_BY_PLATFORM":
        return
    message = (outcome.get("nextAction") or {}).get("message") or "SpokeOps held this run before it started."
    ctx.warn("%s: %s" % (outcome.get("failureClass"), message))


def say_failed_migration(ctx, outcome):
    """Print a failed migration's own words (not silenced by --quiet). The server carries the
    migration's lastError as the outcome's message: the phase, the execution, the exit code and
    the SQLSTATE. A server with no words for it sends the generic sentence, printed as it came."""
    if not isinstance(outcome, dict) or outcome.get("code") != "MIGRATION_FAILED":
        return
    message = (outcome.get("nextAction") or {}).get("message") or "This migration did not finish."
    ctx.warn("%s: %s" % (outcome.get("failureClass") or "migration_failed", message))


def say_outcome_words(ctx, outcome):
    """(pcb WR) The run's own words where the code alone does not tell a pipeline what happened: a plan that differs
    from its pull request's (4), a state lock that outlasted its wait (10) and a release put back (16) print as a
    warning; a run a newer commit replaced (0) prints as progress. Not silenced by --quiet, except the last."""
    if not isinstance(outcome, dict):
        return
    message = str((outcome.get("nextAction") or {}).get("message") or "").strip()
    code = outcome.get("code")
    if code == SUPERSEDED_BY_NEWER_COMMIT:
        ctx.say(message or "A newer commit of this file replaced this run before it applied. Nothing was changed.")
    elif plan_differs(outcome):
        ctx.warn("%s: %s" % (STACK_PLAN_DIFFERS, message or "Its plan differs from the plan its pull request showed, "
                                                           "so it waits for Approve & Apply in the portal."))
    elif code in SAID_OUTCOME_CODES and message:
        ctx.warn("%s: %s" % (code, message))


def say_api_refusal(ctx, err):
    """(pcb AP/WR, P5.1, P5.2c) A refusal's own words on stderr, beside the JSON, for the codes a pipeline acts on by
    hand: an expired or Preview-only registration (3), a locked setting or a missing requirement (4). A requirements
    refusal prints each issue's own sentence."""
    envelope = getattr(err, "envelope", None) or {}
    code = envelope.get("code")
    if code not in SAID_REFUSAL_CODES:
        return
    details = envelope.get("details") if isinstance(envelope.get("details"), dict) else {}
    issues = [i for i in (details.get("issues") or envelope.get("issues") or []) if isinstance(i, dict)]
    said = [str(i.get("message") or "").strip() for i in issues if str(i.get("message") or "").strip()]
    if said:
        for line in said:
            ctx.warn("%s: %s" % (code, line))
    elif str(envelope.get("message") or "").strip():
        ctx.warn("%s: %s" % (code, str(envelope["message"]).strip()))


def refusal_of(outcome):
    """The error object of a run refused before it changed anything: the run's code and its words.
    A preflight refusal's failureReason is the check's sentence, so its code is the check's id."""
    details = outcome.get("details") if isinstance(outcome.get("details"), dict) else {}
    message = (outcome.get("nextAction") or {}).get("message") or "SpokeOps refused this change before it applied anything."
    code = details.get("checkId") if outcome.get("failureClass") == "preflight" else details.get("failureReason")
    return error_body(str(code or outcome.get("failureClass") or "REFUSED"), message,
                      retryable=False, details=details)


def plan_differs(outcome):
    """(pcb PT/WR, P1.1) A run that waits because its own plan differs from the plan its pull request showed (code
    STACK_PLAN_DIFFERS, class stack_plan_differs)."""
    if not isinstance(outcome, dict):
        return False
    details = outcome.get("details") if isinstance(outcome.get("details"), dict) else {}
    return (outcome.get("code") == STACK_PLAN_DIFFERS or details.get("code") == STACK_PLAN_DIFFERS
            or outcome.get("failureClass") == "stack_plan_differs")


def _coded_exit(outcome):
    """(pcb WR) The exits an outcome's code or class decides before its result: a run whose plan differs from the one
    its pull request showed (4), a run a newer commit replaced (0), and a release whose put-back failed (13)."""
    if not isinstance(outcome, dict):
        return None
    if plan_differs(outcome):
        return EXIT_REFUSED
    if outcome.get("code") == SUPERSEDED_BY_NEWER_COMMIT:
        return EXIT_OK
    if outcome.get("result") == "failed" and outcome.get("failureClass") in HEALTH_FAILED_RUN_CLASSES:
        return EXIT_HEALTH_CHECK_FAILED
    return None


def exit_for_result(outcome, default=EXIT_OK):
    """The exit code of an outcome's result, a refusal before the apply read as 4."""
    if refused_before_apply(outcome):
        return EXIT_REFUSED
    if held_before_start(outcome):
        return EXIT_HELD
    coded = _coded_exit(outcome)
    if coded is not None:
        return coded
    return EXIT_BY_RESULT.get((outcome or {}).get("result"), default)


def exit_for_outcome(outcome, timed_out=False):
    if timed_out:
        return EXIT_TIMEOUT
    if refused_before_apply(outcome):
        return EXIT_REFUSED
    if held_before_start(outcome):
        return EXIT_HELD
    coded = _coded_exit(outcome)
    if coded is not None:
        return coded
    result = outcome.get("result")
    if result in EXIT_BY_RESULT:
        return EXIT_BY_RESULT[result]
    if outcome.get("terminal"):
        return EXIT_CLI_ERROR
    return EXIT_TIMEOUT


class Ctx(object):
    def __init__(self, cfg, env, stderr=None):
        self.cfg = cfg
        self.env = env
        self._stderr = stderr
        self.auth = Auth(cfg, self.say)
        self.api = Api(cfg, self.auth, self.say, self.warn)
        self.api.attestation = Attestation(cfg, self.auth, self.warn)
        self.last_say = None
        self._said_expiry = False
        # (pip P1e) What this command started: [("run" | "cascade" | "migration", id), ...]. A stopped CI job cancels
        # it, unless the last outcome read waits for a person's approval.
        self.started = None
        self.last_outcome = None
        # (pip P2d) A Terraform log line not yet ended, held until its chunk's next part comes: (stepId, text).
        self._held_line = None
        # (pcb WR, P1.2d) The (run, step) whose Terraform output the job log's collapsible group holds now.
        self._group = None
        # (pcb WR, P6.1d) The mutating request in flight: {op, params, body, key}. A stop that lands before its
        # answer is read sends it again under the same key, which reads the first answer back, and cancels that.
        self.in_flight = None
        # (pcb WR, fix round) The file a many-file plan or apply is on: an --idempotency-key given once becomes one
        # key per file (key_for), so the second file's request never meets the first file's stored key.
        self.key_scope = None
        # (pcb WR, P1.6a) GitHub was asked which pull request this push merged (once per command).
        self.merged_pr_asked = False
        # (pcb GH/WR, P4.1) The SpokeOps GitHub app posts this command's check and keeps its pull request comment.
        self.posts_check = False
        self.check_words = None

    def say(self, message):
        if self.cfg.quiet:
            return
        stream = self._stderr or sys.stderr
        stream.write("spokeops: %s\n" % log_safe(self.env, message))
        stream.flush()

    def warn(self, message):
        """A warning for the job log. It is not progress, so --quiet does not silence it."""
        stream = self._stderr or sys.stderr
        stream.write(warning_line(self.env, message) + "\n")
        stream.flush()

    def workspace(self):
        if not self.cfg.workspace:
            raise self.auth.fork_refusal() or usage_error("USAGE", "Give the workspace with -w, or set SPOKEOPS_WORKSPACE.")
        return str(self.cfg.workspace)

    def key_for(self, op, params, body):
        if self.cfg.idempotency_key:
            return scoped_key(str(self.cfg.idempotency_key), getattr(self, "key_scope", None))
        if op in KEY_REQUIRED:
            return default_idempotency_key(self.env, request_fingerprint(op, params, body))
        if op in KEY_PER_INVOCATION:
            return per_invocation_key(self.env, request_fingerprint(op, params, body))
        return None

    # -- waiting ------------------------------------------------------------
    def _poll_delay(self, started):
        if self.cfg.poll_interval is not None:
            return self.cfg.poll_interval
        return _jitter(5.0 if _monotonic() - started < 120 else 15.0)

    def wait_on(self, kind, ident, first=None):
        """Poll until the outcome settles or needs a person. Returns (outcome, timed_out)."""
        ws = self.workspace()
        op, params = {
            "run": ("getRunOutcome", {"workspace_id": ws, "run_id": ident}),
            "proposal": ("getProposal", {"workspace_id": ws, "proposal_id": ident}),
            "cascade": ("getCascade", {"workspace_id": ws, "cascade_id": ident}),
            "migration": ("getMigration", {"workspace_id": ws, "migration_id": ident}),
        }[kind]
        outcome = dict(first or {})
        polled = bool(first)
        cursors, settled = {}, set()
        started = _monotonic()
        self._note_expiry({}, outcome)
        try:
            while True:
                if polled:
                    self._announce(outcome)
                    if should_stop(outcome, self.cfg):
                        return outcome, False
                    remaining = self.cfg.deadline() - _monotonic()
                    if remaining <= 0:
                        return outcome, True
                    _sleep(max(0.0, min(self._poll_delay(started), remaining)))
                reply = self.api.call(op, params, budget=READ_BUDGET_S)
                outcome = outcome_of(reply.body) or outcome
                self.last_outcome = outcome
                polled = True
                self._note_expiry(reply.body, outcome)
                if self.cfg.follow_logs:
                    for run_id, done in _runs_to_follow(kind, ident, reply.body):
                        if run_id not in settled:
                            cursors[run_id] = self._follow(ws, run_id, cursors.get(run_id))
                            if done:
                                settled.add(run_id)
        finally:
            self._end_blocks()

    def wait_plan(self, plan_id, first=None):
        """Poll a speculative plan until it is finished, failed or expired. Returns (plan, timed_out)."""
        ws = self.workspace()
        plan = dict(first or {})
        polled = bool(first)
        started = _monotonic()
        while True:
            if polled:
                self._announce_plan(plan)
                if plan.get("status") in PLAN_DONE:
                    return plan, False
                remaining = self.cfg.deadline() - _monotonic()
                if remaining <= 0:
                    return plan, True
                _sleep(max(0.0, min(self._poll_delay(started), remaining)))
            reply = self.api.call("getStackPlan", {"workspace_id": ws, "plan_id": plan_id}, budget=READ_BUDGET_S)
            plan = reply.body if isinstance(reply.body, dict) and reply.body else plan
            polled = True

    def _announce_plan(self, plan):
        line = "Plan: %s." % (plan.get("status") or "unknown")
        if line != self.last_say:
            self.last_say = line
            self.say(line)

    def _note_expiry(self, body, outcome):
        """Say once, while a person's approval is awaited, when the window for it closes."""
        if self._said_expiry or not isinstance(outcome, dict) or outcome.get("result") != "awaiting_approval":
            return
        if outcome.get("code") in NOT_STARTED_CODES:
            return  # approved already: nothing waits for an approval window
        stamp = None
        for source in (body, outcome, outcome.get("nextAction")):
            if isinstance(source, dict):
                stamp = source.get("expiresAt") or source.get("approvalExpiresAt") or stamp
        if stamp:
            self._said_expiry = True
            # LTR-15: windows are stamped before they are enforced, so a stamp can lie in the past.
            # A deadline is named only while it is still ahead.
            when = _stamp_epoch(stamp)
            if when is not None and when <= _now():
                self.say("Waiting for approval.")
            else:
                self.say("Waiting for approval until %s." % _local_time(stamp))

    def _announce(self, outcome):
        line = "%s (%s)" % (outcome.get("phase") or "unknown", outcome.get("code") or "no code")
        if line != self.last_say:
            self.last_say = line
            message = (outcome.get("nextAction") or {}).get("message")
            self.say("State: %s.%s" % (line, (" " + message) if message else ""))

    def _follow(self, ws, run_id, cursor):
        """(pip P2d) The run's events since `cursor`, Terraform's log chunks included: up to FOLLOW_MAX_PAGES
        pages of FOLLOW_PAGE_LIMIT, until a page comes back short. An event says one safe line; a log chunk is
        printed as the block it is (lines kept, log commands broken), and --quiet prints neither."""
        for _page in range(FOLLOW_MAX_PAGES):
            try:
                reply = self.api.call("listRunEvents", {"workspace_id": ws, "run_id": run_id},
                                      query={"cursor": cursor, "includeLogs": "true", "limit": FOLLOW_PAGE_LIMIT},
                                      budget=30)
            except (ApiError, CliExit):
                return cursor
            body = reply.body or {}
            events = body.get("events") or []
            for ev in events:
                if ev.get("stepId") in LOG_CHUNK_STEP_IDS:
                    self._say_block(ev.get("message"), (run_id, ev.get("stepId")))
                    continue
                message = str(ev["message"]) if ev.get("message") else ""
                # The platform's one line in front of Terraform's block or a refused scope's id: the follow says that
                # line; the block itself reaches the log through its step's chunks, and `run get` keeps the rest. Only
                # then: a message whose next lines are its own sentences keeps them.
                head, _, rest = message.partition("\n")
                body_text = rest.lstrip("\n")
                if message.startswith("Error: ") and body_text.startswith(("╷", "│", "/subscriptions/")):
                    message = head
                self.say("%s %s%s" % (ev.get("title") or ev.get("stepId") or "event", ev.get("status") or "",
                                      (": " + message) if message else ""))
            nxt = body.get("cursor") or cursor
            if len(events) < FOLLOW_PAGE_LIMIT or nxt == cursor:
                return nxt
            cursor = nxt
        return cursor

    def _say_block(self, text, step=None):
        """A Terraform log chunk on stderr as it came: its lines kept, its log commands broken (log_safe_block).
        The worker cuts Terraform's output into chunks wherever the count falls, so a chunk's unfinished last line is
        held and joined to the next chunk of the same step; only whole lines are printed, so a log command cut across
        two chunks is broken too. Read only when a chunk arrives, so a bare stand-in with only `api` and `say` still
        follows plain events."""
        cfg = getattr(self, "cfg", None)
        if not text or getattr(cfg, "quiet", False):
            return
        held = getattr(self, "_held_line", None)
        if held and held[0] != step:
            self._flush_held()
            held = None
        if getattr(self, "_group", None) != step:
            self._close_group()
            self._open_group(step)
        whole = (held[1] if held else "") + str(text)
        cut = whole.rfind("\n") + 1
        self._held_line = (step, whole[cut:]) if cut < len(whole) else None
        if cut:
            self._write_block(whole[:cut])

    def _flush_held(self):
        """Print the Terraform line still held, ended."""
        held = getattr(self, "_held_line", None)
        self._held_line = None
        if held and held[1]:
            self._write_block(held[1] + "\n")

    def _end_blocks(self):
        """Print the Terraform line still held, ended, and close its group, when its step changes or the wait ends."""
        self._flush_held()
        self._close_group()

    def _open_group(self, step):
        """(pcb WR, P1.2d) In a job log, each step's Terraform output goes in a collapsible group of its own. The title is
        the CLI's own words and the run id's safe characters, so no server text starts a log command."""
        self._group = step
        line = group_start_line(getattr(self, "env", None) or {}, step)
        if line:
            self._write_raw(line)

    def _close_group(self):
        if getattr(self, "_group", None) is None:
            return
        self._group = None
        line = group_end_line(getattr(self, "env", None) or {})
        if line:
            self._write_raw(line)

    def _write_block(self, block):
        stream = getattr(self, "_stderr", None) or sys.stderr
        stream.write(log_safe_block(getattr(self, "env", None) or {}, block))
        stream.flush()

    def _write_raw(self, line):
        stream = getattr(self, "_stderr", None) or sys.stderr
        stream.write(line)
        stream.flush()


#: (pcb WR, P1.2d) The title of each Terraform log step's group in the job log.
LOG_GROUP_TITLES = {"terraform.init.log": "Terraform init", "terraform.plan.log": "Terraform plan",
                    "terraform.apply.log": "Terraform apply", "terraform.import.log": "Terraform import"}


def group_start_line(env, step):
    """The job log's group start for a (run, step) of Terraform output: GitHub's ::group::, Azure Pipelines'
    ##[group]. None outside those logs."""
    run_id, step_id = step if isinstance(step, tuple) and len(step) == 2 else (None, step)
    title = LOG_GROUP_TITLES.get(str(step_id or ""), "Terraform output")
    short = re.sub(r"[^A-Za-z0-9-]", "", str(run_id or ""))[:8]
    if short:
        title = "%s (run %s)" % (title, short)
    if _env(env, "GITHUB_ACTIONS").lower() == "true":
        return "::group::%s\n" % title
    if _env(env, "TF_BUILD").lower() == "true":
        return "##[group]%s\n" % title
    return None


def group_end_line(env):
    if _env(env, "GITHUB_ACTIONS").lower() == "true":
        return "::endgroup::\n"
    if _env(env, "TF_BUILD").lower() == "true":
        return "##[endgroup]\n"
    return None


def _stamp_epoch(stamp):
    """An ISO time as epoch seconds, or None when it does not parse."""
    text = str(stamp).strip()
    try:
        value = datetime.datetime.fromisoformat(text[:-1] + "+00:00" if text.endswith("Z") else text)
        if value.tzinfo is None:
            value = value.replace(tzinfo=datetime.timezone.utc)
        return value.timestamp()
    except (ValueError, OverflowError, OSError):
        return None


def _local_time(stamp):
    """An ISO time in the reader's own zone. A time that does not parse is shown as it came."""
    text = str(stamp).strip()
    try:
        value = datetime.datetime.fromisoformat(text[:-1] + "+00:00" if text.endswith("Z") else text)
        if value.tzinfo is None:
            value = value.replace(tzinfo=datetime.timezone.utc)
        return value.astimezone().strftime("%Y-%m-%d %H:%M %Z").strip()
    except (ValueError, OverflowError):
        return text[:40]


def warning_line(env, message):
    """One warning in the form the job's log understands: a GitHub annotation, an Azure DevOps
    issue, or plain text anywhere else."""
    text = " ".join(str(message).split())
    if _env(env, "GITHUB_ACTIONS").lower() == "true":
        text = _break_log_markers(text)
        return "::warning::" + text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    if _env(env, "TF_BUILD").lower() == "true":
        return "##vso[task.logissue type=warning]" + _ado_escape(_break_log_markers(text))
    return "spokeops: warning: " + text


# v1-pipeline-5: text the server sends (run events, outcome messages, names quoted from Azure)
# reaches the job log through the CLI. Azure Pipelines acts on `##vso[` anywhere in a line and
# formats `##[` lines; GitHub acts on `::name::` at a line start. In a pipeline, the CLI folds
# every line break in that text to a space (so it never starts a line of its own) and breaks the
# markers, so the log shows the words and the agent acts on none of them.
_LOG_LINE_BREAKS = re.compile("[\r\n\v\f\x1c\x1d\x1e\x85  ]+")
_LOG_MARKERS = re.compile(r"##(?=(?:vso)?\[)", re.IGNORECASE)
_LOG_LINE_START_COMMAND = re.compile(r"(?:^|(?<=\r))(\s*)::", re.MULTILINE)


def in_pipeline_log(env):
    """True when stderr and stdout are an Azure Pipelines or GitHub Actions job log."""
    return _env(env, "TF_BUILD").lower() == "true" or _env(env, "GITHUB_ACTIONS").lower() == "true"


def _break_log_markers(text):
    return _LOG_MARKERS.sub("## ", text)


def log_safe(env, message):
    """One progress line's text, inert in a job log: on one line, with no log command in it.
    Outside a pipeline the text is shown as it came, line breaks kept."""
    text = str(message)
    if not in_pipeline_log(env):
        return text
    return _break_log_markers(_LOG_LINE_BREAKS.sub(" ", text))


def log_safe_block(env, text):
    """A block printed to stdout as it is (a table, an exported file), inert in a job log: lines
    stay lines, the markers are broken and no line starts a GitHub command (a carriage return starts
    a line too). --output writes the exact bytes to a file."""
    if not in_pipeline_log(env):
        return text
    return _LOG_LINE_START_COMMAND.sub(lambda m: m.group(1) + ": :", _break_log_markers(str(text)))


def result_doc(code, outcome, *, deployment_id=None, proposal_id=None, cascade_id=None, migration_id=None, key=None,
               replayed=False, links=None, extra=None):
    doc = {
        "exitCode": code,
        "result": outcome.get("result") if outcome else None,
        "code": outcome.get("code") if outcome else None,
        "outcome": outcome or None,
        "deploymentId": deployment_id,
        "proposalId": proposal_id,
        "cascadeId": cascade_id,
        "idempotencyKey": key,
        "replayed": bool(replayed),
    }
    if migration_id:
        doc["migrationId"] = migration_id
    cautions = (outcome or {}).get("cautions") if isinstance(outcome, dict) else None
    if cautions:
        doc["cautions"] = cautions
    if links:
        doc["links"] = links
    if extra:
        doc.update(extra)
    return doc


# ---------------------------------------------------------------------------
# Commands
# ---------------------------------------------------------------------------
def _put(body, name, value):
    if value is not None:
        body[name] = value
    return body


def parse_input_value(raw):
    """A value that reads as a JSON number, boolean, null, array, object or quoted string is sent as that type."""
    if raw in ("true", "false", "null") or (raw[:1] in "0123456789-[{\"" and raw != ""):
        try:
            return json.loads(raw)
        except ValueError:
            return raw
    return raw


def parse_pairs(items, what="--input"):
    out = {}
    for item in items or []:
        if "=" not in item:
            raise usage_error("USAGE", "%s takes key=value. Got something without an equals sign." % what)
        k, v = item.split("=", 1)
        k = k.strip()
        if not k:
            raise usage_error("USAGE", "%s needs a name before the equals sign." % what)
        out[k] = parse_input_value(v)
    return out


#: The tag keys --tag sets as the stack's own values; any other key is the caller's own tag (tags.custom).
TAG_SCALARS = ("cost_center", "workload_owner", "environment_label")
TAG_HELP = ("A tag as key=value: cost_center, workload_owner or environment_label set those values; "
            "any other key is your own tag.")


def merge_tags(existing, items):
    """--tag key=value pairs merged over the tags a file already holds. A key that is exactly cost_center,
    workload_owner or environment_label sets that value, as typed (1.50 stays 1.50, true stays true); any other
    key goes to tags.custom, as typed, over the file's own custom tags. With no such key the file's tags go on
    unchanged."""
    parse_pairs(items, "--tag")  # today's refusals: no equals sign, no name before it
    tags = dict(existing or {})
    custom = {}
    for item in items or []:
        key, value = item.split("=", 1)
        if key.strip() in TAG_SCALARS:
            tags[key.strip()] = value
        else:
            custom[key.strip()] = value
    if custom:
        held = tags.get("custom")
        if held is not None and not isinstance(held, dict):
            raise usage_error("USAGE", "The tags.custom in the file given with --stack-file must be an object of key: value.")
        tags["custom"] = {**(held or {}), **custom}
    return tags


def load_json_file(path, what, noun=None):
    """``noun`` names the file in full when "the <what> file" would not (the file given with --stack-file)."""
    noun = noun or "the %s file" % what
    try:
        with open(path, "r", encoding="utf-8") as fh:
            return json.load(fh)
    except OSError:
        raise usage_error("USAGE", "Could not read %s." % noun)
    except ValueError:
        raise usage_error("USAGE", "%s is not valid JSON." % (noun[:1].upper() + noun[1:]))


def parse_approval_window(text):
    """--approval-window: 90m, 2h, 1d or a number of seconds, from 5 minutes to 90 days."""
    match = APPROVAL_WINDOW_RE.match(str(text).strip().lower())
    if not match:
        raise usage_error("APPROVAL_WINDOW_INVALID",
                          "--approval-window takes a length like 90m, 2h or 1d, or a number of seconds.")
    seconds = int(match.group(1)) * {"": 1, "s": 1, "m": 60, "h": 3600, "d": 86400}[match.group(2)]
    if not APPROVAL_WINDOW_MIN_S <= seconds <= APPROVAL_WINDOW_MAX_S:
        raise usage_error("APPROVAL_WINDOW_INVALID", "The approval window must be between 5 minutes and 90 days.")
    return seconds


def window_for(a):
    """The approvalWindowSeconds a command asked for, or None."""
    value = getattr(a, "approval_window", None)
    return None if value is None else parse_approval_window(value)


def collect_inputs(args):
    inputs = {}
    if getattr(args, "inputs_file", None):
        data = load_json_file(args.inputs_file, "inputs")
        if not isinstance(data, dict):
            raise usage_error("USAGE", "The inputs file must hold one JSON object.")
        inputs.update(data)
    inputs.update(parse_pairs(getattr(args, "input", None)))
    return inputs


#: --advanced on deploy and redeploy (T3 WS-A). /v1 takes the map as `advancedVariables`, a sibling of `inputs`.
ADVANCED_HELP = ("Set a module variable the blueprint form does not show. Repeat it for more; "
                 "on redeploy NAME=null removes one.")


def put_advanced(body, args):
    """--advanced NAME=JSON pairs as the body's `advancedVariables`, only when the flag is given. The value
    is read as --input reads it. NAME=null is sent as null: on redeploy the server removes that name; on
    deploy the server refuses it, and the CLI shows that refusal as served."""
    items = getattr(args, "advanced", None)
    if items:
        body["advancedVariables"] = parse_pairs(items, "--advanced")
    return body


def _runs_to_follow(kind, ident, body):
    """(pip P2d) The runs a --follow-logs wait prints, each with whether it has settled: the run waited on, each member
    run of a cascade (getCascade's `members`), or the runs a proposal fired (getProposal's `deploymentIds`). A settled
    run is read once more, then left."""
    body = body if isinstance(body, dict) else {}
    if kind == "run":
        return [(str(ident), False)]
    if kind == "cascade":
        return [(str(m["deploymentId"]), bool((m.get("outcome") or {}).get("terminal")))
                for m in body.get("members") or [] if isinstance(m, dict) and m.get("deploymentId")]
    if kind == "proposal":
        return [(str(i), False) for i in body.get("deploymentIds") or [] if i]
    return []


def _wait_target(accepted):
    """Which resource a waiting caller should poll after a submit: (kind, id) or (None, None)."""
    cascade = accepted.get("cascadeId")
    migration = accepted.get("migrationId")
    run = accepted.get("deploymentId")
    proposal = accepted.get("proposalId")
    runs = accepted.get("deploymentIds") or []
    if cascade:
        return "cascade", cascade
    if migration:
        return "migration", migration
    if run:
        return "run", run
    if len(runs) == 1:
        return "run", runs[0]
    if proposal:
        return "proposal", proposal
    return None, None


def strict_code(cfg, code, outcome):
    """With --strict, an applied run that carries cautions exits 13: the change landed, but SpokeOps
    has something it wants a person to read."""
    if getattr(cfg, "strict", False) and code == EXIT_OK and isinstance(outcome, dict) and outcome.get("cautions"):
        return EXIT_HEALTH_CHECK_FAILED
    return code


def report_notices(ctx, body):
    """Surface the notices of an answer to the job log. Reporting a commit status and reading a
    deprecated output are conveniences, so none of this changes the exit code."""
    notices = body.get("notices") if isinstance(body, dict) else None
    for notice in notices or []:
        if not isinstance(notice, dict):
            continue
        key, value = notice.get("key"), notice.get("value")
        if key == "commitStatus" and isinstance(value, dict) and value.get("linked") is False:
            ctx.warn("Commit status not linked (%s): %s" % (value.get("code") or "no code", value.get("message") or "no reason given"))
        elif key == "commitStatus" and isinstance(value, dict) and value.get("postsCheck") is True:
            # (pcb GH/WR, P4.1) The SpokeOps GitHub app posts the check, and keeps the pull request comment.
            ctx.posts_check = True
            ctx.say(getattr(ctx, "check_words", None) or POSTS_A_CHECK_WORDS)
        elif key == "outputDeprecated" and isinstance(value, dict):
            line = "Output %s is deprecated" % (value.get("name") or "")
            if value.get("since"):
                line += " since " + str(value["since"])
            if value.get("replacement"):
                line += ". Use %s instead" % value["replacement"]
            ctx.warn(line + ".")
        elif key == "releaseLane" and value == "apply":
            # (pcb WR, P3.1b) The Terraform lane has no health gate that puts a bad image back.
            ctx.warn(APPLY_LANE_WORDS)
        elif key == "releaseLane":
            ctx.say("Release lane: %s." % _plain(value))
        elif key == "imageOwnerMoved":
            # (pcb RE/WR, P3.1b, D14) The first release from a pipeline moved "Image deployed by" in place.
            ctx.warn(str(notice.get("message") or IMAGE_OWNER_MOVED_WORDS).strip())
        elif key in INFO_NOTICES and isinstance(value, str) and value.strip():
            # (pcb GH/WR, P4.3) A preview's own lines: trusted, superseding, image by tag.
            ctx.say(value.strip())
        elif key == "registryOnly" and value is True:
            ctx.say("Only the instance's record was removed. Nothing in Azure changed, and there is no run to follow.")
        elif key == "recordKept" and isinstance(value, str) and value.strip():
            ctx.warn(value.strip())
        elif key in ALREADY_DECIDED_WORDS and value is True:
            ctx.say(ALREADY_DECIDED_WORDS[key])


#: (pcb GH/WR, P4.1) A commitStatus notice with postsCheck: the SpokeOps GitHub app posts the check.
POSTS_CHECK_WORDS = "SpokeOps posts this plan's check on GitHub."
POSTS_A_CHECK_WORDS = "SpokeOps posts this check on GitHub."
#: (pcb WR, P3.1b) "Release lane: apply." as a warning: the release ran Terraform, so a bad image stays.
APPLY_LANE_WORDS = ("Release lane: apply. This release runs Terraform, so a bad image is not put back. Set Image "
                    "deployed by to Your pipeline.")
#: (pcb RE/WR, P3.1b) The imageOwnerMoved notice's words when it carries none.
IMAGE_OWNER_MOVED_WORDS = "This release moved Image deployed by to Your pipeline."
#: (pcb GH/WR, P4.3) Notices whose value is a line for the job log.
INFO_NOTICES = ("previewTrusted", "previewSuperseding", "previewImageTag")

#: A decision sent again on a run or a migration that already had it: the server records nothing new.
ALREADY_DECIDED_WORDS = {
    "alreadyApproved": "This was already approved, so approving it again changed nothing.",
    "alreadyRejected": "This was already rejected, so rejecting it again changed nothing.",
    "alreadyCanceled": "This was already canceled, so canceling it again changed nothing.",
}


def answer_extra(accepted):
    """What an accepted answer carries beyond its ids, for the document: its notices, and every run it
    names (the runs an approve started, a cascade's members), when it has them."""
    extra = {}
    if accepted.get("notices"):
        extra["notices"] = accepted["notices"]
    if accepted.get("deploymentIds"):
        extra["deploymentIds"] = accepted["deploymentIds"]
    return extra


def say_cautions(ctx, outcome):
    for caution in (outcome.get("cautions") if isinstance(outcome, dict) else None) or []:
        if isinstance(caution, dict):
            ctx.warn("%s: %s" % (caution.get("code") or "CAUTION", caution.get("message") or ""))


def say_refusal(ctx, outcome, extra):
    """A run refused before it changed anything: print its code and words (not silenced by --quiet),
    and put them in the document as `error`, as every other refusal does."""
    if not refused_before_apply(outcome):
        return extra
    error = refusal_of(outcome)
    # A guard: a server sentence that already opens with its own code ("CODE: ...") is printed as it is, so the
    # code is never said twice; every other sentence is printed after its code. No server sentence opens that way
    # today (13, 14 Nov, lbf44; ba124: this named FUNCTION_APP_PLAN_FIXED, whose words no longer open with it).
    said = str(error["message"]).startswith("%s: " % error["code"])
    ctx.warn(error["message"] if said else "%s: %s" % (error["code"], error["message"]))
    out = dict(extra or {})
    out["error"] = error
    return out


def _note_started(ctx, accepted):
    """(pip P1e) Keep what this command started, so a stopped CI job cancels it: its cascade, migration or run, then
    every run the answer names. A direct fire of two or more re-applies names its runs and no cascade, and a chained
    re-apply's cascade leaves out its provider's run, so each named run is kept too. A proposal is left as it is: it
    waits for a person and has nothing running. The answer's outcome is kept as the last one read."""
    kind, ident = _wait_target(accepted)
    started = [(kind, str(ident))] if kind in CANCEL_OPS and ident else []
    for run_id in accepted.get("deploymentIds") or []:
        if run_id and ("run", str(run_id)) not in started:
            started.append(("run", str(run_id)))
    if started:
        ctx.started = started
    ctx.last_outcome = outcome_of(accepted)


def submit(ctx, op, params, body, key=None, adapt=None, describe=None, busy_budget=None):
    """Send one mutating request. Without --wait, a 2xx is exit 0. With --wait, the outcome decides.
    `adapt` turns an answer that is not shaped like an accepted request (a preview environment) into
    one; `describe` adds fields of the answer to the document. `busy_budget` is how long an
    INSTANCE_BUSY refusal is tried again (Api.call)."""
    key = key or ctx.key_for(op, params, body)
    # (pcb WR, P6.1d) The key is kept before the request goes, so a stop that lands before the answer is read can
    # read that answer back by the same key and cancel what it started.
    ctx.in_flight = {"op": op, "params": dict(params or {}), "body": body, "key": key}
    try:
        reply = ctx.api.call(op, params, body=body, key=key, busy_budget=busy_budget)
    except Exception:
        # A refused or failed request has nothing to read back. Not a finally: a stop (_Stopped) mid-request keeps it.
        ctx.in_flight = None
        raise
    ctx.in_flight = None
    answer = reply.body if isinstance(reply.body, dict) else {}
    accepted = adapt(answer) if adapt else answer
    _note_started(ctx, accepted)
    report_notices(ctx, accepted)
    outcome = outcome_of(accepted)
    ids = dict(deployment_id=accepted.get("deploymentId"), proposal_id=accepted.get("proposalId"),
               cascade_id=accepted.get("cascadeId"), migration_id=accepted.get("migrationId"))
    replayed = bool(accepted.get("replayed")) or reply.replayed
    links = accepted.get("links")
    extra = answer_extra(accepted)
    if describe:
        extra.update(describe(ctx, answer) or {})
    if not ctx.cfg.wait:
        ctx.say("The request was accepted.")
        code = strict_code(ctx.cfg, EXIT_OK, outcome)
        return code, result_doc(code, outcome, key=key, replayed=replayed, links=links, extra=extra or None, **ids)
    kind, ident = _wait_target(accepted)
    timed_out = False
    if kind == "run" and not ids["deployment_id"]:
        ids["deployment_id"] = ident
    if kind == "migration" and not ids["migration_id"]:
        ids["migration_id"] = ident
    if kind:
        carried = {"deploymentId": ids["deployment_id"], "proposalId": ids["proposal_id"],
                   "cascadeId": ids["cascade_id"], "idempotencyKey": key, "replayed": replayed}
        if ids["migration_id"]:
            carried["migrationId"] = ids["migration_id"]
        try:
            outcome, timed_out = ctx.wait_on(kind, ident, first=outcome)
        except ApiError as err:
            code = exit_for_api_error(err)
            return code, dict({"exitCode": code, "error": err.envelope}, **carried)
        except CliExit as stop:
            stop.doc = dict(stop.doc, **carried)
            raise
        code = exit_for_outcome(outcome, timed_out)
    else:
        code = exit_for_result(outcome, EXIT_OK)
    code = strict_code(ctx.cfg, code, outcome)
    say_cautions(ctx, outcome)
    say_failed_migration(ctx, outcome)
    say_outcome_words(ctx, outcome)
    if code == EXIT_REFUSED:
        extra = say_refusal(ctx, outcome, extra)
    if code == EXIT_HELD:
        say_held_before_start(ctx, outcome)
    if timed_out:
        extra["timedOut"] = True
    return code, result_doc(code, outcome, key=key, replayed=replayed, links=links, extra=extra or None, **ids)


def cmd_whoami(ctx, a):
    reply = ctx.api.call("getWhoAmI", budget=READ_BUDGET_S)
    doc = _read_doc(reply.body)
    # What this job sent as proof of itself, beside what SpokeOps says it made of it.
    doc["attestationSent"] = ctx.api.attestation.kind if ctx.api.attestation is not None else None
    return EXIT_OK, doc


def _read_doc(body):
    """A read prints the answer's own fields next to the exit code."""
    if isinstance(body, dict):
        if body and outcome_of(body) is body:
            return {"exitCode": EXIT_OK, "outcome": body}
        doc = {"exitCode": EXIT_OK}
        doc.update(body)
        return doc
    return {"exitCode": EXIT_OK, "data": body}


def cmd_deploy(ctx, a):
    ws = ctx.workspace()
    body = {
        "blueprintId": a.blueprint,
        "inputs": collect_inputs(a),
        "reviewPlan": bool(a.review_plan),
        "ifProposalRequired": "propose" if ctx.cfg.propose_if_required else "fail",
    }
    _put(body, "ifDestructive", a.if_destructive)
    _put(body, "variantId", a.variant)
    _put(body, "instanceName", a.instance_name)
    _put(body, "environment", ctx.cfg.environment)
    _put(body, "targetSpokeInventoryId", a.spoke)
    put_advanced(body, a)
    _put(body, "proposalTitle", a.proposal_title)
    _put(body, "commit", commit_for(ctx, a))
    _put(body, "approvalWindowSeconds", window_for(a))
    # Every check above is local; only now look the spoke's name up (resolve_spoke_ref).
    _put(body, "targetSpokeInventoryId", resolve_spoke_ref(ctx, ws, body.get("targetSpokeInventoryId")))
    return submit(ctx, "deployBlueprint", {"workspace_id": ws}, body)


def cmd_redeploy(ctx, a):
    ws = ctx.workspace()
    body = {
        "inputs": collect_inputs(a),
        "reviewPlan": bool(a.review_plan),
        "ifProposalRequired": "propose" if ctx.cfg.propose_if_required else "fail",
    }
    _put(body, "ifDestructive", a.if_destructive)
    _put(body, "variantId", a.variant)
    _put(body, "image", a.image)
    put_advanced(body, a)
    _put(body, "commit", commit_for(ctx, a))
    _put(body, "approvalWindowSeconds", window_for(a))
    return submit(ctx, "redeployInstance", {"workspace_id": ws, "instance_id": a.instance}, body)


def cmd_destroy(ctx, a):
    ws = ctx.workspace()
    body = {"confirmName": a.confirm_name, "policy": a.policy}
    if a.ack:
        body["acknowledgedListings"] = list(a.ack)
    _put(body, "hubKey", a.hub_key)
    _put(body, "stateKey", a.state_key)
    return submit(ctx, "destroyInstance", {"workspace_id": ws, "instance_id": a.instance}, body)


def merge_overrides(existing, items):
    """role.key=value pairs merged over the overrides a file already holds."""
    overrides = {k: dict(v) for k, v in (existing or {}).items()}
    for item in items:
        if "=" not in item or "." not in item.split("=", 1)[0]:
            raise usage_error("USAGE", "--override takes role.key=value.")
        left, right = item.split("=", 1)
        role, field = left.split(".", 1)
        # The fire replaces a member's whole map with overrides[role].advancedVariables (INTERFACE 1),
        # so a one-name override here would wipe the member's other names. The stack file is its door.
        if field == "advancedVariables" or field.startswith("advancedVariables."):
            raise usage_error("USAGE", "Set a member's advancedVariables in the stack file, not with --override.")
        overrides.setdefault(role, {})[field] = parse_input_value(right)
    return overrides


def cmd_stack_deploy(ctx, a):
    ws = ctx.workspace()
    body = {}
    if a.stack_file:
        data = load_json_file(a.stack_file, "stack", "the file given with --stack-file")
        if not isinstance(data, dict):
            raise usage_error("USAGE", "The file given with --stack-file must hold one JSON object.")
        body.update(data)
    _put(body, "baseName", a.base_name)
    _put(body, "targetSpokeInventoryId", a.spoke)
    _put(body, "computeProvider", a.compute_provider)
    _put(body, "location", a.location)
    if a.tag:
        body["tags"] = merge_tags(body.get("tags"), a.tag)
    if a.exclude_role:
        body["excludeRoles"] = list(a.exclude_role)
    if a.override:
        body["overrides"] = merge_overrides(body.get("overrides"), a.override)
    if a.verify_stack is not None:
        body["verifyStack"] = a.verify_stack
    if ctx.cfg.propose_if_required or "ifProposalRequired" not in body:
        body["ifProposalRequired"] = "propose" if ctx.cfg.propose_if_required else "fail"
    for required in ("baseName", "targetSpokeInventoryId"):
        if not body.get(required):
            raise usage_error("USAGE", "A stack deploy needs --base-name and --spoke (or both in the file given with --stack-file).")
    _put(body, "commit", commit_for(ctx, a))
    _put(body, "approvalWindowSeconds", window_for(a))
    # Every check above is local; only now look the spoke's name up, from --spoke or the stack file. A name
    # sent as typed was judged a change that names no spoke, by the workspace-wide rules alone.
    body["targetSpokeInventoryId"] = resolve_spoke_ref(ctx, ws, body["targetSpokeInventoryId"])
    return submit(ctx, "deployStack", {"workspace_id": ws, "set_id": a.set}, body)


def cmd_proposal_create(ctx, a):
    ws = ctx.workspace()
    data = load_json_file(a.file, "changes")
    body = {}
    if isinstance(data, list):
        body["changes"] = data
    elif isinstance(data, dict):
        body.update(data)
    else:
        raise usage_error("USAGE", "The changes file must hold a JSON list, or an object with a changes list.")
    if a.title:
        body["title"] = a.title
    _put(body, "description", a.description)
    if a.review_plan:
        body["reviewPlan"] = True
    if not body.get("title") or not body.get("changes"):
        raise usage_error("USAGE", "A proposal needs a title (--title) and a non-empty list of changes.")
    _put(body, "commit", commit_for(ctx, a))
    _put(body, "approvalWindowSeconds", window_for(a))
    return submit(ctx, "createProposal", {"workspace_id": ws}, body)


def _simple_read(ctx, op, params):
    reply = ctx.api.call(op, params, budget=READ_BUDGET_S)
    return EXIT_OK, _read_doc(reply.body)


def _simple_post(ctx, op, params, body=None):
    key = ctx.key_for(op, params, body)
    reply = ctx.api.call(op, params, body=body, key=key)
    accepted = reply.body if isinstance(reply.body, dict) else {}
    report_notices(ctx, accepted)
    outcome = outcome_of(accepted)
    doc = result_doc(EXIT_OK, outcome, deployment_id=accepted.get("deploymentId"), proposal_id=accepted.get("proposalId"),
                     cascade_id=accepted.get("cascadeId"), migration_id=accepted.get("migrationId"), key=key,
                     replayed=bool(accepted.get("replayed")) or reply.replayed, links=accepted.get("links"),
                     extra=answer_extra(accepted) or None)
    return EXIT_OK, doc


def _say_preview_teardown(ctx, run):
    """A preview's teardown run says why it ran: the run's `previewTeardown.message`, as the first line."""
    held = run.get("previewTeardown") if isinstance(run, dict) else None
    message = held.get("message") if isinstance(held, dict) else None
    if isinstance(message, str) and message.strip():
        ctx.say(message.strip())


def _wait_cmd(kind):
    def run(ctx, a):
        ctx.cfg.wait = True
        if kind == "run":
            try:
                reply = ctx.api.call("getRun", {"workspace_id": ctx.workspace(), "run_id": a.id}, budget=READ_BUDGET_S)
                _say_preview_teardown(ctx, reply.body)
            except (ApiError, CliExit):
                pass
        outcome, timed_out = ctx.wait_on(kind, a.id)
        code = strict_code(ctx.cfg, exit_for_outcome(outcome, timed_out), outcome)
        say_cautions(ctx, outcome)
        say_failed_migration(ctx, outcome)
        say_outcome_words(ctx, outcome)
        extra = {"timedOut": True} if timed_out else None
        if code == EXIT_REFUSED:
            extra = say_refusal(ctx, outcome, extra)
        if code == EXIT_HELD:
            say_held_before_start(ctx, outcome)
        ids = {"deployment_id": a.id if kind == "run" else None, "proposal_id": a.id if kind == "proposal" else None,
               "cascade_id": a.id if kind == "cascade" else None, "migration_id": a.id if kind == "migration" else None}
        return code, result_doc(code, outcome, extra=extra, **ids)
    return run


def cmd_run_get(ctx, a):
    code, doc = _simple_read(ctx, "getRun", {"workspace_id": ctx.workspace(), "run_id": a.id})
    _say_preview_teardown(ctx, doc)
    return code, doc


def cmd_run_outcome(ctx, a):
    return _simple_read(ctx, "getRunOutcome", {"workspace_id": ctx.workspace(), "run_id": a.id})


def cmd_run_events(ctx, a):
    ws = ctx.workspace()
    params = {"workspace_id": ws, "run_id": a.id}
    cursor = a.cursor
    events = []
    last = {}
    for _page in range(200):
        reply = ctx.api.call("listRunEvents", params, query={"cursor": cursor}, budget=READ_BUDGET_S)
        last = reply.body if isinstance(reply.body, dict) else {}
        page = last.get("events") or []
        events.extend(page)
        nxt = last.get("cursor")
        previous, cursor = cursor, (nxt or cursor)
        if not a.all or not nxt or nxt == previous or not page:
            break
    doc = {"exitCode": EXIT_OK, "events": events, "cursor": cursor, "outcome": last.get("outcome")}
    return EXIT_OK, doc


def cmd_run_cancel(ctx, a):
    return _simple_post(ctx, "cancelRun", {"workspace_id": ctx.workspace(), "run_id": a.id})


def cmd_run_approve(ctx, a):
    body = {}
    _put(body, "note", a.note)
    return _simple_post(ctx, "approveRun", {"workspace_id": ctx.workspace(), "run_id": a.id}, body)


def cmd_run_reject(ctx, a):
    return _simple_post(ctx, "rejectRun", {"workspace_id": ctx.workspace(), "run_id": a.id}, {"reason": a.reason})


def cmd_run_request_ack(ctx, a):
    """Ask a person to acknowledge the replace a run stopped on. The answer names the proposal they approve."""
    return _simple_post(ctx, "requestReplaceAcknowledgement", {"workspace_id": ctx.workspace(), "run_id": a.id})


def cmd_proposal_get(ctx, a):
    return _simple_read(ctx, "getProposal", {"workspace_id": ctx.workspace(), "proposal_id": a.id})


def _decision_body(a):
    body = {}
    _put(body, "note", getattr(a, "note", None))
    if getattr(a, "ack", None):
        body["acknowledgedListings"] = list(a.ack)
    if getattr(a, "accept_stale", False):
        body["acceptStale"] = True
    return body


def cmd_proposal_approve(ctx, a):
    return _simple_post(ctx, "approveProposal", {"workspace_id": ctx.workspace(), "proposal_id": a.id}, _decision_body(a))


def cmd_proposal_reject(ctx, a):
    return _simple_post(ctx, "rejectProposal", {"workspace_id": ctx.workspace(), "proposal_id": a.id}, _decision_body(a))


def cmd_cascade_get(ctx, a):
    return _simple_read(ctx, "getCascade", {"workspace_id": ctx.workspace(), "cascade_id": a.id})


def cmd_cascade_cancel(ctx, a):
    return _simple_post(ctx, "cancelCascade", {"workspace_id": ctx.workspace(), "cascade_id": a.id})


def cmd_runs_list(ctx, a):
    return _simple_read_query(ctx, "listInstanceRuns", {"workspace_id": ctx.workspace(), "instance_id": a.instance},
                             {"limit": a.limit, "after": a.after})


def _simple_read_query(ctx, op, params, query):
    reply = ctx.api.call(op, params, query=query, budget=READ_BUDGET_S)
    return EXIT_OK, _read_doc(reply.body)


def _plain(value):
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, str):
        return value
    return json.dumps(value, separators=(",", ":"), sort_keys=True)


def _names(items):
    """Names given as repeated flags or as a comma, space or newline separated list, without repeats."""
    out = []
    for item in items or []:
        for part in re.split(r"[,\s]+", str(item)):
            if part and part not in out:
                out.append(part)
    return out


def and_join(items):
    """Names in a sentence: "a", "a and b", "a, b and c" (the API's api.utils.count_words.and_join)."""
    return _join(items, "and")


def or_join(items):
    """Choices in a sentence: "a", "a or b", "a, b or c"."""
    return _join(items, "or")


def _join(items, word):
    items = [str(i) for i in items]
    if len(items) < 2:
        return "".join(items)
    return "%s %s %s" % (", ".join(items[:-1]), word, items[-1])


def count_words(n, noun, plural=None):
    """ "1 change", "2 changes" (the API's api.utils.count_words.count_words)."""
    return "%d %s" % (n, noun if n == 1 else (plural or noun + "s"))


def _sentence(text):
    """A sentence that ends in one full stop: a reason the server wrote with its own stop keeps it."""
    text = str(text).strip()
    return text if text.endswith((".", "!", "?")) else text + "."


def _no_value_words(name, entry):
    """Why an output asked for by name has no line or step output."""
    if entry.get("sensitive"):
        ref = entry.get("secretReference")
        if ref:
            return ("The output %s is secret, so SpokeOps never shows its value. Read the output %s instead: "
                    "it names where the secret is kept." % (name, ref))
        return "The output %s is secret, so SpokeOps never shows its value." % name
    return "The output %s has no value." % name


def cmd_outputs(ctx, a):
    ws = ctx.workspace()
    required = _names(getattr(a, "require_published", None))
    reply = ctx.api.call("getInstanceOutputs", {"workspace_id": ws, "instance_id": a.instance},
                         query={"require": ",".join(required) if required else None}, budget=READ_BUDGET_S)
    body = reply.body if isinstance(reply.body, dict) else {}
    report_notices(ctx, body)
    if body.get("availability") != "available":
        reason = str(body.get("reason") or "").strip()
        if body.get("availability") == "unknown":
            # Presence after a teardown could not be told: never said as "no outputs".
            message = "SpokeOps could not tell whether this instance has outputs to read%s See its runs with spokeops runs list --instance %s." % (
                (": " + _sentence(reason)) if reason else ".", a.instance)
        else:
            message = "This instance has no outputs to read yet%s" % ((": " + _sentence(reason)) if reason else ".")
        raise CliExit(EXIT_REFUSED, error_body(
            "OUTPUTS_NOT_AVAILABLE", message, details={"availability": body.get("availability")}))
    outputs = dict(body.get("outputs") or {})
    if a.name:
        missing = []
        for n in a.name:
            if n not in outputs and n not in missing:
                missing.append(n)
        if missing:
            raise CliExit(EXIT_REFUSED, error_body(
                "OUTPUT_NOT_FOUND", "The instance has no %s named %s." % (
                    "output" if len(missing) == 1 else "outputs", and_join(missing)), details={"missing": missing}))
        outputs = {n: outputs[n] for n in a.name}
    values = {}
    for name, entry in outputs.items():
        entry = entry if isinstance(entry, dict) else {"value": entry}
        if entry.get("sensitive") or entry.get("value") is None:
            if a.name:
                # Asked for by name: say why it has no line, so a pipeline never reads an unset variable unwarned.
                ctx.warn(_no_value_words(name, entry))
            continue
        values[name] = entry["value"]
    doc = {"exitCode": EXIT_OK, "instanceId": body.get("instanceId"), "availability": "available", "outputs": outputs}
    if isinstance(body.get("contract"), dict):
        doc["contract"] = body["contract"]
    if body.get("notices"):
        doc["notices"] = body["notices"]
    if a.format == "env":
        # (4.5) One output is one line: a value with a line break would start a line of its own in a job log.
        broken = sorted(name for name, value in values.items() if _LOG_LINE_BREAKS.search(_plain(value)))
        if broken:
            words = ("The output %s holds a line break, so it can't be an env line. Read it from the JSON answer "
                     "(leave out --format env)." if len(broken) == 1 else
                     "The outputs %s hold line breaks, so they can't be env lines. Read them from the JSON answer "
                     "(leave out --format env).")
            raise CliExit(EXIT_REFUSED, error_body(
                "OUTPUT_HAS_LINE_BREAK", words % and_join(broken), details={"outputs": broken}))
        lines = []
        for name, value in sorted(values.items()):
            var = re.sub(r"[^A-Za-z0-9_]", "_", name).upper()
            lines.append("%s=%s" % (var, shlex.quote(_plain(value))))
        doc = {"exitCode": EXIT_OK, "_env_lines": lines, "outputs": outputs}
    doc["_plain_values"] = {k: _plain(v) for k, v in values.items()}
    return EXIT_OK, doc


def cmd_contract_outputs(ctx, a):
    if not a.blueprint:
        raise usage_error("USAGE", "contract outputs needs --blueprint.")
    reply = ctx.api.call("getBlueprintOutputContract", {"blueprint_id": a.blueprint},
                         query={"version": a.blueprint_version}, budget=READ_BUDGET_S)
    return EXIT_OK, _read_doc(reply.body)


def cmd_contract_variables(ctx, a):
    """The module variables a blueprint version lets a pipeline set outside its form (T3 WS-A)."""
    if not a.blueprint:
        raise usage_error("USAGE", "contract variables needs --blueprint.")
    reply = ctx.api.call("getBlueprintAdvancedVariables", {"blueprint_id": a.blueprint},
                         query={"version": a.blueprint_version, "variant": a.variant}, budget=READ_BUDGET_S)
    return EXIT_OK, _read_doc(reply.body)


def cmd_contract(ctx, a):
    what = getattr(a, "what", None)
    if what == "variables":
        return cmd_contract_variables(ctx, a)
    if getattr(a, "variant", None):
        raise usage_error("USAGE", "--variant belongs to `contract variables`.")
    if what == "outputs":
        return cmd_contract_outputs(ctx, a)
    if getattr(a, "blueprint", None) or getattr(a, "blueprint_version", None):
        raise usage_error("USAGE", "--blueprint and --version belong to `contract outputs` and `contract variables`.")
    reply = ctx.api.call("getOpenApi", authed=False, budget=READ_BUDGET_S)
    spec = reply.body if isinstance(reply.body, dict) else {}
    version = str((spec.get("info") or {}).get("version") or reply.headers.get(VERSION_HEADER.lower()) or "")
    served = {}
    for path, item in (spec.get("paths") or {}).items():
        if not isinstance(item, dict):
            continue
        for method, op in item.items():
            if isinstance(op, dict) and op.get("operationId"):
                served[op["operationId"]] = (method.upper(), path)
    ok, missing, changed = [], [], []
    for name, want in sorted(OPERATIONS.items()):
        if name not in served:
            if name != "getOpenApi":
                missing.append(name)
            continue
        (changed if tuple(served[name]) != tuple(want) else ok).append(name)
    try:
        major = int(version.split(".")[0])
    except ValueError:
        major = None
    match = major == CONTRACT_MAJOR and not missing and not changed
    doc = {
        "exitCode": EXIT_OK if match else EXIT_CLI_ERROR,
        "cliVersion": VERSION,
        "contractMajor": CONTRACT_MAJOR,
        "serverVersion": version or None,
        "match": match,
        "operations": {"ok": ok, "missing": missing, "changed": changed},
    }
    if not match:
        doc["error"] = error_body("CONTRACT_VERSION_MISMATCH", _contract_mismatch_words(major, version, missing, changed))
    return doc["exitCode"], doc


def _contract_mismatch_words(major, version, missing, changed):
    """What does not match, and the way out that can work in that case: only a server newer than this CLI, or
    one that moved an operation, is met by upgrading the CLI."""
    if major is None and version:
        return ("The server gave the contract version %s, which this CLI cannot read, so this CLI could not be checked "
                "against it. Run spokeops contract again, and report it if it repeats." % version[:64])
    if major is None:
        return ("The server did not say which contract version it serves, so this CLI could not be checked against it. "
                "Run spokeops contract again, and report it if it repeats.")
    if major > CONTRACT_MAJOR:
        return "This CLI speaks v%d and the server speaks v%d. Upgrade the CLI." % (CONTRACT_MAJOR, major)
    if major < CONTRACT_MAJOR:
        return "This CLI speaks v%d and the server speaks v%d. Use a CLI release that speaks v%d." % (
            CONTRACT_MAJOR, major, major)
    if changed:
        return "The server serves %s of this CLI at another address. Upgrade the CLI." % count_words(
            len(changed), "operation")
    return ("The server does not serve %s this CLI uses, so the server is older than this CLI. "
            "Use a CLI release that matches server version %s." % (count_words(len(missing), "operation"), version))


# ---------------------------------------------------------------------------
# Commit statuses: which commit a deploy, redeploy, stack deploy, proposal or release reports on
# ---------------------------------------------------------------------------
GITHUB_PR_EVENTS = ("pull_request", "pull_request_target")


def _github_pr_head_sha(env):
    """The head commit of a pull request, from the event file the runner wrote. On a pull request,
    GITHUB_SHA is the merge commit, and a status posted there never shows on the pull request."""
    path = _env(env, "GITHUB_EVENT_PATH")
    if not path:
        return None
    try:
        with open(path, "r", encoding="utf-8") as fh:
            data = json.load(fh)
    except (OSError, ValueError):
        return None
    pr = data.get("pull_request") if isinstance(data, dict) else None
    head = pr.get("head") if isinstance(pr, dict) else None
    sha = head.get("sha") if isinstance(head, dict) else None
    return sha if isinstance(sha, str) else None


def _detected_commit(env):
    """What the job's own variables say, in the order of EO design A7: GitHub, then Azure Pipelines."""
    if _env(env, "GITHUB_ACTIONS").lower() == "true":
        if _env(env, "GITHUB_EVENT_NAME") in GITHUB_PR_EVENTS:
            sha = _github_pr_head_sha(env)
        else:
            sha = _env(env, "GITHUB_SHA")
        found = {"provider": "github", "repository": _env(env, "GITHUB_REPOSITORY"), "sha": sha or ""}
        # (pip P2g) The pull request too, as Azure Repos sends it. SpokeOps posts pull request statuses only on
        # Azure Repos, so on GitHub the number only names the pull request on the change.
        number = _github_pr_number(env)
        if number:
            found["pullRequest"] = number
        # (pcb GH/WR, P4.1) A GitHub Enterprise Server's commit names its server, so SpokeOps posts there, never on
        # github.com.
        if github_server_is_enterprise(env):
            host = (urllib.parse.urlsplit(_env(env, "GITHUB_SERVER_URL")).hostname or "").lower()
            if re.match(r"^[a-z0-9.-]{1,253}$", host):
                found["host"] = host
        return found
    if _env(env, "TF_BUILD").lower() == "true":
        provider = _env(env, "BUILD_REPOSITORY_PROVIDER").lower()
        sha = _env(env, "SYSTEM_PULLREQUEST_SOURCECOMMITID") or _env(env, "BUILD_SOURCEVERSION")
        if provider == "tfsgit":
            found = {"provider": "azure_devops", "repository": _env(env, "BUILD_REPOSITORY_ID"), "sha": sha}
            pr = _env(env, "SYSTEM_PULLREQUEST_PULLREQUESTID")
            if pr.isdigit() and int(pr) >= 1:
                found["pullRequest"] = int(pr)
            if _env(env, "SYSTEM_COLLECTIONURI"):
                found["organization"] = _env(env, "SYSTEM_COLLECTIONURI")
            if _env(env, "SYSTEM_TEAMPROJECT"):
                found["project"] = _env(env, "SYSTEM_TEAMPROJECT")
            return found
        if provider == "github":
            return {"provider": "github", "repository": _env(env, "BUILD_REPOSITORY_NAME"), "sha": sha}
    return {}


def detect_commit(env, *, sha=None, repo=None, provider=None, context=None):
    """The `commit` object of a request. Explicit flags win over the job's variables. Nothing found
    exits 2 with COMMIT_NOT_DETECTED, before anything is sent."""
    found = _detected_commit(env)
    if provider and found.get("provider") not in (None, provider):
        found = {}
    commit = dict(found)
    if provider:
        commit["provider"] = provider
    if repo:
        commit["repository"] = repo
    if sha:
        commit["sha"] = sha
    if not (commit.get("provider") and commit.get("repository") and commit.get("sha")):
        raise usage_error(
            "COMMIT_NOT_DETECTED",
            "SpokeOps could not tell which commit to report on. Run this step in GitHub Actions or Azure Pipelines "
            "on a GitHub or Azure Repos repository, or give --commit-sha, --commit-repo and --commit-provider.")
    commit["sha"] = str(commit["sha"]).strip().lower()
    if not COMMIT_SHA_RE.match(commit["sha"]):
        raise usage_error("COMMIT_SHA_INVALID", "The commit must be a full 40 or 64 character hex sha.")
    if len(str(commit["repository"])) > 256:
        raise usage_error("COMMIT_REPOSITORY_INVALID",
                          "The repository name is longer than 256 characters. Give the repository with --commit-repo.")
    if context:
        if not STATUS_CONTEXT_RE.match(str(context)):
            raise usage_error("USAGE", "--status-context takes 1 to 40 letters, digits, dots, dashes or underscores.")
        commit["context"] = str(context)
    return commit


def commit_for(ctx, a):
    """The commit object for a command that has the commit flags, or None when none was asked for."""
    wants = getattr(a, "commit_status", False) or getattr(a, "commit_sha", None) or getattr(a, "commit_repo", None)
    context = getattr(a, "status_context", None)
    if not wants:
        if context:
            raise usage_error("USAGE", "--status-context needs --commit-status.")
        return None
    return detect_commit(ctx.env, sha=getattr(a, "commit_sha", None), repo=getattr(a, "commit_repo", None),
                         provider=getattr(a, "commit_provider", None), context=context)


# ---------------------------------------------------------------------------
# Release: put an image on a running app, by digest
# ---------------------------------------------------------------------------
def _check_digest(image):
    if not DIGEST_RE.match(str(image or "")):
        raise usage_error(
            "RELEASE_IMAGE_DIGEST_REQUIRED",
            "Give the image by digest, like registry.example/orders@sha256:<64 hex characters>, "
            "so the release is exactly the image you built.")


def _with_release(ctx, code, doc, ws, instance):
    """Once the run is terminal, add the release as SpokeOps read it back. A failed read changes nothing. (pcb WR,
    P3.1d) Then the release's health decides: 16 when SpokeOps put the image before it back, 17 when it went through
    unchecked (unless --allow-unverified), and the doc carries `rolledBack` and `health` for the step outputs."""
    outcome = doc.get("outcome") if isinstance(doc.get("outcome"), dict) else {}
    run_id = doc.get("deploymentId")
    if not run_id or not outcome.get("terminal"):
        return code, doc
    release = None
    try:
        reply = ctx.api.call("getRelease", {"workspace_id": ws, "instance_id": instance, "deployment_id": run_id},
                             budget=30)
        release = reply.body if isinstance(reply.body, dict) else None
    except (ApiError, CliExit):
        release = None
    if release is not None:
        doc["release"] = release
    return release_health_exit(ctx, code, doc, outcome, release)


def release_health(outcome, release):
    """(pcb WR, P3.1d) What a finished release's health came to: failed (its health check failed, put back or not),
    unverified (it went through and SpokeOps could not check it), verified, or None (not a finished release)."""
    outcome = outcome if isinstance(outcome, dict) else {}
    release = release if isinstance(release, dict) else {}
    result = outcome.get("result")
    if result in ("rolled_back", "health_check_failed") or release.get("rolledBack") is True or (
            result == "failed" and outcome.get("failureClass") in HEALTH_FAILED_RUN_CLASSES):
        return "failed"
    if result != "applied":
        return None
    cautions = [c for c in outcome.get("cautions") or [] if isinstance(c, dict)]
    if release.get("healthVerified") is False or any(c.get("code") == CAUTION_HEALTH_UNVERIFIED for c in cautions):
        return "unverified"
    return "verified"


def release_health_exit(ctx, code, doc, outcome, release):
    """The release's exit by its health (D15): 17 for an unverified release that went through, unless
    --allow-unverified; a rolled-back release already exits 16 by its result."""
    health = release_health(outcome, release)
    if health is not None:
        doc["health"] = health
        doc["rolledBack"] = bool((release or {}).get("rolledBack")) or (outcome or {}).get("result") == "rolled_back"
    if health == "unverified" and code in (EXIT_OK, EXIT_HEALTH_CHECK_FAILED) and not getattr(ctx.cfg, "allow_unverified", False):
        ctx.warn(HEALTH_UNVERIFIED_WORDS)
        code = EXIT_HEALTH_UNVERIFIED
        doc["exitCode"] = code
    return code, doc


#: (pcb WR, P3.1d, D15) Why a release that went through exits 17.
HEALTH_UNVERIFIED_WORDS = ("The release went through, but SpokeOps could not check that the app is healthy, so this "
                           "exits 17. Check the app, or pass --allow-unverified (allow-unverified: true) to exit 0.")


def release_package(a):
    """--package URL --sha256 HEX: the Function App package, as the server takes it. The address is checked
    here only for what must never leave the job: a password or a signature in it."""
    url = str(a.package).strip()
    parts = urllib.parse.urlsplit(url)
    if parts.scheme.lower() != "https" or not parts.hostname or len(url) > PACKAGE_URL_MAX_CHARS:
        raise usage_error("RELEASE_PACKAGE_URL_INVALID",
                          "--package takes an https address, like https://example.blob.core.windows.net/releases/app.zip.")
    # The server takes no query but a blob versionid (app_release_lanes.package_url_refusal), so a SAS
    # token never leaves the job; a versionid passes on to it.
    try:
        pairs = urllib.parse.parse_qsl(parts.query, keep_blank_values=True, strict_parsing=True) if parts.query else []
    except ValueError:
        pairs = None
    if (parts.username or parts.password or parts.fragment or pairs is None
            or any(k.lower() != "versionid" for k, _v in pairs)):
        raise usage_error("RELEASE_PACKAGE_URL_INVALID",
                          "The package address must carry no user name, password, SAS token or #fragment, and no "
                          "query but a blob versionid. Make the package readable to the app another way: a public "
                          "blob, or the app's own identity.")
    digest = str(a.sha256 or "").strip().lower()
    if digest.startswith("sha256:"):
        digest = digest[len("sha256:"):]
    if not PACKAGE_SHA256_RE.match(digest):
        raise usage_error("RELEASE_PACKAGE_DIGEST_REQUIRED",
                          "Give the package's SHA-256 with --sha256, as 64 hex characters, so the release is exactly the package you built.")
    return {"url": url, "sha256": digest}


def release_migrate(a):
    """--migrate-*: the migration to run before the image goes live, in the shape `migrate` sends. None when
    none was asked for. The server judges everything past the shape."""
    commit, image = a.migrate_commit, a.migrate_image
    extras = [flag for flag, value in (("--migrate-command", a.migrate_command), ("--migrate-arg", a.migrate_arg),
                                       ("--migrate-env", a.migrate_env), ("--migrate-timeout", a.migrate_timeout))
              if value not in (None, [])]
    if not commit and not image:
        if extras:
            raise usage_error("MIGRATION_SOURCE_REQUIRED",
                              "%s needs --migrate-commit (SpokeOps runs the SQL at that commit) or --migrate-image (your own migration image)." % extras[0])
        return None
    if commit and image:
        raise usage_error("V1_INPUT_CONFLICT", "Give --migrate-commit or --migrate-image, not both.")
    migrate = {}
    _put(migrate, "commit", commit)
    _put(migrate, "image", image)
    if a.migrate_command:
        migrate["command"] = list(a.migrate_command)
    if a.migrate_arg:
        migrate["args"] = list(a.migrate_arg)
    if a.migrate_env:
        migrate["env"] = parse_env_pairs(a.migrate_env, "--migrate-env")
    _put(migrate, "timeoutSeconds", a.migrate_timeout)
    return migrate


def cmd_release(ctx, a):
    ws = ctx.workspace()
    swap = bool(getattr(a, "swap", False))
    package = getattr(a, "package", None)
    chosen = [flag for flag, given in (("--image", a.image), ("--swap", swap), ("--package", package)) if given]
    if len(chosen) != 1:
        raise usage_error("RELEASE_BODY_INVALID", "Give exactly one of --image, --swap or --package. "
                          "A swap moves what is on the staging slot into production; a package goes to a Function App.")
    if a.sha256 and not package:
        raise usage_error("RELEASE_BODY_INVALID", "--sha256 goes with --package.")
    if (swap or package) and a.traffic == "hold":
        raise usage_error("RELEASE_BODY_INVALID", "--traffic hold needs --image. A swap or a package goes live at once.")
    # Before release_migrate's own checks: a swap or a package never takes a migration, so a --migrate-* flag
    # there is refused for that, never sent on to ask for a migration source it could not use.
    asked_migration = any(value not in (None, []) for value in (
        a.migrate_commit, a.migrate_image, a.migrate_command, a.migrate_arg, a.migrate_env, a.migrate_timeout))
    if asked_migration and not a.image:
        raise usage_error("RELEASE_BODY_INVALID", "--migrate-* runs a migration before an image goes live, so it goes with --image only.")
    migrate = release_migrate(a)
    if not swap and not package:
        _check_digest(a.image)
    if a.label is not None and not LABEL_RE.match(a.label):
        raise usage_error("USAGE", "--label starts with a letter and holds 2 to 32 lowercase letters, digits or dashes.")
    if swap:
        body = {"swap": True}
    elif package:
        body = {"package": release_package(a)}
    else:
        body = {"image": a.image}
    _put(body, "migrate", migrate)
    body["ifProposalRequired"] = "propose" if ctx.cfg.propose_if_required else "fail"
    _put(body, "traffic", a.traffic)
    _put(body, "label", a.label)
    _put(body, "proposalTitle", a.proposal_title)
    _put(body, "commit", commit_for(ctx, a))
    _put(body, "approvalWindowSeconds", window_for(a))
    _put(body, "healthTimeoutSeconds", health_timeout_of(a))
    code, doc = submit(ctx, "createRelease", {"workspace_id": ws, "instance_id": a.instance}, body)
    return _with_release(ctx, code, doc, ws, a.instance)


#: (pcb RE/WR, P3.1c) A release's health window, in seconds (the server's bounds).
HEALTH_TIMEOUT_MIN_S = 30
HEALTH_TIMEOUT_MAX_S = 1800


def health_timeout_of(a):
    value = getattr(a, "health_timeout", None)
    if value is None:
        return None
    if not HEALTH_TIMEOUT_MIN_S <= int(value) <= HEALTH_TIMEOUT_MAX_S:
        raise usage_error("USAGE", "--health-timeout takes %d to %d seconds." % (HEALTH_TIMEOUT_MIN_S, HEALTH_TIMEOUT_MAX_S))
    return int(value)


def newest_release_of(ctx, ws, instance):
    """(pcb WR, P3.1d) The instance's newest release, for a rollback that names none: the newest of its last runs that
    SpokeOps reads back as a release and that is not itself a rollback. None when none of them is.

    A rollback run records the image it replaced (the bad one) as its previousImage, so rolling a rollback back would
    put that image back: a re-run of a rollback step finds the release it rolled back again, which is harmless."""
    reply = ctx.api.call("listInstanceRuns", {"workspace_id": ws, "instance_id": instance},
                         query={"limit": NEWEST_RELEASE_RUNS}, budget=READ_BUDGET_S)
    body = reply.body if isinstance(reply.body, dict) else {}
    runs = body.get("items") if isinstance(body.get("items"), list) else body.get("runs")
    for run in runs if isinstance(runs, list) else []:
        run_id = run.get("id") if isinstance(run, dict) else None
        if not run_id or (run.get("isDestroy") is True):
            continue
        try:
            release = ctx.api.call("getRelease", {"workspace_id": ws, "instance_id": instance,
                                                  "deployment_id": run_id}, budget=30)
        except ApiError as err:
            if err.status == 404:
                continue
            raise
        if rollback_of(release.body):
            continue
        return str(run_id)
    return None


def rollback_of(release):
    """The release a rollback run rolled back, from getRelease's ``rollbackOf`` (pcb RE); None for any other run."""
    if not isinstance(release, dict):
        return None
    back = release.get("rollbackOf")
    if not back and isinstance(release.get("rollback"), dict):
        back = release["rollback"].get("fromDeploymentId")
    return str(back) if back else None


#: How many of an instance's newest runs a rollback with no release id reads to find the newest release.
NEWEST_RELEASE_RUNS = 10


def cmd_release_rollback(ctx, a):
    """(pcb WR, P3.1d) rollbackRelease: put back the image the app served before the release (default: its newest
    release), or the image of an earlier release (--to), through the same gates as a release."""
    ws = ctx.workspace()
    release_id = a.id
    if not release_id:
        release_id = newest_release_of(ctx, ws, a.instance)
        if not release_id:
            raise CliExit(EXIT_REFUSED, error_body(
                "RELEASE_NOT_FOUND", "SpokeOps found no release to roll back among this instance's last %d runs. Give the release "
                "to roll back by its id." % NEWEST_RELEASE_RUNS))
        ctx.say("Rolling back release %s, the newest." % release_id)
    body = {"ifProposalRequired": "propose" if ctx.cfg.propose_if_required else "fail"}
    _put(body, "toDeploymentId", a.rollback_to)
    _put(body, "commit", commit_for(ctx, a))
    _put(body, "approvalWindowSeconds", window_for(a))
    _put(body, "healthTimeoutSeconds", health_timeout_of(a))
    code, doc = submit(ctx, "rollbackRelease",
                       {"workspace_id": ws, "instance_id": a.instance, "deployment_id": release_id}, body)
    doc["rolledBackFrom"] = release_id
    return _with_release(ctx, code, doc, ws, a.instance)


def cmd_release_retry(ctx, a):
    """(pcb WR, P3.2-inherit) retryRelease: send a release that failed or was canceled again, with its own request,
    through the same gates as a release."""
    ws = ctx.workspace()
    body = {"ifProposalRequired": "propose" if ctx.cfg.propose_if_required else "fail"}
    _put(body, "commit", commit_for(ctx, a))
    _put(body, "approvalWindowSeconds", window_for(a))
    code, doc = submit(ctx, "retryRelease", {"workspace_id": ws, "instance_id": a.instance, "deployment_id": a.id}, body)
    doc["retriedFrom"] = a.id
    return _with_release(ctx, code, doc, ws, a.instance)


def cmd_release_get(ctx, a):
    ws = ctx.workspace()
    reply = ctx.api.call("getRelease", {"workspace_id": ws, "instance_id": a.instance, "deployment_id": a.id},
                         budget=READ_BUDGET_S)
    release = reply.body if isinstance(reply.body, dict) else {}
    outcome = release.get("outcome") if isinstance(release.get("outcome"), dict) else {}
    doc = result_doc(EXIT_OK, outcome, deployment_id=release.get("deploymentId") or a.id, extra={"release": release})
    return EXIT_OK, doc


def cmd_release_promote(ctx, a):
    ws = ctx.workspace()
    body = {"ifProposalRequired": "propose" if ctx.cfg.propose_if_required else "fail"}
    _put(body, "approvalWindowSeconds", window_for(a))
    code, doc = submit(ctx, "promoteRelease", {"workspace_id": ws, "instance_id": a.instance, "deployment_id": a.id}, body)
    return _with_release(ctx, code, doc, ws, a.instance)


# ---------------------------------------------------------------------------
# Environment promote: up the Releases ladder, as the portal's Promote does
# ---------------------------------------------------------------------------
def _with_promotion(_ctx, answer):
    """The promotion the server minted (its source and child releases, where it lands), beside the outcome."""
    promotion = answer.get("promotion") if isinstance(answer, dict) else None
    return {"promotion": promotion} if isinstance(promotion, dict) else {}


def cmd_environment_promote(ctx, a):
    """promoteToEnvironment: what the instance runs becomes a reviewed change for --to. It always waits for a
    person, so --wait exits 20 while it waits; --wait-through-approval keeps waiting for its run."""
    ws = ctx.workspace()
    target = str(a.to or "").strip()
    if not target:
        raise usage_error("USAGE", "--to names the environment to promote into, such as staging.")
    overrides = {}
    if a.overrides_file:
        data = load_json_file(a.overrides_file, "overrides")
        if not isinstance(data, dict):
            raise usage_error("USAGE", "The overrides file must hold one JSON object of input values.")
        overrides.update(data)
    overrides.update(parse_pairs(a.override, "--override"))
    body = {"targetEnvironment": target}
    _put(body, "targetSpokeInventoryId", a.spoke)
    _put(body, "sourceDeploymentId", a.from_run)
    if overrides:
        body["envOverrides"] = overrides
    _put(body, "commit", commit_for(ctx, a))
    _put(body, "approvalWindowSeconds", window_for(a))
    _put(body, "targetSpokeInventoryId", resolve_spoke_ref(ctx, ws, body.get("targetSpokeInventoryId")))
    return submit(ctx, "promoteToEnvironment", {"workspace_id": ws, "instance_id": a.instance}, body,
                  describe=_with_promotion)


# ---------------------------------------------------------------------------
# Migrate: run a database migration for an app, as its own record
# ---------------------------------------------------------------------------
def parse_env_pairs(items, flag="--env"):
    out = {}
    for item in items or []:
        if "=" not in item:
            raise usage_error("USAGE", "%s takes KEY=value. Got something without an equals sign." % flag)
        k, v = item.split("=", 1)
        k = k.strip()
        if not k:
            raise usage_error("USAGE", "%s needs a name before the equals sign." % flag)
        out[k] = v
    return out


def _is_retryable_hold(outcome):
    """A migration SpokeOps held for its own reason, and that a later try can run."""
    if not isinstance(outcome, dict) or outcome.get("result") != "held":
        return False
    details = outcome.get("details") if isinstance(outcome.get("details"), dict) else {}
    if "retryable" in details:
        return bool(details["retryable"])
    return outcome.get("failureClass") in RETRYABLE_HELD_CLASSES


#: Why SpokeOps held a migration that a later try can run, in the words the job log shows.
_HELD_MIGRATION_WHY = {
    "instance_busy": "because another run was using this deployment",
    "registry_access_pending": "because access to the registry was still being granted",
    "migration_not_started": "because the migration did not start in time",
}


def _derived_key(key, n):
    return _fit("%s:r%d" % (key, n))


def cmd_migrate(ctx, a):
    ws = ctx.workspace()
    if not a.commit and not a.image:
        raise usage_error("MIGRATION_SOURCE_REQUIRED", "Give --commit (SpokeOps runs the SQL at that commit) or --image (your own migration image).")
    if a.commit and a.image:
        raise usage_error("V1_INPUT_CONFLICT", "Give --commit or --image, not both.")
    body = {}
    _put(body, "commit", a.commit)
    _put(body, "image", a.image)
    if a.command_part:
        body["command"] = list(a.command_part)
    if a.arg:
        body["args"] = list(a.arg)
    if a.env_pair:
        body["env"] = parse_env_pairs(a.env_pair)
    _put(body, "targetVersion", a.target_version)
    _put(body, "whenDatabaseAhead", a.when_database_ahead)
    _put(body, "timeoutSeconds", a.timeout_seconds)
    _put(body, "note", a.note)
    _put(body, "approvalWindowSeconds", window_for(a))
    # The commit a status is reported on: the CI's repository and sha, as deploy sends it. The SQL runner's
    # `commit` above stays the commit whose SQL SpokeOps runs.
    _put(body, "commitRef", commit_for(ctx, a))
    params = {"workspace_id": ws, "instance_id": a.instance}
    base_key = ctx.key_for("migrateInstance", params, body)
    resubmits = 0
    while True:
        key = base_key if resubmits == 0 else _derived_key(base_key, resubmits)
        code, doc = submit(ctx, "migrateInstance", params, body, key=key)
        outcome = doc.get("outcome") if isinstance(doc.get("outcome"), dict) else {}
        if resubmits >= MIGRATE_HELD_RESUBMITS or not _is_retryable_hold(outcome):
            break
        if _monotonic() + HELD_RESUBMIT_DELAY_S >= ctx.cfg.deadline():
            break
        resubmits += 1
        ctx.say("SpokeOps held the migration %s. Submitting it again in %ds under key %s." % (
            _HELD_MIGRATION_WHY.get(outcome.get("failureClass"), "for a reason a later try can clear"),
            HELD_RESUBMIT_DELAY_S, _derived_key(base_key, resubmits)))
        _sleep(HELD_RESUBMIT_DELAY_S)
    if resubmits:
        doc["resubmits"] = resubmits
    return code, doc


def _migration_post(ctx, op, a, body=None):
    key = ctx.key_for(op, {}, body)
    reply = ctx.api.call(op, {"workspace_id": ctx.workspace(), "migration_id": a.id}, body=body or {}, key=key)
    answer = reply.body if isinstance(reply.body, dict) else {}
    report_notices(ctx, answer)
    outcome = outcome_of(answer)
    doc = result_doc(EXIT_OK, outcome, migration_id=answer.get("migrationId") or answer.get("id") or a.id, key=key,
                     replayed=bool(answer.get("replayed")) or reply.replayed, links=answer.get("links"),
                     extra=answer_extra(answer) or None)
    return EXIT_OK, doc


def cmd_migration_get(ctx, a):
    return _simple_read(ctx, "getMigration", {"workspace_id": ctx.workspace(), "migration_id": a.id})


def cmd_migration_approve(ctx, a):
    body = {}
    _put(body, "note", a.note)
    return _migration_post(ctx, "approveMigration", a, body)


def cmd_migration_reject(ctx, a):
    return _migration_post(ctx, "rejectMigration", a, {"reason": a.reason})


def cmd_migration_cancel(ctx, a):
    return _migration_post(ctx, "cancelMigration", a)


def cmd_migrations_list(ctx, a):
    return _simple_read_query(ctx, "listInstanceMigrations", {"workspace_id": ctx.workspace(), "instance_id": a.instance},
                              {"limit": a.limit})


# ---------------------------------------------------------------------------
# Events: where SpokeOps tells you a run, proposal, cascade or migration moved
# ---------------------------------------------------------------------------
SECRET_FIELD = "signingSecret"


def _check_secret_path(path):
    """Fail before the call when the file could not be written, so a secret shown once is never lost."""
    folder = os.path.dirname(os.path.abspath(path))
    if not os.path.isdir(folder) or not os.access(folder, os.W_OK) or os.path.isdir(path):
        raise usage_error("USAGE", "--secret-to-file needs a path in a folder that exists and can be written.")


def write_secret_file(path, secret):
    """Write a secret to `path` with mode 0600, through a private temporary file, so it is never
    readable by others and a failed write leaves the old file as it was."""
    folder = os.path.dirname(os.path.abspath(path))
    tmp = os.path.join(folder, ".spokeops-secret-%s.tmp" % uuid.uuid4().hex[:12])
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(secret + "\n")
        os.chmod(tmp, 0o600)
        os.replace(tmp, path)
    except BaseException:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


def _secret_result(ctx, a, answer, what):
    """The document of an answer that may hold a signing secret. A live answer holds it once: it is
    written to --secret-to-file (and left out of the document), or kept in the document. A replayed
    answer holds none and says so; a file already written is not touched."""
    doc = _read_doc(answer)
    path = getattr(a, "secret_to_file", None)
    secret = doc.pop(SECRET_FIELD, None)
    if secret:
        if path:
            try:
                write_secret_file(path, str(secret))
            except OSError:
                raise CliExit(EXIT_CLI_ERROR, error_body(
                    "SECRET_FILE_WRITE_FAILED",
                    "SpokeOps made the signing secret but the file could not be written. The secret is shown only once, "
                    "so rotate it to get a new one: spokeops events targets rotate."))
            doc["signingSecretWritten"] = path
            ctx.say("The signing secret was written to %s." % path)
        else:
            doc[SECRET_FIELD] = secret
            ctx.say("The signing secret is in the JSON document once. Keep it; SpokeOps does not show it again.")
    elif doc.get("signingSecretShown"):
        ctx.say("%s was shown once, when this request was first answered, so this answer holds none. "
                "Rotate the secret to get a new one." % what)
    return doc


def _default_display_name(kind, url, repository):
    host = urllib.parse.urlsplit(url).hostname if url else None
    label = {"webhook": "Webhook", "azure_pipelines_webhook": "Azure Pipelines webhook",
             "github_dispatch": "GitHub dispatch", "commit_status": "Commit statuses"}.get(kind, kind)
    tail = host or repository or ""
    return ("%s %s" % (label, tail)).strip()[:80]


def cmd_events_types(ctx, a):
    if a.name:
        return _simple_read(ctx, "getEventType", {"type": a.name})
    return _simple_read(ctx, "listEventTypes", {})


def cmd_targets_list(ctx, a):
    return _simple_read(ctx, "listEventTargets", {"workspace_id": ctx.workspace()})


def cmd_targets_get(ctx, a):
    return _simple_read(ctx, "getEventTarget", {"workspace_id": ctx.workspace(), "target_id": a.id})


def cmd_targets_create(ctx, a):
    ws = ctx.workspace()
    body = {"kind": a.kind}
    _put(body, "url", a.url)
    body["displayName"] = a.display_name or _default_display_name(a.kind, a.url, a.repository)
    if a.event:
        body["eventTypes"] = _names(a.event)
    if a.environments:
        body["environments"] = _names([a.environments])
    _put(body, "checksumHeader", a.checksum_header)
    _put(body, "repository", a.repository)
    if a.repositories_file:
        data = load_json_file(a.repositories_file, "repositories")
        if not isinstance(data, list):
            raise usage_error("USAGE", "The repositories file must hold a JSON list.")
        body["repositories"] = data
    if a.secret_env:
        value = ctx.env.get(a.secret_env)
        if not value:
            raise usage_error("USAGE", "The environment variable %s is not set." % a.secret_env)
        body["secret"] = value
    if a.secret_to_file:
        _check_secret_path(a.secret_to_file)
    # The key never depends on the secret, so a low-entropy secret is never guessable from it.
    keyed = {k: v for k, v in body.items() if k != "secret"}
    key = ctx.key_for("createEventTarget", {"workspace_id": ws}, keyed)
    reply = ctx.api.call("createEventTarget", {"workspace_id": ws}, body=body, key=key)
    answer = reply.body if isinstance(reply.body, dict) else {}
    doc = _secret_result(ctx, a, answer, "The signing secret")
    doc["idempotencyKey"] = key
    if reply.replayed or answer.get("replayed"):
        doc["replayed"] = True
    return EXIT_OK, doc


def cmd_targets_update(ctx, a):
    body = {}
    _put(body, "displayName", a.display_name)
    _put(body, "url", a.url)
    _put(body, "status", a.status)
    if a.event:
        body["eventTypes"] = _names(a.event)
    if a.all_environments and a.environments:
        raise usage_error("USAGE", "Give --environments or --all-environments, not both.")
    if a.environments:
        body["environments"] = _names([a.environments])
    elif a.all_environments:
        body["environments"] = None
    if not body:
        raise usage_error("USAGE", "Give at least one field to change.")
    reply = ctx.api.call("updateEventTarget", {"workspace_id": ctx.workspace(), "target_id": a.id}, body=body,
                         key=ctx.key_for("updateEventTarget", {}, body))
    return EXIT_OK, _read_doc(reply.body)


def cmd_targets_delete(ctx, a):
    ctx.api.call("deleteEventTarget", {"workspace_id": ctx.workspace(), "target_id": a.id}, budget=READ_BUDGET_S)
    return EXIT_OK, {"exitCode": EXIT_OK, "deleted": True, "targetId": a.id}


def cmd_targets_rotate(ctx, a):
    ws = ctx.workspace()
    if a.secret_to_file:
        _check_secret_path(a.secret_to_file)
    body = {}
    if a.expire_previous_hours is not None:
        if not 0 <= a.expire_previous_hours <= 24:
            raise usage_error("USAGE", "--expire-previous-hours takes a number from 0 to 24.")
        body["expirePreviousInHours"] = a.expire_previous_hours
    params = {"workspace_id": ws, "target_id": a.id}
    key = ctx.cfg.idempotency_key
    reply = ctx.api.call("rotateEventTargetSecret", params, body=body, key=str(key) if key else None)
    answer = reply.body if isinstance(reply.body, dict) else {}
    return EXIT_OK, _secret_result(ctx, a, answer, "The new signing secret")


def cmd_targets_ping(ctx, a):
    reply = ctx.api.call("pingEventTarget", {"workspace_id": ctx.workspace(), "target_id": a.id}, body={},
                         key=ctx.key_for("pingEventTarget", {}, None))
    return EXIT_OK, _read_doc(reply.body)


def cmd_deliveries_list(ctx, a):
    return _simple_read_query(ctx, "listEventDeliveries", {"workspace_id": ctx.workspace(), "target_id": a.target},
                              {"state": a.state, "cursor": a.cursor})


def cmd_deliveries_redeliver(ctx, a):
    reply = ctx.api.call("redeliverEvent", {"workspace_id": ctx.workspace(), "delivery_id": a.id}, body={},
                         key=ctx.key_for("redeliverEvent", {}, None))
    return EXIT_OK, _read_doc(reply.body)


# ---------------------------------------------------------------------------
# Stack files: plan, apply, export
# ---------------------------------------------------------------------------
def _repo_relative(env, path):
    """The path of a file for the record: relative to the checkout, never absolute."""
    root = ""
    for name in ("GITHUB_WORKSPACE", "BUILD_SOURCESDIRECTORY"):
        root = _env(env, name)
        if root:
            break
    root = os.path.realpath(root or os.getcwd())
    full = os.path.realpath(path)
    try:
        rel = os.path.relpath(full, root)
    except ValueError:
        rel = os.path.basename(full)
    rel = rel.replace(os.sep, "/")
    if rel == ".." or rel.startswith("../") or os.path.isabs(rel):
        rel = os.path.basename(full)
    return rel[:512]


def read_stack_file(env, path):
    """The file as the server takes it: {path, content, sha256}. The CLI parses nothing, so YAML
    stays the server's concern and this file stays standard library only."""
    if not path:
        raise usage_error("USAGE", "Give the file with -f FILE.")
    try:
        with open(path, "rb") as fh:
            data = fh.read(STACK_FILE_MAX_BYTES + 1)
    except OSError:
        raise usage_error("STACK_FILE_UNREADABLE", "Could not read the file.")
    if len(data) > STACK_FILE_MAX_BYTES:
        raise usage_error("STACK_FILE_TOO_LARGE", "The file is larger than 256 KiB.")
    if not data.strip():
        raise usage_error("STACK_FILE_EMPTY", "The file is empty.")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        raise usage_error("STACK_FILE_NOT_UTF8", "The file must be UTF-8 text.")
    return {"path": _repo_relative(env, path), "content": text, "sha256": hashlib.sha256(data).hexdigest()}


def _stack_file_body(ctx, a, path=None):
    body = {"file": read_stack_file(ctx.env, path if path is not None else _one_file(a.file))}
    if a.base_name:
        if not BASE_NAME_RE.match(a.base_name):
            raise usage_error("BASE_NAME_INVALID", "--base-name starts with a letter and holds 3 to 32 lowercase letters, digits or dashes.")
        body["baseNameOverride"] = a.base_name
    return body


def _check_out_path(path, flag):
    """Fail before the call when the file could not be written."""
    folder = os.path.dirname(os.path.abspath(path))
    if not os.path.isdir(folder) or not os.access(folder, os.W_OK) or os.path.isdir(path):
        raise usage_error("USAGE", "%s needs a path in a folder that exists and can be written." % flag)


def _write_text(path, text):
    with open(path, "w", encoding="utf-8", newline="") as fh:
        fh.write(text)


def _plan_item_view(item):
    """One plan item with names, kinds and codes only. A value never leaves the server. (pip P2c) The
    checks' verdict is kept as its state alone; (P2f) the keys changed in SpokeOps that the file leaves
    out ride as keptOutsideFile. (P2h) A member that already runs, fired again with its approved design's
    copy, comes as an add with its baseRunId: it reads kind change, as the plan's counts and comment
    count and mark it, so the items agree with the counts beside them."""
    if not isinstance(item, dict):
        return {}
    keep = ("role", "instanceName", "blueprintId", "kind", "instanceId", "baseRunId", "changedKeys",
            "backToDefault", "changedOutsideFile", "keptOutsideFile", "needsPerson", "refusal", "planned",
            "notPlanned", "summary", "stopsForAPerson")
    view = {k: item[k] for k in keep if item.get(k) not in (None, [], {})}
    if view.get("kind") == "add" and str(item.get("baseRunId") or "").strip():
        view["kind"] = "change"
    checks = item.get("checks")
    if isinstance(checks, dict) and checks.get("state"):
        view["checks"] = {"state": checks["state"]}
    return view


def _change_count(counts, items):
    if isinstance(counts, dict) and any(k in counts for k in ("add", "change", "remove")):
        return sum(int(counts.get(k) or 0) for k in ("add", "change", "remove"))
    return sum(1 for i in items if isinstance(i, dict) and i.get("kind") in ("add", "change", "remove"))


def plan_exit_code(cfg, plan, timed_out, detailed):
    """The exit code of a finished plan. 10 a plan that failed, 30 a wait that ran out. With
    --detailed-exitcode: 42 an apply that would be refused now, 0 nothing to do, 41 changes that
    wait for a person, 40 changes that apply on their own. --strict makes an incomplete plan 13."""
    if timed_out:
        return EXIT_TIMEOUT
    if plan.get("status") in ("failed", "expired"):
        return EXIT_FAILED
    items = [i for i in (plan.get("items") or []) if isinstance(i, dict)]
    if detailed and any(i.get("refusal") for i in items):
        return EXIT_PLAN_WOULD_BE_REFUSED
    if cfg.strict and plan.get("incomplete"):
        return EXIT_HEALTH_CHECK_FAILED
    if not detailed:
        return EXIT_OK
    if _change_count(plan.get("counts"), items) == 0:
        return EXIT_OK
    needs = plan.get("applyNeeds")
    if (needs and needs != "nothing") or any(i.get("needsPerson") or i.get("stopsForAPerson") for i in items):
        return EXIT_PLAN_NEEDS_A_PERSON
    return EXIT_PLAN_HAS_CHANGES


def plan_doc(plan, plan_id, code):
    items = [_plan_item_view(i) for i in (plan.get("items") or [])]
    comment = plan.get("comment") if isinstance(plan.get("comment"), dict) else {}
    summary = {
        "planId": plan_id, "status": plan.get("status"), "counts": plan.get("counts") or {},
        "applyNeeds": plan.get("applyNeeds"), "incomplete": bool(plan.get("incomplete")),
        # LTR-40: the 202 of a plan whose inputs the worker still resolves says so; --no-wait shows it.
        "inputsPending": bool(plan.get("inputsPending")), "items": items,
    }
    # (pip P2c) The list-price estimate's total and the checks' counts, as the plan comment shows them.
    cost = plan.get("cost") if isinstance(plan.get("cost"), dict) else None
    if cost:
        summary["cost"] = {k: cost[k] for k in ("monthlyDelta", "currency", "confidence") if k in cost}
    if isinstance(plan.get("checksCount"), dict):
        summary["checksCount"] = plan["checksCount"]
    doc = {"exitCode": code}
    doc.update(summary)
    doc["changes"] = _change_count(plan.get("counts"), items)
    doc["comment"] = {"marker": comment.get("marker"), "truncated": bool(comment.get("truncated"))}
    if isinstance(plan.get("error"), dict):
        doc["error"] = plan["error"]
    if plan.get("links"):
        doc["links"] = plan["links"]
    doc["_plan_json"] = summary
    return doc


# -- the pull request a job builds, and the comment the plan leaves on it -----------------------
def _github_event(env):
    path = _env(env, "GITHUB_EVENT_PATH")
    if not path:
        return {}
    try:
        with open(path, "r", encoding="utf-8") as fh:
            data = json.load(fh)
    except (OSError, ValueError):
        return {}
    return data if isinstance(data, dict) else {}


def _github_pr_number(env):
    if _env(env, "GITHUB_ACTIONS").lower() != "true":
        return None
    match = re.match(r"^refs/pull/(\d+)/", _env(env, "GITHUB_REF"))
    if match:
        return int(match.group(1))
    if _env(env, "GITHUB_EVENT_NAME") in GITHUB_PR_EVENTS:
        event = _github_event(env)
        pr = event.get("pull_request") if isinstance(event.get("pull_request"), dict) else {}
        number = pr.get("number") or event.get("number")
        if isinstance(number, int) and number >= 1:
            return number
    return None


# On these events a run for a pull request from a fork gets read-only permissions, and id-token has no read
# level, so GitHub offers it no OIDC token. pull_request_target runs as the base repository and is not one.
GITHUB_FORK_LIMITED_EVENTS = ("pull_request", "pull_request_review", "pull_request_review_comment")
GITHUB_FORK_NO_OIDC = ("A pull request from a fork gets no OIDC token from GitHub, so this step cannot sign in to "
                       "SpokeOps. Push the branch to this repository and open the pull request from there.")


def github_fork_pull_request(env):
    """True when this GitHub job runs for a pull request from a fork: the head and base repository ids differ,
    else their names do, or the head repository was deleted. head.repo.fork is not read: it is true for every
    pull request inside a repository that is itself a fork."""
    if _env(env, "GITHUB_ACTIONS").lower() != "true" or _env(env, "GITHUB_EVENT_NAME") not in GITHUB_FORK_LIMITED_EVENTS:
        return False
    pr = _github_event(env).get("pull_request")
    if not isinstance(pr, dict):
        return False
    head = pr.get("head") if isinstance(pr.get("head"), dict) else {}
    base = pr.get("base") if isinstance(pr.get("base"), dict) else {}
    if "repo" in head and head["repo"] is None:
        return True
    head_repo = head.get("repo") if isinstance(head.get("repo"), dict) else {}
    base_repo = base.get("repo") if isinstance(base.get("repo"), dict) else {}
    if isinstance(head_repo.get("id"), int) and isinstance(base_repo.get("id"), int):
        return head_repo["id"] != base_repo["id"]
    head_name = str(head_repo.get("full_name") or "").lower()
    base_name = str(base_repo.get("full_name") or _env(env, "GITHUB_REPOSITORY")).lower()
    return bool(head_name and base_name and head_name != base_name)


def _ado_pr_number(env):
    """The pull request an Azure Pipelines job builds. For a GitHub repository the id is GitHub's own, and the number
    people see is SYSTEM_PULLREQUEST_PULLREQUESTNUMBER."""
    if _env(env, "TF_BUILD").lower() != "true":
        return None
    number = _env(env, "SYSTEM_PULLREQUEST_PULLREQUESTID")
    if _env(env, "BUILD_REPOSITORY_PROVIDER").lower() in ("github", "githubenterprise"):
        number = _env(env, "SYSTEM_PULLREQUEST_PULLREQUESTNUMBER") or number
    return int(number) if number.isdigit() and int(number) >= 1 else None


def pull_request_context(env):
    """The pull request this job builds, as labels for a record: provider, repository, number, url.
    None when the job is not a pull request build."""
    number = _github_pr_number(env)
    if number:
        repo, server = _env(env, "GITHUB_REPOSITORY"), (_env(env, "GITHUB_SERVER_URL") or "https://github.com").rstrip("/")
        found = {"provider": "github", "repository": repo, "number": number}
        if repo:
            found["url"] = "%s/%s/pull/%d" % (server, repo, number)
        return {k: v for k, v in found.items() if v}
    number = _ado_pr_number(env)
    if number:
        provider = _env(env, "BUILD_REPOSITORY_PROVIDER").lower()
        repo = _env(env, "BUILD_REPOSITORY_NAME") or _env(env, "BUILD_REPOSITORY_ID")
        found = {"provider": "github" if provider == "github" else "azure_devops", "repository": repo, "number": number}
        collection, project = _env(env, "SYSTEM_COLLECTIONURI"), _env(env, "SYSTEM_TEAMPROJECT")
        if provider == "tfsgit" and collection and project and repo:
            found["url"] = "%s%s/_git/%s/pullrequest/%d" % (
                collection if collection.endswith("/") else collection + "/",
                urllib.parse.quote(project), urllib.parse.quote(repo), number)
        return {k: v for k, v in found.items() if v}
    return None


class CommentFailed(Exception):
    pass


#: (F2) The plan comment on a GitHub pull request names the commit it was planned for, in words and in a stamp
#: the CLI reads back, so an older plan that finishes last does not replace the plan of the latest commit.
PLANNED_COMMIT_WORDS = "This plan is for commit `%s`."
COMMIT_STAMP = "<!-- spokeops:commit %s -->"
COMMIT_STAMP_RE = re.compile(r"^<!-- spokeops:commit ([0-9a-f]{40}(?:[0-9a-f]{24})?) -->$")
#: (F4) How much of GitHub's own message a warning quotes.
GITHUB_MESSAGE_CHARS = 200
#: (F5) Names the user behind any token, an installation token's bot included.
GITHUB_VIEWER_QUERY = "query { viewer { login } }"


class CommentKept(Exception):
    """The comment already shows the pull request's latest commit, and this run planned another."""

    def __init__(self, shown, planned):
        super().__init__(shown)
        self.shown = shown
        self.planned = planned


def _api_reply(method, url, token, body=None, accept="application/json", extra_headers=None):
    """_api_call, with the answer's headers too (their names lower-cased)."""
    headers = {"Authorization": "Bearer " + token, "Accept": accept, "User-Agent": USER_AGENT}
    headers.update(extra_headers or {})
    data = None
    if body is not None:
        headers["Content-Type"] = "application/json"
        data = json.dumps(body, separators=(",", ":")).encode("utf-8")
    try:
        raw = _http(method, url, headers, data, timeout=30)
    except Transport:
        raise CommentFailed("The host could not be reached.")
    return raw.status, _json_or_none(raw.body), raw.headers


def _api_call(method, url, token, body=None, accept="application/json", extra_headers=None):
    """One call to a code host, with the job's own token. No redirect is followed, so the token
    never leaves the host the job named."""
    status, parsed, _headers = _api_reply(method, url, token, body=body, accept=accept, extra_headers=extra_headers)
    return status, parsed


def _github_comment_target(env):
    number = _github_pr_number(env)
    repo = _env(env, "GITHUB_REPOSITORY")
    if not number or not repo:
        return None
    return {"number": number, "repository": repo}


def _ado_comment_target(env):
    number = _ado_pr_number(env)
    if not number or _env(env, "BUILD_REPOSITORY_PROVIDER").lower() != "tfsgit":
        return None
    base = ado_base_url(_env(env, "SYSTEM_COLLECTIONURI"))
    project, repo = _env(env, "SYSTEM_TEAMPROJECTID"), _env(env, "BUILD_REPOSITORY_ID")
    if not (base and project and repo):
        return None
    return {"number": number, "base": base, "project": project, "repository": repo}


def _planned_commit(env, commit=None):
    """(F2) The pull request commit this plan is for, on a GitHub pull request build: the commit the plan was sent
    with, else the event's head commit (GITHUB_SHA is the merge commit there). None elsewhere."""
    if not _github_pr_number(env):
        return None
    sha = commit.get("sha") if isinstance(commit, dict) and commit.get("provider") == "github" else _github_pr_head_sha(env)
    sha = str(sha or "").strip().lower()
    return sha if COMMIT_SHA_RE.match(sha) else None


def _shown_commit(body):
    """The commit a plan comment's stamp names, read from its last line; None when it has no stamp."""
    lines = [line.strip() for line in str(body or "").splitlines() if line.strip()]
    match = COMMIT_STAMP_RE.match(lines[-1]) if lines else None
    return match.group(1) if match else None


def _github_pr_head(api, repo, number, token, accept, extra):
    """The pull request's head commit as GitHub has it now, or None when GitHub does not say."""
    try:
        status, pr = _api_call("GET", "%s/repos/%s/pulls/%d" % (api, repo, number), token, accept=accept, extra_headers=extra)
    except CommentFailed:
        return None
    head = pr.get("head") if status == 200 and isinstance(pr, dict) and isinstance(pr.get("head"), dict) else {}
    sha = head.get("sha")
    return sha.lower() if isinstance(sha, str) else None


def _github_graphql_url(env, api):
    """GitHub's GraphQL address: GITHUB_GRAPHQL_URL when the runner sets it, else the one beside the REST address
    (GitHub Enterprise Server serves REST at /api/v3 and GraphQL at /api/graphql)."""
    given = _env(env, "GITHUB_GRAPHQL_URL")
    if given:
        return given.rstrip("/")
    if api.endswith("/api/v3"):
        return api[:-len("/api/v3")] + "/api/graphql"
    return api + "/graphql"


def _github_viewer_login(env, api, token):
    """(F5) The login of the token's user from GraphQL's viewer, or None. An installation token (an app's, or the
    job's own) answers its bot, "<app>[bot]", which GET /user refuses to name."""
    try:
        url = _github_graphql_url(env, api)
        require_secure(url, "GitHub GraphQL address")
        status, answer = _api_call("POST", url, token, body={"query": GITHUB_VIEWER_QUERY})
    except (CliExit, CommentFailed):
        return None
    data = answer.get("data") if status == 200 and isinstance(answer, dict) else None
    viewer = data.get("viewer") if isinstance(data, dict) else None
    login = viewer.get("login") if isinstance(viewer, dict) else None
    return login if isinstance(login, str) and login else None


def _github_refusal(env, status, body, headers, target, doing):
    """(F4) What GitHub's refusal to list, add or update the comment means, in its own words where it gave some."""
    message = body.get("message") if isinstance(body, dict) else None
    message = _cell(message, GITHUB_MESSAGE_CHARS).strip().rstrip(".") if isinstance(message, str) else ""
    said = "GitHub answered %d" % status
    if status == 429 or (status == 403 and (headers.get("retry-after") is not None
                                            or headers.get("x-ratelimit-remaining") == "0"
                                            or "rate limit" in message.lower())):
        return said + ": this token hit a rate limit. The next run tries again."
    if status == 403 and (not message or "resource not accessible" in message.lower()):
        reason = said + (": %s." % message if message else ".")
        if github_fork_pull_request(env):
            return reason + " A pull request from a fork gets a read-only token, so this job cannot comment on it."
        return reason + " Check that the job has 'pull-requests: write'."
    if status == 404 and doing != "update":
        return said + ": it found no pull request #%d in %s that this token can read." % (target["number"], target["repository"])
    if status == 422:
        errors = body.get("errors") if isinstance(body, dict) else None
        first = errors[0].get("message") if isinstance(errors, list) and errors and isinstance(errors[0], dict) else None
        detail = _cell(first, GITHUB_MESSAGE_CHARS).strip().rstrip(".") if isinstance(first, str) and first.strip() else message
        return said + ": it refused the text of the comment" + (" (%s)." % detail if detail else ".")
    return said + (": %s." % message if message else ".")


def upsert_github_comment(env, target, marker, markdown, planned=None):
    """Update the pull request's plan comment, or add one. It looks only at comments the token's own user wrote
    (GET /user, else GraphQL's viewer, else github-actions[bot]), so it edits only its own comment. (F2) When that
    comment shows a commit that is the pull request's head now, and this run planned another, it is left as it is."""
    token = _env(env, "GITHUB_TOKEN")
    if not token:
        raise CommentFailed("GITHUB_TOKEN is not set. Pass it to the step with env, and give the job 'pull-requests: write'.")
    api = (_env(env, "GITHUB_API_URL") or GITHUB_API_DEFAULT).rstrip("/")
    require_secure(api, "GitHub API address")
    extra = {"X-GitHub-Api-Version": "2022-11-28"}
    accept = "application/vnd.github+json"
    repo = urllib.parse.quote(target["repository"], safe="/")
    status, who = _api_call("GET", api + "/user", token, accept=accept, extra_headers=extra)
    login = who.get("login") if status == 200 and isinstance(who, dict) else None
    login = login or _github_viewer_login(env, api, token) or "github-actions[bot]"
    found = shown = None
    for page in range(1, 11):
        status, items, headers = _api_reply(
            "GET", "%s/repos/%s/issues/%d/comments?per_page=100&page=%d" % (api, repo, target["number"], page),
            token, accept=accept, extra_headers=extra)
        if status != 200:
            raise CommentFailed(_github_refusal(env, status, items, headers, target, "list"))
        if not isinstance(items, list):
            raise CommentFailed("GitHub sent a list of comments that could not be read.")
        for item in items:
            user = item.get("user") if isinstance(item, dict) and isinstance(item.get("user"), dict) else {}
            if user.get("login") == login and str(item.get("body") or "").startswith(marker):
                found = item.get("id")
                shown = _shown_commit(item.get("body"))
                break
        if found is not None or len(items) < 100:
            break
    if (found is not None and planned and shown and shown != planned
            and _github_pr_head(api, repo, target["number"], token, accept, extra) == shown):
        raise CommentKept(shown, planned)
    if found is not None:
        doing = "update"
        status, answer, headers = _api_reply(
            "PATCH", "%s/repos/%s/issues/comments/%s" % (api, repo, urllib.parse.quote(str(found), safe="")),
            token, body={"body": markdown}, accept=accept, extra_headers=extra)
        ok = status == 200
    else:
        doing = "add"
        status, answer, headers = _api_reply("POST", "%s/repos/%s/issues/%d/comments" % (api, repo, target["number"]),
                                             token, body={"body": markdown}, accept=accept, extra_headers=extra)
        ok = status == 201
    if not ok:
        raise CommentFailed(_github_refusal(env, status, answer, headers, target, doing))
    return "updated" if found is not None else "added"


def upsert_ado_comment(env, target, marker, markdown, has_changes, prop_name=PLAN_MARKER_PROPERTY, held=None):
    """Update the pull request's plan thread, or open one. The thread is found by its own property. When the
    comment was updated but its thread's status could not be changed, (wanted status, answer) goes on `held`:
    the comment itself is on the pull request, so that is not a failure to post."""
    token = _env(env, "SYSTEM_ACCESSTOKEN")
    if not token:
        raise CommentFailed("SYSTEM_ACCESSTOKEN is not set. Map it into the step: env: SYSTEM_ACCESSTOKEN: $(System.AccessToken).")
    threads = "%s/%s/_apis/git/repositories/%s/pullRequests/%d/threads" % (
        target["base"], urllib.parse.quote(target["project"], safe=""), urllib.parse.quote(target["repository"], safe=""), target["number"])
    status, listed = _api_call("GET", threads + "?api-version=7.1", token)
    if status != 200 or not isinstance(listed, dict):
        raise CommentFailed("Azure DevOps answered %d when the threads were listed." % status)
    found = None
    for thread in listed.get("value") or []:
        if not isinstance(thread, dict) or thread.get("isDeleted"):
            continue
        prop = (thread.get("properties") or {}).get(prop_name)
        if isinstance(prop, dict) and prop.get("$value") == marker:
            found = thread
            break
    first = None
    if found is not None:
        comments = [c for c in (found.get("comments") or []) if isinstance(c, dict) and c.get("id") is not None]
        first = comments[0] if comments else None
    if found is not None and first is not None:
        status, _ = _api_call("PATCH", "%s/%s/comments/%s?api-version=7.1" % (
            threads, urllib.parse.quote(str(found.get("id")), safe=""), urllib.parse.quote(str(first.get("id")), safe="")),
            token, body={"content": markdown})
        ok = status == 200
        # The thread's status follows the plan as it does when the thread is opened: active while there are
        # changes, closed when there are none. A status a person chose (fixed, won't fix, by design) is kept.
        current = str(found.get("status") or "")
        wanted = "active" if (has_changes and current == "closed") else (
            "closed" if (not has_changes and current in ("active", "pending")) else None)
        if ok and wanted:
            try:
                answer, _ = _api_call("PATCH", "%s/%s?api-version=7.1" % (
                    threads, urllib.parse.quote(str(found.get("id")), safe="")), token, body={"status": wanted})
            except CommentFailed:
                answer = None
            if answer != 200 and held is not None:
                held.append((wanted, answer))
    else:
        status, _ = _api_call("POST", threads + "?api-version=7.1", token, body={
            "comments": [{"parentCommentId": 0, "content": markdown, "commentType": 1}],
            "status": "active" if has_changes else "closed",
            "properties": {prop_name: {"$type": "System.String", "$value": marker}},
        })
        ok = status in (200, 201)
    if not ok:
        raise CommentFailed("Azure DevOps answered %d. Check that the build service may contribute to pull requests." % status)
    return "updated" if found is not None and first is not None else "added"


def _no_comment_target_words(env, what):
    """Why an Azure Pipelines pull request build gets no comment, or None when the job is not one. Such a build
    is a pull request build, so "not a pull request build" would be false there."""
    if _github_comment_target(env) or not _ado_pr_number(env):
        return None
    provider = _env(env, "BUILD_REPOSITORY_PROVIDER").lower()
    if provider != "tfsgit":
        way = "Write it to a file with --comment-file" if what == "plan" else None
        if provider.startswith("github"):
            way = (way + ", or run this step in GitHub Actions") if way else "Run this step in GitHub Actions to post it"
        return ("The %s comment was not posted: this Azure Pipelines build is for a pull request of a repository "
                "outside Azure Repos, and SpokeOps comments from Azure Pipelines only on Azure Repos pull requests.%s"
                % (what, (" " + way + ".") if way else ""))
    if not _ado_comment_target(env):
        return ("The %s comment was not posted: this pull request build does not name the Azure DevOps organization, "
                "project and repository it builds, so SpokeOps cannot find the pull request." % what)
    return None


def _wrong_host_words(env, mode, what):
    """Why --comment github or --comment azure-devops posted nothing because the job runs on another host, or
    None: each posts only from its own host's pull request build."""
    on_github = _env(env, "GITHUB_ACTIONS").lower() == "true"
    on_ado = _env(env, "TF_BUILD").lower() == "true"
    if mode == "github" and not on_github:
        way = ""
        if on_ado:
            # --comment auto posts from Azure Pipelines only on an Azure Repos pull request.
            provider = _env(env, "BUILD_REPOSITORY_PROVIDER").lower()
            if provider == "tfsgit":
                way = " Use --comment auto to post from an Azure Pipelines pull request build."
            elif provider.startswith("github"):
                way = " Run this step in GitHub Actions to post it."
            elif what == "plan":
                way = " Write it to a file with --comment-file."
        return ("The %s comment was not posted: --comment github posts only from GitHub Actions, and this job does "
                "not run there.%s" % (what, way))
    if mode == "azure-devops" and not on_ado:
        return ("The %s comment was not posted: --comment azure-devops posts only from Azure Pipelines, and this job "
                "does not run there.%s" % (what, " Use --comment auto to post from a GitHub Actions pull request build." if on_github else ""))
    return None


def post_pr_comment(ctx, mode, marker, markdown, has_changes, what="plan", prop_name=PLAN_MARKER_PROPERTY, planned=None):
    """--comment auto|github|azure-devops. Posting is a convenience: it never changes the exit code. Returns
    "added" or "updated", or None when nothing was posted."""
    env = ctx.env
    try:
        github, ado = _github_comment_target(env), _ado_comment_target(env)
        if mode == "github":
            target, host = github, "github"
        elif mode == "azure-devops":
            target, host = ado, "azure-devops"
        else:
            target, host = (github, "github") if github else ((ado, "azure-devops") if ado else (None, None))
        if target is None:
            why = _no_comment_target_words(env, what)
            why = why or _wrong_host_words(env, mode, what)
            if why:
                ctx.warn(why)
            elif mode != "auto":
                ctx.warn("The %s comment was not posted: this job is not a pull request build on that host." % what)
            else:
                ctx.say("This is not a pull request build, so no %s comment was posted." % what)
            return None
        held = []
        if host == "github":
            did = upsert_github_comment(env, target, marker, markdown, planned=planned)
        else:
            did = upsert_ado_comment(env, target, marker, markdown, has_changes, prop_name, held=held)
        if held:
            wanted, answer = held[0]
            ctx.warn("The %s comment was %s, but its thread could not be %s (%s). %s it on the pull request." % (
                what, did, "marked closed" if wanted == "closed" else "reopened",
                "Azure DevOps answered %d" % answer if answer is not None else "Azure DevOps could not be reached",
                "Resolve" if wanted == "closed" else "Reactivate"))
        else:
            ctx.say("The %s comment was %s." % (what, did))
        return did
    except CommentKept as kept:
        ctx.say("The %s comment was left as it is: it already shows commit %s, the latest on the pull request, "
                "and this run planned commit %s." % (what, kept.shown[:7], kept.planned[:7]))
    except CommentFailed as exc:
        ctx.warn("The %s comment was not posted. %s" % (what, exc))
    except CliExit as stop:
        ctx.warn("The %s comment was not posted. %s" % (what, (stop.error or {}).get("message") or "The address was refused."))
    return None


#: (pcb GH/WR, P4.1, GH minor 14) Where the SpokeOps GitHub app posts the check, it keeps the pull request comment too, so
#: the CLI adds none of its own (two posters at once could make two comments).
SERVER_COMMENTS_WORDS = "The SpokeOps GitHub app keeps this %s's comment on the pull request."


def _server_keeps_github_comment(ctx):
    """True when this command's commitStatus notice said postsCheck and the comment would go to a GitHub pull request.
    On Azure DevOps the CLI keeps commenting."""
    return bool(getattr(ctx, "posts_check", False)) and _github_comment_target(ctx.env) is not None


def post_plan_comment(ctx, mode, marker, markdown, has_changes, planned=None):
    return post_pr_comment(ctx, mode, marker, markdown, has_changes, planned=planned)


def write_plan_summary(ctx, markdown, plan_id, doc):
    """--summary auto: the plan on the job's summary page. GitHub appends to $GITHUB_STEP_SUMMARY;
    Azure DevOps uploads a file as a summary."""
    env = ctx.env
    try:
        if _env(env, "GITHUB_STEP_SUMMARY"):
            with open(_env(env, "GITHUB_STEP_SUMMARY"), "a", encoding="utf-8") as fh:
                fh.write(markdown + "\n")
        elif _env(env, "TF_BUILD").lower() == "true":
            folder = _env(env, "AGENT_TEMPDIRECTORY") or _env(env, "BUILD_ARTIFACTSTAGINGDIRECTORY") or os.getcwd()
            path = os.path.join(folder, "spokeops-plan-%s.md" % re.sub(r"[^A-Za-z0-9]", "", str(plan_id))[:12])
            _write_text(path, markdown + "\n")
            doc.setdefault("_stdout_lines", []).append("##vso[task.uploadsummary]%s" % _ado_escape(path))
    except OSError:
        ctx.warn("The plan summary could not be written.")


def deliver_plan(ctx, a, plan, plan_id, doc, planned=None):
    """The plan's comment for the pull request, its summary page and its file. A failed plan has a comment too (it
    says why); a plan a newer one of the same file replaced has none, so nothing older overwrites the newer."""
    if plan.get("newerPlanId"):
        ctx.say("A newer plan of this file replaced this one, so its comment was left to the newer plan.")
        return
    comment = plan.get("comment") if isinstance(plan.get("comment"), dict) else {}
    markdown = comment.get("markdown")
    if not markdown or not isinstance(markdown, str):
        return
    marker = comment.get("marker") or markdown.splitlines()[0]
    if planned:
        # (F2) The commit this plan is for, in words for people and as a last-line stamp the next run reads back.
        markdown = "%s\n\n%s\n\n%s\n" % (markdown.rstrip("\n"), PLANNED_COMMIT_WORDS % planned[:7], COMMIT_STAMP % planned)
    if a.comment_file:
        try:
            _write_text(a.comment_file, markdown + "\n")
        except OSError:
            ctx.warn("The plan comment file could not be written.")
    if a.comment in ("auto", "github") and _server_keeps_github_comment(ctx):
        ctx.say(SERVER_COMMENTS_WORDS % "plan")
    elif a.comment != "none":
        post_plan_comment(ctx, a.comment, marker, markdown, doc.get("changes", 0) > 0, planned=planned)
    if a.summary != "none":
        write_plan_summary(ctx, markdown, plan_id, doc)


def cmd_plan(ctx, a):
    if a.what == "get":
        if not a.id:
            raise usage_error("USAGE", "plan get needs the plan id.")
        reply = ctx.api.call("getStackPlan", {"workspace_id": ctx.workspace(), "plan_id": a.id}, budget=READ_BUDGET_S)
        plan = reply.body if isinstance(reply.body, dict) else {}
        return EXIT_OK, plan_doc(plan, plan.get("id") or a.id, EXIT_OK)
    if a.id:
        raise usage_error("USAGE", "Give plan get before the plan id.")
    if a.no_wait and a.detailed_exitcode:
        raise usage_error("USAGE", "--detailed-exitcode needs the finished plan, so it cannot go with --no-wait.")
    if a.comment_file and _many_files(a):
        raise usage_error("USAGE", "--comment-file takes the comment of one plan, so it goes with one file.")
    if a.comment_file:
        _check_out_path(a.comment_file, "--comment-file")
    if not _many_files(a):
        return _plan_one(ctx, a, _one_file(a.file))
    return run_each_file(ctx, a, "plan", _plan_one)


def _plan_one(ctx, a, path):
    """One file's plan: sent, waited for unless --no-wait, its exit code read, and its comment delivered."""
    ws = ctx.workspace()
    body = _stack_file_body(ctx, a, path)
    if a.commit or a.commit_sha or a.commit_repo:
        body["commit"] = detect_commit(ctx.env, sha=a.commit_sha, repo=a.commit_repo, provider=a.commit_provider)
    params = {"workspace_id": ws}
    ctx.posts_check, ctx.check_words = False, POSTS_CHECK_WORDS
    reply = ctx.api.call("planStackFile", params, body=body, key=ctx.key_for("planStackFile", params, body))
    accepted = reply.body if isinstance(reply.body, dict) else {}
    report_notices(ctx, accepted)
    plan_id = accepted.get("planId") or accepted.get("id")
    if not plan_id:
        raise CliExit(EXIT_CLI_ERROR, error_body("CONTRACT_BAD_JSON", "The service did not name the plan."))
    timed_out = False
    plan = accepted
    if not a.no_wait:
        try:
            plan, timed_out = ctx.wait_plan(plan_id, first=accepted)
        except ApiError as err:
            code = exit_for_api_error(err)
            return code, {"exitCode": code, "error": err.envelope, "planId": plan_id}
    code = plan_exit_code(ctx.cfg, plan, timed_out, a.detailed_exitcode)
    doc = plan_doc(plan, plan_id, code)
    doc["_stack"] = (plan.get("baseName") or accepted.get("baseName"), plan.get("spokeId") or accepted.get("spokeId"))
    if timed_out:
        doc["timedOut"] = True
    if plan.get("status") in PLAN_DONE:
        deliver_plan(ctx, a, plan, plan_id, doc, planned=_planned_commit(ctx.env, body.get("commit")))
    return code, doc


# ---------------------------------------------------------------------------
# (pcb WR, P1.4f) More than one file: repeat -f, give a pattern, or plan only what this change touched
# ---------------------------------------------------------------------------
#: How bad each plan exit is, for the exit of a run over many files: 42 > 41 > 40 > 0. Any other code (an error, a
#: failed or timed-out plan, an apply's refusal) is worse than all four; the first such file's code is the exit.
PLAN_EXIT_RANK = {EXIT_OK: 0, EXIT_PLAN_HAS_CHANGES: 1, EXIT_PLAN_NEEDS_A_PERSON: 2, EXIT_PLAN_WOULD_BE_REFUSED: 3}
#: At most this many files in one command, so one change can't queue more plans than a workspace allows in an hour.
MAX_FILES = 50
_GLOB_CHARS = re.compile(r"[*?\[]")
_BASE_NAME_LINE = re.compile(r"""^\s*["']?baseName["']?\s*:\s*["']?([a-z][a-z0-9-]{1,30}[a-z0-9])["']?\s*(?:[,#}].*)?$""", re.M)
_SPOKE_LINE = re.compile(r"""^\s*["']?spoke["']?\s*:\s*["']?([A-Za-z0-9][A-Za-z0-9._-]{0,127})["']?\s*(?:[,#}].*)?$""", re.M)
_GIT_REF = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._/^~-]{0,199}$")


def _one_file(files):
    """The single -f of a command that takes one file."""
    given = [f for f in (files if isinstance(files, list) else [files]) if f is not None and str(f).strip()]
    if not given:
        raise usage_error("USAGE", "Give the file with -f FILE.")
    return given[0]


def _many_files(a):
    """True when the command runs over many files: -f given twice, a pattern, or --changed-only. A single -f with a
    plain path keeps the one-document answer."""
    given = [f for f in (a.file or []) if f is not None and str(f).strip()] if isinstance(a.file, list) else [a.file]
    return (len(given) > 1 or any(_GLOB_CHARS.search(str(f or "")) for f in given)
            or bool(getattr(a, "changed_only", False)) or bool(getattr(a, "changed_since", None)))


def stack_files_of(ctx, a):
    """The files a many-file command runs over, in the order given, each once: a pattern is expanded (** reaches into
    folders), and with --changed-only only the files this change touched stay. A pattern that matches no file in the
    checkout is refused (exit 2) in every mode, so a typo never plans nothing and reads green: only git saying no file
    changed ends a run with no file at 0."""
    given = [str(f).strip() for f in (a.file or []) if f is not None and str(f).strip()]
    if not given:
        raise usage_error("USAGE", "Give the files with -f FILE, -f again for each more, or a pattern like 'infra/*.stack.yaml'.")
    files, seen = [], set()
    for item in given:
        found = sorted(p for p in glob.glob(item, recursive=True) if os.path.isfile(p)) if _GLOB_CHARS.search(item) else [item]
        if not found:
            raise usage_error("NO_STACK_FILE_MATCHES", "No file matches %s. Check the pattern against the repository. "
                                                       "Nothing was sent." % item)
        for path in found:
            real = os.path.realpath(path)
            if real not in seen:
                seen.add(real)
                files.append(path)
    if getattr(a, "changed_only", False) or getattr(a, "changed_since", None):
        changed = changed_paths(ctx, getattr(a, "changed_since", None))
        if changed is None:
            ctx.warn("SpokeOps could not tell which files this change touched, so every file given is used. Fetch the "
                     "base branch in the checkout (fetch-depth: 0) to plan only the changed ones.")
        else:
            files = [f for f in files if os.path.realpath(f) in changed]
    if len(files) > MAX_FILES:
        raise usage_error("TOO_MANY_FILES", "%d files were given. One command takes at most %d." % (len(files), MAX_FILES))
    return files


def diff_base(env, since=None):
    """The git range this change spans: --changed-since's ref, a pull request's target branch, a GitHub push's
    before commit, else the commit's first parent (the merge on main). None when the ref is not a plain ref."""
    if since:
        ref = str(since).strip()
        return (ref + "...HEAD") if _GIT_REF.match(ref) else None
    if _env(env, "GITHUB_ACTIONS").lower() == "true":
        base = _env(env, "GITHUB_BASE_REF")
        if base:
            return ("origin/%s...HEAD" % base) if _GIT_REF.match(base) else None
        before = str(_github_event(env).get("before") or "")
        if COMMIT_SHA_RE.match(before) and before.strip("0"):
            return before + "..HEAD"
    if _env(env, "TF_BUILD").lower() == "true":
        target = _env(env, "SYSTEM_PULLREQUEST_TARGETBRANCH")
        if target.startswith("refs/heads/"):
            target = target[len("refs/heads/"):]
        if target:
            return ("origin/%s...HEAD" % target) if _GIT_REF.match(target) else None
    return "HEAD^1..HEAD"


def changed_paths(ctx, since=None):
    """The real paths of the files this change added or changed (git diff of diff_base), or None when git cannot tell
    (no git, a shallow checkout without the base, an odd ref)."""
    span = diff_base(ctx.env, since)
    if not span:
        return None
    try:
        rc, top, _err = _run_command(["git", "rev-parse", "--show-toplevel"], timeout=30)
        if rc != 0 or not top.strip():
            return None
        rc, out, _err = _run_command(["git", "diff", "--name-only", "--diff-filter=ACMRT", "--no-renames", span, "--"],
                                     timeout=60)
    except (OSError, subprocess.SubprocessError, ValueError):
        return None
    if rc != 0:
        return None
    root = top.strip()
    return {os.path.realpath(os.path.join(root, line.strip())) for line in out.splitlines() if line.strip()}


def _stack_of_file(path):
    """(base name, spoke) a file names, read as text: the CLI parses no YAML, so this is a light read of the
    metadata.baseName and spec.spoke lines. None when either is not found."""
    try:
        with open(path, "rb") as fh:
            text = fh.read(STACK_FILE_MAX_BYTES + 1).decode("utf-8", "replace")
    except OSError:
        return None
    name, spoke = _child_value(text, "metadata", _BASE_NAME_LINE), _child_value(text, "spec", _SPOKE_LINE)
    return (name, spoke.lower()) if name and spoke else None


def _child_value(text, parent, pattern):
    """The value of `pattern`'s key directly under the top-level `parent:` block, at that block's own indentation, so
    a member's nested `spoke:` is never read as the stack's. None when the block or the key is not there (a file
    written another way is left to the server's check)."""
    inside, indent = False, None
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        column = len(line) - len(line.lstrip(" "))
        if column == 0:
            if inside:
                return None
            inside = re.match(r"""^["']?%s["']?\s*:\s*(?:#.*)?$""" % re.escape(parent), line) is not None
            continue
        if not inside:
            continue
        if indent is None:
            indent = column
        if column == indent:
            found = pattern.match(line)
            if found:
                return found.group(1)
    return None


def refuse_same_stack(a, files):
    """Two files of one command that name the same stack on the same spoke would apply over each other: refused,
    and nothing is sent. --base-name names one stack, so it goes with one file."""
    if getattr(a, "base_name", None):
        raise usage_error("USAGE", "--base-name names one stack, so it goes with one file.")
    named = {}
    for path in files:
        stack = _stack_of_file(path)
        if stack is None:
            continue
        if stack in named:
            raise usage_error("STACK_FILES_SAME_STACK", "%s and %s both name stack %s on spoke %s. Keep one file per "
                                                        "stack. Nothing was sent." % (named[stack], path, stack[0], stack[1]))
        named[stack] = path


def worst_exit(codes):
    """The exit of a run over many files: 42 > 41 > 40 > 0, and any other code over all four (the first such)."""
    worst = EXIT_OK
    for code in codes:
        if PLAN_EXIT_RANK.get(code, 4) > PLAN_EXIT_RANK.get(worst, 4):
            worst = code
    return worst


def _json_line(doc):
    """One document as the JSON line _emit writes, its private keys left out and its log markers escaped."""
    clean = {k: v for k, v in doc.items() if not str(k).startswith("_")}
    line = json.dumps(clean, separators=(",", ":"), sort_keys=False)
    return _JSON_LOG_MARKERS.sub(lambda m: "#\\u0023", line)


def run_each_file(ctx, a, verb, one):
    """(pcb WR, P1.4f) `plan` or `apply` over many files, one after another. stdout holds one JSON line per file, then
    one summary line (files, each file's exit code, and the exit of the whole run, the worst of them). A file whose
    plan names the same stack and spoke as an earlier one's is refused (4)."""
    files = stack_files_of(ctx, a)
    if not files:
        # Only --changed-only or --changed-since leaves no file: every pattern matched one, and git said none changed.
        ctx.say("No stack file was changed, so nothing was %s." % ("planned" if verb == "plan" else "applied"))
        return EXIT_OK, {"exitCode": EXIT_OK, "files": [], "changes": 0}
    refuse_same_stack(a, files)
    lines, rows, pre, plans, stacks = [], [], [], [], {}
    for path in files:
        ctx.say("%s %s." % ("Planning" if verb == "plan" else "Applying", _repo_relative(ctx.env, path)))
        ctx.key_scope = _repo_relative(ctx.env, path)
        try:
            code, doc = one(ctx, a, path)
        except ApiError as err:
            code = exit_for_api_error(err)
            say_api_refusal(ctx, err)
            doc = {"exitCode": code, "error": err.envelope}
        except CliExit as stop:
            code, doc = stop.code, dict(stop.doc or {"exitCode": stop.code})
        doc = dict(doc)
        rel = _repo_relative(ctx.env, path)
        stack = doc.pop("_stack", None)
        if verb == "plan" and isinstance(stack, tuple) and all(stack):
            if stack in stacks:
                code = EXIT_REFUSED
                doc["exitCode"] = code
                doc["error"] = error_body("STACK_FILES_SAME_STACK", "%s plans stack %s on the spoke %s plans too. "
                                          "Keep one file per stack." % (rel, stack[0], stacks[stack]))
                ctx.warn(doc["error"]["message"])
            else:
                stacks[stack] = rel
        doc["file"] = rel
        pre.extend(doc.pop("_stdout_lines", None) or [])
        if isinstance(doc.get("_plan_json"), dict):
            plans.append(dict(doc["_plan_json"], file=rel))
        lines.append(_json_line(doc))
        row = {"file": rel, "exitCode": code}
        for key in ("planId", "deploymentId", "proposalId", "cascadeId", "applyNeeds", "changes"):
            if doc.get(key) not in (None, ""):
                row[key] = doc[key]
        if isinstance(doc.get("error"), dict):
            row["code"] = doc["error"].get("code")
        rows.append(row)
    ctx.key_scope = None
    code = worst_exit([r["exitCode"] for r in rows])
    summary = {"exitCode": code, "files": rows,
               "changes": sum(r["changes"] for r in rows if isinstance(r.get("changes"), int))}
    summary["_stdout_lines"] = pre + lines
    if verb == "plan":
        summary["_plan_json"] = {"files": plans}
    return code, summary


CHANGE_ROW_KINDS = ("add", "change", "remove")


def _left_alone_names(answer):
    """The instance names of the answer's `changes` rows of kind leftAlone: the members the file does not
    list, which SpokeOps neither changed nor removed. `changes` is a list of StackChangeV1 rows on a stack
    apply and on a preview `up`; an older server's answer may not carry it, which reads as none."""
    changes = answer.get("changes") if isinstance(answer, dict) else None
    if not isinstance(changes, list):
        return []
    names = []
    for row in changes:
        if isinstance(row, dict) and row.get("kind") == "leftAlone":
            name = str(row.get("instanceName") or row.get("role") or "").strip()
            if name and name not in names:
                names.append(name)
    return names


def _drift_names(changes, field):
    """Each key a change row lists under `field`, as role.key, in order and once."""
    names = []
    for row in changes if isinstance(changes, list) else []:
        if not isinstance(row, dict):
            continue
        who = str(row.get("role") or row.get("instanceName") or "").strip()
        for key in row.get(field) or []:
            name = "%s.%s" % (who, key) if who else str(key)
            if str(key or "").strip() and name not in names:
                names.append(name)
    return names


def _stack_apply_extra(ctx, answer):
    changes = answer.get("changes")
    items = [_plan_item_view(i) for i in changes] if isinstance(changes, list) else []
    # Unchanged members come back in the list too; only add, change and remove rows are changes.
    if isinstance(changes, list):
        count = sum(1 for i in changes if isinstance(i, dict) and i.get("kind") in CHANGE_ROW_KINDS)
    else:
        count = changes if isinstance(changes, int) and not isinstance(changes, bool) else None
    left = _left_alone_names(answer)
    extra = {}
    if count is not None:
        extra["changes"] = count
        if count == 0:
            ctx.say("No changes." if left else "No changes: the stack already matches the file.")
    if items:
        extra["changeItems"] = items
    if left:
        ctx.say("Not in this file, left as %s: %s." % ("it is" if len(left) == 1 else "they are", and_join(left)))
    # (pip P2f) The two drift lines the plan comment says: keys the file sets back, and keys changed in SpokeOps
    # that the file leaves out, which the apply keeps.
    outside, kept = _drift_names(changes, "changedOutsideFile"), _drift_names(changes, "keptOutsideFile")
    if outside:
        ctx.say("Changed outside this file: %s; this apply sets %s back." % (
            and_join(outside), "it" if len(outside) == 1 else "them"))
    if kept:
        them = "it" if len(kept) == 1 else "them"
        ctx.say("Changed in SpokeOps only: %s. This apply keeps %s. Add %s to the file to keep %s in Git." % (
            and_join(kept), them, them, them))
    if isinstance(answer.get("stackFile"), dict) and answer["stackFile"]:
        extra["stackFile"] = answer["stackFile"]
    return extra


#: `apply --plan auto`: SpokeOps binds the apply to the newest plan of this file's exact bytes, for its stack and spoke.
PLAN_AUTO = "auto"


def _is_busy_hold(outcome):
    """(pip P1d) Two applies met at once and nothing ran: the change reads held, instance_busy, retryable."""
    return _is_retryable_hold(outcome) and (outcome or {}).get("failureClass") == "instance_busy"


def cmd_apply(ctx, a):
    if not _many_files(a):
        return _apply_one(ctx, a, _one_file(a.file))
    if a.plan is not None and a.plan.strip().lower() != PLAN_AUTO:
        raise usage_error("USAGE", "--plan names one file's plan. With more than one file, give --plan auto, or leave it out.")
    return run_each_file(ctx, a, "apply", _apply_one)


def merged_pull_request(env):
    """(pcb WR, P1.6a) The pull request a GitHub push job's commit merged, for an apply no plan binds: GitHub's
    "pull requests of a commit" read with the job's GITHUB_TOKEN (pull-requests: read), the one whose merge commit is
    this commit. None anywhere else, or when GitHub does not say. A label only: SpokeOps names the pull request on the
    change and in the audit export. Never fails the command."""
    if (_env(env, "GITHUB_ACTIONS").lower() != "true" or _env(env, "GITHUB_EVENT_NAME") != "push"
            or not _env(env, "GITHUB_TOKEN")):
        return None
    repo, sha = _env(env, "GITHUB_REPOSITORY"), _env(env, "GITHUB_SHA").lower()
    if not _REPO_NAME.match(repo) or not COMMIT_SHA_RE.match(sha):
        return None
    api = (_env(env, "GITHUB_API_URL") or GITHUB_API_DEFAULT).rstrip("/")
    try:
        require_secure(api, "GitHub API address")
        status, pulls = _api_call("GET", "%s/repos/%s/commits/%s/pulls" % (api, repo, sha), _env(env, "GITHUB_TOKEN"),
                                  accept="application/vnd.github+json",
                                  extra_headers={"X-GitHub-Api-Version": "2022-11-28"})
    except (CliExit, CommentFailed):
        return None
    for pr in pulls if status == 200 and isinstance(pulls, list) else []:
        number = pr.get("number") if isinstance(pr, dict) else None
        if (isinstance(number, int) and number >= 1 and str(pr.get("merge_commit_sha") or "").lower() == sha
                and pr.get("merged_at")):
            return number
    return None


_REPO_NAME = re.compile(r"^[A-Za-z0-9-]+/[A-Za-z0-9._-]+$")


def _apply_one(ctx, a, path):
    ws = ctx.workspace()
    body = _stack_file_body(ctx, a, path)
    body["reviewPlan"] = bool(a.review_plan)
    body["ifProposalRequired"] = "propose" if ctx.cfg.propose_if_required else "fail"
    if a.plan is not None and a.plan.strip().lower() == PLAN_AUTO:
        body["requirePlan"] = True
    else:
        _put(body, "planId", a.plan)
    _put(body, "proposalTitle", a.proposal_title)
    _put(body, "commit", commit_for(ctx, a))
    _put(body, "approvalWindowSeconds", window_for(a))
    if (not body.get("requirePlan") and not body.get("planId")
            and PIPELINE_PULL_REQUEST_HEADER not in ctx.api.extra_headers and not getattr(ctx, "merged_pr_asked", False)):
        # (pcb WR, P1.6a) An apply no plan binds, on a push to the branch: name the pull request it merged. GitHub is
        # asked once per command: an apply over many files reads the same commit.
        ctx.merged_pr_asked = True
        number = merged_pull_request(ctx.env)
        if number:
            ctx.api.extra_headers[PIPELINE_PULL_REQUEST_HEADER] = str(number)
            if isinstance(body.get("commit"), dict) and body["commit"].get("provider") == "github":
                body["commit"]["pullRequest"] = number
    params = {"workspace_id": ws}
    base_key = ctx.key_for("applyStackFile", params, body)
    resubmits = 0
    while True:
        key = base_key if resubmits == 0 else _derived_key(base_key, resubmits)
        # A member with a run going answers INSTANCE_BUSY before anything is stored: wait for that run, up to this
        # command's own --timeout, then send the file again.
        code, doc = submit(ctx, "applyStackFile", params, body, key=key, describe=_stack_apply_extra,
                           busy_budget=max(0.0, ctx.cfg.deadline() - _monotonic()))
        outcome = doc.get("outcome") if isinstance(doc.get("outcome"), dict) else {}
        if resubmits >= MIGRATE_HELD_RESUBMITS or not _is_busy_hold(outcome):
            break
        if _monotonic() + HELD_RESUBMIT_DELAY_S >= ctx.cfg.deadline():
            break
        resubmits += 1
        # (pcb WR carry 2) A fire that started part of the file before it met the busy resource is held the same way
        # (PROPOSAL_PARTLY_STARTED_INSTANCE_BUSY); it is sent again too, but "nothing ran" would be untrue.
        ctx.say("%s Sending it again in %ds under key %s." % (
            PARTLY_STARTED_WORDS if outcome.get("code") == PROPOSAL_PARTLY_STARTED_INSTANCE_BUSY else
            "Nothing ran: another run was using a resource in this file.",
            HELD_RESUBMIT_DELAY_S, _derived_key(base_key, resubmits)))
        _sleep(HELD_RESUBMIT_DELAY_S)
    if resubmits:
        doc["resubmits"] = resubmits
    if code == EXIT_AWAITING_APPROVAL:
        say_waiting_for_approve_and_apply(ctx, doc)
    return code, doc


def say_waiting_for_approve_and_apply(ctx, doc):
    """(pcb WR, SU P1.3d) An apply that ends waiting for a person (exit 20) says where, with the link, as a warning, so
    the merge job's red reads as a wait: "Waiting for Approve & Apply in Production: <link>". The environments are the
    ones the outcome's approvers name; the link is the outcome's own, else the portal link of the answer (https only).
    Not silenced by --quiet."""
    outcome = doc.get("outcome") if isinstance(doc.get("outcome"), dict) else {}
    nxt = outcome.get("nextAction") if isinstance(outcome.get("nextAction"), dict) else {}
    names = []
    for rule in nxt.get("approvers") or []:
        name = _cell((rule or {}).get("environment"), 64).strip() if isinstance(rule, dict) else ""
        if name and name not in names:
            names.append(name)
    where = ("%s and %s" % (", ".join(names[:-1]), names[-1]) if len(names) > 1 else names[0]) if names else "the portal"
    links = doc.get("links") if isinstance(doc.get("links"), dict) else {}
    link = next((str(u) for u in (nxt.get("url"), links.get("portal"))
                 if isinstance(u, str) and u.lower().startswith("https://")), None)
    ctx.warn("Waiting for Approve & Apply in %s%s" % (where, (": " + link) if link else "."))


def cmd_stack_export(ctx, a):
    """A deployed stack as a Stack file, or one standalone instance as an Instance file (--instance)."""
    ws = ctx.workspace()
    if a.instance and (a.spoke or a.base_name):
        raise usage_error("USAGE", "Give --instance for one instance, or --spoke with --base-name for a whole stack, not both.")
    if not a.instance and not (a.spoke and a.base_name):
        raise usage_error("USAGE", "Give --spoke with --base-name for a whole stack, or --instance for one instance.")
    if a.output:
        _check_out_path(a.output, "--output")
    query = ({"instanceId": a.instance} if a.instance
             else {"spoke": resolve_spoke_ref(ctx, ws, a.spoke), "baseName": a.base_name})
    reply = ctx.api.call("exportStackFile", {"workspace_id": ws}, query=query, budget=READ_BUDGET_S, text=True)
    text = reply.body if isinstance(reply.body, str) else ""
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    if a.output:
        try:
            _write_text(a.output, text)
        except OSError:
            raise CliExit(EXIT_CLI_ERROR, error_body("STACK_EXPORT_WRITE_FAILED", "The exported file could not be written."))
        return EXIT_OK, {"exitCode": EXIT_OK, "written": a.output, "sha256": digest, "bytes": len(text.encode("utf-8"))}
    return EXIT_OK, {"exitCode": EXIT_OK, "_raw_text": text, "sha256": digest}


def cmd_stack_schema(ctx, a):
    """(pip P2e) The file schema needs no sign-in: the call carries no token. --kind Instance prints the Instance
    file's schema."""
    reply = ctx.api.call("getStackFileSchema", {}, query={"kind": a.kind}, budget=READ_BUDGET_S, authed=False)
    return EXIT_OK, _read_doc(reply.body)


def stack_view_doc(body):
    """A deployed stack as SpokeOps reads it back. A member's inputs lose every name SpokeOps marks as secret
    (the names stay in sensitiveInputNames), so no secret is printed even if one came."""
    doc = _read_doc(body)
    if isinstance(doc.get("members"), list):
        members = []
        for member in doc["members"]:
            if isinstance(member, dict):
                member = dict(member)
                hidden = {str(name) for name in (member.get("sensitiveInputNames") or [])}
                if isinstance(member.get("inputs"), dict):
                    member["inputs"] = {k: v for k, v in member["inputs"].items() if k not in hidden}
            members.append(member)
        doc["members"] = members
    return doc


def _cell(value, width=48):
    text = "".join(ch if ch.isprintable() else " " for ch in str(value if value is not None else ""))
    return text[:width]


def stack_table(doc):
    """The members of a stack as a short table: one line each, names and states only."""
    rows = [("MEMBER", "BLUEPRINT", "VERSION", "STATUS", "INSTANCE")]
    for member in doc.get("members") or []:
        if isinstance(member, dict):
            # (T0048-4) The blueprint by the title the catalog shows; its id only from a server that sends no title.
            member = {**member, "blueprintId": member.get("blueprintTitle") or member.get("blueprintId")}
            rows.append(tuple(_cell(member.get(k)) for k in ("key", "blueprintId", "bundleVersion", "status", "instanceId")))
    widths = [max(len(row[i]) for row in rows) for i in range(5)]
    lines = ["Stack %s on spoke %s" % (_cell(doc.get("baseName")), _cell(doc.get("spokeId")))]
    lines += ["  ".join(cell.ljust(widths[i]) for i, cell in enumerate(row)).rstrip() for row in rows]
    if doc.get("sha256"):
        lines.append("sha256 %s" % _cell(doc["sha256"], 64))
    return "\n".join(lines) + "\n"


def cmd_stack_get(ctx, a):
    ws = ctx.workspace()
    if not BASE_NAME_RE.match(a.base_name):
        raise usage_error("BASE_NAME_INVALID", "The base name starts with a letter and holds 3 to 32 lowercase letters, digits or dashes.")
    reply = ctx.api.call("getStack", {"workspace_id": ws, "baseName": a.base_name},
                         query={"spokeId": resolve_spoke_ref(ctx, ws, a.spoke)}, budget=READ_BUDGET_S)
    doc = stack_view_doc(reply.body)
    doc["_stack_json"] = {k: v for k, v in doc.items() if k != "exitCode"}
    if a.format == "table":
        doc["_raw_text"] = stack_table(doc)
    return EXIT_OK, doc


# ---------------------------------------------------------------------------
# Preview environments, instance reads and removal requests
# ---------------------------------------------------------------------------
def preview_key_for(ctx, given):
    """The preview's key: --key, else pr-<number> of the pull request this job builds."""
    key = given
    if not key:
        pr = pull_request_context(ctx.env)
        if not pr:
            raise usage_error("PREVIEW_KEY_NOT_DETECTED",
                              "SpokeOps could not tell which pull request this is. Give the preview's key with --key, like pr-123.")
        key = "pr-%d" % pr["number"]
    if not PREVIEW_KEY_RE.match(key):
        raise usage_error("PREVIEW_KEY_INVALID",
                          "A preview key holds 1 to 16 lowercase letters, digits or dashes, and starts and ends with a letter or digit.")
    return key


def parse_ttl_hours(text):
    match = TTL_RE.match(str(text).strip().lower())
    if not match or int(match.group(1)) < 1:
        raise usage_error("USAGE", "--ttl takes a length in hours or days, like 48h or 2d.")
    return int(match.group(1)) * (24 if match.group(2) == "d" else 1)


def preview_source(ctx, a):
    """The preview's source: a curated set, or a file. A JSON file with no apiVersion is a custom set,
    which works without the stack file reader; any other file travels as a stack file."""
    if bool(a.set) == bool(a.stack_file):
        raise usage_error("PREVIEW_SOURCE_REQUIRED", "Give the stack to preview with --set (a curated Solution) "
                                                     "or --stack-file (a stack file)%s." % (", not both" if a.set else ""))
    if a.set:
        return {"setId": a.set}
    ref = read_stack_file(ctx.env, a.stack_file)
    try:
        data = json.loads(ref["content"])
    except ValueError:
        data = None
    if isinstance(data, dict) and "apiVersion" not in data:
        return {"customSet": data}
    return {"document": ref}


def _preview_accepted(answer):
    """A preview answer, shaped like an accepted request so the wait follows its newest cascade."""
    cascades = [c for c in (answer.get("cascadeIds") or []) if c]
    outcome = answer.get("outcome") if isinstance(answer.get("outcome"), dict) else {}
    accepted = {"outcome": outcome, "links": answer.get("links")}
    if answer.get("notices"):
        accepted["notices"] = answer["notices"]
    # (pcb GH/WR, P4.3a) A superseding up started nothing yet: the newest cascade is the one being replaced, so the
    # wait follows the preview itself (wait_superseded), never that cascade.
    if answer.get("status") in ("creating", "updating") and cascades and not answer.get("superseding"):
        accepted["cascadeId"] = cascades[-1]
    proposal = outcome.get("proposalId") or answer.get("proposalId")
    if proposal:
        accepted["proposalId"] = proposal
    return accepted


_SPOKE_ID_SHAPE = re.compile(r"^[0-9a-fA-F]{8}-?[0-9a-fA-F]{4}-?[0-9a-fA-F]{4}-?[0-9a-fA-F]{4}-?[0-9a-fA-F]{12}$")


def resolve_spoke_ref(ctx, ws, ref):
    """A spoke's inventory id from its name or id, for every command that takes --spoke. A name is matched
    without case against the spokes this sign-in can read. An id goes on as given, and so does anything when
    the list was refused, so the server's own answer stays the last word. Two spokes with one name, or a
    name that matches no spoke of a list that was read, are usage errors and nothing is sent: a name sent
    unresolved would reach SpokeOps as a change that names no spoke (fix round 3, small b). For the same
    reason a name is never sent when the list could not be read because SpokeOps was busy or unreachable:
    that is refused as retryable, and nothing is sent."""
    given = str(ref or "").strip()
    if not given:
        return ref
    if _SPOKE_ID_SHAPE.match(given):
        return given  # already an inventory id: nothing to look up
    try:
        reply = ctx.api.call("listSpokes", {"workspace_id": ws}, budget=READ_BUDGET_S)
    except ApiError as err:
        if err.exhausted or err.status == 0 or err.status >= 500 or err.envelope.get("retryable"):
            raise CliExit(EXIT_UNAVAILABLE, error_body(
                "SPOKE_LOOKUP_FAILED",
                "SpokeOps could not look up the spoke named %s because the service was busy or unreachable, so "
                "nothing was sent. Run the step again, or give the spoke's inventory id with --spoke "
                "(spokeops spokes list shows them)." % given,
                retryable=True, details={"spoke": given}))
        return given
    except CliExit:
        return given
    listed = reply.body.get("spokes") if isinstance(reply.body, dict) else None
    if not isinstance(listed, list):
        return given  # an answer this CLI cannot read: the server judges what was given
    rows = [r for r in listed if isinstance(r, dict)]
    if any(str(r.get("spokeInventoryId")) == given for r in rows):
        return given
    named = [r for r in rows if str(r.get("name") or "").lower() == given.lower() and r.get("spokeInventoryId")]
    if len(named) > 1:
        raise usage_error("SPOKE_NAME_AMBIGUOUS",
                          "More than one spoke is named %s. Give the spoke's inventory id with --spoke instead." % given)
    if not named:
        raise usage_error("SPOKE_NOT_FOUND", SPOKE_NOT_FOUND_WORDS % given)
    return str(named[0]["spokeInventoryId"])


#: What every command that takes --spoke says when the name matches no spoke.
SPOKE_NOT_FOUND_WORDS = ("No spoke you can read is named %s. Give the spoke's name or inventory id with --spoke "
                         "(spokeops spokes list shows them). Nothing was sent.")


def _preview_up_extra(_ctx, answer):
    """The preview as it came. When its `changes` hold members the file left alone, one line names them."""
    left = _left_alone_names(answer)
    if left:
        _ctx.say("Not in this file, left until the preview ends: %s." % and_join(left))
    return {"preview": answer}


def _with_submitted_changes(read_back, submitted):
    """The preview as read back after the wait, with the up answer's `changes` kept: a read's `changes` is
    always empty, so without this the leftAlone rows reached the JSON only without --wait (fix round 3,
    small c)."""
    changes = submitted.get("changes") if isinstance(submitted, dict) else None
    if not isinstance(changes, list):
        return read_back
    return {**read_back, "changes": changes}


def parse_preview_images(items):
    """(pcb GH/WR, P4.3b) --image role=ref, repeatable: the image each member role runs in this preview, by digest
    (registry/repository@sha256:...) or by tag. The file is left as it is; the server lays each image on its role."""
    images = {}
    for item in items or []:
        role, sep, ref = str(item).partition("=")
        role, ref = role.strip(), ref.strip()
        if not sep or not role or not ref:
            raise usage_error("USAGE", "--image takes role=image, like api=registry.example/orders@sha256:<digest>.")
        if not re.match(r"^[A-Za-z0-9][A-Za-z0-9_-]{0,63}$", role) or re.search(r"\s", ref) or len(ref) > 512:
            raise usage_error("USAGE", "--image %s: the role is a member's role from the file, and the image has no spaces." % role[:64])
        if role in images and images[role] != ref:
            raise usage_error("USAGE", "--image names role %s twice." % role)
        images[role] = ref
    return images


def preview_url_of(ctx, ws, preview):
    """(pcb GH/WR, P4.3d) The first address a live preview's members publish (app_url, else default_hostname, as the
    pull request comment reads them), or None. Read from each member's outputs, at most MAX_PREVIEW_URL_READS."""
    if not isinstance(preview, dict) or preview.get("status") != "live":
        return None
    for instance_id in (preview.get("memberInstanceIds") or [])[:MAX_PREVIEW_URL_READS]:
        try:
            reply = ctx.api.call("getInstanceOutputs", {"workspace_id": ws, "instance_id": instance_id}, budget=30)
        except (ApiError, CliExit):
            continue
        outputs = reply.body.get("outputs") if isinstance(reply.body, dict) else None
        for name in PREVIEW_URL_OUTPUTS:
            entry = (outputs or {}).get(name)
            value = entry.get("value") if isinstance(entry, dict) else entry
            if isinstance(entry, dict) and entry.get("sensitive"):
                continue
            url = _as_preview_url(name, value)
            if url:
                return url
    return None


#: The member outputs a preview's address is read from, in order (services/preview_comment.URL_OUTPUTS).
PREVIEW_URL_OUTPUTS = ("app_url", "default_hostname")
MAX_PREVIEW_URL_READS = 10


def _as_preview_url(name, value):
    if not isinstance(value, str) or not value.strip() or len(value) > 2048 or re.search(r"[\s<>\"']", value.strip()):
        return None
    text = value.strip()
    if "://" not in text:
        if name != "default_hostname" or not re.match(r"^[A-Za-z0-9.-]{1,253}$", text):
            return None
        text = "https://" + text.rstrip(".")
    parts = urllib.parse.urlsplit(text)
    if parts.scheme.lower() not in ("https", "http") or not parts.hostname or parts.username or parts.password:
        return None
    return text


def wait_superseded(ctx, ws, key, replaced):
    """(pcb GH/WR, P4.3a) After a superseding up: read the preview until the newer commit's deploy starts (a cascade
    other than the replaced ones) or the preview settles. Each read fires the kept source once the replaced apply has
    settled. Returns the last row and whether the time ran out."""
    started = _monotonic()
    row = {}
    while True:
        remaining = ctx.cfg.deadline() - _monotonic()
        if remaining <= 0:
            return row, True
        _sleep(max(0.0, min(ctx._poll_delay(started), remaining)))
        reply = ctx.api.call("getPreviewEnvironment", {"workspace_id": ws, "key": key}, budget=READ_BUDGET_S)
        row = reply.body if isinstance(reply.body, dict) and reply.body else row
        cascades = [c for c in (row.get("cascadeIds") or []) if c]
        if cascades and cascades[-1] not in replaced and row.get("status") in ("creating", "updating"):
            return row, False
        if row.get("status") not in ("creating", "updating"):
            return row, False


def cmd_preview_up(ctx, a):
    ws = ctx.workspace()
    key = preview_key_for(ctx, a.key)
    body = {"source": preview_source(ctx, a), "targetSpokeInventoryId": a.spoke,
            "ifProposalRequired": "propose" if ctx.cfg.propose_if_required else "fail"}
    if a.ttl is not None:
        body["ttlHours"] = parse_ttl_hours(a.ttl)
    if a.override:
        body["overrides"] = merge_overrides(None, a.override)
    if a.exclude_role:
        body["excludeRoles"] = list(a.exclude_role)
    if a.tag:
        body["tags"] = merge_tags(None, a.tag)
    images = parse_preview_images(getattr(a, "image", None))
    if images:
        if "setId" in body["source"]:
            raise usage_error("USAGE", "--image goes with --stack-file. A curated Solution's images are its own.")
        body["images"] = images
    pr = pull_request_context(ctx.env)
    # The pull request is a label only, and the server takes it whole or refuses the call:
    # send it when it names its repository, and keep only an https link.
    if pr and pr.get("repository"):
        if not str(pr.get("url") or "").lower().startswith("https://"):
            pr.pop("url", None)
        body["pullRequest"] = pr
    _put(body, "commit", commit_for(ctx, a))
    _put(body, "approvalWindowSeconds", window_for(a))
    # Every check above is local; only now look the spoke's name up, so a bad input is refused
    # before anything is sent.
    body["targetSpokeInventoryId"] = resolve_spoke_ref(ctx, ws, a.spoke)
    code, doc = submit(ctx, "upsertPreviewEnvironment", {"workspace_id": ws, "key": key}, body,
                       adapt=_preview_accepted, describe=_preview_up_extra)
    preview = doc.get("preview") if isinstance(doc.get("preview"), dict) else {}
    if preview.get("superseding"):
        # (pcb GH/WR, P4.3a) A newer commit replaced the deploy in flight: that is the point of the push, so exit 0.
        doc["superseding"] = True
        if not any(isinstance(n, dict) and n.get("key") == "previewSuperseding" for n in preview.get("notices") or []):
            ctx.say(SUPERSEDING_WORDS)
        if ctx.cfg.wait:
            code, doc = _follow_superseding(ctx, ws, key, preview, doc)
    if ctx.cfg.wait:
        try:
            reply = ctx.api.call("getPreviewEnvironment", {"workspace_id": ws, "key": key}, budget=30)
            if isinstance(reply.body, dict):
                doc["preview"] = _with_submitted_changes(reply.body, doc.get("preview"))
        except (ApiError, CliExit):
            pass
        url = preview_url_of(ctx, ws, doc.get("preview"))
        if url:
            doc["previewUrl"] = url
    deliver_preview_comment(ctx, a, doc)
    return code, doc


#: (pcb GH/WR, P4.3a) The superseding line, the server's previewSuperseding words.
SUPERSEDING_WORDS = "A newer commit replaced the deploy in flight."


def _follow_superseding(ctx, ws, key, preview, doc):
    """--wait after a superseding up: wait for the newer commit's deploy, as a fresh up's wait does."""
    replaced = set(c for c in (preview.get("cascadeIds") or []) if c)
    try:
        row, timed_out = wait_superseded(ctx, ws, key, replaced)
    except ApiError as err:
        code = exit_for_api_error(err)
        return code, dict(doc, exitCode=code, error=err.envelope)
    if timed_out:
        return EXIT_TIMEOUT, dict(doc, exitCode=EXIT_TIMEOUT, timedOut=True)
    accepted = _preview_accepted(row)
    if accepted.get("cascadeId"):
        ctx.started = [("cascade", str(accepted["cascadeId"]))]
        doc["cascadeId"] = accepted["cascadeId"]
        try:
            outcome, timed_out = ctx.wait_on("cascade", accepted["cascadeId"], first=outcome_of(accepted))
        except ApiError as err:
            code = exit_for_api_error(err)
            return code, dict(doc, exitCode=code, error=err.envelope)
    else:
        outcome, timed_out = outcome_of(accepted), False
    code = strict_code(ctx.cfg, exit_for_outcome(outcome, timed_out) if outcome else EXIT_OK, outcome)
    say_cautions(ctx, outcome)
    doc.update({"exitCode": code, "outcome": outcome or None, "result": (outcome or {}).get("result"),
                "code": (outcome or {}).get("code")})
    if timed_out:
        doc["timedOut"] = True
    return code, doc


def deliver_preview_comment(ctx, a, doc, post=None):
    """The preview's own words for the pull request. With --wait, the answer's `comment` is put on the pull
    request with the job's own token: the comment that carries its marker is updated, else one is added. The
    text is taken out of the document either way, so stdout stays short. Posting never changes the exit.
    `post` (pip proof 3) overrides the --wait rule: a close posts its "Ending." words without waiting."""
    preview = doc.get("preview")
    text = preview.get("comment") if isinstance(preview, dict) else None
    if isinstance(preview, dict) and "comment" in preview:
        doc["preview"] = {k: v for k, v in preview.items() if k != "comment"}
    if not isinstance(text, str) or not text.strip():
        return
    text = text.lstrip()
    match = PREVIEW_MARKER_RE.match(text)
    summary = {"marker": match.group(0) if match else None, "length": len(text)}
    doc["comment"] = summary
    if not (ctx.cfg.wait if post is None else post) or a.comment == "none":
        return
    if not match:
        ctx.warn("The preview comment was not posted. SpokeOps sent it without its marker, so it could not be kept up to date.")
        return
    if len(text) > COMMENT_MAX_CHARS:
        # The cut is made before the host is chosen, so its note names no host: it is true on GitHub and Azure Repos.
        text = text[:COMMENT_MAX_CHARS] + "\n\n(Cut: SpokeOps posts at most {:,} characters of a preview comment.)".format(
            COMMENT_MAX_CHARS)
    if a.comment in ("auto", "github") and _server_keeps_github_comment(ctx):
        ctx.say(SERVER_COMMENTS_WORDS % "preview")
        summary["posted"] = None
        return
    # An informational thread: closed, so a pull request that requires comments resolved is not held by it.
    did = post_pr_comment(ctx, a.comment, match.group(0), text, False, "preview", PREVIEW_MARKER_PROPERTY)
    summary["posted"] = did


def cmd_preview_get(ctx, a):
    key = preview_key_for(ctx, a.key_flag or a.key)
    return _simple_read(ctx, "getPreviewEnvironment", {"workspace_id": ctx.workspace(), "key": key})


def cmd_preview_list(ctx, a):
    return _simple_read_query(ctx, "listPreviewEnvironments", {"workspace_id": ctx.workspace()}, {"status": a.status})


def _people_only(ctx, call):
    """The preview policy is a person's to read and set. A pipeline is refused by the server, and its words are
    shown as they came; the exit is 3 like every refusal of the sign-in or the access."""
    try:
        return call()
    except ApiError as err:
        if err.status in (401, 403):
            ctx.warn(str(err.envelope.get("message") or "SpokeOps refused this call."))
        raise


def cmd_preview_policy_get(ctx, a):
    params = {"workspace_id": ctx.workspace()}
    reply = _people_only(ctx, lambda: ctx.api.call("getPreviewPolicy", params, budget=READ_BUDGET_S))
    return EXIT_OK, _read_doc(reply.body)


def cmd_preview_policy_set(ctx, a):
    ws = ctx.workspace()
    body = load_json_file(a.file, "preview policy")
    if not isinstance(body, dict):
        raise usage_error("USAGE", "The preview policy file must hold one JSON object.")
    params = {"workspace_id": ws}
    key = ctx.key_for("putPreviewPolicy", params, body)
    reply = _people_only(ctx, lambda: ctx.api.call("putPreviewPolicy", params, body=body, key=key))
    doc = _read_doc(reply.body)
    doc["idempotencyKey"] = key
    if reply.replayed:
        doc["replayed"] = True
    return EXIT_OK, doc


# A closed preview ends when the platform has torn it down, or has stopped for a reason of its own.
PREVIEW_END_EXIT = {"torn_down": EXIT_OK, "held": EXIT_HELD, "kept": EXIT_HELD}

#: A preview's status in the product's words (the portal's Previews list and the shared word list).
PREVIEW_STATUS_WORDS = {
    "creating": "deploying",
    "updating": "deploying",
    "live": "live",
    "create_failed": "did not deploy",
    "awaiting_create_approval": "first deploy waits for approval",
    "awaiting_update_approval": "update waits for approval",
    "closing": "ending",
    "tearing_down": "ending",
    "awaiting_teardown_approval": "waiting for a person to approve the teardown",
    "held": "teardown paused",
    "kept": "kept",
    "torn_down": "torn down",
}


def preview_status_words(status):
    if not status:
        return "status not given"
    return PREVIEW_STATUS_WORDS.get(status, "a status this CLI does not know (spokeops preview get shows it)")


def wait_preview_end(ctx, ws, key, row):
    """Poll a closed preview until it is torn down, held, or waiting for a person's approval.
    Returns (row, exit code)."""
    started = _monotonic()
    last = None
    while True:
        status = row.get("status")
        if status != last:
            last = status
            ctx.say("Preview %s: %s." % (key, preview_status_words(status)))
        if status in PREVIEW_END_EXIT:
            if status in ("held", "kept"):
                ctx.say(_held_words(row))
            return row, PREVIEW_END_EXIT[status]
        if status == "awaiting_teardown_approval" and not ctx.cfg.wait_through_approval:
            return row, EXIT_AWAITING_APPROVAL
        remaining = ctx.cfg.deadline() - _monotonic()
        if remaining <= 0:
            return row, EXIT_TIMEOUT
        _sleep(max(0.0, min(ctx._poll_delay(started), remaining)))
        reply = ctx.api.call("getPreviewEnvironment", {"workspace_id": ws, "key": key}, budget=READ_BUDGET_S)
        row = reply.body if isinstance(reply.body, dict) and reply.body else row


def _held_words(row):
    held = row.get("held") if isinstance(row.get("held"), dict) else {}
    return str(held.get("message") or "SpokeOps is holding it; see the preview's own words with spokeops preview get.")


def _closed_words(row):
    """What a close did, by the status it answered: a close of a preview already ending answers it as it is."""
    status = row.get("status")
    if status in ("held", "kept"):
        return "The preview is %s. %s" % ("kept" if status == "kept" else "still held: its teardown is paused",
                                         _held_words(row))
    if status == "awaiting_teardown_approval":
        return "The preview was closed. Its teardown waits for a person to approve it."
    if status == "tearing_down":
        return "The preview was closed. SpokeOps is tearing it down."
    if status == "torn_down":
        return "The preview has already ended. Nothing is left to tear down."
    if status == "closing":
        return "The preview was closed. SpokeOps tears it down on its next pass."
    return "The preview was closed. Preview status: %s." % preview_status_words(status)


def cmd_preview_close(ctx, a):
    ws = ctx.workspace()
    key = preview_key_for(ctx, a.key_flag or a.key)
    params = {"workspace_id": ws, "key": key}
    reply = ctx.api.call("closePreviewEnvironment", params, body={}, key=ctx.key_for("closePreviewEnvironment", params, {}))
    row = reply.body if isinstance(reply.body, dict) else {}
    # (pip proof 3) The close updates the preview's pull request comment: without --wait to "Ending.", with --wait to
    # the words of where the teardown ended. Each row the wait reads carries its comment.
    if not ctx.cfg.wait:
        ctx.say(_closed_words(row))
        doc = {"exitCode": EXIT_OK, "preview": row, "status": row.get("status")}
        deliver_preview_comment(ctx, a, doc, post=True)
        return EXIT_OK, doc
    try:
        row, code = wait_preview_end(ctx, ws, key, row)
    except ApiError as err:
        code = exit_for_api_error(err)
        doc = {"exitCode": code, "error": err.envelope, "preview": row}
        deliver_preview_comment(ctx, a, doc, post=False)
        return code, doc
    doc = {"exitCode": code, "preview": row, "status": row.get("status")}
    if code == EXIT_TIMEOUT:
        doc["timedOut"] = True
    deliver_preview_comment(ctx, a, doc, post=True)
    return code, doc


def cmd_instance_get(ctx, a):
    return _simple_read(ctx, "getInstance", {"workspace_id": ctx.workspace(), "instance_id": a.id})


def cmd_instance_list(ctx, a):
    ws = ctx.workspace()
    return _simple_read_query(ctx, "listInstances", {"workspace_id": ws}, {
        "name": a.name, "blueprintId": a.blueprint, "spokeId": resolve_spoke_ref(ctx, ws, a.spoke), "state": a.state,
        "limit": a.limit, "after": a.after})


def cmd_spokes_list(ctx, a):
    return _simple_read(ctx, "listSpokes", {"workspace_id": ctx.workspace()})


def cmd_destroy_request(ctx, a):
    """Ask for a removal. Nothing is removed by this call: it opens a review, and a person decides."""
    ws = ctx.workspace()
    if a.instance and (a.base_name or a.spoke):
        raise usage_error("USAGE", "Give --instance, or --base-name with --spoke for a whole stack, not both.")
    if a.instance:
        body = {"policy": a.policy}
        if a.ack:
            body["acknowledgedListings"] = list(a.ack)
        _put(body, "note", a.note)
        _put(body, "approvalWindowSeconds", window_for(a))
        return submit(ctx, "requestInstanceDestroy", {"workspace_id": ws, "instance_id": a.instance}, body)
    if a.base_name and a.spoke:
        # The request to remove a whole stack carries no policy, note or acknowledgement, so a person
        # would review something other than what was asked: refused, and nothing is sent.
        dropped = [flag for flag, given in (("--policy cascade", a.policy == "cascade"), ("--note", a.note),
                                            ("--ack", a.ack)) if given]
        if dropped:
            raise usage_error("USAGE", "A request to remove a whole stack does not take %s, so nothing was sent. "
                                       "Leave %s out, or ask for one instance's removal with --instance." % (
                                           and_join(dropped), "it" if len(dropped) == 1 else "them"))
        body = {"baseName": a.base_name, "targetSpokeInventoryId": a.spoke}
        _put(body, "approvalWindowSeconds", window_for(a))
        body["targetSpokeInventoryId"] = resolve_spoke_ref(ctx, ws, a.spoke)
        return submit(ctx, "requestStackDestroy", {"workspace_id": ws}, body)
    raise usage_error("USAGE", "Give --instance, or --base-name with --spoke for a whole stack.")


# ---------------------------------------------------------------------------
# webhook verify: for the receiver of an event. Standard Webhooks v1, HMAC-SHA256
# ---------------------------------------------------------------------------
def _webhook_key(secret):
    raw = secret.strip()
    if raw.startswith("whsec_"):
        raw = raw[len("whsec_"):]
    try:
        key = base64.b64decode(raw.encode("ascii"), validate=True)
    except (ValueError, UnicodeEncodeError):
        key = b""
    if not key:
        raise usage_error("WEBHOOK_SECRET_INVALID", "The secret is not a whsec_ value. Copy it exactly as SpokeOps showed it.")
    return key


def verify_webhook(secret, msg_id, timestamp, signature_header, body, now, tolerance):
    """Return None when the message is genuine, or the error code that says why not."""
    key = _webhook_key(secret)
    try:
        sent_at = int(str(timestamp).strip())
    except ValueError:
        return "WEBHOOK_TIMESTAMP_INVALID"
    if abs(now - sent_at) > tolerance:
        return "WEBHOOK_TIMESTAMP_OUTSIDE_TOLERANCE"
    signed = ("%s.%s." % (msg_id, str(timestamp).strip())).encode("utf-8") + body
    expected = base64.b64encode(hmac.new(key, signed, hashlib.sha256).digest())
    matched = False
    for part in str(signature_header or "").split():
        version, _comma, sig = part.partition(",")
        if version == "v1" and sig and hmac.compare_digest(expected, sig.encode("utf-8")):
            matched = True
    return None if matched else "WEBHOOK_SIGNATURE_INVALID"


def cmd_webhook_verify(ctx, a):
    secret = ctx.env.get(a.secret_env)
    if not secret:
        raise usage_error("WEBHOOK_SECRET_MISSING", "The environment variable %s is not set. Put the signing secret there, not on the command line." % a.secret_env)
    if a.tolerance < 0:
        raise usage_error("USAGE", "--tolerance takes a number of seconds, zero or more.")
    if a.body_file:
        try:
            with open(a.body_file, "rb") as fh:
                body = fh.read()
        except OSError:
            raise usage_error("USAGE", "Could not read the body file.")
    else:
        body = sys.stdin.buffer.read()
    problem = verify_webhook(secret, a.id, a.timestamp, a.signature, body, _now(), a.tolerance)
    if problem:
        message = {
            "WEBHOOK_TIMESTAMP_OUTSIDE_TOLERANCE":
                "The message was sent more than %d seconds from now, so it is refused as a possible replay." % a.tolerance,
            "WEBHOOK_TIMESTAMP_INVALID":
                "The webhook-timestamp header is not a Unix time in whole seconds. Pass the header exactly as it came "
                "with --timestamp.",
        }.get(problem, "The signature does not match this message and secret.")
        raise CliExit(EXIT_REFUSED, error_body(problem, message))
    return EXIT_OK, {"exitCode": EXIT_OK, "valid": True, "webhookId": a.id}


# ---------------------------------------------------------------------------
# The Action / task entry point: every input arrives as INPUT_<NAME> in the environment
# ---------------------------------------------------------------------------
def _input(env, name):
    return env.get("INPUT_" + name.upper().replace("-", "_"))


def _truthy(value, default=False, name=None):
    if value is None or str(value).strip() == "":
        return default
    v = str(value).strip().lower()
    if v in ("1", "true", "yes", "y", "on"):
        return True
    if v in ("0", "false", "no", "n", "off"):
        return False
    raise usage_error("USAGE", "%s takes true or false. It got '%s'." % (
        ("Input '%s'" % name) if name else "A true/false input", _cell(str(value).strip(), 40)))


def _lines(value, comments=False):
    """The non-empty lines of a multi-line input. With comments=True, lines that start with # are dropped."""
    out = []
    for line in (value or "").splitlines():
        line = line.strip()
        if line and not (comments and line.startswith("#")):
            out.append(line)
    return out


def _file_lines(env, value):
    """(pcb WR, P1.4f) The file input's lines: a path or a pattern each, # lines left out. Each goes on as --file=,
    so none is read as a flag."""
    lines = _lines(value, comments=True)
    if not lines:
        raise usage_error("USAGE", "Input 'file' names no file.")
    return lines


def action_argv(env):
    """Turn the INPUT_* environment into CLI tokens. Values are attached with `=`, so none is read as a flag."""
    def s(name):
        v = _input(env, name)
        return v.strip() if v is not None and v.strip() != "" else None

    command = s("command")
    if command == "destroy":
        raise usage_error("USAGE", "A pipeline can't destroy. A person does it in the portal. To ask for a removal, "
                                   "use the command destroy-request.")
    if command in PERSON_ONLY_COMMANDS:
        raise usage_error("USAGE", "A pipeline can't approve. A person does it in the portal. To wait for it, use "
                                   "run-wait with wait-through-approval.")
    if command not in ACTION_COMMANDS:
        raise usage_error("USAGE", "Input 'command' must be one of %s." % or_join(ACTION_COMMANDS))
    ws = s("workspace")
    tokens = []

    def need(name, why):
        v = s(name)
        if v is None:
            raise usage_error("USAGE", "Input '%s' is required for %s." % (name, why))
        return v

    def need_id(name, why):
        """An id that is placed in the command line as a bare word, so it can never start with a dash."""
        v = need(name, why)
        if not SAFE_ID_RE.match(v):
            raise usage_error("USAGE", "Input '%s' is not a valid id." % name)
        return v

    wait = _truthy(_input(env, "wait"), True, "wait")
    if command == "deploy":
        tokens = ["deploy", "--blueprint=" + need("blueprint", "deploy")]
        if s("instance"):
            tokens.append("--instance-name=" + s("instance"))
        if s("spoke"):
            tokens.append("--spoke=" + s("spoke"))
    elif command == "redeploy":
        tokens = ["redeploy", "--instance=" + need("instance", "redeploy")]
    elif command == "destroy-request":
        # (pip P1e) Ask for a removal; a person reviews it. --policy, --note and --ack go through `args`.
        if s("instance"):
            tokens = ["destroy-request", "--instance=" + s("instance")]
        else:
            tokens = ["destroy-request", "--base-name=" + need("base-name", "destroy-request (or give instance)"),
                      "--spoke=" + need("spoke", "destroy-request with base-name")]
    elif command == "stack-deploy":
        tokens = ["stack", "deploy", "--set=" + need("stack-set", "stack-deploy"),
                  "--base-name=" + need("base-name", "stack-deploy"), "--spoke=" + need("spoke", "stack-deploy")]
    elif command == "outputs":
        tokens = ["outputs", "--instance=" + need("instance", "outputs")]
        for name in _names(_lines(_input(env, "require-published"))):
            tokens.append("--require-published=" + name)
        wait = False
    elif command == "release":
        tokens = ["release", "--instance=" + need("instance", "release")]
        swap = _truthy(_input(env, "swap"), name="swap")
        if s("image") or not (swap or s("package-url")):
            tokens.append("--image=" + need("image", "release (or set swap, or package-url)"))
        if swap:
            tokens.append("--swap")
        if s("package-url"):
            tokens.append("--package=" + s("package-url"))
        if s("package-sha256"):
            tokens.append("--sha256=" + s("package-sha256"))
        if s("traffic"):
            tokens.append("--traffic=" + s("traffic"))
        if s("label"):
            tokens.append("--label=" + s("label"))
        # A migration that runs before the image goes live. The migration-* inputs are the ones `migrate` reads.
        if s("migrate-commit"):
            tokens.append("--migrate-commit=" + s("migrate-commit"))
        if s("migrate-image"):
            tokens.append("--migrate-image=" + s("migrate-image"))
        if s("migrate-commit") or s("migrate-image"):
            for line in _lines(_input(env, "migration-command")):
                tokens.append("--migrate-command=" + line)
            for line in _lines(_input(env, "migration-args")):
                tokens.append("--migrate-arg=" + line)
            for line in _lines(_input(env, "migration-env"), comments=True):
                tokens.append("--migrate-env=" + line)
            if s("timeout-seconds"):
                tokens.append("--migrate-timeout=" + s("timeout-seconds"))
    elif command == "release-promote":
        tokens = ["release", "promote", need_id("release-id", "release-promote"), "--instance=" + need("instance", "release-promote")]
    elif command == "release-rollback":
        # (pcb WR, P3.1d) Without release-id, the instance's newest release is the one put back.
        tokens = ["release", "rollback"]
        if s("release-id"):
            tokens.append(need_id("release-id", command))
        tokens.append("--instance=" + need("instance", command))
        if s("rollback-to"):
            tokens.append("--to=" + need_id("rollback-to", command))
    elif command == "release-retry":
        tokens = ["release", "retry", need_id("release-id", command), "--instance=" + need("instance", command)]
    elif command == "environment-promote":
        # Up the Releases ladder: the 'environment' input is where it goes, never where it comes from.
        tokens = ["environment", "promote", "--instance=" + need("instance", "environment-promote"),
                  "--to=" + need("environment", "environment-promote")]
        if s("spoke"):
            tokens.append("--spoke=" + s("spoke"))
    elif command == "migrate":
        tokens = ["migrate", "--instance=" + need("instance", "migrate")]
        if s("image"):
            tokens.append("--image=" + s("image"))
        if s("commit"):
            tokens.append("--commit=" + s("commit"))
        for line in _lines(_input(env, "migration-command")):
            tokens.append("--command=" + line)
        for line in _lines(_input(env, "migration-args")):
            tokens.append("--arg=" + line)
        for line in _lines(_input(env, "migration-env"), comments=True):
            tokens.append("--env=" + line)
        if s("timeout-seconds"):
            tokens.append("--timeout-seconds=" + s("timeout-seconds"))
    elif command == "migration-wait":
        tokens = ["migration", "wait", need_id("id", command)]
        wait = True
    elif command == "plan":
        # (pcb WR, P1.4f) One file, pattern or path per line of the file input.
        tokens = ["plan"] + ["--file=" + f for f in _file_lines(env, need("file", "plan"))]
        if _truthy(_input(env, "changed-only"), name="changed-only"):
            tokens.append("--changed-only")
        if s("base-name-override"):
            tokens.append("--base-name=" + s("base-name-override"))
        if s("comment"):
            tokens.append("--comment=" + s("comment"))
        if s("summary"):
            tokens.append("--summary=" + s("summary"))
        # (pcb WR, P1.2b) On by default: 42 turns the step red; 40 and 41 stay green unless allow-exit-codes says
        # otherwise. The exit-code output keeps the real code either way.
        if _truthy(_input(env, "detailed-exitcode"), True, name="detailed-exitcode") and wait:
            tokens.append("--detailed-exitcode")
            if s("allow-exit-codes") is None:
                tokens.append("--allow-exit-code=" + ",".join(str(c) for c in PLAN_GREEN_EXIT_CODES))
        if not wait:
            tokens.append("--no-wait")
        wait = False
    elif command == "apply":
        tokens = ["apply"] + ["--file=" + f for f in _file_lines(env, need("file", "apply"))]
        if _truthy(_input(env, "changed-only"), name="changed-only"):
            tokens.append("--changed-only")
        if s("base-name-override"):
            tokens.append("--base-name=" + s("base-name-override"))
        if s("plan-id"):
            tokens.append("--plan=" + s("plan-id"))
        if _truthy(_input(env, "review-plan"), name="review-plan"):
            tokens.append("--review-plan")
    elif command == "stack-export":
        if s("instance"):
            tokens = ["stack", "export", "--instance=" + s("instance")]
        else:
            tokens = ["stack", "export", "--spoke=" + need("spoke", "stack-export"), "--base-name=" + need("base-name", "stack-export")]
        if s("file"):
            tokens.append("--output=" + _file_lines(env, s("file"))[0])
        wait = False
    elif command == "stack-get":
        tokens = ["stack", "get", need_id("base-name", "stack-get"), "--spoke=" + need("spoke", "stack-get")]
        wait = False
    elif command == "preview-up":
        tokens = ["preview", "up", "--spoke=" + need("spoke", "preview-up")]
        if s("preview-key"):
            tokens.append("--key=" + s("preview-key"))
        if s("stack-set"):
            tokens.append("--set=" + s("stack-set"))
        if s("stack-file"):
            tokens.append("--stack-file=" + s("stack-file"))
        if s("ttl"):
            tokens.append("--ttl=" + s("ttl"))
        if s("comment"):
            tokens.append("--comment=" + s("comment"))
        # (pcb GH/WR, P4.3b) The image each member role runs, one role=image per line (the build step's digests).
        for line in _lines(_input(env, "images"), comments=True):
            tokens.append("--image=" + line)
    elif command == "preview-close":
        tokens = ["preview", "close"]
        if s("preview-key"):
            tokens.append("--key=" + s("preview-key"))
        if s("comment"):
            tokens.append("--comment=" + s("comment"))
    else:
        group = {"run-wait": ("run", "wait"), "proposal-wait": ("proposal", "wait"), "cascade-wait": ("cascade", "wait"),
                 "cancel-run": ("run", "cancel"), "request-ack": ("run", "request-ack")}[command]
        tokens = list(group) + [need_id("id", command)]
        if group[1] == "wait":
            wait = True
        else:
            wait = False
    raw_inputs = _input(env, "inputs")
    if command in ("deploy", "redeploy"):
        for line in (raw_inputs or "").splitlines():
            line = line.strip()
            if line and not line.startswith("#"):
                tokens.append("--input=" + line)
        # Module variables the blueprint form does not show: one NAME=JSON per line, as `inputs` reads its lines.
        for line in _lines(_input(env, "advanced-variables"), comments=True):
            tokens.append("--advanced=" + line)
        if s("inputs-file"):
            tokens.append("--inputs-file=" + s("inputs-file"))
    if command in COMMIT_STATUS_COMMANDS and _truthy(_input(env, "commit-status"), name="commit-status"):
        # A plan records the commit it plans (--commit); its check is spokeops/<env>/plan.
        tokens.append("--commit" if command == "plan" else "--commit-status")
        if s("status-context") and command != "plan":
            tokens.append("--status-context=" + s("status-context"))
    if command in RELEASE_COMMANDS:
        if _truthy(_input(env, "allow-unverified"), name="allow-unverified"):
            tokens.append("--allow-unverified")
        # A promote and a retry keep the window their release asked for (release retry refuses the flag).
        if s("health-timeout") and command in HEALTH_TIMEOUT_COMMANDS:
            tokens.append("--health-timeout=" + s("health-timeout"))
    # (pcb WR, P6.2e, P1.2d) Exit 13 on cautions or an incomplete plan; Terraform's own output in the job log.
    if _truthy(_input(env, "strict"), name="strict"):
        tokens.append("--strict")
    if _truthy(_input(env, "follow-logs"), name="follow-logs"):
        tokens.append("--follow-logs")
    if command in APPROVAL_WINDOW_COMMANDS and s("approval-window"):
        tokens.append("--approval-window=" + s("approval-window"))
    if ws:
        tokens.append("--workspace=" + ws)
    if s("environment"):
        tokens.append("--environment=" + s("environment"))
    if wait:
        tokens.append("--wait")
    if _truthy(_input(env, "wait-through-approval"), name="wait-through-approval"):
        tokens.append("--wait-through-approval")
    if s("timeout-minutes"):
        try:
            tokens.append("--timeout=%s" % (float(s("timeout-minutes")) * 60))
        except ValueError:
            raise usage_error("USAGE", "Input 'timeout-minutes' must be a number.")
    if _truthy(_input(env, "propose-if-required"), name="propose-if-required"):
        tokens.append("--propose-if-required")
    for name, flag in (("idempotency-key", "--idempotency-key="), ("allow-exit-codes", "--allow-exit-code="),
                       ("auth", "--auth="), ("client-id", "--client-id="), ("tenant-id", "--tenant-id="),
                       ("identity", "--identity="), ("api-base", "--api-base=")):
        if s(name):
            tokens.append(flag + s(name))
    extra = _input(env, "args")
    if extra and extra.strip():
        try:
            tokens.extend(shlex.split(extra))
        except ValueError:
            raise usage_error("USAGE", "Input 'args' has an unbalanced quote.")
    return tokens


# ---------------------------------------------------------------------------
# Output channels
# ---------------------------------------------------------------------------
def _gh_write(path, name, value):
    delim = "spokeops_" + uuid.uuid4().hex
    with open(path, "a", encoding="utf-8") as fh:
        fh.write("%s<<%s\n%s\n%s\n" % (name, delim, value, delim))


def _ado_escape(value):
    return str(value).replace("%", "%AZP25").replace("\r", "%0D").replace("\n", "%0A")


def _ado_var(name, value):
    prop = str(name).replace("%", "%AZP25").replace(";", "%3B").replace("]", "%5D")
    return "##vso[task.setvariable variable=%s;isOutput=true]%s" % (prop, _ado_escape(value))


def publish_outputs(cfg, env, doc, out):
    """Write the GitHub step outputs and print the Azure DevOps variable commands, when asked."""
    outcome = doc.get("outcome") if isinstance(doc.get("outcome"), dict) else None
    error = doc.get("error") if isinstance(doc.get("error"), dict) else None
    code = (outcome or {}).get("code") or (error or {}).get("code") or ""
    pairs = [
        ("exit-code", "SpokeOpsExitCode", doc.get("exitCode")),
        ("result", "SpokeOpsResult", doc.get("result") or ""),
        ("code", "SpokeOpsCode", code),
        ("deployment-id", "SpokeOpsDeploymentId", doc.get("deploymentId") or ""),
        ("proposal-id", "SpokeOpsProposalId", doc.get("proposalId") or ""),
        ("cascade-id", "SpokeOpsCascadeId", doc.get("cascadeId") or ""),
        ("migration-id", "SpokeOpsMigrationId", doc.get("migrationId") or ""),
        ("plan-id", "SpokeOpsPlanId", doc.get("planId") or ""),
        ("plan-json", "SpokeOpsPlanJson", json.dumps(doc["_plan_json"], sort_keys=True) if doc.get("_plan_json") else ""),
        ("apply-needs", "SpokeOpsApplyNeeds", doc.get("applyNeeds") or ""),
        ("changes", "SpokeOpsChanges", doc["changes"] if isinstance(doc.get("changes"), int) else ""),
        ("stack-json", "SpokeOpsStackJson", json.dumps(doc["_stack_json"], sort_keys=True) if doc.get("_stack_json") else ""),
        ("outcome-json", "SpokeOpsOutcomeJson", json.dumps(outcome if outcome is not None else error, sort_keys=True) if (outcome or error) else ""),
        # (pcb WR, P3.1d) A release's put-back and health; (P4.3d) a preview's address and the preview itself.
        ("rolled-back", "SpokeOpsRolledBack", _plain(doc["rolledBack"]) if isinstance(doc.get("rolledBack"), bool) else ""),
        ("health", "SpokeOpsHealth", doc.get("health") or ""),
        ("preview-url", "SpokeOpsPreviewUrl", doc.get("previewUrl") or ""),
        ("preview-json", "SpokeOpsPreviewJson", json.dumps(doc["preview"], sort_keys=True) if isinstance(doc.get("preview"), dict) else ""),
    ]
    named = doc.get("_plain_values")
    if named is not None:
        pairs.append(("outputs-json", "SpokeOpsOutputsJson", json.dumps(named, sort_keys=True)))
    if cfg.github_output:
        path = env.get("GITHUB_OUTPUT")
        if path:
            for gh, _ado, value in pairs:
                _gh_write(path, gh, value)
            # An instance output never takes the name of one of SpokeOps' own step outputs, which the next step
            # reads (the Azure DevOps side keeps them apart with the SpokeOpsOutput_ prefix).
            own = {gh for gh, _ado, _value in pairs}
            clashing = sorted(name for name in (named or {}) if name in own)
            for name, value in (named or {}).items():
                if re.match(r"^[A-Za-z0-9_-]+$", name) and name not in own:
                    _gh_write(path, name, value)
            if len(clashing) == 1:
                sys.stderr.write(warning_line(env, (
                    "The instance output %s has the name of a SpokeOps step output, so it is not written as a step "
                    "output of its own. Read it from outputs-json." % clashing[0])) + "\n")
            elif clashing:
                sys.stderr.write(warning_line(env, (
                    "The instance outputs %s have the names of SpokeOps step outputs, so they are not written as step "
                    "outputs of their own. Read them from outputs-json." % and_join(clashing))) + "\n")
    if cfg.ado_output:
        for _gh, ado, value in pairs:
            out.write(_ado_var(ado, value) + "\n")
        for name, value in (named or {}).items():
            out.write(_ado_var("SpokeOpsOutput_" + re.sub(r"[^A-Za-z0-9_]", "_", name), value) + "\n")


# ---------------------------------------------------------------------------
# Argument parsing
# ---------------------------------------------------------------------------
def _globals(suppress):
    """Flags every command accepts, before or after the subcommand."""
    p = argparse.ArgumentParser(add_help=False)
    d = argparse.SUPPRESS if suppress else None
    p.add_argument("--api-base", default=d, help="API address (SPOKEOPS_API_BASE; default %s)" % DEFAULT_API_BASE)
    p.add_argument("--auth", default=d, help="auto, token, az, github-oidc or client-assertion (SPOKEOPS_AUTH)")
    p.add_argument("--client-id", default=d, help="Entra application (client) id (SPOKEOPS_CLIENT_ID)")
    p.add_argument("--tenant-id", default=d, help="Entra directory (tenant) id (SPOKEOPS_TENANT_ID)")
    p.add_argument("--identity", default=d, help="registration id of the pipeline identity (SPOKEOPS_IDENTITY)")
    p.add_argument("-w", "--workspace", default=d, help="workspace id (SPOKEOPS_WORKSPACE)")
    p.add_argument("--environment", default=d, help="environment for a deploy, such as dev or prod")
    p.add_argument("--json", action="store_true", default=d, help="no effect: stdout is one JSON document, except the text that outputs --format env, "
                        "stack get --format table and stack export without --output print")
    p.add_argument("--wait", action="store_true", default=d, help="wait for the outcome")
    p.add_argument("--wait-through-approval", action="store_true", default=d, help="keep waiting while a person approves")
    p.add_argument("--wait-through-blocks", action="store_true", default=d, help="keep waiting while the run is blocked in preflight")
    p.add_argument("--timeout", default=d, help="seconds to wait in total (default 3600)")
    p.add_argument("--poll-interval", default=d, help="seconds between polls (default 5, then 15 after two minutes)")
    p.add_argument("--idempotency-key", default=d, help="use this key instead of the derived one")
    p.add_argument("--propose-if-required", action="store_true", default=d, help="open a proposal when policy requires one")
    p.add_argument("--follow-logs", action="store_true", default=d,
                   help="print run events and Terraform's output to stderr while waiting")
    p.add_argument("--cancel-on-stop", dest="cancel_on_stop", action="store_true", default=d,
                   help="when the job stops this command, cancel what it started (the default in GitHub Actions and Azure Pipelines)")
    p.add_argument("--no-cancel-on-stop", dest="cancel_on_stop", action="store_false", default=d,
                   help="when the job stops this command, leave what it started running")
    p.add_argument("--quiet", action="store_true", default=d, help="no progress on stderr")
    p.add_argument("--strict", action="store_true", default=d, help="exit 13 when an applied run carries cautions, or when a plan could not cover every change")
    p.add_argument("--allow-exit-code", "--allow-exit-codes", nargs="+", default=d, metavar="N",
                   help="treat these exit codes as success for the process (the JSON keeps the real one)")
    p.add_argument("--github-output", action="store_true", default=d, help="write step outputs to $GITHUB_OUTPUT")
    p.add_argument("--ado-output", action="store_true", default=d, help="print Azure DevOps output variable commands")
    return p


def _commit_flags(p):
    p.add_argument("--commit-status", action="store_true",
                   help="report the outcome on the commit this job builds (found from the job's variables)")
    p.add_argument("--commit-sha", help="the full commit sha to report on, instead of the detected one")
    p.add_argument("--commit-repo", help="the repository to report on: owner/name on GitHub, the repository id or name on Azure Repos")
    p.add_argument("--commit-provider", choices=["github", "azure_devops"], help="needed only outside GitHub Actions and Azure Pipelines")
    p.add_argument("--status-context", help="a short suffix for the status name, after spokeops/<environment>/")


def _if_destructive_flag(p):
    p.add_argument("--if-destructive", choices=["fail", "propose"],
                   help="propose: when the plan would delete or replace something that needs a person's acknowledgement, ask for that person (default fail)")


def _window_flag(p):
    p.add_argument("--approval-window", metavar="LENGTH",
                   help="close the approval this opens after a shorter time than the workspace's: 90m, 2h, 1d or seconds (5 minutes to 90 days)")


def _changed_flags(p):
    p.add_argument("--changed-only", action="store_true",
                   help="only the files this change touched: a pull request's against its target branch, a push's against "
                        "the commit before it")
    p.add_argument("--changed-since", metavar="REF", help="only the files changed since this git ref")


def cmd_release_any(ctx, a):
    if a.what is None:
        if a.id:
            raise usage_error("USAGE", "Give release get, promote, rollback or retry before the id.")
        if not a.image and not a.swap and not a.package:
            raise usage_error("USAGE", "A release needs --image, --swap to move the staging slot into production, "
                                       "or --package to release a Function App package.")
        if a.rollback_to:
            raise usage_error("USAGE", "--to goes with release rollback.")
        return cmd_release(ctx, a)
    if not a.id and a.what != "rollback":
        raise usage_error("USAGE", "release %s needs the release id (the run id)." % a.what)
    new_only = (a.image, a.traffic, a.label, a.swap, a.package, a.sha256, a.migrate_commit, a.migrate_image,
                a.migrate_command, a.migrate_arg, a.migrate_env, a.migrate_timeout)
    if any(value not in (None, False, []) for value in new_only):
        raise usage_error("USAGE", "--image, --swap, --package, --traffic, --label and --migrate-* belong to a new release, "
                                   "not to release %s." % a.what)
    # A promote's request carries no commit and no proposal title, and a read carries nothing: a flag that would
    # be dropped without a word is refused instead. (pcb WR) A rollback and a retry carry a commit, never a title.
    sends_commit = a.what in ("rollback", "retry")
    dropped = [flag for flag, value in (
        ("--commit-status", None if sends_commit else a.commit_status),
        ("--commit-sha", None if sends_commit else a.commit_sha),
        ("--commit-repo", None if sends_commit else a.commit_repo),
        ("--commit-provider", None if sends_commit else a.commit_provider),
        ("--status-context", None if sends_commit else a.status_context),
        ("--proposal-title", a.proposal_title),
        ("--to", a.rollback_to if a.what != "rollback" else None),
        ("--health-timeout", a.health_timeout if a.what in ("get", "promote", "retry") else None),
        ("--allow-unverified", a.allow_unverified if a.what == "get" else None),
        ("--approval-window", a.approval_window if a.what == "get" else None)) if value not in (None, False)]
    if dropped:
        raise usage_error("USAGE", "release %s does not take %s. Leave %s out." % (
            a.what, and_join(dropped), "it" if len(dropped) == 1 else "them"))
    if a.what == "rollback":
        return cmd_release_rollback(ctx, a)
    if a.what == "retry":
        return cmd_release_retry(ctx, a)
    return cmd_release_get(ctx, a) if a.what == "get" else cmd_release_promote(ctx, a)


def build_parser():
    top = _Parser(prog="spokeops", parents=[_globals(False)], allow_abbrev=False,
                  description="Run SpokeOps from a pipeline. Every command prints one JSON document, except outputs "
                              "--format env, stack get --format table and stack export without --output, which print "
                              "text; the exit code is the contract.")
    top.add_argument("--version", action="version", version="spokeops-cli " + VERSION)
    sub = top.add_subparsers(dest="command", required=True, metavar="COMMAND")

    def leaf(parent, name, fn, help=None):
        p = parent.add_parser(name, parents=[_globals(True)], help=help, allow_abbrev=False)
        p.set_defaults(handler=fn)
        return p

    leaf(sub, "whoami", cmd_whoami, "show who the API sees")
    p = leaf(sub, "contract", cmd_contract,
             "check this CLI against the server's contract, or read a blueprint's output contract or variables")
    p.add_argument("what", nargs="?", choices=["outputs", "variables"],
                   help="outputs: read the published outputs of a blueprint; "
                        "variables: list the module variables a blueprint version lets you set outside its form")
    p.add_argument("--blueprint", help="blueprint id (contract outputs, contract variables)")
    p.add_argument("--version", dest="blueprint_version",
                   help="blueprint version (contract outputs, contract variables; default: the current one)")
    p.add_argument("--variant", help="blueprint variant (contract variables)")

    p = leaf(sub, "deploy", cmd_deploy, "deploy a blueprint")
    p.add_argument("--blueprint", required=True)
    p.add_argument("--variant")
    p.add_argument("--instance-name")
    p.add_argument("--spoke", help="the target spoke's name or inventory id")
    p.add_argument("--input", action="append", help="blueprint input, key=value (repeatable)")
    p.add_argument("--inputs-file", help="JSON object of blueprint inputs")
    p.add_argument("--advanced", action="append", metavar="NAME=JSON", help=ADVANCED_HELP)
    p.add_argument("--review-plan", action="store_true")
    p.add_argument("--proposal-title")
    _if_destructive_flag(p)
    _window_flag(p)
    _commit_flags(p)

    p = leaf(sub, "redeploy", cmd_redeploy, "redeploy an instance from its last applied config")
    p.add_argument("--instance", required=True)
    p.add_argument("--input", action="append")
    p.add_argument("--inputs-file")
    p.add_argument("--advanced", action="append", metavar="NAME=JSON", help=ADVANCED_HELP)
    p.add_argument("--variant")
    p.add_argument("--image", help="release this container image through SpokeOps")
    p.add_argument("--review-plan", action="store_true")
    _if_destructive_flag(p)
    _window_flag(p)
    _commit_flags(p)

    p = leaf(sub, "destroy", cmd_destroy, "destroy an instance (owners and admins only)")
    p.add_argument("--instance", required=True)
    p.add_argument("--confirm-name", required=True)
    p.add_argument("--policy", choices=["strict", "cascade"], default="strict")
    p.add_argument("--ack", action="append", help="acknowledge a listed resource (repeatable)")
    p.add_argument("--hub-key")
    p.add_argument("--state-key")

    stack = sub.add_parser("stack", help="stack commands").add_subparsers(dest="stack_command", required=True, metavar="SUBCOMMAND")
    p = leaf(stack, "deploy", cmd_stack_deploy, "deploy a stack")
    p.add_argument("--set", required=True, help="a curated Solution's id")
    p.add_argument("--base-name")
    p.add_argument("--spoke", help="the target spoke's name or inventory id")
    p.add_argument("--compute-provider")
    p.add_argument("--location")
    p.add_argument("--stack-file", help="JSON file of stack deploy fields")
    p.add_argument("--tag", action="append", help=TAG_HELP)
    p.add_argument("--exclude-role", action="append")
    p.add_argument("--override", action="append", help="role.key=value (repeatable)")
    p.add_argument("--verify-stack", dest="verify_stack", action="store_true", default=None)
    p.add_argument("--no-verify-stack", dest="verify_stack", action="store_false", default=None)
    _window_flag(p)
    _commit_flags(p)

    p = leaf(stack, "export", cmd_stack_export, "write a deployed stack out as a stack file, or one instance as an instance file")
    p.add_argument("--spoke", help="the spoke's name or inventory id (with --base-name)")
    p.add_argument("--base-name", help="the stack's base name (with --spoke)")
    p.add_argument("--instance", help="export this standalone instance as a kind: Instance file instead of a stack")
    p.add_argument("--output", help="write the file here and print a JSON document, instead of printing the file")
    p = leaf(stack, "schema", cmd_stack_schema, "print the JSON Schema of the stack file (no sign-in needed)")
    p.add_argument("--kind", choices=["Stack", "Instance"], default="Stack", help="Stack (default) or Instance")
    p = leaf(stack, "get", cmd_stack_get, "read a deployed stack: its members, inputs by name, and the sha of its export")
    p.add_argument("base_name", help="the stack's base name")
    p.add_argument("--spoke", required=True, help="the spoke's name or inventory id")
    p.add_argument("--format", choices=["json", "table"], default="json", help="json (default), or a short table of the members")

    proposal = sub.add_parser("proposal", help="proposal commands").add_subparsers(dest="proposal_command", required=True, metavar="SUBCOMMAND")
    p = leaf(proposal, "create", cmd_proposal_create, "open a proposal from a changes file")
    p.add_argument("--title")
    p.add_argument("--description")
    p.add_argument("--file", required=True, help="JSON: a list of changes, or an object with a changes list")
    p.add_argument("--review-plan", action="store_true")
    _window_flag(p)
    _commit_flags(p)
    for name, fn in (("get", cmd_proposal_get), ("wait", _wait_cmd("proposal")), ("approve", cmd_proposal_approve),
                     ("reject", cmd_proposal_reject)):
        p = leaf(proposal, name, fn)
        p.add_argument("id")
        if name in ("approve", "reject"):
            p.add_argument("--note")
            p.add_argument("--ack", action="append")
            p.add_argument("--accept-stale", action="store_true")

    run = sub.add_parser("run", help="run commands").add_subparsers(dest="run_command", required=True, metavar="SUBCOMMAND")
    for name, fn in (("get", cmd_run_get), ("outcome", cmd_run_outcome), ("wait", _wait_cmd("run")), ("events", cmd_run_events),
                     ("cancel", cmd_run_cancel), ("approve", cmd_run_approve), ("reject", cmd_run_reject),
                     ("request-ack", cmd_run_request_ack)):
        p = leaf(run, name, fn)
        p.add_argument("id")
        if name == "events":
            p.add_argument("--cursor")
            p.add_argument("--all", action="store_true", help="follow every page")
        if name == "approve":
            p.add_argument("--note")
        if name == "reject":
            p.add_argument("--reason", required=True)

    cascade = sub.add_parser("cascade", help="cascade commands").add_subparsers(dest="cascade_command", required=True, metavar="SUBCOMMAND")
    for name, fn in (("get", cmd_cascade_get), ("wait", _wait_cmd("cascade")), ("cancel", cmd_cascade_cancel)):
        p = leaf(cascade, name, fn)
        p.add_argument("id")

    p = leaf(sub, "outputs", cmd_outputs, "read an instance's outputs")
    p.add_argument("--instance", required=True)
    p.add_argument("--name", action="append", help="only this output (repeatable)")
    p.add_argument("--format", choices=["json", "env"], default="json")
    p.add_argument("--require-published", action="append", metavar="NAME",
                   help="exit 4 unless this output is part of the blueprint's published contract (repeatable, or comma separated)")

    runs = sub.add_parser("runs", help="run history").add_subparsers(dest="runs_command", required=True, metavar="SUBCOMMAND")
    p = leaf(runs, "list", cmd_runs_list, "list an instance's runs")
    p.add_argument("--instance", required=True)
    p.add_argument("--limit", type=int, default=50)
    p.add_argument("--after")

    p = leaf(sub, "release", cmd_release_any, "release an image to a running app, by digest")
    p.add_argument("what", nargs="?", choices=["get", "promote", "rollback", "retry"],
                   help="get: read a release. promote: move traffic to a held release. rollback: put back the image the "
                        "app served before a release. retry: send a release that failed again")
    p.add_argument("id", nargs="?", help="the release id (the run id), for get, promote and retry; for rollback, the "
                                         "release to roll back (default: the instance's newest release)")
    p.add_argument("--instance", required=True)
    p.add_argument("--image", help="the image, by digest: registry/repo@sha256:...")
    p.add_argument("--swap", action="store_true", help="move what is on the staging slot into production (Web App, Function App)")
    p.add_argument("--package", help="release a package to a Function App: the https address of a zip, read with the app's own identity")
    p.add_argument("--sha256", help="the package's SHA-256, 64 hex characters (with --package)")
    p.add_argument("--traffic", choices=["all", "hold"], help="all: go live (default). hold: keep production where it is")
    p.add_argument("--label", help="a name for the held revision, with --traffic hold (a Delivery-managed Container App only)")
    p.add_argument("--migrate-commit", help="run the SQL at this commit before the image goes live")
    p.add_argument("--migrate-image", help="run your own migration image before the image goes live")
    p.add_argument("--migrate-command", action="append", help="the migration image's command, one part per flag (use --migrate-command=VALUE)")
    p.add_argument("--migrate-arg", action="append", help="an argument for the migration image, one per flag (use --migrate-arg=VALUE)")
    p.add_argument("--migrate-env", action="append", metavar="KEY=value", help="a non-secret environment value for the migration")
    p.add_argument("--migrate-timeout", type=int, metavar="SECONDS", help="how long the migration may run")
    p.add_argument("--proposal-title")
    p.add_argument("--to", dest="rollback_to", metavar="RELEASE_ID",
                   help="rollback: go back to the image of this earlier release instead of the one served before")
    p.add_argument("--health-timeout", type=int, metavar="SECONDS",
                   help="how long the new revision may take to answer as healthy (30 to 1800; never shorter than the app's Startup time)")
    p.add_argument("--allow-unverified", action="store_true",
                   help="exit 0, not 17, when the release went through but SpokeOps could not check its health")
    _window_flag(p)
    _commit_flags(p)

    environment = sub.add_parser("environment", help="the Releases ladder: promote to the next environment").add_subparsers(
        dest="environment_command", required=True, metavar="SUBCOMMAND")
    p = leaf(environment, "promote", cmd_environment_promote,
             "promote what an instance runs to another environment, as a change a person approves "
             "(release promote moves traffic instead)")
    p.add_argument("--instance", required=True, help="the instance whose last applied run is promoted")
    p.add_argument("--to", required=True, metavar="ENVIRONMENT", help="the environment to promote into, such as staging")
    p.add_argument("--spoke", help="the target spoke's name or inventory id (default: the spoke tagged with that environment)")
    p.add_argument("--from-run", metavar="RUN_ID", help="promote the release of this run of the instance instead of its last applied run")
    p.add_argument("--override", action="append", metavar="KEY=value", help="an input value for the target environment only (repeatable)")
    p.add_argument("--overrides-file", help="JSON object of input values for the target environment only")
    _window_flag(p)
    _commit_flags(p)

    p = leaf(sub, "migrate", cmd_migrate, "run a database migration for an app")
    p.add_argument("--instance", required=True)
    p.add_argument("--commit", help="SpokeOps runs the SQL at this commit")
    p.add_argument("--image", help="your own migration image, by digest")
    p.add_argument("--command", dest="command_part", action="append", help="the image's command, one part per flag (use --command=VALUE)")
    p.add_argument("--arg", action="append", help="an argument for the image, one per flag (use --arg=VALUE)")
    p.add_argument("--env", dest="env_pair", action="append", metavar="KEY=value", help="a non-secret environment value for this run")
    p.add_argument("--target-version", type=int)
    p.add_argument("--when-database-ahead", choices=["refuse", "skip"])
    p.add_argument("--timeout-seconds", type=int, help="how long the migration may run")
    p.add_argument("--note")
    _window_flag(p)
    _commit_flags(p)

    migration =sub.add_parser("migration", help="migration commands").add_subparsers(dest="migration_command", required=True, metavar="SUBCOMMAND")
    for name, fn in (("get", cmd_migration_get), ("wait", _wait_cmd("migration")), ("approve", cmd_migration_approve),
                     ("reject", cmd_migration_reject), ("cancel", cmd_migration_cancel)):
        p = leaf(migration, name, fn)
        p.add_argument("id")
        if name == "approve":
            p.add_argument("--note")
        if name == "reject":
            p.add_argument("--reason", required=True)

    migrations = sub.add_parser("migrations", help="migration history").add_subparsers(dest="migrations_command", required=True, metavar="SUBCOMMAND")
    p = leaf(migrations, "list", cmd_migrations_list, "list an instance's migrations")
    p.add_argument("--instance", required=True)
    p.add_argument("--limit", type=int, default=50)

    events = sub.add_parser("events", help="event commands").add_subparsers(dest="events_command", required=True, metavar="SUBCOMMAND")
    p = leaf(events, "types", cmd_events_types, "list the event types, or read one")
    p.add_argument("name", nargs="?")
    targets = events.add_parser("targets", help="where events are sent").add_subparsers(dest="targets_command", required=True, metavar="SUBCOMMAND")
    leaf(targets, "list", cmd_targets_list)
    p = leaf(targets, "get", cmd_targets_get)
    p.add_argument("id")
    p = leaf(targets, "create", cmd_targets_create, "add a target")
    p.add_argument("--kind", required=True, choices=["webhook", "azure_pipelines_webhook", "github_dispatch", "commit_status"])
    p.add_argument("--display-name")
    p.add_argument("--url", help="https address (webhook, azure_pipelines_webhook)")
    p.add_argument("--event", action="append", help="an event type to send (repeatable)")
    p.add_argument("--environments", help="send only events of these environments, comma separated (default: all)")
    p.add_argument("--checksum-header", help="the header your Azure DevOps incoming webhook reads the checksum from")
    p.add_argument("--secret-env", help="the environment variable that holds the secret you chose (azure_pipelines_webhook)")
    p.add_argument("--repository", help="owner/name (github_dispatch)")
    p.add_argument("--repositories-file", help="JSON list of repositories allowed for commit statuses (commit_status)")
    p.add_argument("--secret-to-file", help="write the signing secret here with mode 0600, instead of printing it")
    p = leaf(targets, "update", cmd_targets_update, "change a target")
    p.add_argument("id")
    p.add_argument("--display-name")
    p.add_argument("--url")
    p.add_argument("--event", action="append", help="the event types to send (repeatable; replaces the list)")
    p.add_argument("--environments", help="comma separated; replaces the list")
    p.add_argument("--all-environments", action="store_true")
    p.add_argument("--status", choices=["active", "paused"])
    p = leaf(targets, "delete", cmd_targets_delete)
    p.add_argument("id")
    p = leaf(targets, "rotate", cmd_targets_rotate, "make a new signing secret")
    p.add_argument("id")
    p.add_argument("--expire-previous-hours", type=int, help="keep signing with the old secret too, for 0 to 24 hours")
    p.add_argument("--secret-to-file", help="write the new signing secret here with mode 0600, instead of printing it")
    p = leaf(targets, "ping", cmd_targets_ping, "send one test event")
    p.add_argument("id")
    deliveries = events.add_parser("deliveries", help="the delivery log").add_subparsers(dest="deliveries_command", required=True, metavar="SUBCOMMAND")
    p = leaf(deliveries, "list", cmd_deliveries_list)
    p.add_argument("target", help="the target id")
    p.add_argument("--state")
    p.add_argument("--cursor")
    p = leaf(deliveries, "redeliver", cmd_deliveries_redeliver, "send a delivery again")
    p.add_argument("id")

    webhook = sub.add_parser("webhook", help="for the receiver of an event").add_subparsers(dest="webhook_command", required=True, metavar="SUBCOMMAND")
    p = leaf(webhook, "verify", cmd_webhook_verify, "check the signature of an event you received")
    p.add_argument("--secret-env", required=True, help="the environment variable that holds the signing secret")
    p.add_argument("--id", required=True, help="the webhook-id header")
    p.add_argument("--timestamp", required=True, help="the webhook-timestamp header")
    p.add_argument("--signature", required=True, help="the webhook-signature header")
    p.add_argument("--tolerance", type=int, default=WEBHOOK_TOLERANCE_S, help="seconds the timestamp may differ from now (default 300)")
    p.add_argument("--body-file", help="read the body from this file instead of standard input")

    p = leaf(sub, "plan", cmd_plan, "show what a stack or instance file would change, without changing anything")
    p.add_argument("what", nargs="?", choices=["get"], help="get: read a plan that was made earlier")
    p.add_argument("id", nargs="?", help="the plan id, for get")
    p.add_argument("-f", "--file", action="append",
                   help="the stack or instance file; repeat it, or give a pattern like 'infra/*.stack.yaml', for more than one")
    _changed_flags(p)
    p.add_argument("--base-name", help="use this base name instead of the one in the file")
    p.add_argument("--no-wait", action="store_true", help="return when the plan is queued, without waiting for it")
    p.add_argument("--comment", choices=["auto", "github", "azure-devops", "none"], default="auto",
                   help="leave the plan on the pull request. auto: on a pull request build, where the job runs (default). "
                        "github posts only from GitHub Actions, azure-devops only from Azure Pipelines")
    p.add_argument("--comment-file", help="also write the plan's comment to this file")
    p.add_argument("--summary", choices=["auto", "none"], default="auto", help="auto: also show the plan on the job's summary page (default)")
    p.add_argument("--detailed-exitcode", action="store_true",
                   help="exit 0 for no changes, 40 for changes that apply on their own, 41 for changes that wait for a person, 42 for an apply that would be refused")
    p.add_argument("--commit", action="store_true", help="record the commit this job builds on the plan")
    p.add_argument("--commit-sha", help="the full commit sha to record, instead of the detected one")
    p.add_argument("--commit-repo", help="the repository to record: owner/name on GitHub, the repository id or name on Azure Repos")
    p.add_argument("--commit-provider", choices=["github", "azure_devops"], help="needed only outside GitHub Actions and Azure Pipelines")

    p = leaf(sub, "apply", cmd_apply, "apply a stack or instance file")
    p.add_argument("-f", "--file", action="append", required=True,
                   help="the stack or instance file; repeat it, or give a pattern like 'infra/*.stack.yaml', for more than one")
    _changed_flags(p)
    p.add_argument("--base-name", help="use this base name instead of the one in the file")
    p.add_argument("--plan", help="the plan this apply was reviewed against, or auto for the newest plan of this file's "
                                  "exact bytes. A changed file or stack is refused")
    p.add_argument("--review-plan", action="store_true", help="stop each run at its plan for a person to read")
    p.add_argument("--proposal-title")
    _window_flag(p)
    _commit_flags(p)

    preview = sub.add_parser("preview", help="per pull request environments").add_subparsers(dest="preview_command", required=True, metavar="SUBCOMMAND")
    p = leaf(preview, "up", cmd_preview_up, "create or update a preview environment")
    p.add_argument("--key", help="the preview's key, like pr-123 (default: pr-<number> of the pull request)")
    p.add_argument("--set", help="a curated Solution to deploy")
    p.add_argument("--stack-file", help="a stack file to deploy (JSON also works)")
    p.add_argument("--spoke", required=True, help="the target spoke's name or inventory id")
    p.add_argument("--ttl", help="how long it lives after its last update: 48h or 2d")
    p.add_argument("--override", action="append", help="role.key=value (repeatable)")
    p.add_argument("--exclude-role", action="append")
    p.add_argument("--tag", action="append", help=TAG_HELP)
    p.add_argument("--image", action="append", metavar="ROLE=IMAGE",
                   help="run this image for a member role, by digest or tag, without changing the file (repeatable)")
    p.add_argument("--comment", choices=["auto", "github", "azure-devops", "none"], default="auto",
                   help="with --wait, leave the preview's address on the pull request. auto: on a pull request build, where the job runs (default). "
                        "github posts only from GitHub Actions, azure-devops only from Azure Pipelines")
    _window_flag(p)
    _commit_flags(p)
    policy = preview.add_parser("policy", help="the workspace's preview policy (people only)").add_subparsers(
        dest="policy_command", required=True, metavar="SUBCOMMAND")
    leaf(policy, "get", cmd_preview_policy_get, "read the preview policy")
    p = leaf(policy, "set", cmd_preview_policy_set, "set the preview policy from a JSON file")
    p.add_argument("--file", "-f", required=True, help="a JSON file with the policy (enabled, spokeIds, defaultTtlHours, maxTtlHours, maxActive, namePrefix)")
    for name, fn, text in (("get", cmd_preview_get, "read a preview environment"), ("close", cmd_preview_close, "end a preview environment now")):
        p = leaf(preview, name, fn, text)
        p.add_argument("key", nargs="?", help="the preview's key (default: pr-<number> of the pull request)")
        p.add_argument("--key", dest="key_flag", help="the preview's key")
        if name == "close":
            p.add_argument("--comment", choices=["auto", "github", "azure-devops", "none"], default="auto",
                           help="update the preview's comment on the pull request: ending now, or with --wait, ended. "
                                "auto: on a pull request build, where the job runs (default)")
    p = leaf(preview, "list", cmd_preview_list, "list preview environments")
    p.add_argument("--status", help="only previews in this state, such as live")

    instance = sub.add_parser("instance", help="read instances").add_subparsers(dest="instance_command", required=True, metavar="SUBCOMMAND")
    p = leaf(instance, "get", cmd_instance_get, "read one instance")
    p.add_argument("id")
    p = leaf(instance, "list", cmd_instance_list, "list instances")
    p.add_argument("--name")
    p.add_argument("--blueprint")
    p.add_argument("--spoke", help="the spoke's name or inventory id")
    p.add_argument("--state")
    p.add_argument("--limit", type=int)
    p.add_argument("--after")

    spokes = sub.add_parser("spokes", help="read spokes").add_subparsers(dest="spokes_command", required=True, metavar="SUBCOMMAND")
    leaf(spokes, "list", cmd_spokes_list, "list the workspace's spokes")

    p = leaf(sub, "destroy-request", cmd_destroy_request, "ask for an instance or a stack to be removed; a person reviews it")
    p.add_argument("--instance", help="the instance to remove")
    p.add_argument("--base-name", help="the stack to remove, with --spoke")
    p.add_argument("--spoke", help="the stack's spoke, by name or inventory id")
    p.add_argument("--policy", choices=["strict", "cascade"], default="strict")
    p.add_argument("--ack", action="append", help="acknowledge a listed resource (repeatable)")
    p.add_argument("--note")
    _window_flag(p)

    leaf(sub, "action-run", None, argparse.SUPPRESS)
    return top


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------
_JSON_LOG_MARKERS = re.compile(r"##(?=(?:vso)?\[)", re.IGNORECASE)


def _emit(doc, out):
    """The answer as one JSON line. The line is the job log in a pipeline, and JSON leaves `##vso[`
    as it is, so the second `#` of a log marker is written as its JSON escape: the line decodes to
    the same document and the agent finds no command in it (v1-pipeline-5)."""
    clean = {k: v for k, v in doc.items() if not k.startswith("_")}
    line = json.dumps(clean, separators=(",", ":"), sort_keys=False)
    out.write(_JSON_LOG_MARKERS.sub(lambda m: "#\\u0023", line) + "\n")
    out.flush()


# ---------------------------------------------------------------------------
# (pip P1e) A canceled CI job: cancel what this command started, then exit 11
# ---------------------------------------------------------------------------
_STOP_SIGNALS = tuple(getattr(signal, name) for name in ("SIGINT", "SIGTERM") if hasattr(signal, name))


class _Stopped(BaseException):
    """The job stopped this command with SIGINT or SIGTERM while cancel-on-stop is on. A BaseException, so no
    handler for ordinary errors swallows it on the way to main."""

    def __init__(self, signum):
        super().__init__(signum)
        self.signum = signum


def cancel_on_stop_wanted(cfg, env, from_action):
    """--cancel-on-stop or --no-cancel-on-stop when given. Otherwise on in a GitHub Actions or Azure Pipelines job
    (or under the Action and the task), and off at a terminal, where Ctrl-C only stops the watching."""
    chosen = getattr(cfg, "cancel_on_stop", None)
    if chosen is not None:
        return bool(chosen)
    return bool(from_action) or in_pipeline_log(env)


def _on_stop(signum, _frame):
    for sig in _STOP_SIGNALS:
        signal.signal(sig, signal.SIG_IGN)  # the kill that follows is not ours to soften; one cancel is enough
    raise _Stopped(signum)


def _install_stop_handlers(state):
    previous = state.setdefault("stopHandlers", {})
    for sig in _STOP_SIGNALS:
        try:
            previous[sig] = signal.signal(sig, _on_stop)
        except (ValueError, OSError):  # not the main thread: the job's signal keeps its default
            pass


def _restore_stop_handlers(state):
    for sig, handler in (state.pop("stopHandlers", None) or {}).items():
        try:
            signal.signal(sig, handler if handler is not None else signal.SIG_DFL)
        except (ValueError, OSError):
            pass


def stopped_doc(ctx, stop):
    """The answer of a stopped command: one cancel, with no retry, of each thing this command started (never what a
    wait command only watched), all within STOP_CANCEL_BUDGET_S, then exit 11 with cancelRequested. A change whose
    last outcome waits for a person's approval is left as it is."""
    requested = False
    doc = {"exitCode": EXIT_CANCELED}
    deadline = _monotonic() + STOP_CANCEL_BUDGET_S
    read_back = _read_back_in_flight(ctx, deadline)
    started = list(getattr(ctx, "started", None) or []) if ctx is not None else []
    last = getattr(ctx, "last_outcome", None) if ctx is not None else None
    runs = [ident for kind, ident in started if kind == "run"]
    for kind, ident in started:
        if kind != "run":
            doc[{"cascade": "cascadeId", "migration": "migrationId"}[kind]] = ident
    if len(runs) == 1:
        doc["deploymentId"] = runs[0]
    elif runs:
        doc["deploymentIds"] = runs
    what = _started_words(started)
    if started and isinstance(last, dict) and last.get("result") == "awaiting_approval":
        message = "The job was stopped. The %s it started waits for approval, so it was left as it is." % what
    elif started:
        taken = missed = 0
        for kind, ident in started:
            op, name = CANCEL_OPS[kind]
            left = deadline - _monotonic()
            if left <= 0:
                missed += 1
                continue
            try:
                ctx.api.call(op, {"workspace_id": ctx.workspace(), name: ident}, body={}, budget=0, http_timeout=left)
                taken += 1
            except (ApiError, CliExit, Transport, OSError, ValueError):
                missed += 1
        requested = not missed
        message = ("The job was stopped, so SpokeOps was asked to cancel the %s it started." % what if requested
                   else "The job was stopped. SpokeOps could not be asked to cancel the %s it started: "
                        "cancel it in the portal." % what)
    elif read_back == "unread":
        message = UNREAD_ON_STOP_WORDS
    elif read_back == "left":
        message = LEFT_ON_STOP_WORDS
    else:
        message = "The job was stopped. This command had started nothing to cancel."
    if started and read_back in LAST_REQUEST_ON_STOP_WORDS:
        # An earlier request of this command started what was canceled; the one in flight when the stop came is not
        # known, so the stop says where to look for it.
        message = "%s %s" % (message, LAST_REQUEST_ON_STOP_WORDS[read_back])
    if read_back == "read" and started:
        doc["readBackByKey"] = True
    doc["error"] = error_body("STOPPED_BY_CI", message)
    doc["cancelRequested"] = requested
    if ctx is not None:
        ctx.warn(message)
    return EXIT_CANCELED, doc


#: (pcb WR, P6.1d) The requests whose answer names a run, cascade or migration it started. A stop that lands while one
#: is in flight sends it again under its own key, which reads the first answer back (or, when the first never
#: arrived, starts it), and the stop then cancels what that answer names. promoteToEnvironment is not one: its answer
#: is always a change that waits for a person, so sending it again could only open a change nobody asked for.
READ_BACK_ON_STOP = frozenset({
    "deployBlueprint", "redeployInstance", "deployStack", "createRelease", "promoteRelease", "rollbackRelease",
    "retryRelease", "migrateInstance", "applyStackFile", "upsertPreviewEnvironment",
})

#: The stop's words when the answer of the request in flight could not be read again in time.
UNREAD_ON_STOP_WORDS = ("The job was stopped while SpokeOps was answering, and the answer could not be read again in "
                        "time. Check the runs of this resource in the portal, and cancel the one it started.")
#: The stop's words when the request in flight may open a change for a person (--propose-if-required), so it is not
#: sent again: a stop never opens a change.
LEFT_ON_STOP_WORDS = ("The job was stopped while SpokeOps was answering. Check this resource in the portal: cancel the "
                      "run it started, or reject the change it opened.")
#: Added when an earlier request of the same command started something (an earlier file, a request sent before a
#: busy hold) and the request in flight was not read back, by why.
LAST_REQUEST_ON_STOP_WORDS = {
    "unread": "Its last request could not be read again in time: check the runs of this resource in the portal, and "
              "cancel the one it started.",
    "left": "Check this resource in the portal for its last request: cancel the run it started, or reject the change "
            "it opened.",
}


def _read_back_in_flight(ctx, deadline):
    """(pcb WR, P6.1d, W Later 4) When the stop landed before the answer of a request in READ_BACK_ON_STOP was read,
    send it again with the same key inside the stop's budget, so `started` names what it started. Returns "read",
    "unread" (it could not be read in time), "left" (it may open a change for a person, so it is not sent again), or
    None (nothing was in flight)."""
    if ctx is None:
        return None
    flight = getattr(ctx, "in_flight", None)
    ctx.in_flight = None
    # Read back whatever the command started before: a later file's request, or one sent again after a busy hold,
    # is what is in flight now, and its answer replaces what the command started, as a read answer does.
    if not isinstance(flight, dict) or flight.get("op") not in READ_BACK_ON_STOP:
        return None
    body = flight.get("body")
    if isinstance(body, dict) and str(body.get("ifProposalRequired") or "").lower() == "propose":
        # If the first never arrived, sending it again could open a change and ask people to approve it. The key
        # holds the body, so it can't be sent again with "fail" either.
        return "left"
    left = deadline - _monotonic()
    if left <= 0:
        return "unread"
    try:
        reply = ctx.api.call(flight["op"], flight["params"], body=flight["body"], key=flight["key"], budget=0,
                             http_timeout=max(0.5, min(left, left / 2.0)))
    except (ApiError, CliExit, Transport, OSError, ValueError):
        return "unread"
    answer = reply.body if isinstance(reply.body, dict) else {}
    if flight["op"] == "upsertPreviewEnvironment":
        answer = _preview_accepted(answer)
    _note_started(ctx, answer)
    return "read"


def _started_words(started):
    """What a stopped command started, in words: "run", "2 runs", "cascade and run"."""
    counts = []
    for kind in ("cascade", "migration", "run"):
        n = sum(1 for k, _ in started if k == kind)
        if n:
            counts.append(kind if n == 1 else "%d %ss" % (n, kind))
    return " and ".join(counts) or "work"


def _run(argv, env, state):
    """Parse and run. `state["cfg"]` is set as soon as the settings are read, so main can use them on a failure."""
    parser = build_parser()
    from_action = "action-run" in argv
    if from_action:
        i = argv.index("action-run")
        argv = argv[:i] + action_argv(env) + argv[i + 1:]
    args = parser.parse_args(argv)
    cfg = Cfg(args, env)
    state["cfg"] = cfg
    ctx = Ctx(cfg, env)
    state["ctx"] = ctx
    if cancel_on_stop_wanted(cfg, env, from_action):
        _install_stop_handlers(state)
    try:
        code, doc = args.handler(ctx, args)
    except ApiError as err:
        code = exit_for_api_error(err)
        say_api_refusal(ctx, err)
        doc = {"exitCode": code, "error": err.envelope}
    return code, doc


def main(argv=None, env=None, out=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    env = os.environ if env is None else env
    out = sys.stdout if out is None else out
    state = {}
    try:
        try:
            code, doc = _run(argv, env, state)
        except _Stopped as stop:
            code, doc = stopped_doc(state.get("ctx"), stop)
        finally:
            _restore_stop_handlers(state)
    except CliExit as stop:
        code, doc = stop.code, stop.doc
    except SystemExit as stop:
        return stop.code if isinstance(stop.code, int) else (0 if stop.code is None else 1)
    except KeyboardInterrupt:
        code = EXIT_CLI_ERROR
        doc = {"exitCode": code, "error": error_body("INTERRUPTED", "Stopped before it finished.")}
    except Exception as exc:  # a bug, not a user error: say so without leaking anything
        code = EXIT_CLI_ERROR
        doc = {"exitCode": code, "error": error_body(
            "CLI_ERROR", "The CLI hit an unexpected error (%s). Run it again with the same arguments, and report it if it repeats." % type(exc).__name__)}
    cfg = state.get("cfg") or _late_cfg(argv)
    allowed = code != EXIT_OK and code in cfg.allow_exit_codes
    if allowed:
        doc["exitCodeAllowed"] = True
    env_lines = doc.pop("_env_lines", None)
    raw_text = doc.pop("_raw_text", None)
    pre_lines = doc.pop("_stdout_lines", None)
    try:
        publish_outputs(cfg, env, doc, out)
    except OSError:
        pass
    if raw_text is not None:
        out.write(log_safe_block(env, raw_text))
        out.flush()
    elif env_lines is not None:
        # (4.5) An output value is text a member chose: in a job log its log markers are broken, as raw text's are.
        out.write(log_safe_block(env, "".join(line + "\n" for line in env_lines)))
        out.flush()
    else:
        for line in pre_lines or []:
            out.write(line + "\n")
        _emit(doc, out)
    return EXIT_OK if allowed else code


def _late_cfg(argv):
    """When parsing failed before a Cfg existed, a cheap one so the output flags still work."""
    class _Bare(object):
        github_output = "--github-output" in argv
        ado_output = "--ado-output" in argv
        allow_exit_codes = []
    return _Bare()


if __name__ == "__main__":
    sys.exit(main())
