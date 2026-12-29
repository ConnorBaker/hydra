# Grouped PostgreSQL deployment

This is the application interface for two `registration-v2` jobsets, two
physical evaluation journals and one shared realization fleet. Install one
revision throughout. No provider SDK, cloud administrator login or Kubernetes
context is required by the application initializer. This is not the older
`hydra-init-two-hosts` greeting or a migration from an existing installation.

## Pick the boundary

- **One provisioning host with all seven application connections:** use the
  coordinated CLI below. The `plan.json` file names the configuration, not
  passwords. Preserve the original file and private state outside the
  databases. Running the CLI does not start application processes.
- **Split identities:** use Hydra's [service configuration](model/README.md)
  and the individual commands below through the site installer. Do not pool
  credentials on an application host to run the single-host example. Do not
  switch installation protocols or try to convert one set of receipts to the
  other. The [cloud examples](https://github.com/ConnorBaker/hydra-examples)
  demonstrate SSH and Kubernetes transports with independent identity checks.

## Prepare a fresh installation

Use PostgreSQL 18 with an authenticated writer. Exclude competing provisioning,
DDL, restore, failover and runtime writers. A DBA can run
[bootstrap-grouped.sql](../postgres/bootstrap-grouped.sql) via `psql -XqAtw`
from `postgres` as the temporary `hydra_admin` login with CREATEDB and
CREATEROLE. Supply new, protected `HYDRA_CONTROL_PASSWORD`,
`HYDRA_WORKER_PASSWORD`, `HYDRA_EVAL_A_PASSWORD` and `HYDRA_EVAL_B_PASSWORD`
only to that process. Require exit zero **and** `initialized`, then verify
logins, remove the temporary administrator's access and check sessions. A
refusal or missing reply is not permission to repeat DDL. This is a fresh-only
script, not a transaction spanning seven databases.

Use a private, absolute `PGSERVICEFILE` (mode 0400 or 0600) with explicit
host, port, dbname, user, password and verified TLS for each service. Use
`hydra_control` on `source_a`, `ledger_a`, `source_b`, `ledger_b`, `managed`;
`hydra_eval_a` and `hydra_eval_b` on `journal_a` and `journal_b` respectively.
Service names equal database names. Use role-specific files at the same
logical path for the running services: in particular, `hydra_worker` only
on `managed`. Protect the route and the file throughout. Do not put credentials
in Nix expressions, application configuration, command lines or Helm history.

From the Hydra checkout on Linux, use a private directory **outside** it:

```bash
set -eu
umask 077
: "${SITE:?absolute private installation directory outside this checkout}"
export PGSERVICEFILE="$SITE/pg_service.conf"
nix build --no-link .#hydra-fleet-initialize .#hydra-fleet-observe
nix run .#hydra-fleet-initialize -- --help
# Generate a candidate only. Adjust endpoints, systems, sources, public
# trust bindings, installation name and actor before approving plan.json.
nix-instantiate --eval --strict --json deploy/grouped/example.nix \
  --argstr serviceFile "$PGSERVICEFILE" > "$SITE/candidate.json"
```

[example.nix](example.nix) uses paired physical slots and shared initial routing;
use `--arg sharedEvaluation false` for independent initial evaluators. It does
not provision DNS or job files. Review `settings.spec.workerSystems` against the
actual builders and job platform (default x86_64-linux). Publish the approved
plan exactly once. Use local storage supporting exclusive file creation,
hard links, locking and durable sync. Back up the entire directory, including
the original `.lock` and every intent and receipt; never manufacture files.

```bash
mkdir -m 0700 "$SITE/state"
nix run .#hydra-fleet-initialize -- initialize "$SITE/plan.json" "$SITE/state"
```

Alternatively, use `prepare` **instead of** `initialize` to pause after lane A,
verify its result, then `resume` with the same arguments. A complete result
has `record` and `roster`. Each writer requires a verified fresh prefix,
create-only intent and exclusive administration. There is no automatic retry
of a writer whose outcome is uncertain.

## Interrupted operations and recovery

| Command (before `PLAN STATE`) | Contract |
| --- | --- |
| `initialize` / `prepare` | Fresh state and databases only. Validate both journal and setup templates before effects. |
| `resume` | Original actor and plan. Advance an unstarted step after live checks. For a committed journal or setup whose reply was lost, restore only the original reply and **stop** with `step` and `receipt`. Inspect before resuming again. |
| `recover` | Read only. Return the verified prefix or complete record; a reader need not be the original actor. Never publish a missing receipt or start a writer. |
| `restart` | Read only. Verify the original actor, sealed installation, current bindings and roster. |
| `replace` | Read only. Takes an additional `FENCE` file. Check a different actor against the original sealed installation and an independently authenticated fence. |

The fence object must contain exactly `installation`, `original`, `replacement`,
`fingerprint` (the record's `safety_fingerprint`) and `quiescent: true`. Acquire
and authenticate these facts **outside** the CLI. A JSON file is not proof of
termination. No command transfers a charge, authorizes service startup, restores
a backup or admits a replacement worker. Before activating services, compare the
[restricted observer](../postgres/README.md) with the independent progress floor,
review outstanding charges and effects, and verify writer exclusion. Equal
bindings alone cannot distinguish a stale backup or independently writable clone.

Journal provisioning for the coordinator retains an operation tag and the
original canonical request in the same transaction as the generated authority.
A read can recover that response, never select the authority of a new journal.
Setup and attachment use the native installation inspector and receipt lookup.
A managed precommit can exist **before** B's databases change. A precommit
without a completed receipt requires separate, explicit reconciliation against
the original intent; do not rerun the initial command, discard evidence or
recreate a database. A roster with a missing completion witness is not
recoverable from scope alone. Halt and reconcile.

## Install the services

- **NixOS:** import `hydra.nixosModules.grouped-fleet` and configure
  `services.hydra-grouped-fleet` on each [host](../../nixos-modules/grouped-fleet/README.md).
  The site supplies the protected host checkpoint, credentials, actual
  inventory and network access. Workers do not implicitly start at boot.
- **Kubernetes:** build `.#hydra-fleet-controller-image` (node Nix store) or
  `.#hydra-portable-fleet-controller-image` (Pod-local Nix),
  `.#hydra-fleet-worker-image` and `.#hydra-grouped-chart`. Publish the
  [images](image/README.md) to the approved registry, verify their digests
  and supply them to the [workload renderer](kubernetes/README.md). Use the
  [Helm 4 chart](../helm/hydra-grouped/README.md) for checked serial releases.
  Do not put one-shot writers in Helm hooks. Workers require real, independently
  retained Deployment UIDs; a release revision cannot authorize a new claimant.

For a split-login deployment, `hydra-fleet-initialize ACTION REQUEST` exposes
`journal-a`, `journal-b`, `setup-a`, `setup-b`, `recover-a`, `recover-b` and
`install-rosters`. The [control image](image/README.md) also exposes the
combined `bootstrap-fleet-a-v1` and `bootstrap-fleet-b-v1` writers. These are
**stage primitives**, not alternate coordinator commands. Before issuing the
first writer, the combined bootstrap checks both lanes’ setup targets and
`install-rosters` checks both configurations, including local budget and
history constraints. These checks cannot confirm live database bindings,
pool membership or service credentials. A later refusal can still leave a
partially installed prefix. Require a durable
create-before-dispatch barrier on the transport, authenticate each request and
reply, verify both physical journals and the A prefix before attachment, then
verify unused histories before the roster. Retain the exact witness and do
not replay an interrupted command. A stage process cannot see the site's
transport journal or infer a missing response.

[Lean policy](../../packages/control/queue/core/HydraQueue/Installation.lean)
characterizes the decisions under those premises. Filesystem durability,
provider observations, the split-login transports, and complete concurrent
PostgreSQL correspondence are not established by that theorem. Check the
packaged behavior separately with `nix build --no-link
.#checks.aarch64-linux.grouped-installation .#checks.aarch64-linux.grouped-fleet
.#checks.aarch64-linux.grouped-helm` (substitute `x86_64-linux` on Intel/AMD).
