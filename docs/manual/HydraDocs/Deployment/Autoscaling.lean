import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Autoscaling direct realization workers" =>
%%%
tag := "warm-worker-deployment"
%%%

Each {bpref "warm-pool-controller"}[warm pool] claimant owns one Deployment, one stable Service, and a desired target of `0` or `1` replica. A baseline setting, held grant, or {ref "warm-pressure-deployment"}[pressure rule] requests one replica; pending queue entries alone do not.

:::table +header
* * Controller
  * Responsibility
* * Queue
  * Checks placement against limits and charges grants (optional {ref "highs-placement-deployment"}[HiGHS] proposes placements).
* * Scaler
  * Controls replicas and launch gates; a Ready Pod alone does not guarantee available capacity.
* * Host Nix daemon
  * `max-jobs` bounds local builds; `cores` sets `NIX_BUILD_CORES`; Pod limits exclude delegated daemon builds.
:::

Assign distinct claimant numbers to workers and unrelated evaluators, checking retained grants before reuse. The {ref "cpu-arbitration-deployment"}[freeze and thaw controls] apply only to isolated managed builds.

# Prepare and install the pool

1. *Prerequisites:* x86-64 Linux, private cluster, Bash, Nix with flakes, GNU tar, jq, Helm, and kubectl. Ensure Service IP reachability from the ledger host and {ref "named-authority-deployment"}[protected listener] access from Pods.
2. *Provision:* Build the worker image, prepare the PostgreSQL queue/ledger and listeners, install the Helm chart with optional cache/inventory settings, and record Deployment UIDs and identities.
3. *Refresh and admit:* Enroll/refresh workers via `refresh-managed-warm` (or continuous `advertise-managed-warm` / `advertise-managed-warm-group`), which performs challenge-verified `RouteCheck` before updating the directory, then start the scaler.

:::table +header
* * Task
  * Primary command / mechanism
  * Safety invariant
* * Expand fleet slots
  * `hydra-managed-warm-setup-postgres --expand-group`
  * Preserves old placements, rejects duplicates, and bumps the fleet epoch once per change
* * {ref "warm-worker-refresh"}[Refresh worker route]
  * `refresh-managed-warm` / `advertise-managed-warm-group`
  * Requires matching challenge-verified `RouteCheck` before directory update
* * {ref "warm-worker-inspection"}[Inspect pool]
  * Read-only inspection commands
  * Reports desired replicas, observed Pod UID/readiness, gate state, and held charges
* * Recover worker loss
  * Fresh Pod with new UID and confirmed closure of prior instance
  * Unconfirmed live workers never reopen; charged slots persist across Pod rebind
* * Replace scaler
  * `scalerElection` (`electionQuietMs > intervalMs`)
  * Epoch-fenced writes and `resourceVersion` preconditions block delayed zero-replica patches
:::

Keep all writers fenced through expansion and every retry. The managed transaction commits before the lane switches; this is not live resizing. A busy cursor can abort a transaction with `55P03`. Check the fence, then retry the same plan, not a new enrollment. Recovery reads at most 64 completed predecessor edges per lane. Do not expand past that horizon while work, tickets or historical reads still require an older policy. Restore the original migration chain and evaluator history if either is missing. Use the returned per-lane targets. Different names can address one destination, but the shared scheduler requires identical service targets and the same ordered worker profiles and claimants across lanes. Keep the original local stores. Recovery checks the live roster and dispatch independently of the recorded alternatives. An old ticket can be delivered without granting newly added workers that job.

# Refresh an enrolled worker
%%%
tag := "warm-worker-refresh"
%%%

Run `refresh-managed-warm` (or continuous `advertise-managed-warm` / `advertise-managed-warm-group`) against the listener's instance-aware `RouteCheck` endpoint. Directory updates occur only after the challenge, history, claimant, and admitted instance match.

# Inspecting the warm pool
%%%
tag := "warm-worker-inspection"
%%%

Read-only inspection combines PostgreSQL ledger state (baseline, holds, cumulative grant count, gate epoch) with provider observations (Deployment UID, `resourceVersion`, desired replicas, and Ready Pod identity). Matching requires `desired = 1` and identical non-absent instance identity across both observations.

# Warming a standby under load
%%%
tag := "warm-pressure-deployment"
%%%

A dedicated `Baseline.Producer` samples CPU/memory allocation outside locks and serves 32-byte challenged `Baseline.Grpc` replies (`<= 16 KiB` protobuf). `Baseline.Relay` (`relayOnce`) verifies monotonic counters, nondecreasing UTC, strictly advancing elapsed end, and writes atomically (`<= 65,536` bytes) via temp-file rename. Pressure triggers standby activation only when the published interval meets duration, rate, age, and watermark bounds against active source demand.

# AWS / multi-host design
%%%
tag := "eks-worker-design"
%%%

On AWS/EKS or multi-host PostgreSQL clusters, `PostgresHostGroup` manages an elected host-group lifecycle controller:

* *Membership:* Duplicate member claimants are rejected; fence all writers externally through `--expand-group` and every retry. The plan checks the binding and roster, not an elected-epoch pin. A new expansion advances the epoch.
* *Fencing:* A successor fences prior epochs before mutating idle or closed gates; held claimants are never closed while charged.
* *Reopening:* Reconciliation reopens an unheld, non-draining gate only for a route-confirmed live `WorkerInstance`.

Minimal configuration (omitted `drainRequested` defaults to `false`, `quietMs` to `1000` ms, `allowDrain` to `true`, and `allowReopen` to `true`; `timeoutMs` and `expectedWorker` are optional; decode errors report indexed `members[i]: <field>` paths):

```
{
  "postgres": {
    "serviceFile": "/etc/hydra/pg_service.conf",
    "service": "hydra-managed"
  },
  "history": "000102030405060708090a0b0c0d0e0f",
  "wireHistory": "00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff",
  "scope": "ffeeddccbbaa99887766554433221100ffeeddccbbaa99887766554433221100",
  "pool": "warm-hosts",
  "resourceLimits": [{ "name": "cpu", "maximum": 1 }],
  "claimants": ["19"],
  "members": [
    {
      "claimant": "19",
      "host": "192.0.2.10",
      "port": 50070,
      "expectedWorker": "worker-19-boot-1"
    }
  ]
}
```

## Operator CLI reference

:::table +header
* * Command
  * Purpose
* * `hydra-scheduler-postgres inspect-managed-host-group CONFIG`
  * The `demand` object reads selected bindings, all nonterminal generations (including missing reservations), held charges, pulse and the directory in one primary statement. It refuses more than 4096 routes, including withdrawn or unconfigured rows. Without the bindings table, `demand` is null. Member gates and live probes are separate observations.
* * `hydra-scheduler-postgres register-managed-host-group CONFIG CLAIMANT INVOCATION [--no-advertise] [--once]`
  * Register a host-group member claimant and optional route advertisement.
* * `hydra-scheduler-postgres activate-managed-host-group CONFIG (--binding BINDING_FILE | CLAIMANT INVOCATION HOST PORT GENERATION DIRECTORY_REVISION ACTIVATION_TOKEN) [--once]`
  * Activate a reopened gate under exact token, generation, and directory revision.
* * `hydra-scheduler-postgres drain-managed-host-group CONFIG CLAIMANT [--once]`
  * Request draining of a host-group member claimant without closing held slots.
* * `hydra-scheduler-postgres recover-prejoin-managed-host CONFIG CLAIMANT (--host-termination PROVIDER INSTANCE PROOF | --never-admitted) [FALLBACK_CLAIMANT]`
  * Recover a pre-join host-group member using termination proof or never-admitted evidence.
* * `hydra-scheduler-postgres inspect-assignment-managed-warm-group CONFIG TRIGGER_ID [--single-selection]`
  * Inspect the active assignment for a registered trigger. Use `--single-selection` only for a dedicated registry with one trigger across scopes, one binding for its invocation and only generation zero. Strict mode brackets the assignment with the exact registration, refuses ambiguity without a fallback, and does not authorize a later write.
* * `hydra-scheduler-postgres replan-unused-managed-warm-group CONFIG TRIGGER_ID CLAIMANT [FALLBACK_CLAIMANT] [--require-replacement]`
  * Replan an unused warm-group assignment onto an eligible claimant.
* * `hydra-scheduler-postgres replan-quiesced-managed-warm-group CONFIG TRIGGER_ID CLAIMANT FALLBACK_CLAIMANT`
  * Replan a confirmed-quiesced warm-group assignment to a fallback claimant.
* * `hydra-scheduler-postgres replan-lost-managed-warm-group CONFIG TRIGGER_ID CLAIMANT VANISHED_ACTOR [FALLBACK_CLAIMANT] [--host-termination PROVIDER INSTANCE PROOF | --termination-evidence RAW]`
  * Replan a lost warm-group worker once host or process termination is evidenced.
* * `hydra-scheduler warm-pool ./pool.json --inspect`
  * Read-only inspection of the local SQLite warm pool state and charges.
* * `hydra-phase-collect --serve-baseline CONFIG IPv4:PORT`
  * Serve challenged 32-byte `Baseline.Grpc` CPU/memory telemetry samples.
* * `hydra-evaluation-reconciler-postgres --settle-grouped-successor CONFIG TRIGGER`
  * Settle the grouped successor independently of predecessor retirement. With `autoSettle: false`, roster repair can deliver an accepted ticket offline but leaves both evaluator holds for explicit settlement and retirement.
:::
