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
  * Rejects overlapping, duplicate, or empty claimants; preserves existing members and bumps fleet epoch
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

* *Membership:* Duplicate member claimants are rejected; expansion uses `--expand-group` against the active elected epoch.
* *Fencing:* A successor fences prior epochs before mutating idle or closed gates; held claimants are never closed while charged.
* *Reopening:* Reconciliation reopens an unheld, non-draining gate only for a route-confirmed live `WorkerInstance`.
