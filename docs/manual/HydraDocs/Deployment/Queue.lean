import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Headless and browser queues" =>
%%%
tag := "headless-admission-deployment"
%%%

The scheduler admits registered work. Run `nix run .#hydra-headless-example` on trusted Linux for the fixed greeting, `hydra-run schedule|agent` for a single output, or `POST /api/v1/jobsets/<project>/<jobset>/trigger` on the {ref "local-scheduled-comparison"}[loopback gateway] for browser queues.

# Configuring reconciliation
%%%
tag := "reconciliation-deployment"
%%%

`nix run .#hydra-scheduler -- reconcile ./queue.json [--once]` serves one {bpref "durable-queue-admission"}[admission scope]. Set `"wakeOnRegistrationChange": true` to skip one poll wait on registration mtime changes, `"withdrawals": []` for retirement-aware admission, `"resourceLimits"` for named capacity (replacing scalar `slots`), and `"registrationPageSize": 1..256` for bounded round-robin scans.

# Admitting retained PostgreSQL work
%%%
tag := "postgres-ordinary-admission-deployment"
%%%

`nix run .#hydra-scheduler-postgres -- reconcile ./issuer.json --once` admits work on a provisioned ordinary named pool using two fixed writable libpq primaries (`registry` and `ledger`) with saved hexadecimal identities (`evaluationOrigin`, `realizationOrigin`, `ledgerHistory`).

## Serving independently scheduled PostgreSQL jobsets
%%%
tag := "managed-jobset-portfolio"
%%%

Combine single-jobset configs under `remote.managedWarmQueues` (with `remote.readinessBudgetMs`, default 300 ms). `GET /api/v1/ready` returns 200 if at least one scope reports within budget; `GET /api/v1/jobsets/PROJECT/JOBSET/{ready,operations}` probes one scope.

# Scheduling a browser trigger
%%%
tag := "named-queue-deployment"
%%%

Configure `remote.namedQueue` (`ledger`, `pool`, `resourceLimits`, `evaluationPlacement` or `evaluationPlacements`) on the gateway and match `registrations`, `ledger`, `pool`, `resourceLimits`, `evaluationScopes`, `evaluators`, `materialization`, and `realizationWorkers` in `queue.json`. Optional `resultWorkers` reads winning worker `outputPath` values within a one-second shared budget per request.

## Check worker eligibility before granting
%%%
tag := "queue-eligibility-deployment"
%%%

Enable `realizationEligibility` (`nix`, `nixStore`, `workers[]` with `launchScopes` and optional `metadataStore`) on every named issuer. Each batch caches up to 256 derivation documents (8 MiB UTF-8) before capacity planning and `workerLocality` probes.

## Enroll and drain a worker
%%%
tag := "executor-operator"
%%%

Add `"executorDirectory":{"psql":"/absolute/path/to/psql"}` to `queue.json` and manage routes via `hydra-scheduler directory ./queue.json {provision|show|register|drain|withdraw}`.

## Initialize the ledger and run the scheduler loops
%%%
tag := "queue-loops-deployment"
%%%

Initialize with `hydra-scheduler reconcile ./queue.json --once`, then run continuous loops `reconcile`, `execute-evaluations`, and `execute-realizations`. Tune `evaluationBatch`/`realizationBatch` (1–32, default 8) and `materialization.reportPage` (1–256, default 32). Dedicated headless SQLite queues can register joint output families via `{"joint":[...]}` and execute them with `--joint --once` against a `--serve-joint` worker.

## Release capacity after execution
%%%
tag := "queue-settlement-deployment"
%%%

`trustDirectSuccess` defaults to `false` (enable only when direct success covers all descendants). Managed workers require whole-attempt settlement; `ledger.terminalJoinedFailure` allows retiring exact retained nonzero exits. Unused/superseded holds may release even while an old worker route is offline.

## Offering a choice of evaluator journals
%%%
tag := "evaluation-alternatives"
%%%

Replace `evaluationPlacement` with nonempty `evaluationPlacements` (distinct `authority`, `worker`, `operation`). List every eligible authority once across `remote.evaluator`/`remote.retainedEvaluators` and match `queue.json` `evaluators` with `enablePrelaunch = true`.

# Scheduler reports
%%%
tag := "scheduler-reports-deployment"
%%%

Set `reportAuthority` for versioned JSON Lines admission reports on stdout (diagnostics on stderr), joined on `authority`, `pool`, `request`, `generation`, and `operation`. Configure at most one comparison input (`forecast`, `recordingForecast`, `localityForecast`, or `workerLocality`); planning events record `phaseAdvice` outcomes (`unavailable`, `declined`, `preserved`, `changed`).

# Recover an evaluation attempt
%%%
tag := "queue-recovery-deployment"
%%%

* *Seal unused attempt.* With a {ref "journal-provisioning"}[protected journal] and `enablePrelaunch`, `execute-evaluations` atomically binds and seals superseded zero-report attempts (or recovers committed receipts offline via `prelaunchJournal`).
* *Replace interrupted evaluation.* `hydra-scheduler replace-evaluation ./queue.json ./replacement.json` charges a fresh successor attempt (same journal or independent `nextAt` journal) while keeping the predecessor charged until settled.
* *Retry sealed managed failure.* `hydra-scheduler retry-evaluation ./queue.json ./retry.json` transfers a failed managed grant after confirming whole-cgroup drain and matching join seal.

# Ad hoc build RPCs
%%%
tag := "local-build-ingress-deployment"
%%%

`nix run .#hydra-build-ingress -- ./ingress.json 127.0.0.1:50115` exposes `BuildIngress.Submit` (immutable token binding, exact retry) and `BuildIngress.Observe` (assignment, decision, and charge separately) for operator-approved builds against a named queue.
