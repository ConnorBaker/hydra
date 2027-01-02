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

`nix run .#hydra-scheduler -- reconcile ./queue.json [--once]` serves one {bpref "durable-queue-admission"}[admission scope]. Set `"wakeOnRegistrationChange": true` to skip one poll wait on registration mtime changes, `"resourceLimits"` for named capacity (replacing scalar `slots`), and `"registrationPageSize": 1..256` for bounded round-robin scans.

## Retire a prepared SQLite offer
%%%
tag := "queue-retirement-deployment"
%%%

If a prepared call to A has no known comparison, that generation can exclude B even after capacity returns. Draining A, losing a reply, or observing no receipt does not authorize a different placement. Restore A or use the following explicit policy. Never delete the preparation or edit the grant tables to unblock the queue.

1. For a named queue, stop old issuers and use the same protected registration source, ledger, activation and configuration on all replicas. Set a nonempty `reportAuthority` label for {ref "scheduler-reports-deployment"}[admission reports]. From the report take the decimal request, generation and operation. Run `hydra-scheduler named-pins ./queue.json --proposal REQUEST GENERATION OPERATION` on the ledger host. This reads one pending first preparation; plain `named-pins` still prints only the two pins. Protect the output as carefully as the original work descriptor. It can contain sensitive inputs. An unsettled caller row can coexist with an authoritative comparison or retirement.
2. Independently check history, scope, owner, operation, and the entire charged descriptor. If authorized to fence that operation permanently, put the returned object under `withdrawals` in the queue configuration: `{"history":"…","scope":"…","calls":[…]}`. Preserve the original worker roster and registration scopes. The {bpref "named-retirement-preflight"}[preflight] checks all requested bindings. Effects then commit per operation, not as a batch. A racing grant can win; that leaves its dispatch and charge intact. The policy grants no permission to stop an execution or release a hold.
3. Run `hydra-scheduler reconcile ./queue.json --once`. Look for `"status":"retired"` at the `retirementLookup` or `withdrawal` stage for the exact call. A stage name alone does not identify the decision. A failed reply can hide a committed effect. Reopen the same history; retry with the original permission while it remains valid, or use the same pins with `"calls":[]` to recover decisions without authorizing new withdrawals. An empty list alone does not prevent retry of a still-live proposal. Neither a successful sweep nor the read-only selector confirms retirement. A distinct eligible alternative still needs a planning opportunity and a successful grant.

For a unit-slot queue the existing `withdrawals` array remains the only format; its entries contain `request`, `generation`, `operation`, `claimant` (canonical unsigned decimal strings) and `descriptor`. Do not pass a unit array to a named issuer. Once enabled, keep retirement-aware admission on every restart, even with no new permissions. The {bpref "named-retirement-adapter"}[adapter] retains caller rows and reads decisions for them on each sweep; `registrationPageSize` does not bound that work. This is not withdrawal of a subscriber, a joint-consumer claim or a granted assignment.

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

* *Seal unused attempt.* With a {ref "journal-provisioning"}[protected journal] and `enablePrelaunch`, `execute-evaluations` atomically binds and seals unused superseded attempts (or recovers committed receipts offline via `prelaunchJournal`). A Begin with zero reports is already occupied.
* *Replace interrupted evaluation.* `hydra-scheduler replace-evaluation ./queue.json ./replacement.json` charges a fresh successor attempt (same journal or independent `nextAt` journal) while keeping the predecessor charged until settled.
* *Retry sealed managed failure.* `hydra-scheduler retry-evaluation ./queue.json ./retry.json` transfers a failed managed grant after confirming whole-cgroup drain and matching join seal.

## Distinguish a wait from an interrupted effect

A pending assignment is not a PostgreSQL diagnosis. The legacy queue’s last reported “Sending inputs” phase can itself be stale. Record the attempt, step, operation, claimant, journal and backend before intervening. Use a separate read-only connection to the affected primary:

```
SELECT pid, application_name, state, wait_event_type, wait_event,
       xact_start, pg_blocking_pids(pid) AS blockers
FROM pg_stat_activity
WHERE datname = current_database() AND pid <> pg_backend_pid();
```

A PostgreSQL launch issuer reopening its pool can contend with a fresh grant. Even an existing index takes a table lock during `CREATE INDEX IF NOT EXISTS`. Use matching upgraded binaries for every opener: the launch binding must precede the tag index. Otherwise an opener waiting to alter the pool can block the grant that would let it proceed. Stop older openers before upgrade. An aborted transaction and a missing commit reply are different observations. Recover the latter by exact lookup on the protected history.

A blocked backend need not form a cycle. Look for a `40P01` victim in the database logs, distinguish lock refusal (`55P03`) and cancellation (`57014`), and check for client-pool exhaustion, store transfer and a missing writer separately. A snapshot without blockers does not rule out an earlier cycle. Use bounded lock waits appropriate to the installation. Retry only an aborted operation under its original identity. An unanswered commit requires authoritative readback or the supported exact retry.

An expiring pooled libpq read checks admission against its original monotonic deadline. It may miss a brief release. This is not a bound on ordinary writers, the CLI fallback or unresponsive external services. A managed launch can wait for the reservation pool even while controller reads succeed. A committed claim with no observed launch is different: an idle backend and a repeated Start do not retire the occurrence.

For an unanswered managed PostgreSQL claim on a persistent systemd or local worker, `CONFIG --retire-unentered CLAIM.json` is an explicit request to prevent entry permanently, not a status check. Use the matching `hydra-managed-warm-worker-postgres` or `hydra-managed-warm-worker-postgres-local` wrapper. Do not use this procedure for Pods, a lost or copied directory, a changed actor, a split history or possible independent execution.

1. Stop the listener. Keep its protected directory, ledger pin, decision files and writer intact. Exclude other maintenance and actor changes. Use the original `HYDRA_WORKER_INSTANCE` and service configuration. Every delayed executor must use the very same exclusive decision file before any work.
2. From the original authenticated dispatch, worker installation and consumed claim, supply one object containing exactly `request`, `generation`, `operation`, `claimant` (canonical unsigned decimal strings), `assignment` (a JSON natural number), `descriptor` (unchanged outer charged string), `history` (native pool), `wireHistory`, `scope`, `workerInstance`, `boundary` and `occurrence` (strings). Protect the file like the work descriptor. A cursor, guessed actor or matching numeric assignment alone is insufficient.
3. Run the wrapper with the configuration first and `--retire-unentered CLAIM.json` second. The supervisor checks the actor on the primary, arbitrates the physical decision, records exact closure and checks the original charge again. An already entered or joined execution needs its own ordinary recovery. On uncertainty preserve both histories; retry only that exact request under the original premises. If the gate changed after evidence but before release, use the admitted supervisor’s reconciliation on the same protected boundary. Do not re-enable the old actor merely to obtain a reply.
4. The confirmation concerns physical exclusion and the original hold, not completion, new placement or which caller released it. Check input cleanup separately after an uncertain reply, even without a diagnostic. A crash after release can skip cleanup entirely. Use `--retry-inputs PROFILE REQUEST GENERATION ASSIGNMENT` to retry that separate release. The generation may still need an independently authorized replan.

For input staging, check the protected Begin, source, last committed ordinal and seal. An occupied open attempt can outlive its capture service. Ordinary visits wait on an attributed open page. Grouped automatic routing still probes the original Start endpoint even when page reads work. Failure on a held page is not evidence that any particular producer stopped. Exact replay does not relaunch it, and prelaunch refusal cannot replace it. Use the supported replacement or fenced takeover with the required capacity and termination evidence. A failed RPC, elapsed time or a missing process listing is not authority to release a physical hold. Never clear a busy row, delete the binding or change a winner to force progress.

# Ad hoc build RPCs
%%%
tag := "local-build-ingress-deployment"
%%%

`nix run .#hydra-build-ingress -- ./ingress.json 127.0.0.1:50115` exposes `BuildIngress.Submit` (immutable token binding, exact retry) and `BuildIngress.Observe` (assignment, decision, and charge separately) for operator-approved builds against a named queue.
