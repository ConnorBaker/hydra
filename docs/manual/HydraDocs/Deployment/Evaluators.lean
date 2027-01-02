import HydraEvaluationLaws.ReportReordering
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.History
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Remote evaluators" =>
%%%
tag := "remote-evaluator-deployment"
%%%

{ref "queue-recovery-deployment"}[Guarded recovery] requires {ref "journal-provisioning"}[journal provisioning]. Separate stores need derivation transfer between {ref "producer-cache-deployment"}[publisher] and {ref "named-authority-deployment"}[worker].

# Evaluation worker app

`nix run .#hydra-evaluator-worker -- ./evaluator.json [HOST:PORT]` serves native gRPC over h2c (default `127.0.0.1:50060`) using pooled `libsqlite3` (`HydraSqlSQLiteFfi`) or `libpq` (`HydraSqlPostgresFfi`). Configure `profiles` (`key`, `source`, `evaluationArgs`, optional `bindingDescriptor`).

* *Providers.* Iets is the default (`--deterministic-reports` strips volatile `stats` into `--stats-file` while streaming sorted prefixes). For `nix-eval-jobs`, pin its absolute path in both `bindingDescriptor.nixEvalJobs` and `remote.profiles[].nixEvalJobs`.
* *Managed evaluation.* Requires Linux systemd/cgroup v2, private `managedIets.directory`, `bindingDescriptor.managedExecution = "systemd-cgroup-v2"`, `remote.profiles[].managedExecution = true`, and a protected journal.

## Staging an evaluator source
%%%
tag := "evaluator-input-staging-deployment"
%%%

Pin `source` to `/nix/store/<hash>-<name>`, record `{narHash, narSize}` in both gateway and worker `inputArtifact`, and configure `inputStaging[]` (`profile`, `nix`, `nixStore`, `cache`). Fresh starts verify the cache and destination closure before launching; exact replays read the original attempt without re-transferring.

## Provisioning a protected evaluator journal
%%%
tag := "journal-provisioning"
%%%

Run `hydra-evaluator-worker --provision-journal ./evaluator.json` once and save the printed `hydra-journal-v1:<64 hex>` identity as `prelaunchAuthority`. Match it across registrations, routes, and `queue.json` (`enablePrelaunch: true`). Protected routes never fall back to legacy calls.

* *Shared PostgreSQL journal.* Use `postgresJournal` (`service`, `serviceFile`, `epoch`) and `--serve-postgres CONFIG HOST:PORT`. Assign unique `listenerInstance` IDs; inspect/drain one listener via `--inspect-listener` and `--drain-listener` before planned scale-down. Advance epochs only after independent fencing via `--advance-journal-epoch`.
* *Installation & resume.* Grouped `hydra-managed-warm-setup-postgres` installations write immutable precommitted intents (`hydra_installation_intent.precommitted`, pinning `(db, sysId, oid)`) before provisioning and receipts (`hydra_resource_reserved.installation_receipts`) before stdout; recover via `--recover-receipt` / `--inspect-installation` / `--continue-setup`.
* *Read-only grouped observations.* After installing both lanes, use `deploy/postgres/fleet-observer.sql` as each schema owner. Run `hydra-managed-warm-setup-postgres --inspect-fleet SERVICE_FILE` with the separate observer logins. Compare both journal identities, scopes, progress, balances and delivery tokens against independent records. The seven snapshots are local, not an atomic fleet check or permission to resume. See `deploy/postgres/README.md`.
* *Group budgets & successors.* Optional `evaluationGroupBudget` pools capacity across independent lanes (charging `max(demand(pred), demand(succ))` across atomic swaps); inspect via `--inspect-group-evaluation-budget`. Grouped prefix recovery and automatic delivery use `--install-managed-successors`, `--reserve-managed-successors`, `--visit-managed-successors`, `--resume-grouped-successor`, `--install-managed-successor-selection`, and `--select-grouped-successor` / `--repair-grouped-successor`.
* *Empty frontier.* For a grouped replacement with no earlier reports, resume and visit still check the replacement binding after Start and recheck dispatch. A match consumes no suffix and does not attest delivery. The separate selection step reads the first report. Replaying the same grouped reservation after expansion checks the recorded operation, token and predecessor history; it grants no fresh execution permission.
* *Shared invocation ownership.* Use the same ordered `invocationRange.ranges` (including owner names) with distinct checked owners on every lane of a shared scheduler, even without a pooled budget. Gateway routes sharing an evaluator journal or destination also need this separation.
* *Upgrade an existing pooled installation offline.* Stop and drain all old coordinators, evaluator-ledger writers and delayed submissions. Keep them excluded. Run `hydra-evaluation-reconciler-postgres --upgrade-group-budget CONFIG --writers-drained` for each pinned lane before restarting any writer. The flag asserts drainage; it does not establish it. The command installs vetoes, classifies old unissued rows and checks the pool limits. If interrupted, keep the pool offline and repeat. Investigate excess, mismatched histories or missing evidence; never erase a real charge to force the check to pass. Verify every lane and the common pool before resuming. Never mix old and new writers.
* *Recover one abandoned caller.* Read the successor operation and exact stage token from the budget inspection. With the original lane configuration, use `hydra-evaluation-reconciler-postgres --revoke-successor-lease CONFIG TRIGGER SUCCESSOR STAGE_TOKEN`. This excludes that submission even if the caller is merely delayed. On contention, uncertainty or a lost reply, inspect and retry that same token. `reconciled` is not proof of process exit or release. Check the remaining tokens, pairing and local comparison. Ordinary successors fund both assignments until independent retirement. Use a fresh token for a new attempt, never the vetoed one.
* *HA promotion & fresh-history boundary.* `hydra-postgres-promote --watch --auto-promote --fence-command CMD` refuses promotion whenever `replay_lsn != receive_lsn` or fence evidence is invalid. `registration-v2` / `scheduled-trigger-group-v2` establish a fresh-history installation boundary; `hydra-check-suite` dispatches VM verifier subcommands.

## Recording managed evaluation phases
%%%
tag := "managed-evaluation-telemetry"
%%%

Optional `managedIets.telemetry` (`profile`, `directory`, `systemctl`, `cgroupRoot`, `worker`, `workKey`, `intervalMs` 1–60000, `intervals` 1–65536) records `<command-nonce>.json` after checking systemd invocation ID and cgroup path around each reading ({bpref "queue-recording-forecast"}[observer]).

## Publishing derivations from a managed evaluator
%%%
tag := "producer-cache-deployment"
%%%

Optional `derivationPublication` (`nix`, `originStore`, `storeDir`, `cacheDirectory`, `secretKey`, `signer`, `profile`, `selections`, `timeoutMs`) stages signed derivations. SQLite publishes after confirmation; PostgreSQL requires `"publishBeforeAppend": true` to verify before offering the report. Repair missed exports via `hydra-evaluator-worker --repair-publication ./evaluator.json ./citation.json` or enable `"repairPublicationOnStartup": true`.

# Trigger registry listener

`nix run .#hydra-trigger-registry -- ./registry.json 127.0.0.1:50080` serves the {bpref "native-trigger-registry"}[trigger registry] over h2c (`hydra-trigger-registry-sqlite` / `-postgres` for single-client builds). Use `"colocatedGateway": true` for gateway-attached SQLite listeners, `remote.independentRegistry` + `admissionPolicy` for independent registration against a direct pool, and identical `invocationRanges` (inclusive `1..9223372036854775807`) for disjoint multi-owner allocation.

# Connecting the web gateway

Match `remote.evaluator` (authority, host, port, profiles) and `remote.registry` (SQLite or PostgreSQL); list older journals in `remote.retainedEvaluators`. Configure `remote.evaluationAdmission` for shared evaluator slots, `remote.reservations` for realization quotas, and `remote.publication` for retained colocated closures.

# Splitting one evaluation across hosts

`remote.shards` partitions pure, IFD-free evaluations via `iets --chunks COUNT --chunk INDEX --chunk-depth DEPTH` (`ParallelEvaluation.profileFor`, `remote.shardReplayReports` default 100,000 rows, optional `branchInventory` via `iets-with-branch-inventory`). Explicit replacement uses `replacements[]` on open, unreserved assignments across independent protected journals.

## Upgrade a retained SQLite shard registry
%%%
tag := "upgrade-shard-registry"
%%%

Stop older writers and seal checkers, then run the current SQLite registry opener once per retained database to create additional tables while preserving legacy receipts.

# Remote discovery correspondence

:::theorem "named-open-range-recovery" (parent := "deployment-refinement") (uses := "qualified-acknowledged-range, sqlite-report-admission") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.History.recovered, Hydra.Controller.NamedEvaluationMaterialization.Visit.Recovered.exactRequests, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.first, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.receipt")
Consider the sequential registration history for one named evaluation grant, for example unmarked single-report visits. Supply the journal openings and positions, successful admitted polls from an authenticated stream, prior-name reads and bounds, ordered registry effects (including any unanswered call that committed) and checkpoint outcomes. The saved receipts project to the ordered requests of a single scan of the committed prefix. The first selected answer retains its ordinal, parent key and evidence. An unpublished checkpoint need not mean the registration was absent.

The grant and descriptor are inputs to this history. An acknowledged append commits its per-grant checkpoint; it does not guarantee successful advancement of the separate sweep cursor. The deployed `openRounds` uses batch registration. A batch can commit a later intent even when an earlier conflict stops callbacks; the sequential history alone does not cover that case.
:::

:::proof "named-open-range-recovery" (uses := "report-registration-checkpoint, sqlite-report-admission")
Recover each page from its qualified relay and the absolute report ordinal. Replay the prior-name lookup over the durable prefix. Append only published visits to the saved receipts, retaining every positive registration in the registry history. Compare retries in their common continuation. For a first selected output this supplies the registry calls and membership used by {bpref "sqlite-held-service"}[direct launch]. That step still requires an actual grant, worker checks and Start. An unmarked page alone cannot establish the producer’s state at Start.

The batch SQLite fixture reopens the scheduler’s report sweep between pulls. It rejects stale, future, foreign, conflicting and misnumbered pages. Only the evaluator endpoint is scripted.
:::

:::theorem "keyed-checkpoint-submission" (parent := "deployment-refinement") (uses := "named-open-range-recovery") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.returned, Hydra.Controller.NamedEvaluationMaterialization.Visit.Registered.receipts, Hydra.Controller.NamedEvaluationMaterialization.Visit.SubmittedAs.encoded")
A returning sequential visit distinguishes an empty selection policy from a route with confirmed descriptor and assignment. For the registration pass with the supplied prior answers, the same parent calls supply the classified work and its keys. Given the actual submission, the fresh checkpoint evidence encodes those pairs in order, even if the journal then raises an error. This identifies the submitted bytes and keys, not a committed checkpoint or independent proof of the inventory.
:::

:::theorem "named-report-checkpoint-membership" (parent := "deployment-refinement") (uses := "sqlite-report-admission") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.History.polled_origin, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.saved_iff")
Consider one {bpref "sqlite-report-admission"}[authenticated history] with sequential registration passes and arbitrary page boundaries. Take any positive registration in that history, including one with a lost reply whose registry effect is known. The exact intent and key occur among the receipts of committed pages if and only if the checkpoint has passed the cited ordinal. The registry replays that key even when the checkpoint still excludes the row. Neither conclusion requires a seal or another successful read.

The cited registration pass starts at the final state of the poll that returned the first answer. The checked evidence links the cited ordinal either to an admitted live page or to the exact prefix of a retained pending page, including its marker. Its job and selected output supplied the original evidence. This depends on the assignment, authenticated prefix for every poll, prior-name lookup and registry and checkpoint outcomes. It establishes no ordering of unobserved rows or availability of later pages.
:::

:::proof "named-report-checkpoint-membership"
Find the registration in the ordered calls of a visit. The history’s poll and prefix premises give the absolute ordinal from the page index and prior checkpoint. A committed receipt must cite a committed row. Conversely, once that row is committed its name suppresses every later occurrence. The request must therefore belong to the committed prefix, where the registry fixes its exact key.

In the separate batch integration fixture `RegistrationPages.lean`, one page contains `x`, `x`, `y`. The first checkpoint fails after the three registrations for `x.dev`, `x.out` and `y.out`. Reopening one row at a time from the retained page commits both occurrences of `x` and then `y` without contacting the scripted producer. Before `y` is committed, the prior-name query returns the first `x` and no `y`. Range readback distinguishes the two `x` rows by a trailing space. All three registrations keep their original keys, ordinals and evidence. In a separate SQLite run, the three-row page carries a seal counting four rows. After the first append fails and the producer is replaced, the three admitted rows replay one at a time with the same marker. The unseen fourth predecessor row is refused even with that marker.
:::

:::theorem "remote-discovery-refinement" (parent := "deployment-refinement") (uses := "discovery-observation, reference-closure, report-delivery-refinement, report-registration-checkpoint, qualified-acknowledged-range, named-report-checkpoint-membership") (lean := "Hydra.Evaluator.ReportDelivery.State.exact_retention_iff, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.drained, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.polled_origin, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.saved_iff")
Starting empty, the receiver retains exactly the delivered events of one invocation despite omissions, retries and reordering if the markers agree, each position has at most one distinct row, each name has at most one distinct answer, and every delivered marker covers all delivered positions. In the attributed SQLite history each positive registration, even one known to have committed without a reply, traces to its admitted poll and first-occurrence row. Its key replays on either side of the checkpoint, but the receipt is saved exactly when the checkpoint passes its ordinal. At a drained seal the history accounts for the ordered scan. Registration alone does not promise availability at a consuming store.
:::

:::proof "remote-discovery-refinement" (uses := "report-inbox-exact-retention, sqlite-report-admission, fresh-admission-after-error, managed-warm-selection-recovery, absence-requires-coverage, named-open-range-recovery, qualified-acknowledged-range")
Use the {bpref "report-inbox-exact-retention"}[event compatibility criterion] for retention and position completeness. Use `History.polled_origin` to identify the admitted row and absolute ordinal, `History.saved_iff` for checkpoint membership and `History.drained` for the exhausted history. Do not infer a seal from an acknowledged prefix.
:::
