import VersoManual
import VersoBlueprint

open Verso.Genre Manual
open Informal


#doc (Manual) "Design review" =>
%%%
tag := "design-review"
%%%

A replacement must preserve the observations promised to callers. These checks compare upstream Hydra with the Lean contracts and identify failure cases for the {ref "distribution-study"}[backend comparisons].

# Which evaluation does a job belong to?

## Triggers and inputs

:::table +header
* * Observation
  * Failure case
  * Required distinction
* * Revision
  * Upstream pushes (`subprojects/hydra/lib/Hydra/Controller/API.pm`) update one jobset timestamp and can coalesce before the evaluator (`subprojects/hydra-evaluator/src/evaluator.rs`) runs in [NixOS/hydra](https://github.com/NixOS/hydra).
  * Evaluating every revision requires durable occurrences and snapshots.
* * Recheck
  * After reply loss, gateways with independent registries can allocate the same attempt number.
  * Distinct retained operations prevent report confusion. Progress needs shared or disjoint allocation.
* * Inputs
  * The upstream fetcher (`subprojects/hydra-evaluator/src/fetcher.rs`) resolves inputs. The reuse check (`subprojects/hydra-evaluator/src/evaluate.rs`) uses a space-joined argument encoding (`subprojects/hydra-evaluator/src/nix_eval_jobs.rs`).
  * One `--argstr a` value of `x --argstr b y` collides with two arguments for `a` and `b`.
:::

The Lean {bpref "absence-requires-coverage"}[citation model] distinguishes reuse of compatible typed inputs with provenance from a fresh evaluation after observation. The {bpref "native-trigger-registry"}[durable sweep] recovers registered work after transient evaluator failure. Full {bpref "jobset-gateway-exchange"}[gateway correspondence] is proved in Lean under its stated transport and authority assumptions.

## Reported, missing or unknown

* *Positive.* Upstream Hydra collects (`subprojects/hydra-evaluator/src/nix_eval_jobs.rs`) before ingestion (`subprojects/hydra-evaluator/src/ingest.rs`). [Iets](https://github.com/numtide/iets) can register (`src/jobs/instantiate.rs`) and emit (`src/jobs/emit.rs`) jobs early. Overwriting an admitted binding breaks the {bpref "discovery-observation"}[stability law] that supports early builds.
* *Absent.* A parser (`subprojects/hydra-evaluator/src/nix_eval_jobs.rs`) may drop malformed records. An Iets chunk may miss another chunk’s ancestor failure. Even preserving jobs and coverage sets can {bpref "absence-requires-coverage"}[invalidate an earlier absence]. For partitioned discovery, absence requires {bpref "sqlite-static-shard-recovery"}[shard results] covering the original scope and effective context.
* *Historical.* After repointing a build (`subprojects/hydra-evaluator/src/queries.rs`), its current derivation can differ from the reported one. The {bpref "membership-history"}[history law] preserves the discovery.

# Who can start or stop work?

## Placement and admission

Upstream combines graph admission (`subprojects/hydra-queue-runner/src/state/mod.rs`) with worker capacity (`subprojects/hydra-queue-runner/src/state/machine.rs`). Lean separates three checks.

* *Identity.* The {bpref "validated-placement-candidates"}[controller] derives the plan and call map from common offers. An unrelated map can dispatch the wrong generation.
* *Feasibility.* Two pools can offer the last slot. The {bpref "durable-queue-admission"}[grant authority] rechecks {bpref "worker-execution-authority"}[shared capacity]. The {bpref "scoped-capacity-composition"}[capacity law] combines disjoint loads against one baseline. {bpref "scoped-capacity-composition"}[Separate peaks] hide overlap or shared quotas.
* *Policy.* Planners can omit feasible work. Concurrent {bpref "configuration-edit-composition"}[configuration changes] may remove a worker while raising its limit. Specify delegated settings and whether omission deletes or preserves each one.

## Withdrawal and physical execution

The upstream web command (`subprojects/hydra/lib/Hydra/Helper/Nix.pm`) cancels a logical build. The queue runner (`subprojects/hydra-queue-runner/src/state/queue.rs`) checks surviving dependents before attempting to abort a shared step. A worker (`subprojects/hydra-builder/src/state.rs`) can finish despite reply loss.

Lean cancellation during polling signals readers to stop. The launcher fixture checks evaluator reaping and process group shutdown after `SIGTERM` during evaluation. Delegated daemons can survive. Capacity release needs quiescence evidence beyond a {bpref "worker-control-exchange"}[worker session] reply under the {bpref "controller-worker-trace-refinement"}[controller trace] and {bpref "worker-settlement-quiescence"}[execution assumptions].

## Measured use and scheduling priority

* *Accounting.* Upstream combines recent elapsed time and shares (`subprojects/hydra-queue-runner/src/state/jobset.rs`) with other ranking signals (`subprojects/hydra-queue-runner/src/state/step_info.rs`). Adding 10 s then 20 s at one timestamp charges 30 s in its accumulator (`subprojects/hydra-queue-runner/src/state/jobset.rs`) but records only 20 s for expiry. Expiry leaves 10 charged.
* *Conservation.* Distinct attempt keys and fixed charges make {bpref "usage-conservation"}[replay] agree with rebuilding the window. The {bpref "usage-conservation"}[physical accounting law] requires complete history, matching windows and classes, faithful readings and charges summing to each reading. The {bpref "usage-conservation"}[conservation theorem] is proved in Lean under those premises; establishing them and defining owner shares remain deployment responsibilities.
* *Fairness.* Inherited priority leaves payment and waiting bounds unspecified. Trace an obligation from submission. Visiting every roster entry can miss an unlisted caller; a {bpref "admission-call-exclusions"}[pending preparation] can exclude another routed placement for that generation. The {bpref "scheduler-progress"}[admission results] require specific opportunities, not just successful sweeps.

# What can a downstream user install?

## One realization and one receiving observation

:::table +header
* * Claim
  * Necessary check
  * Counterexample
* * Compatible outputs
  * Fix one realization or establish the {bpref "realization-witness"}[exact criterion for independent queries].
  * Independent reads can yield {bpref "mixed-output-counterexample"}[a pair no build produced]. Three realizations supplying different pairs cover every pair without covering the triple.
* * Installable outputs
  * Apply the {bpref "reference-closure"}[closure test] to the complete reference graph.
  * Even {bpref "reference-closure"}[all roots can exist] while a dependency is missing.
* * Simultaneous availability
  * The {bpref "reference-closure"}[union law] fixes one receiving observation.
  * Losing one output before acquiring another defeats {bpref "retained-selection-transfer"}[joint availability] despite two positive replies.
:::

For generated derivations (`subprojects/crates/db/src/connection/resolve.rs` in [NixOS/hydra](https://github.com/NixOS/hydra)), {bpref "accepted-realization-substitution"}[dependent lookup] follows answers within the same witness. Interpreting Nix reports is covered by the {bpref "nix-static-terminal"}[provider refinement] under its stated assumptions.

## Publication after a crash

Upstream direct transfer (`subprojects/hydra-builder/src/state.rs`) and the uploader (`subprojects/hydra-queue-runner/src/state/uploader.rs`) move artifacts. Finishing an upload attempt can release work without {bpref "store-retention-release"}[availability]. A crash between enqueue and the local snapshot requires reconstructible or durable obligations per occurrence and destination.

GC roots (`subprojects/hydra/script/hydra-update-gc-roots`) protect one store. A {bpref "nix-retention-registry"}[retention binding] must survive replacement and respect release even during late installation. Endpoint samples miss intervening loss. Changed trust can invalidate unchanged bytes.

# Which observations survive a reconnect?

## Completion and notifications

* *Completion.* Callers can request a realization (`subprojects/hydra-ad-hoc/src/submit.rs`) without a jobset. The upstream listener (`subprojects/hydra-ad-hoc/src/waiter.rs`) reconciles pending waiters on reconnect but loses them on process death. The Lean {bpref "recover-committed-completion"}[completion protocol] requires recoverable request identity and committed history.
* *Delivery.* Scanning unfinished work (`subprojects/hydra-queue-runner/src/state/mod.rs`) recovers missed job arrivals but can miss cancellations and priority changes. A live status hint (`subprojects/hydra-ws/src/pg_listener.rs`) prompts rereading. A plugin (`subprojects/hydra/script/hydra-notify`) can act before acknowledgment. Track each occurrence and destination.

## Session state and permission

Replica login requires recovery of the upstream web session’s (`subprojects/hydra/lib/Hydra.pm`) OIDC challenge plus provider and expiry checks (`subprojects/hydra/lib/Hydra/Helper/OIDC.pm`). For restart and cancellation (`subprojects/hydra/lib/Hydra/Controller/Build.pm`), record authorization and revocation policy. The upstream jobset editor (`subprojects/hydra/lib/Hydra/Controller/Jobset.pm`) checks parent project permission for dynamic commands. Cross-key interference remains possible under the {bpref "configuration-edit-composition"}[partial edit law].

## Historical success and release

* *History.* The {bpref "discovery-observation"}[membership model] records positive history. A successful build (`subprojects/hydra/lib/Hydra/Controller/Build.pm`) can outlive outputs. Upstream jobset deletion (`subprojects/hydra/lib/Hydra/Controller/Jobset.pm`) removes builds and evaluations. Attempts can overwrite the same log (`subprojects/hydra-queue-runner/src/state/mod.rs`). Each query needs a retention period.
* *Release.* Upstream success selection (`subprojects/hydra/lib/Hydra/Schema/Result/Builds.pm`) takes the highest successful build ID per active jobset, job and system. Revision-specific release needs stronger evidence. Ingestion (`subprojects/hydra-evaluator/src/ingest.rs`) may omit an unmatched constituent. Only an independent inventory lets the {bpref "finite-jobset-verdict"}[manifest check] detect a missing build and edge together. This is formalized by {bpref "finite-jobset-verdict"}[release policy correspondence].

# Which checks compose?

* *Evidence.* The {bpref "finite-support-characterization"}[applicative law] combines fixed demands in one context. Use {bpref "finite-support-characterization"}[bind] for dependent demands. Requiring every natural-number fact is monotone without finite support. The {bpref "finite-support-characterization"}[continuity criterion] characterizes finite support.
* *Order.* Mathlib’s `List.traverse_append` preserves order. Swapping failures may change the first `Except` diagnostic. Successive {bpref "report-inbox-exact-retention"}[delivery histories] compose through the intermediate state, including early markers. {bpref "report-inbox-exact-retention"}[Reordering] requires compatibility. Offer order affects a {bpref "snapshot-placement-validation"}[greedy plan]. A {bpref "snapshot-placement-validation"}[last-slot race] requires revalidation.
* *Progress.* Deadlock after a request can preserve {bpref "trace-equivalence-allows-deadlock"}[finite traces] because successful exchanges share that prefix. Beyond {ref "protocols"}[projections], a {bpref "backend-response"}[response promise] needs evidence about maximal executions under explicit fairness and failure assumptions.

# Package boundaries under substitution

Read the operation and its callers before moving a dependency. Import counts locate the edge. A replacement tells us which part of the dependency belongs in the contract.

:::table +header
* * If we replace
  * Preserve this behavior
* * The evaluator
  * Keep attributed jobs, diagnostics, and coverage comparable. Jobset consumers need those observations. Iets process management and shard ownership rules belong with that provider.
* * The planner
  * Planners may choose different feasible offers. Validate the plan and recover grant calls from the same snapshot. The {bpref "durable-queue-admission"}[caller] checks eligibility. The authority checks capacity and the expected assignment at reservation. Replays must preserve existing grants.
* * The completion authority
  * Preserve the exact winning assignment and receipt across restart. Keep reservation and discovery ports above the PostgreSQL and SQLite adapters. Provider-specific proofs state the writer and transaction assumptions.
* * The destination
  * Preserve selection, references, and usability at the observation. A recorded receipt can survive loss of the live root. Carry receiving scope across replay and check current retention separately.
* * The supervisor
  * Preserve launch identity and quiescence evidence. Keep Nix realization, Linux process control, and Kubernetes activation in the adapters that establish those facts.
:::

# Parallel work and independent review
%%%
tag := "parallel-review"
%%%

1. *Assign.* Record each change and integration, owner, independent reviewer, claim and observable acceptance check in a shared register.
2. *Challenge.* Before reading code, vary backend or order. Remove a premise. Check positive and unresponsive runs. A guarantee for prepared work holds vacuously if nothing prepares. Construct one history satisfying the premises together. Apply the cited theorem to it, use the intended branch and check that changing one relevant observation defeats it. Record which premises still need a provider.
3. *Repair.* Record failures and rerun both controls. Replace reviewers who helped implement fixes. Track assumptions in Blueprint or the {ref "completion-plan"}[completion plan].
4. *Integrate.* Build libraries, applications, drivers and manual from one revision. Rebuild changed packages and all affected dependents, including proof libraries, using that revision’s dependency sources. Run {ref "verification"}[packaged checks] together. Record providers, failures and observations.
5. *Review the whole project* at baseline, on shared interface changes, after integration and before milestones. Rotate reviewers. Check naming and layout across languages and documentation against tests. Trace each claim through Lean imports, protocol, adapter, launch configuration and visible result.

For example, after changing `HydraQueue.DurableQueue.EnrollmentPlacements`, run `lake build @hydra-lib-queue @hydra-lib-queue-sqlite-laws @hydra-lib-system-laws` or `nix build --no-link .#hydra-lib-queue .#hydra-lib-queue-sqlite-laws .#hydra-lib-system-laws`. Those proof libraries cover `HydraQueueSQLiteLaws.DurableQueue.RegistrationService` and `HydraSystemLaws.Queue.DurableQueue.HeldService`. Service targets such as `lake build @hydra-scheduler` elaborate neither proof package. The manifest check (`--check-imports`) checks source headers, package requirements, and architectural layering without elaborating proofs.

*Early admission control.* With capacity free, withhold a sibling report until the first admitted job starts. With the evaluator holding the last slot, check that the build waits until evaluation finishes and starts after release.
