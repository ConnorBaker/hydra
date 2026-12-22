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
  * Upstream [pushes](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Controller/API.pm#L237-L283) update one jobset timestamp and can coalesce before the [evaluator](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/evaluator.rs) runs.
  * Evaluating every revision requires durable occurrences and snapshots.
* * Recheck
  * After reply loss, gateways with independent registries can allocate the same attempt number.
  * Distinct retained operations prevent report confusion. Progress needs shared or disjoint allocation.
* * Inputs
  * The upstream [fetcher](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/fetcher.rs) resolves inputs. The [reuse check](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/evaluate.rs#L242-L262) uses a [space-joined argument encoding](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/nix_eval_jobs.rs#L316-L330).
  * One `--argstr a` value of `x --argstr b y` collides with two arguments for `a` and `b`.
:::

The Lean {bpref "evaluation-reuse"}[citation model] distinguishes reuse of compatible typed inputs with provenance from a fresh evaluation after observation. The {bpref "remote-jobset-registration-recovery"}[durable sweep] recovers registered work after transient evaluator failure. Full {bpref "jobset-gateway-transport-refinement"}[gateway correspondence] is proved in Lean under its stated transport and authority assumptions.

## Reported, missing or unknown

* *Positive.* Upstream Hydra [collects](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/nix_eval_jobs.rs#L466-L489) before [ingestion](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/ingest.rs). Pinned Iets can [register](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/jobs/instantiate.rs) and [emit](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/jobs/emit.rs) jobs early. Overwriting an admitted binding breaks the {bpref "accepted-report-prefix"}[stability law] that supports early builds.
* *Absent.* A [parser](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/nix_eval_jobs.rs#L465-L482) may drop malformed records. An Iets chunk may miss another chunk’s ancestor failure. Even preserving jobs and coverage sets can {bpref "evaluation-reuse"}[invalidate an earlier absence]. For partitioned discovery, absence requires {bpref "durable-shard-runtime-refinement"}[shard results] covering the original scope and effective context.
* *Historical.* After [repointing a build](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/queries.rs#L318-L344), its current derivation can differ from the reported one. The {bpref "membership-history"}[history law] preserves the discovery.

# Who can start or stop work?

## Placement and admission

Upstream combines [graph admission](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs#L2776-L2933) with [worker capacity](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/machine.rs#L788-L810). Lean separates three checks.

* *Identity.* The {bpref "validated-placement-candidates"}[controller] derives the plan and call map from common offers. An unrelated map can dispatch the wrong generation.
* *Feasibility.* Two pools can offer the last slot. The {bpref "durable-queue-admission"}[grant authority] rechecks {bpref "authority-and-capacity"}[shared capacity]. The {bpref "scoped-capacity-composition"}[capacity law] combines disjoint loads against one baseline. {bpref "capacity-projection-counterexamples"}[Separate peaks] hide overlap or shared quotas.
* *Policy.* Planners can omit feasible work. Concurrent {bpref "configuration-edit-composition"}[configuration changes] may remove a worker while raising its limit. Specify delegated settings and whether omission deletes or preserves each one.

## Withdrawal and physical execution

The upstream [web command](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Helper/Nix.pm#L527-L540) cancels a logical build. The [queue runner](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/queue.rs#L278-L321) checks surviving dependents before attempting to abort a shared step. A [worker](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L393-L673) can finish despite reply loss.

Lean cancellation during polling signals readers to stop. The launcher fixture checks evaluator reaping and process group shutdown after `SIGTERM` during evaluation. Delegated daemons can survive. Capacity release needs quiescence evidence beyond a {bpref "worker-control-live-without-quiescence"}[worker session] reply under the {bpref "controller-worker-trace-refinement"}[controller trace] and {bpref "worker-execution-refinement"}[execution assumptions].

## Measured use and scheduling priority

* *Accounting.* Upstream combines [recent elapsed time and shares](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/jobset.rs#L71-L109) with other [ranking signals](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/step_info.rs#L202-L213). Adding 10 s then 20 s at one timestamp charges 30 s in its [accumulator](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/jobset.rs#L92-L108) but records only 20 s for expiry. Expiry leaves 10 charged.
* *Conservation.* Distinct attempt keys and fixed charges make {bpref "usage-history-conservation"}[replay] agree with rebuilding the window. The {bpref "usage-provider-conservation"}[physical accounting law] requires complete history, matching windows and classes, faithful readings and charges summing to each reading. The {bpref "usage-conservation"}[conservation theorem] is proved in Lean under those premises; establishing them and defining owner shares remain deployment responsibilities.
* *Fairness.* Inherited priority leaves payment and waiting bounds unspecified. Visiting every roster entry can starve an unlisted caller. The {bpref "scheduler-progress"}[progress check] starts at submission.

# What can a downstream user install?

## One realization and one receiving observation

:::table +header
* * Claim
  * Necessary check
  * Counterexample
* * Compatible outputs
  * Fix one realization or establish the {bpref "dynamic-output-lookup"}[exact criterion for independent queries].
  * Independent reads can yield {bpref "mixed-output-counterexample"}[a pair no build produced]. Three realizations supplying different pairs cover every pair without covering the triple.
* * Installable outputs
  * Apply the {bpref "reference-closure"}[closure test] to the complete reference graph.
  * Even {bpref "reference-closure"}[all roots can exist] while a dependency is missing.
* * Simultaneous availability
  * The {bpref "reference-closure"}[union law] fixes one receiving observation.
  * Losing one output before acquiring another defeats {bpref "retained-selection-transfer"}[joint availability] despite two positive replies.
:::

For [generated derivations](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/connection/resolve.rs), {bpref "compose-output-lookups"}[dependent lookup] follows answers within the same witness. Interpreting Nix reports is covered by the {bpref "nix-realization-refinement"}[provider refinement] under its stated assumptions.

## Publication after a crash

Upstream [direct transfer](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L1308-L1370) and the [uploader](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs) move artifacts. [Finishing an upload attempt](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs) can release work without {bpref "completion-without-publication"}[availability]. A crash between [enqueue](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs#L317-L335) and the [local snapshot](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs#L158-L183) requires reconstructible or durable obligations per occurrence and destination.

[GC roots](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/script/hydra-update-gc-roots) protect one store. A {bpref "nix-retention-registry"}[retention binding] must survive replacement and respect release even during late installation. Endpoint samples miss intervening loss. Changed trust can invalidate unchanged bytes.

# Which observations survive a reconnect?

## Completion and notifications

* *Completion.* Callers can [request a realization](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/submit.rs) without a jobset. The upstream [listener](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/waiter.rs#L139-L195) reconciles [pending waiters](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/waiter.rs#L133-L191) on reconnect but loses them on process death. The Lean {bpref "recover-committed-completion"}[completion protocol] requires recoverable request identity and committed history.
* *Delivery.* Scanning [unfinished work](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs#L1447-L1488) recovers missed job arrivals but can miss [cancellations and priority changes](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs#L1583-L1598). A [live status hint](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ws/src/pg_listener.rs) prompts rereading. A [plugin](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/script/hydra-notify#L120-L156) can act before acknowledgment. Track each occurrence and destination.

## Session state and permission

Replica login requires recovery of the upstream [web session](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra.pm#L66-L76)’s [OIDC challenge](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Helper/OIDC.pm#L89-L127) plus provider and [expiry checks](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Helper/OIDC.pm#L171-L184). For [restart and cancellation](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Controller/Build.pm#L524-L545), record authorization and revocation policy. The upstream [jobset editor](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Controller/Jobset.pm#L233-L296) checks parent project permission for dynamic commands. Cross-key interference remains possible under the {bpref "configuration-edit-composition"}[partial edit law].

## Historical success and release

* *History.* The {bpref "job-membership"}[membership model] records positive history. A [successful build](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Controller/Build.pm#L77-L112) can outlive outputs. Upstream [jobset deletion](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Controller/Jobset.pm#L93-L108) removes builds and evaluations. Attempts can [overwrite the same log](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs#L1186-L1213). Each query needs a retention period.
* *Release.* Upstream [success selection](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Schema/Result/Builds.pm#L538-L559) takes the highest successful build ID per active jobset, job and system. Revision-specific release needs stronger evidence. [Ingestion](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/ingest.rs#L284-L342) may omit an unmatched constituent. Only an independent inventory lets the {bpref "aggregate-judgments"}[manifest check] detect a missing build and edge together. This is formalized by {bpref "release-policy-correspondence"}[release policy correspondence].

# Which checks compose?

* *Evidence.* The {bpref "applicative-evidence-composition"}[applicative law] combines fixed demands in one context. Use {bpref "finite-support-characterization"}[bind] for dependent demands. Requiring every natural-number fact is monotone without finite support. The {bpref "finite-support-characterization"}[continuity criterion] characterizes finite support.
* *Order.* Mathlib’s `List.traverse_append` preserves order. Swapping failures may change the first `Except` diagnostic. Successive {bpref "report-inbox-exact-retention"}[delivery histories] compose through the intermediate state, including early markers. {bpref "report-inbox-exact-retention"}[Reordering] requires compatibility. Offer order affects a {bpref "placement-feasibility"}[greedy plan]. A {bpref "snapshot-placement-validation"}[last-slot race] requires revalidation.
* *Progress.* Deadlock after a request can preserve {bpref "trace-equivalence-allows-deadlock"}[finite traces] because successful exchanges share that prefix. Beyond {ref "protocols"}[projections], progress requires a {bpref "causal-policy"}[policy] covering maximal executions under explicit fairness and failure assumptions.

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
2. *Challenge.* Before reading code, vary backend or order. Remove a premise. Check positive and unresponsive runs. A guarantee for prepared work holds vacuously if nothing prepares.
3. *Repair.* Record failures and rerun both controls. Replace reviewers who helped implement fixes. Track assumptions in Blueprint or the {ref "completion-plan"}[completion plan].
4. *Integrate.* Build libraries, applications, drivers and manual from one revision. Rebuild changed packages and all affected dependents, including proof libraries, using that revision’s dependency sources. Run {ref "verification"}[packaged checks] together. Record providers, failures and observations.
5. *Review the whole project* at baseline, on shared interface changes, after integration and before milestones. Rotate reviewers. Check naming and layout across languages and documentation against tests. Trace each claim through Lean imports, protocol, adapter, launch configuration and visible result.

For example, after changing `HydraQueue.DurableQueue.EnrollmentPlacements`, run `lake build @hydra-lib-queue @hydra-lib-queue-sqlite-laws @hydra-lib-system-laws` or `nix build --no-link .#hydra-lib-queue .#hydra-lib-queue-sqlite-laws .#hydra-lib-system-laws`. Those proof libraries cover `HydraQueueSQLiteLaws.DurableQueue.RegistrationService` and `HydraSystemLaws.Queue.DurableQueue.HeldService`. Service targets such as `lake build @hydra-scheduler` elaborate neither proof package. The manifest check (`--check-imports`) checks source headers, package requirements, and architectural layering without elaborating proofs.

*Early admission control.* With capacity free, withhold a sibling report until the first admitted job starts. With the evaluator holding the last slot, check that the build waits until evaluation finishes and starts after release.
