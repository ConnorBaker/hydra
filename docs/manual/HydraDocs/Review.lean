import VersoManual
import VersoBlueprint

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Design review" =>
%%%
tag := "design-review"
%%%

Can a build start before the jobset finishes evaluating? A positive report can justify a build while its sibling is pending. But if the evaluator holds the only slot, waiting may be correct. The distinction matters to both the scheduler and the test.

The examples compare the linked upstream Hydra sources with the Lean contracts. Each asks what a caller can rely on when an adapter, process or machine changes. See the {ref "distribution-study"}[backend comparisons] for alternative implementations.

# Which evaluation does a job belong to?

## Triggers and inputs

Upstream [pushes](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Controller/API.pm#L237-L283) update one time per jobset. Two pushes can coalesce before the [evaluator](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/evaluator.rs) runs. An evaluate-every-revision contract would require durable occurrences and snapshots.

In Lean, try submitting a recheck, losing the reply and retrying through another gateway. Two independent registries can allocate the same numeric attempt. Distinct retained operations prevent accepting each other’s reports, but progress still needs shared or disjoint allocation. The {bpref "remote-jobset-registration-recovery"}[durable sweep] recovers registered work after a transient evaluator outage. The full {bpref "jobset-gateway-transport-refinement"}[gateway correspondence] remains open.

Upstream, the [fetcher](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/fetcher.rs) supplies resolved inputs and the [reuse check](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/evaluate.rs#L242-L262) uses a [space-joined argument encoding](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/nix_eval_jobs.rs#L316-L330). One `--argstr a` value of `x --argstr b y` has the same encoding as two arguments for `a` and `b`. Preserve typed inputs and their provenance. The {bpref "evaluation-reuse"}[citation model] distinguishes a compatible prior evaluation from a fresh start after the input observation.

## Reported, missing or unknown

Upstream Hydra [collects](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/nix_eval_jobs.rs#L466-L489) before [ingestion](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/ingest.rs). Pinned Iets can [register](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/jobs/instantiate.rs) and [emit](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/jobs/emit.rs) jobs early. The {bpref "report-lookup-stability"}[stability law] explains when an admitted report survives later pages. Overwriting a job with a conflicting binding can invalidate a build already admitted.

A [parser](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/nix_eval_jobs.rs#L465-L482) can drop an undecodable record. A successful Iets chunk can also miss an ancestor failure reported in a different chunk. Even preserving accepted jobs and coverage sets can {bpref "known-discovery-observation-stability"}[invalidate an earlier absence]. Ask which original scope and effective context the {bpref "durable-shard-runtime-refinement"}[shard results] cover before concluding a job is missing.

Recover history from the report. After [repointing a build](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/queries.rs#L318-L344), its current derivation can differ from the one discovered. The {bpref "membership-history"}[history law] keeps those observations separate.

# Who can start or stop work?

## Placement and admission

The upstream runner combines [graph admission](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs#L2776-L2933) with [worker capacity](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/machine.rs#L788-L810). In Lean, pairing a valid plan with an unrelated call map can dispatch the wrong generation. The {bpref "validated-placement-candidates"}[controller] derives both from the same offers. A planner can omit feasible work. Two web pools can each offer the last slot. The {bpref "live-first-grant-admission"}[grant authority] must check {bpref "authority-and-capacity"}[shared capacity] at admission.

Shared limits matter even when every machine passes its local test. The {bpref "scoped-capacity-composition"}[capacity law] combines disjoint loads against one baseline. {bpref "capacity-projection-counterexamples"}[Separate peaks] can hide simultaneous demand or a common quota.

Test {bpref "configuration-edit-composition"}[configuration changes] by removing a worker while another administrator raises its limit. The edits touch different settings. Can the limit outlive the worker? Check which settings the administrator may delegate and whether omitting a setting preserves it or deletes it.

## Withdrawal and physical execution

The upstream [web command](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Helper/Nix.pm#L527-L540) cancels a logical build. Its [queue runner](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/queue.rs#L278-L321) checks for other live dependents before trying to abort a shared step. A second request may still need it. A [worker](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L393-L673) may also finish before its reply is lost.

Try cancelling during a poll. The Lean coordinator signals its readers to stop. The packaged launcher fixture sends `SIGTERM` during evaluation and checks that the launcher reaps its evaluator and stops the owned process group. A delegated daemon can outlive that group. The {bpref "worker-control-live-without-quiescence"}[worker session] distinguishes a reply from quiescence. Check the {bpref "controller-worker-trace-refinement"}[controller trace] and {bpref "worker-execution-refinement"}[execution assumptions] before releasing capacity.

## Measured use and scheduling priority

The upstream scheduler combines [recent elapsed time and shares](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/jobset.rs#L71-L109) with other [ranking signals](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/step_info.rs#L202-L213). Test its [accumulator](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/jobset.rs#L92-L108) with two attempts starting at the same time. Adding 10 and 20 seconds records 30 in total and retains 20 under the shared timestamp. Expiration leaves 10 charged.

With distinct attempt keys and fixed charges, {bpref "usage-history-conservation"}[replay] agrees with rebuilding the window. The {bpref "usage-provider-conservation"}[physical accounting law] needs complete history, matching windows and classes, faithful readings and charges that sum to each reading. Establishing those premises and each owner’s share remains {bpref "usage-conservation"}[open].

Suppose a shared build inherits the highest priority among its callers. Who benefits, who pays and how long can another eligible job wait? A scheduler can visit every roster entry while an earlier request waits outside the roster. Start the {bpref "scheduler-progress"}[progress check] at submission.

# What can a downstream user install?

## One realization and one receiving observation

Independent queries can return {bpref "mixed-output-counterexample"}[a pair no build produced]. Even pairwise checks can miss the problem. If each realization supplies two of three names and omits a different third, every pair passes. Use the {bpref "independent-output-queries"}[exact criterion for independent queries] or fix one witness. For [generated derivations](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/connection/resolve.rs), {bpref "compose-output-lookups"}[dependent lookup] follows each answer within that witness. Interpreting Nix reports as an admissible witness remains a {bpref "nix-realization-refinement"}[provider obligation].

At the receiver, {bpref "root-presence-insufficient"}[all roots can exist] while a dependency is missing. The {bpref "usable-root-adjunction"}[closure test] needs the complete reference graph. The {bpref "reference-closure-union"}[union law] also fixes one store observation. If the receiver loses the first output before acquiring the second, two successful replies cannot establish {bpref "named-output-set-transfer"}[joint availability].

## Publication after a crash

Upstream [direct transfer](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L1308-L1370) and the [uploader](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs) move artifacts. [Finishing an upload attempt](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs) can release a gated step without establishing {bpref "completion-without-publication"}[availability]. A crash between [enqueue](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs#L317-L335) and the [local snapshot](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs#L158-L183) can lose pending work. Recovery needs a durable or reconstructible duty for that occurrence and destination.

[GC roots](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/script/hydra-update-gc-roots) protect a particular store. The same endpoint samples can hide a missing dependency between reads. A {bpref "nix-retention-registry"}[retention binding] must survive controller replacement, and late installation must respect release. Changing trust policy can invalidate verification even if every byte survives.

# Which observations survive a reconnect?

## Completion and notifications

A caller can [request a realization](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/submit.rs) without a jobset. The upstream [listener](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/waiter.rs#L139-L195) reconciles [pending waiters](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/waiter.rs#L133-L191) on reconnect. Killing that process also loses its waiters. The {bpref "recover-committed-completion"}[completion protocol] needs a recoverable request identity and access to committed history.

Scanning [unfinished work](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs#L1447-L1488) can replace lost wake-ups for new jobs. It can still miss [cancellations and priority changes](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs#L1583-L1598). A [live status hint](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ws/src/pg_listener.rs) can prompt another read. A [plugin](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/script/hydra-notify#L120-L156) can perform an effect before its acknowledgement is recorded. Check delivery by occurrence and destination.

## Session state and permission

An upstream [web session](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra.pm#L66-L76) holds the [OIDC challenge](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Helper/OIDC.pm#L89-L127). A second replica can finish the login only if it can recover that state and enforce the provider and [expiry checks](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Helper/OIDC.pm#L171-L184). For [restart and cancellation](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Controller/Build.pm#L524-L545), identify which policy authorized each command and what revocation changes. The [jobset editor](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Controller/Jobset.pm#L233-L296) checks the parent project’s permission for dynamic commands. A valid edit to one key can invalidate another under the {bpref "configuration-edit-composition"}[open edit law].

## Historical success and release

The {bpref "job-membership"}[membership model] records positive history. A [successful build](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Controller/Build.pm#L77-L112) can outlive its outputs. Upstream [jobset deletion](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Controller/Jobset.pm#L93-L108) removes builds and evaluations, and two attempts can [overwrite the same log](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs#L1186-L1213). State how long the service supports each historical query.

Upstream [success selection](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Schema/Result/Builds.pm#L538-L559) takes the highest successful build ID per active jobset, job and system. A release policy may instead require a particular revision. [Ingestion](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/ingest.rs#L284-L342) can omit a constituent lacking a matching build. Withhold both a required build and its edge. The {bpref "aggregate-judgments"}[manifest check] needs an independent inventory to detect that omission. See the {bpref "release-policy-correspondence"}[release policy obligation].

# Which checks compose?

* *Evidence.* Use the {bpref "applicative-evidence-composition"}[applicative law] for fixed demands in one context and {bpref "compose-finite-evidence"}[bind] when an answer determines the next demand. Monotonicity alone permits a demand requiring every natural-number fact. That demand has no finite witness. The {bpref "finite-support-characterization"}[continuity criterion] characterizes finite support.
* *Order.* Mathlib’s `List.traverse_append` preserves chunk order. Swapping failures can change the first `Except` diagnostic. For {bpref "report-action-trace-composition"}[delivery histories], run the second chunk from the first chunk’s final state, including any early marker. {bpref "compatible-report-reordering"}[Reordering] needs compatibility. A {bpref "placement-feasibility-composition"}[greedy plan] can change when offers move, and a {bpref "stale-placement-race"}[last-slot race] still needs a fresh check.
* *Progress.* Adding a path that deadlocks after a request can preserve all {bpref "trace-equivalence-allows-deadlock"}[finite traces]. The request already occurs as a prefix of a successful exchange. The {ref "protocols"}[projections] describe the represented paths. To promise progress, check maximal executions and a {bpref "causal-policy"}[policy] that succeeds under stated fairness and failure assumptions.

# Parallel work and independent review
%%%
tag := "parallel-review"
%%%

1. *State the claim.* In a shared register, give each change and its integration an owner, an independent reviewer and an observable acceptance check. For the opening question, hold back the second job until the first starts. In a separate run, let the evaluator hold the last slot. Check that the build is pending. Let evaluation finish, release the slot and check that the build starts.
2. *Challenge it independently.* Before reading the implementation, vary the backend or execution order. Remove a premise. Check a positive example and a run with no response. A promise about prepared work can hold forever if nothing is prepared.
3. *Recheck the repair.* Record the failure and rerun both controls. Assign a fresh reviewer if the reviewer helped implement the fix. Keep unresolved assumptions in the affected Blueprint entry or the {ref "completion-plan"}[completion plan].
4. *Check the composition.* Build the libraries, applications, drivers and manual from one revision. Run the {ref "verification"}[packaged checks] together. Record providers, failures and observations. Review the whole project at baseline, on shared interface changes, after integration and before each milestone. Rotate reviewers across components. Check naming and layout across languages and confirm the documentation matches the tests. Trace the caller’s claim through the Lean imports, protocol, adapter, launch configuration and user-visible result.
