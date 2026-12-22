import HydraSemantics.BackendContract
import HydraCompletionApi.Capacity
import HydraCompletionLaws.Capacity
import HydraSemantics.TwoStageLedger
import HydraFoundation.Demand
import HydraFoundationProof.Demand
import HydraStoreApi.Evaluation
import HydraMetering.EvaluationCost
import HydraMeteringLaws.EvaluationCost
import HydraAuthorityLaws.Execution.Release
import HydraStoreLaws.Execution.JointExecution
import HydraAuthorityLaws.Execution.BackendSubstitution
import HydraStoreApi.Publication
import HydraAuthorityLaws.Execution.Service
import HydraAuthorityLaws.Execution.RequestResolution
import HydraDocs.Diagrams.Shared
import HydraDocs.Publishing.Formula
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal
open HydraDocs.Publishing

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Denotational design" =>
%%%
tag := "design"
file := "Design"
htmlSplit := .never
%%%

Hydra derives work from jobset policies and explicit requests. For a given history of commands and input changes, which events can callers observe together?

:::group "service"
Service histories and refinement
:::

:::definition "service-denotation" (parent := "service") (lean := "Hydra.Service.denotation")
A policy determines the set `admitted` of service histories that satisfy its contracts for evidence, effects and failures. Keep histories whose `inputs` match the given input history `u`. A caller family’s `view` projects each remaining history to one ordered stream of visible events, finite or infinite.

{formula}`Hydra.Service.denotation`
:::

Either of two callers could receive the {bpref "last-slot-history"}[last slot]. No permitted history grants it to the second while the first still holds it.

Select any formula to open its Lean declaration. The text fixes the context, and the declaration gives the full parameter types and assumptions.

The histories, policy and projections are parameters. The {bpref "web-jobset-publication"}[end-to-end correspondence] and {bpref "replicated-jobset-service"}[continued service after failure] are proved in Lean under their stated hypotheses.

# Scope
%%%
tag := "design-questions"
%%%

## Caller observations
%%%
tag := "design-observations"
%%%

The policy fixes authority, triggers, freshness, admissible evidence, resource limits, publication and delivery promises, and the failures covered. The evaluation and realization relations and the rules for accepting store objects are parameters of the model.

These observations assume fixed policy and evidence.

:::table +header
* * Responsibility
  * Domain
  * Result
* * {ref "design-standing"}[Outstanding requests]
  * Triggers and results
  * Set of requests
* * {ref "design-evaluation"}[Discovery]
  * Invocation and job name
  * Job, diagnostic, absent or unknown
* * {ref "design-realization"}[Realization]
  * Derivation and selected outputs
  * Set of assignments of artifacts to selected outputs
* * {ref "design-admission"}[Admission]
  * Work and allocation state
  * Grant or refusal
* * {ref "design-completion"}[Decision]
  * Request identifier and generation
  * Unknown, pending, succeeded, failed or cancelled
* * {ref "design-publication"}[Usability]
  * Roots and store view
  * Proposition
* * {bpref "dispatch-obligation"}[Pending deliveries]
  * Occurrences and acknowledgements
  * Set of events
* * {ref "design-accounting"}[Usage]
  * Scope, window and events
  * Amount per resource
:::

An {tech}[input observation] carries an identity, effective inputs and provenance. Each {tech}[request generation] fixes a principal, intent and optional cutoffs for input and execution. {bpref "request-resolution"}[Input freshness] alone does not establish execution freshness.

## Evidence and demand
%%%
tag := "design-demand"
%%%

A {bpref "evidence-demand"}[demand] maps a set of accepted facts to the results they justify.

{formula}`Hydra.Demand`

The continuation `next` selects a demand based on the first answer. The same facts must justify that answer and the final result.

{formula}`Hydra.Demand.mem_bind`

{bpref "reuse-accepted-evidence"}[Supplying facts early] gives {inlineFormula}`Hydra.Demand.residual_apply`. {bpref "finite-support-characterization"}[Finite positive supports] imply monotonicity while the acceptance context stays fixed.

{flow_chart HydraDocs.Shared.diagram "An arrow points from a required input to a package that needs it."}

:::theorem "shared-prerequisites" (parent := "demand") (uses := "finite-evidence-supports, reuse-accepted-evidence") (lean := "Hydra.Demand.Shared.edge_iff, Hydra.Demand.Shared.after_compiler, Hydra.Demand.Shared.library_only")
In this example a package is ready when every incoming arrow has an accepted input. With just the compiler, A is ready. The same compiler evidence counts toward B, so B and C now need only the library. With just the library, only C is ready. Readiness says nothing about how many builds run.
:::

# When two answers belong together
%%%
tag := "design-together"
%%%

## Discovery and selection
%%%
tag := "design-lookup"
%%%

For one invocation, look up a segmented {tech}[job] name in the current discovery state. A report gives a job or diagnostic.

{formula}`Hydra.Evaluation.Discovery.lookup_present_iff`

{formula}`Hydra.Evaluation.Discovery.lookup_error_iff`

When there is no report, certified coverage distinguishes absence from uncertainty.

{formula}`Hydra.Evaluation.Discovery.lookup_absent_iff`

{formula}`Hydra.Evaluation.Discovery.lookup_unknown_iff`

A positive job report can enable {bpref "early-job-admission"}[early admission] while other names remain unknown. A terminal marker can arrive before all reports. {bpref "absence-requires-coverage"}[Absence needs coverage], and a {bpref "report-inbox-exact-retention"}[checkpoint] must retain enough evidence to recover it. When {bpref "shard-assembly-with-history"}[combining shards], each new answer and each covered omission needs a witness.

{bpref "evaluation-reuse"}[Discovery reuse] preserves the original citation. Equal effective inputs can belong to {bpref "input-does-not-identify-membership"}[different invocations].

## Realization and publication
%%%
tag := "design-usable-outputs"
%%%

An {bpref "attributed-job-publication"}[attributed publication] assigns an artifact to every selected output. For a given invocation, job name, chain of generated derivations and destination view, it requires exactly these witnesses.

1. Historical lookup returns the cited source and job.
2. One interpretation admitted for that source, job and evidence resolves the chain from the job’s derivation, even for an empty selection. Every selected output of the resulting derivation gives the artifact in the answer.
3. One {bpref "addressed-closure-certificate"}[certificate] of accepted artifacts contains the entire answer. Every address declared by a member resolves in the destination view to a member of the same certificate.

{bpref "realization-witness"}[Restricting a selection] preserves its witness. Extending it requires checking all outputs together. Combining outputs from two admissible realizations can produce a {bpref "mixed-output-counterexample"}[pair that neither permits].

Fix one interpretation of the derivation, a reference relation and a view of available artifacts at the destination. A selection is published when every selected output is defined and usable there. Under those same conditions, {bpref "publication-establishes-usability"}[publication distributes over union].

{formula}`Hydra.Publication.published_union`

Two {bpref "replay-unacknowledged-delivery"}[receipts] can each match its request while the first root disappears before the second arrives. {bpref "retained-selection-transfer"}[Joint verification] needs one coherent view. {bpref "publication-retention-contract"}[Retention] requires a permitted route supplying *all* roots at each promised observation. The route may vary over time.

## Jobsets and subscribers
%%%
tag := "design-judgments"
%%%

Under the {bpref "finite-jobset-verdict"}[finite all-required policy], success has support exactly when discovery is accounted for and every required selection is satisfied.

{formula}`Hydra.JobsetObservation.allRequired_succeeded_iff`

The facts can also support failure. A {bpref "aggregate-judgments"}[published release] must cover the exact declared inventory, exclude fatal diagnostics and supply one admissible answer per required job in a common destination view.

Standing policies map input changes to requests. For each request, a permitted source pairs an occurrence with its effective inputs. The {bpref "standing-policy-reconciliation"}[outstanding requests] are the accepted requests without a result from a permitted source.

{formula}`Hydra.StandingDemand.outstanding`

If publication is required, an accepted request needs {bpref "standing-policy-reconciliation"}[one invocation] supplying both the permitted source and the release. A later fatal report can {bpref "aggregate-judgments"}[invalidate the selection].

Shared work remains due while any {bpref "authorized-demand-withdrawal"}[reason] survives. Here each delivery event identifies a subscriber generation and an occurrence.

{formula}`Hydra.Semantics.TwoStageLedger.Journal.pending`

One {bpref "standing-delivery-recovery"}[subscriber’s receipt] leaves the others’ obligations intact. Withdrawal alone gives no authority to stop active work.

# Recovery and substitution
%%%
tag := "design-recovery"
%%%

## Effects

A configuration pairs the current state with the ordered results so far. For a state type `C` and result bundle type `B`, {inlineFormula}`Hydra.Joint.Frame`. The relation `run` connects the initial and final configurations of a plan.

{formula}`Hydra.Joint.run_append`

The {bpref "plan-execution-refinement"}[composition] on the right runs `p` first, then `q`, through one shared intermediate configuration. After the first plan emits a result, a second plan requiring an empty history cannot start.

## Admission and accounting
%%%
tag := "design-charges"
%%%

To check a {bpref "scoped-reservation"}[reservation], let `holds` be the finite set of all allocations that would be held after the grant, including those awaiting launch. For each {bpref "scoped-capacity"}[resource], charges add in a commutative monoid with a comparison operation.

{formula}`Hydra.Capacity.withinCapacity_iff`

A new reservation also requires authorization, eligibility and fresh, distinct allocation identities. Two proposals can each fit the {bpref "last-slot-history"}[last slot]. Their grants must agree on one allocation history even when a reply is lost. Independent pools need no common queue. Releasing a hold requires {bpref "settlement-covers-pending-starts"}[evidence covering delayed starts] as well as active executions.

{ref "design-measurements"}[Measured usage] counts physical events. Take two finite sets `left` and `right` of charge identities with decidable equality. Fix the CPU microseconds `used` per identity across both sets.

{formula}`Hydra.EvaluationCost.cpuTotal_union_add_inter`

The {bpref "scoped-cpu-accounting"}[intersection] corrects double counting. Replay preserves event identity. Re-execution creates distinct events.

## Decisions and retries

A guarded commit requires both a {bpref "request-evidence-guard"}[policy-admitted proposal] and current authority for its claimant and assignment. A definitive refusal can justify failure before launch. An unconfirmed observation supplies no decision. {bpref "completion-preserves-decisions"}[Terminal outcomes persist] for a generation even when the {bpref "store-retention-versus-closure"}[outputs disappear].

An {bpref "receipt-handoff-retry"}[interrupted exchange] can hide either a lost call or a committed effect. Recovery must preserve the identities, receipts and outstanding obligations the interface promises. A {ref "protocols"}[projected session] constrains messages. Its provider must justify the corresponding effects.

## Finite observations
%%%
tag := "design-traces"
%%%

:::definition "service-prefixes" (parent := "service") (uses := "service-denotation") (lean := "Hydra.Service.prefixes")
Take finite prefixes of the joint stream before projecting individual callers’ views.

{formula}`Hydra.Service.prefixes`
:::

:::definition "service-refinement" (parent := "service") (uses := "service-denotation, service-prefixes") (lean := "Hydra.Service.Refines")
Fix the input history `u`. Here `view` assigns each family `c` its joint projection. The implementation’s finite public traces for that family must be prefixes of permitted streams.

{formula}`Hydra.Service.Refines`
:::

:::theorem "service-cuts" (parent := "service") (uses := "service-prefixes, service-denotation") (lean := "Hydra.Service.mem_prefixes_iff")
A finite trace is permitted exactly when one admitted history with the given input explains every cut of that trace. Different traces can have different witnesses.
:::

Equality of the trace sets gives equivalence for finite observations.

The {bpref "finite-backend-substitution"}[substitution theorem] lifts finite trace inclusion through a fixed synchronized client and observation map. Each finite public trace has a matching specification run. At every prefix, some prefix of that same run explains all callers’ views together.

Fix the policy and caller family. For each input, `legal` gives the finite prefixes of the permitted joint public histories and `spec` gives the synchronized specification’s public traces. Applying the specification requires showing each trace extends to the public projection of a permitted history for its input.

`RefinesBy` accepts each trace of `actual` if some input with the same {bpref "observation-key-soundness"}[key] admits that whole trace in `spec`. The witness may vary by trace. When does this check suffice for every implementation language?

{formula}`Hydra.BackendSubstitution.refinesBy_sound_iff`

A request number alone can {bpref "completion-context-substitution"}[confuse two generations].

## Deriving a backend contract

Fix one input and let `legal` be its set of permitted public prefixes. From `start`, the `client` can perform finite traces of shared and local events. On a trace, `filterMap` with `getLeft?` keeps the shared actions and with `publish` produces the public view.

The {bpref "backend-contract"}[greatest safe prefix-closed backend language] checks every client trace whose shared actions form a prefix of `t`. Even with no shared actions, the client may publish local events.

{formula}`Hydra.BackendSubstitution.contract`

A backend from a fixed state meets all configured clients’ constraints exactly when its traces belong to every client’s contract. Include callers sharing authority in a joint client. {bpref "finite-backend-substitution"}[Separate checks] can miss a violation.

:::theorem "service-backend" (parent := "service") (uses := "service-cuts, service-refinement, backend-contract") (lean := "Hydra.Service.refines_connect_iff")
The connected systems refine the service exactly when every client trace that can synchronize with a backend prefix has an admitted history with this input that explains every cut of its public projection.
:::

:::theorem "service-grant-prefixes" (parent := "service") (uses := "service-prefixes, service-denotation, concurrent-grant-history") (lean := "Hydra.Service.grant_prefixes")
Fix the calls and the permitted reports for each final state. Hiding the order of effects gives exactly the finite lists of reports admitted together by one valid order. For the {bpref "finite-backend-substitution"}[charge checks], these reports name held allocations at one cut. Reports can repeat.
:::

A build and an import may give the {bpref "accepted-realization-substitution"}[same selected artifacts] under the same policy. A client observing provenance or cost can distinguish them. Earlier discovery can change admission even when final job lists agree.

## Progress

:::theorem "finite-prefixes-without-stream" (parent := "service") (uses := "service-prefixes") (lean := "Hydra.Service.finite_prefixes_without_stream")
A policy allowing only finite repetitions of one event can explain each finite cut of an infinite repetition. The infinite stream itself is outside that policy.
:::

Even {bpref "trace-equivalence-allows-deadlock"}[equal finite traces] can conceal permanent blocking. A service promise must specify the failures, authority recovery, capacity opportunities and retry fairness it assumes. Under those conditions every maximal execution must meet the promised response or fulfillment condition. {bpref "scheduler-progress"}[Scheduler progress] and {bpref "backend-substitution"}[deployed substitution] are proved separately under those explicit hypotheses.
