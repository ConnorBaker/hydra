import HydraSemantics.BackendContract
import HydraCompletionApi.Capacity
import HydraCompletionLaws.Capacity
import HydraSemantics.TwoStageLedger
import HydraFoundation.Demand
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

A policy determines the set `admitted` of service histories that satisfy its contracts for evidence, effects and failures. Keep histories whose `inputs` match the given input history `u`. A caller family’s `view` projects each remaining history to one ordered stream of visible events, finite or infinite.

{formula}`Hydra.Service.denotation`

Either of two callers could receive the {bpref "atomic-reservation-and-grant"}[last slot]. No permitted history grants it to the second while the first still holds it.

Select any formula to open its Lean declaration. The text fixes the context, and the declaration gives the full parameter types and assumptions.

The histories, policy and projections are parameters. The {bpref "web-jobset-publication"}[end-to-end correspondence] and {bpref "deployed-multi-service-conformance"}[continued service after failure] are proved in Lean under their stated hypotheses.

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
* * {bpref "recoverable-dispatch"}[Pending deliveries]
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

{bpref "finite-support-characterization"}[Supplying facts early] gives `Hydra.Demand.residual_apply`. {bpref "finite-support-characterization"}[Finite positive supports] imply monotonicity while the acceptance context stays fixed.

{flow_chart HydraDocs.Shared.diagram "An arrow points from a required input to a package that needs it."}

# When two answers belong together
%%%
tag := "design-together"
%%%

## Discovery and selection
%%%
tag := "design-lookup"
%%%

For one invocation, look up a segmented {tech}[job] name in the current discovery state. A report gives a job or diagnostic.

`Hydra.Evaluation.Discovery.lookup_present_iff` and `Hydra.Evaluation.Discovery.lookup_error_iff` characterize positive and diagnostic reports.

When there is no report, certified coverage distinguishes absence from uncertainty.

{formula}`Hydra.Evaluation.Discovery.lookup_absent_iff`

{formula}`Hydra.Evaluation.Discovery.lookup_unknown_iff`

A positive job report can enable {bpref "causal-admission-safety"}[early admission] while other names remain unknown. A terminal marker can arrive before all reports. {bpref "absence-requires-coverage"}[Absence needs coverage], and a {bpref "report-inbox-exact-retention"}[checkpoint] must retain enough evidence to recover it. When {bpref "distributed-evaluator-refinement"}[combining shards], each new answer and each covered omission needs a witness.

{bpref "absence-requires-coverage"}[Discovery reuse] preserves the original citation. Equal effective inputs can belong to {bpref "membership-history"}[different invocations].

## Realization and publication
%%%
tag := "design-usable-outputs"
%%%

An {bpref "attributed-job-publication"}[attributed publication] assigns an artifact to every selected output. For a given invocation, job name, chain of generated derivations and destination view, it requires exactly these witnesses.

1. Historical lookup returns the cited source and job.
2. One interpretation admitted for that source, job and evidence resolves the chain from the job’s derivation, even for an empty selection. Every selected output of the resulting derivation gives the artifact in the answer.
3. One {bpref "reference-closure-certificate"}[certificate] of accepted artifacts contains the entire answer. Every address declared by a member resolves in the destination view to a member of the same certificate.

{bpref "realization-witness"}[Restricting a selection] preserves its witness. Extending it requires checking all outputs together. Combining outputs from two admissible realizations can produce a {bpref "mixed-output-counterexample"}[pair that neither permits].

Fix one interpretation of the derivation, a reference relation and a view of available artifacts at the destination. A selection is published when every selected output is defined and usable there. Under those same conditions, {bpref "publication-establishes-usability"}[publication distributes over union] (`Hydra.Publication.published_union`).

Two {bpref "named-delivery-session"}[receipts] can each match its request while the first root disappears before the second arrives. {bpref "retained-selection-transfer"}[Joint verification] needs one coherent view. {bpref "store-retention-release"}[Retention] requires a permitted route supplying *all* roots at each promised observation. The route may vary over time.

## Jobsets and subscribers
%%%
tag := "design-judgments"
%%%

Under the {bpref "finite-jobset-verdict"}[finite all-required policy], success has support exactly when discovery is accounted for and every required selection is satisfied.

{formula}`Hydra.JobsetObservation.allRequired_succeeded_iff`

The facts can also support failure. A {bpref "finite-jobset-verdict"}[published release] must cover the exact declared inventory, exclude fatal diagnostics and supply one admissible answer per required job in a common destination view.

Standing policies map input changes to requests. For each request, a permitted source pairs an occurrence with its effective inputs. The {bpref "standing-policy-reconciliation"}[outstanding requests] (`Hydra.StandingDemand.outstanding`) are the accepted requests without a result from a permitted source.

If publication is required, an accepted request needs {bpref "standing-policy-reconciliation"}[one invocation] supplying both the permitted source and the release. A later fatal report can {bpref "finite-jobset-verdict"}[invalidate the selection].

Shared work remains due while any {bpref "standing-policy-reconciliation"}[reason] survives. Here each delivery event identifies a subscriber generation and an occurrence (`Hydra.Semantics.TwoStageLedger.Journal.pending`).

One {bpref "standing-policy-reconciliation"}[subscriber’s receipt] leaves the others’ obligations intact. Withdrawal alone gives no authority to stop active work.

# Recovery and substitution
%%%
tag := "design-recovery"
%%%

## Effects

A configuration pairs the current state with the ordered results so far (`Hydra.Joint.Frame`). The relation `run` connects the initial and final configurations of a plan.

{formula}`Hydra.Joint.run_append`

The {bpref "causal-admission-safety"}[composition] on the right runs `p` first, then `q`, through one shared intermediate configuration. After the first plan emits a result, a second plan requiring an empty history cannot start.

## Admission and accounting
%%%
tag := "design-charges"
%%%

To check a {bpref "atomic-reservation-and-grant"}[reservation], let `holds` be the finite set of all allocations that would be held after the grant, including those awaiting launch. For each {bpref "scoped-capacity-composition"}[resource], charges add in a commutative monoid with a comparison operation.

{formula}`Hydra.Capacity.withinCapacity_iff`

A new reservation also requires authorization, eligibility and fresh, distinct allocation identities. Two proposals can each fit the {bpref "atomic-reservation-and-grant"}[last slot]. Their grants must agree on one allocation history even when a reply is lost. Independent pools need no common queue. Releasing a hold requires {bpref "worker-settlement-quiescence"}[evidence covering delayed starts] as well as active executions.

{ref "design-measurements"}[Measured usage] counts physical events. Take two finite sets `left` and `right` of charge identities with decidable equality. Fix the CPU microseconds `used` per identity across both sets.

{formula}`Hydra.EvaluationCost.cpuTotal_union_add_inter`

The {bpref "scoped-cpu-accounting"}[intersection] corrects double counting. Replay preserves event identity. Re-execution creates distinct events.

## Decisions and retries

A guarded commit requires both a {bpref "request-evidence-guard"}[policy-admitted proposal] and current authority for its claimant and assignment. A definitive refusal can justify failure before launch. An unconfirmed observation supplies no decision. {bpref "completion-preserves-decisions"}[Terminal outcomes persist] for a generation even when the {bpref "publication-establishes-usability"}[outputs disappear].

An {bpref "receipt-handoff-retry"}[interrupted exchange] can hide either a lost call or a committed effect. Recovery must preserve the identities, receipts and outstanding obligations the interface promises. A {ref "protocols"}[projected session] constrains messages. Its provider must justify the corresponding effects.

## Finite observations
%%%
tag := "design-traces"
%%%

:::definition "service-denotation" (parent := "service") (lean := "Hydra.Service.denotation, Hydra.Service.prefixes, Hydra.Service.Refines")
A policy determines `admitted` service histories matching input `u`, projected by `view` to ordered visible streams. `prefixes` takes finite cuts of those visible streams. For each caller family and finite implementation trace, `Refines` requires one permitted stream with that prefix. Observe callers together when their answers must have a common explanation.

{formula}`Hydra.Service.denotation`
{formula}`Hydra.Service.prefixes`
{formula}`Hydra.Service.Refines`
:::

:::theorem "service-cuts" (parent := "service") (uses := "service-denotation") (lean := "Hydra.Service.mem_prefixes_iff, Hydra.Service.grant_prefixes")
A finite trace is permitted iff one admitted history with input `u` explains every cut (`mem_prefixes_iff`). Hiding effect order on concurrent grants yields exactly the finite lists of reports admitted together by one valid order (`grant_prefixes`).
:::

:::theorem "service-backend" (parent := "service") (uses := "service-cuts, service-denotation") (lean := "Hydra.Service.refines_connect_iff")
Connected systems refine the service iff every client trace synchronized with a backend prefix has an admitted history with input `u` explaining every cut of its public projection.
:::

A build and an import may give the {bpref "accepted-realization-substitution"}[same selected artifacts] under the same policy. A client observing provenance or cost can distinguish them. Earlier discovery can change admission even when final job lists agree.

## Progress

:::theorem "finite-prefixes-without-stream" (parent := "service") (uses := "service-denotation") (lean := "Hydra.Service.finite_prefixes_without_stream")
A policy allowing only finite repetitions of one event can explain each finite cut of an infinite repetition. The infinite stream itself is outside that policy.
:::

Even {bpref "trace-equivalence-allows-deadlock"}[equal finite traces] can conceal permanent blocking. If the input has an admitted history, a caller who sees only the empty prefix has not witnessed a safety violation. A promise to serve a particular request must also name the qualifying event, what ends the obligation, and which failures and opportunities it covers. Check every covered maximal execution of the connected service. Neither a reply about registration nor service to another request proves fulfillment.

Keep the capacity rule, not a database lock order, in the admission policy. Two grants may not spend the same last slot. How a provider prevents this, and whether waiting for another writer can defeat a promised response, belong to its refinement argument. Separate {bpref "backend-substitution"}[finite substitution], {bpref "backend-response"}[conditional response] and {bpref "scheduler-progress"}[admission progress].
