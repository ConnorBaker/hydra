import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Terminology" =>
%%%
tag := "terminology"
htmlSplit := .never
%%%

# Hydra vocabulary
%%%
tag := "hydra-vocabulary"
%%%

:::table +header
* * Term
  * Meaning
* * {deftech}[project]
  * Namespace for jobsets with shared administration. The {bpref "configuration-edit-composition"}[partial edit law] assumes checks at each edit. Project permissions still need justification.
* * {deftech}[jobset]
  * Named policy for selecting inputs, evaluating jobs and deciding when {bpref "standing-evaluation-evidence"}[new evidence is due].
* * {deftech}[job]
  * Task identified within an evaluation by a segmented name. {bpref "job-membership"}[Membership] binds the payload to that invocation. {bpref "realization-registration-replay"}[`["ci.job"]` and `["ci", "job"]`] are distinct names.
:::

# Evidence and identity

## Evaluation

:::table +header
* * Term
  * Meaning
* * {deftech}[input observation]
  * Effective inputs with {bpref "discovery-observation"}[identity and provenance]. {bpref "evaluation-reuse"}[Reuse] can preserve a citation.
* * {deftech}[evaluation invocation]
  * One evaluation with its own report history. Equal inputs can yield {bpref "input-does-not-identify-membership"}[different memberships].
* * {deftech}[evaluator attempt]
  * An invocation ID and attempt number in the {bpref "durable-evaluation-journal"}[journal]. Replacing a lost producer uses a new attempt number. An attempt can be recorded before any process starts.
* * {deftech}[prelaunch receipt]
  * Result of a {bpref "prelaunch-receipt"}[request to prevent launch]. Creation or exact replay confirms the attempt was bound before ordinary `Begin`. A preparation failure can produce the {bpref "prelaunch-omissions"}[same journal marker].
:::

## Authorization and execution

:::table +header
* * Term
  * Meaning
* * {deftech}[request generation]
  * Pair of request identity and generation used for {bpref "sequential-completion-history"}[commit, read and retry].
* * {deftech}[assignment]
  * Authority over one pending generation. {bpref "guarded-completion-history"}[Guarded completion] requires the current assignment.
* * {deftech}[grant receipt]
  * The {bpref "grant-receipt"}[recorded result] of an assignment comparison, including refusal. {bpref "grant-receipt-replay"}[Exact replay] returns that result even after reassignment.
* * {deftech}[capacity hold]
  * Charge against available capacity. A {bpref "unit-reserved-completion-store"}[reservation] may outlive a terminal decision until settlement.
* * {deftech}[dispatch]
  * Work paired with a recorded claimant and assignment. Launch requires {bpref "current-dispatch-recovery"}[current authority] and, for a reservation, a live hold.
* * {deftech}[attempt]
  * One physical execution. A {bpref "unit-capacity-for-physical-attempts"}[retry] can cause another attempt for the same assignment, with {bpref "usage-conservation"}[separate cost].
:::

## Artifacts

:::table +header
* * Term
  * Meaning
* * {deftech}[reference closure]
  * Selected artifacts and {bpref "reference-closure"}[everything reachable] by following references in one interpretation. A {bpref "addressed-closure-certificate"}[certificate] must resolve every declared reference.
* * {deftech}[Publication]
  * Evidence that all selected outputs and their {tech}[reference closure] are usable together in {bpref "resolved-store-observation"}[one destination observation].
* * {deftech}[Retention]
  * A {ref "artifact-store-interface"}[store] guarantee of {bpref "store-retention-versus-closure"}[usability at every promised observation]. {bpref "completion-without-publication"}[Past success] alone cannot establish current availability.
:::
