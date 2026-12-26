import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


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
  * Named policy for selecting inputs, evaluating jobs and deciding when {bpref "standing-policy-reconciliation"}[new evidence is due].
* * {deftech}[job]
  * Task identified within an evaluation by a segmented name. {bpref "discovery-observation"}[Membership] binds the payload to that invocation. {bpref "realization-registration-replay"}[`["ci.job"]` and `["ci", "job"]`] are distinct names.
:::

# Evidence and identity

## Evaluation

:::table +header
* * Term
  * Meaning
* * {deftech}[input observation]
  * Effective inputs with {bpref "discovery-observation"}[identity and provenance]. {bpref "absence-requires-coverage"}[Reuse] can preserve a citation.
* * {deftech}[evaluation invocation]
  * One evaluation with its own report history. Equal inputs can yield {bpref "membership-history"}[different memberships].
* * {deftech}[evaluator attempt]
  * An invocation ID and attempt number in the {bpref "scoped-jobset-registration"}[journal]. Replacing a lost producer uses a new attempt number. An attempt can be recorded before any process starts.
* * {deftech}[prelaunch receipt]
  * Result of a {bpref "headless-named-evaluation-consumer"}[request to prevent launch]. Creation or exact replay confirms the attempt was bound before ordinary `Begin`. A preparation failure can produce the {bpref "prelaunch-winner"}[same journal marker].
:::

## Authorization and execution

:::table +header
* * Term
  * Meaning
* * {deftech}[request generation]
  * Pair of request identity and generation used for {bpref "request-resolution"}[commit, read and retry].
* * {deftech}[assignment]
  * Authority over one pending generation. {bpref "request-resolution"}[Guarded completion] requires the current assignment.
* * {deftech}[grant receipt]
  * The {bpref "grant-receipt-replay"}[recorded result] of an assignment comparison, including refusal. {bpref "grant-receipt-replay"}[Exact replay] returns that result even after reassignment.
* * {deftech}[capacity hold]
  * Charge against available capacity. A {bpref "completion-store-interface"}[reservation] may outlive a terminal decision until settlement.
* * {deftech}[dispatch]
  * Work paired with a recorded claimant and assignment. Launch requires {bpref "grant-receipt-replay"}[current authority] and, for a reservation, a live hold.
* * {deftech}[attempt]
  * One physical execution. A {bpref "worker-settlement-quiescence"}[retry] can cause another attempt for the same assignment, with {bpref "usage-conservation"}[separate cost].
:::

## Artifacts

:::table +header
* * Term
  * Meaning
* * {deftech}[reference closure]
  * Selected artifacts and {bpref "reference-closure"}[everything reachable] by following references in one interpretation. A {bpref "reference-closure-certificate"}[certificate] must resolve every declared reference.
* * {deftech}[Publication]
  * Evidence that all selected outputs and their {tech}[reference closure] are usable together in {bpref "publication-observation"}[one destination observation].
* * {deftech}[Retention]
  * A {ref "realization-interface"}[store] guarantee of {bpref "publication-establishes-usability"}[usability at every promised observation]. {bpref "store-retention-release"}[Past success] alone cannot establish current availability.
:::
