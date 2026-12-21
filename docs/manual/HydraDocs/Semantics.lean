import HydraRegistry.JobsetRunRegistry.Allocation
import HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery
import HydraRegistryShardSQLiteLaws.ShardAuthority.Refinement
import HydraEvaluationLaws.Execution.CausalAdmission
import HydraAuthorityLaws.Execution.BackendSubstitution
import HydraAuthorityLaws.Execution.GrantRecovery
import HydraAuthorityLaws.Execution.Service
import HydraAuthorityLaws.Execution.ConcurrentGrants
import HydraIngestion.EvaluationFailover
import HydraEvaluationLaws.Execution.ShardReportIdentity
import HydraAuthorityLaws.Execution.ExecutionAuthority
import HydraAuthorityLaws.Execution.GrantAuthorization
import HydraAuthorityLaws.Execution.RequestResolution
import HydraStoreLaws.Execution.JointExecution
import HydraPlacementLaws.Execution.PlacementAuthority
import HydraEvaluationLaws.Prelaunch
import HydraMeteringLaws.EvaluationCost
import HydraMeteringLaws.UsageWindow
import HydraStoreLaws.Execution.RetentionRelease
import HydraEvaluationLaws.Execution.PublishedRelease
import HydraStoreLaws.Realization
import HydraRegistryLaws.Execution.ReleasePolicy
import HydraQueue.NamedEvaluationMaterialization.Successor.Selection
import HydraStoreApi.AdmissibleRealization
import HydraStoreLaws.Capabilities
import HydraFoundationProof.Demand
import HydraSemantics.TwoStageLedger
import HydraSemantics.KeysetScan
import HydraCompletionLaws.Capacity
import HydraAuthorityLaws.ExecutionAdmission
import HydraRegistryLaws.Execution.RealizationRegistration
import HydraCompletionLaws.Execution.ReservedEvidence
import HydraEvaluationLaws.ReportReordering
import HydraEvaluationLaws.Execution.SharedAdmission
import HydraAuthorityLaws.Execution.StandingObligation
import HydraAuthority.WorkerExecution
import HydraPlacementLaws.Admission
import HydraQueueLaws.DurableQueue.HeldDecision
import HydraSystemLaws.Queue.DurableQueue.HeldService
import HydraPlacement.Snapshot
import HydraPlacementLaws.BudgetSelection
import HydraSystemLaws.Placement.Pause
import HydraDocs.Diagrams.Identity
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Request semantics" =>
%%%
tag := "semantics"
file := "Semantics"
%%%

{ref "design"}[Denotational design] specifies Hydra as a whole. Here each request denotes the answers and effects its caller may observe.

:::table +header
* * Subject
  * Laws
* * {ref "design-semantics"}[Evidence]
  * {ref "design-laws"}[Composition] and reuse
* * {ref "design-evaluation"}[Discovery] and {ref "design-realization"}[realization]
  * Provenance, joint outputs and {ref "design-publication"}[availability]
* * {ref "design-completion"}[Decisions] and {ref "design-standing"}[standing obligations]
  * Replacement, replay and delivery
* * {ref "design-measurements"}[Measurements]
  * {ref "design-admission"}[Admission], progress and {ref "design-accounting"}[accounting]
:::

{flow_chart HydraDocs.IdentityFlow.diagram "What identifies the outputs of a published job?"}

In a fixed history, the invocation and job name together locate a {bpref "job-membership"}[positive report] when one exists. For an {bpref "attributed-job-publication"}[attributed publication], one allowed interpretation resolves the derivation chain and supplies every selected output. One destination view must support the roots and their references together.

# Evidence and composition
%%%
htmlSplit := .never
%%%

## What an operation must preserve
%%%
tag := "design-semantics"
%%%

The {bpref "evidence-demand"}[demand] of a request relates accepted facts to justified results.

* For a deterministic operation, interpreting its result must give the same answer as applying the specified operation to the interpreted input. Equal meanings are interchangeable.

* When several outcomes are allowed, the reported values must be jointly admissible. {ref "design-progress"}[Progress] additionally requires a strategy that meets the service promise under its stated assumptions.

{ref "interfaces"}[Interfaces] specify operations. {ref "protocols"}[Protocols] specify exchanges and recovery. Each representation and transport must preserve the observations.

*Open obligation* marks a law or correspondence still to prove.

## When answers compose
%%%
tag := "design-laws"
%%%

Composition requires evidence of a shared context. Dependent demands share an intermediate answer. Output selections share one realization witness. Closure checks share one store observation.

Independent choices can yield a {bpref "mixed-output-counterexample"}[tuple no realization supplies]. Separate checks can succeed at different times without joint availability.

:::group "demand"
Evidence and composition
:::

:::definition "evidence-demand" (parent := "demand") (lean := "Hydra.Demand, Hydra.Demand.bind, Hydra.Demand.residual")
A {ref "design-demand"}[demand] maps accepted facts to justified results. A monotone demand preserves every justified result when facts are added. Binding uses the same facts for both stages. A residual supplies some facts in advance.
:::

:::theorem "applicative-evidence-composition" (parent := "demand") (uses := "evidence-demand") (lean := "Hydra.Demand.mem_bind, Hydra.Demand.residual_apply, Hydra.Demand.bind_eq_readerT, Hydra.Demand.image2_eq_bind")
In a common universe, `bind` agrees with `ReaderT` over the powerset monad `SetM`.
For fixed demands `D, G`, lifting `f` gives `Set.image2 f (D E) (G E)`, equivalently two binds with `G` independent of the first answer.
To exclude {bpref "mixed-output-counterexample"}[mixed outputs], fix the realization witness first or pass it through the bind.
:::

## Finite evidence and reuse

:::definition "finite-evidence-supports" (parent := "demand") (uses := "evidence-demand") (lean := "Hydra.FiniteSupports, Hydra.FiniteSupports.bind, Hydra.Demand.ofSupports")
`S : Result → Set (Finset Fact)` assigns alternative finite supports. Its demand satisfies `r ∈ ofSupports S E ↔ ∃ U ∈ S r, U ⊆ E`.
:::

:::theorem "finite-support-characterization" (parent := "demand") (uses := "finite-evidence-supports") (lean := "Hydra.Demand.ofSupports_mono, Hydra.Demand.ofSupports_scottContinuous, Hydra.Demand.scottContinuous_iff_exists_ofSupports, Hydra.Demand.bind_ofSupports")
`ofSupports S` is monotone, preserves `bind` via union of finite supports, and admits finite supports exactly when it preserves unions of nonempty directed families ([Scott continuity in Mathlib](https://api.cslib.io/docs/Mathlib/Order/ScottContinuity.html)). Every result at such a union holds at some member and has a finite witness.
:::

:::theorem "reuse-accepted-evidence" (parent := "demand") (uses := "evidence-demand") (lean := "Hydra.Demand.residual_empty, Hydra.Demand.residual_union, Hydra.Demand.residual_bind")
Let `R A D = residual D A`.

* `R A (bind D K) = bind (R A D) (fun a => R A (K a))`.
* `R ∅ D = D` and `R B (R A D) = R (A ∪ B) D`.
:::

:::proof "reuse-accepted-evidence"
At later evidence `E`, both stages read `A ∪ E`. The remaining identities use the unit and associativity of union.
:::

# Evaluation and provenance
%%%
tag := "design-evaluation"
%%%

The {ref "evaluation-interface"}[discovery interface] separates report values from certified coverage. Only coverage can justify absence.

:::group "evaluation"
Job discovery and provenance
:::

:::definition "discovery-observation" (parent := "evaluation") (lean := "Hydra.Evaluation.Discovery, Hydra.Evaluation.Discovery.lookup, Hydra.Evaluation.Discovery.ExtendsReports, Hydra.Evaluation.InputObservation, Hydra.Evaluation.Result, Hydra.Evaluation.Observation, Hydra.Evaluation.Observation.admissible, Hydra.Evaluation.Result.cite")
A discovery pairs a partial map of names to jobs or diagnostics with a set of covered names; report extension is inclusion of report graphs, and restriction limits reports and coverage to `S`. The {ref "design-lookup"}[lookup rules] consult coverage only for unreported names.

An input observation records identity, effective input key and provenance. Each answer cites a discovery and its source observation.
:::

:::theorem "evaluation-reuse" (parent := "evaluation") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Result.cite_admissible_iff, Hydra.Evaluation.Result.cite_lookup, Hydra.Evaluation.Result.cite_observation, Hydra.Evaluation.Result.cite_result")
For admitted evidence, admissibility factors through specification, effective inputs and evaluation context. Reuse at equal values retains the new input observation and original provenance. The caller still checks whether its policy admits this prefix or sealed outcome.
:::

:::theorem "absence-requires-coverage" (parent := "evaluation") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Discovery.lookup_absent_iff, Hydra.Evaluation.Discovery.lookup_present_iff, Hydra.Evaluation.Discovery.lookup_error_iff, Hydra.Evaluation.Discovery.lookup_unknown_iff")
Absence requires a covered name with no report. Identical reports with different coverage can give absence and uncertainty; all known lookups remain stable iff reports extend and every previous absence stays covered and unreported.
:::

:::definition "accepted-report-prefix" (parent := "evaluation") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Prefix, Hydra.Evaluation.Prefix.offer, Hydra.Evaluation.Prefix.finish")
A prefix fixes its input observation. While open, a fresh name inserts, an equal normalized answer duplicates and a different answer at the same name conflicts.
Finish seals the reports with a terminal observation and separately justified coverage. Sealed prefixes refuse offers.
:::

:::theorem "accepted-report-preservation" (parent := "evaluation") (uses := "accepted-report-prefix, absence-requires-coverage") (lean := "Hydra.Evaluation.Prefix.offer_inserted_iff, Hydra.Evaluation.Prefix.offer_preserves_result_source, Hydra.Evaluation.Prefix.finish_preserves_source_and_reports, Hydra.Evaluation.Prefix.finish_lookup_absent_iff")
Only open, fresh offers change state. They expose exactly the inserted answer and preserve previous bindings and source.
First finish fixes terminal and coverage, preserving reports and source. Unreported names are then absent exactly within coverage. Later finishes have no effect.
:::

A terminal status can precede delayed reports. Certification must account for every report affecting the scope. This model introduces coverage at finish. Earlier subtree certification would require an extension law preserving certified absences.

## Distributed discovery

:::group "distributed-discovery"
Scoped evaluation
:::

:::theorem "scoped-discovery-coverage" (parent := "distributed-discovery") (uses := "absence-requires-coverage") (lean := "Hydra.Evaluation.Distributed.assemble_restrictions, Hydra.Evaluation.Distributed.mem_assemble_iff, Hydra.Evaluation.Distributed.assemble_eq_knownGraph_iff, Hydra.Evaluation.Distributed.local_admissibility_does_not_compose")
For one invocation and source, assembly is a relational image preserving unions and matching restrictions on scopes. Matching fragments justify scoped reports and absence only at covered omissions, defining a partial function iff known answers agree at each name; however, disjoint locally admissible fragments can still admit no common witness.
:::

:::theorem "exact-discovery-inventories" (parent := "distributed-discovery") (uses := "scoped-discovery-coverage, absence-requires-coverage") (lean := "Hydra.Evaluation.Distributed.scoped_membership_common_iff, Hydra.Evaluation.Distributed.Coverage.exact_iff_overlap_and_union, Hydra.Evaluation.Distributed.Coverage.lookup_absent_iff")
A common membership set exists iff exact observations agree on covered overlaps. Inventories list reported names including diagnostics; exactness against a retained map equals overlap agreement plus equality of combined listings and reported names within the union of scopes (so `absent = (⋃ scopes) ∖ (⋃ listings)`), whereas omissions or agreements in the union alone can hide retained jobs.
:::

:::theorem "common-discovery-reference" (parent := "distributed-discovery") (uses := "exact-discovery-inventories, absence-requires-coverage") (lean := "Hydra.Evaluation.Distributed.Coverage.admissible_iff, Hydra.Evaluation.Distributed.Coverage.compatible_partial_reference, Hydra.Evaluation.Distributed.Coverage.repartition_iff")
Exact inventories and consistency with one permitted discovery hold iff every listed name has a retained report and one permitted discovery preserves all retained jobs and diagnostics (even outside the scopes) while establishing absence at every scoped omission; repartition preserves known answers iff new scopes cover all earlier absences. Per-name witnesses and membership equality alone do not identify a common reference.
:::

### Combining shard reports

:::group "distributed-evaluator-correspondence"
Distributed evaluator correspondence
:::

:::theorem "shard-assembly-with-history" (parent := "distributed-evaluator-correspondence") (uses := "job-membership, scoped-discovery-coverage, exact-discovery-inventories") (lean := "Hydra.Evaluation.Distributed.assemble_with_history_iff, Hydra.Evaluation.Distributed.assignment_does_not_certify_absence, Hydra.Controller.ShardAuthority.Refinement.checked_citation, Hydra.Controller.ShardAuthority.Refinement.open_refinement")
Combine the parent’s recorded jobs and diagnostics with matching shard answers (excluding earlier absences): this union gives the known answers iff history accepts the candidate, shard answers agree, every new report comes from a matching shard, and every covered omission has a matching certifying shard. Checked shard citations and finite-request normalization (`ShardAuthority.Refinement`) assemble open and sealed shard positives into one permitted answer when positives are directed.
:::

:::theorem "distributed-evaluator-refinement" (parent := "distributed-evaluator-correspondence") (uses := "shard-assembly-with-history, common-discovery-reference, evaluation-shard-publication, evaluation-replacement-reports") (tags := "open-obligation")
*Open obligation.* Establish a common interpretation for actual evaluator results, including inventory scopes, provisioning, immutable reads and replay. Check authority at first admission despite late reports. Relate any completion of accepted predecessor bytes to that admission and preserve the original attribution. A historical grant alone cannot resolve a replacement race. A checked candidate may lack a committed seal. Positive facts retain segmented names, normalized derivations and outputs. Prove absence, diagnostic agreement, exhaustive coverage and aggregate correctness separately, including ancestor failures and unresolved shards.
:::

:::proof "distributed-evaluator-refinement" (uses := "sqlite-report-admission, postgres-first-report-admission, managed-warm-selection-recovery")
*Proof plan.* Relate the two guarded admissions and the explicit managed selection repair to real journal and registry histories. Establish that joint shard recovery preserves the same attribution and accounts for every assigned scope before interpreting a seal. A compatible successor must recover the original citation and key when reusing a reported fact.
:::

:::theorem "scoped-shard-frontier" (parent := "distributed-discovery") (uses := "scoped-discovery-coverage") (lean := "Hydra.Evaluation.ShardAuthority.State.perform_accounted, Hydra.Evaluation.ShardAuthority.State.settle_installs, Hydra.Evaluation.ShardAuthority.State.stale_settlement_refused, Hydra.Evaluation.ShardAuthority.State.readyToSeal_iff")
Settlement atomically replaces one obligation by its certified portion and finite successors, preserving the union of certified, failed and outstanding scopes. Stale children cannot settle. Exact replay preserves receipt and state.
:::

:::theorem "canonical-shard-report-citation" (parent := "distributed-discovery") (uses := "job-membership, realization-registration-replay, scoped-shard-frontier") (lean := "Hydra.Evaluation.ShardReportIdentity.State.extends_of_steps, Hydra.Evaluation.ShardReportIdentity.State.compatible_reuses_registration, Hydra.Evaluation.ShardReportAuthority.claim_fences_reports, Hydra.Evaluation.ShardReportAuthority.fresh_accepted_authorized")
The first accepted positive fixes its citation. After replacement, exact retry recovers its receipt. A compatible successor answer reuses citation and realization key. Fresh unauthorized reports add nothing.
:::

:::theorem "durable-shard-delegation" (parent := "distributed-evaluator-correspondence") (uses := "distributed-evaluator-refinement, durable-evaluation-journal, scoped-shard-frontier, canonical-shard-report-citation, evaluation-shard-publication") (tags := "open-obligation")
*Open obligation.* Show that recovered frontier operations and citations belong to the same protected parent history (including checked successor partitions, joint recovery logs, and configured SQLite joint checkpoints). Bind assignment identities to the eligible roster and certified scopes to the accepted inputs. A replacement must see the original obligation or its settlement with all uncovered successors. Preserve exact receipts, physical evidence and the first realization binding across recovery. An earlier journal check cannot authorize a fresh effect after supersession.

The SQLite child replay fixture reopens a provisioned journal across three processes and rejects the wrong identity. A completed cursor can still miss a fork beyond its probe. Establish that the configured joint checkpoint covers the actual effects (`upgrade-shard-registry`). A matching policy identifier cannot authenticate callback behavior, effective inputs or exclusive storage. These remain part of {bpref "durable-shard-runtime-refinement"}[runtime correspondence].
:::

## Membership and report replay

:::definition "job-membership" (parent := "evaluation") (uses := "discovery-observation, accepted-report-prefix") (lean := "Hydra.Evaluation.Result.membership, Hydra.Evaluation.MembershipHistory, Hydra.Evaluation.MembershipHistory.lookup, Hydra.Evaluation.MembershipHistory.Accepts, Hydra.Evaluation.MembershipHistory.record")
`(invocation, name) ↦ (source, job)` retains the whole positive report, including any derivation and named outputs. Updates at that invocation must preserve source and extend reports. Incompatible proposals have no effect.
:::

:::theorem "membership-history" (parent := "evaluation") (uses := "job-membership, accepted-report-preservation") (lean := "Hydra.Evaluation.Result.membership_iff_lookup, Hydra.Evaluation.MembershipHistory.lookup_record_of_accepts, Hydra.Evaluation.MembershipHistory.accepts_offer_of_recorded, Hydra.Evaluation.MembershipHistory.lookup_foldl_record_preserved")
Compatible records expose the reported memberships and leave other invocations unchanged. Offers and finish are compatible prefix updates. Finite sequences of proposed records preserve every positive lookup.
:::

:::theorem "input-does-not-identify-membership" (parent := "evaluation") (uses := "membership-history") (lean := "Hydra.Evaluation.MembershipHistory.input_observation_does_not_determine_membership")
The same input observation and name can yield different jobs across invocations. Input alone cannot recover both.
:::

Adapters must preserve attribution and history. Absence requires coverage. Current results require an invocation selection policy.

:::group "evaluation-journal-semantics"
Evaluation replay and checkpoints
:::

:::theorem "disjoint-invocation-allocation" (parent := "evaluation-journal-semantics") (uses := "journal-invocation-namespace") (lean := "Hydra.Controller.JobsetRunRegistry.Allocation.exists_reserve, Hydra.Controller.JobsetRunRegistry.Allocation.reserve_owner, Hydra.Controller.JobsetRunRegistry.Allocation.reserve_key_injective, Hydra.Controller.JobsetRunRegistry.Allocation.reserve_disjoint")
One successful check binds the registry to both the assignment and its listed owner interval. Each allocated number identifies a unique entry. Distinct owners in the assignment have disjoint inclusive intervals.
:::

Separate checks can assign `1–17` to A and B. Allocators sharing a journal must agree on ownership and retain each allocation history. Number order across owners implies no commit order.

:::theorem "report-inbox-exact-retention" (parent := "evaluation-journal-semantics") (uses := "accepted-report-preservation, input-does-not-identify-membership") (lean := "Hydra.Evaluation.Journal.replay_append, Hydra.Evaluator.ReportDelivery.State.exact_retention_iff, Hydra.Evaluator.ReportDelivery.State.project_eq_of_same_events, Hydra.Evaluation.Journal.Failover.acknowledged_seal_survives")
At a fixed invocation, journal and receiver trace replays compose over finite receipt chunks (`replay_append`); admissible fresh reports at distinct positions commute on discovery, and an inbox retains exactly the distinct delivered events across arbitrary omissions, repeats and orders iff one inbox accommodates all rows and markers compatibly (`exact_retention_iff`). Extending a protected acknowledged prefix across promotion preserves all acknowledged reports, the first marker and any sealed inbox, while mixing attempts or omitting a marker can diverge on absence.
:::

## Preventing a delayed evaluator launch

A {tech}[prelaunch receipt] for creation or replay establishes that withdrawal won the first binding of an {tech}[evaluator attempt]. The table assumes matching sources.

:::table +header
* * Prior binding
  * Begin
  * Prelaunch
* * Unused
  * Bind and grant launch
  * Bind and seal zero reports with origin
* * Begin
  * Replay without permission
  * Occupied, even before launch
* * Prelaunch
  * Replay without permission
  * Replay same outcome, conflict otherwise
:::

:::definition "prelaunch-authority" (parent := "evaluation-journal-semantics") (lean := "Hydra.Evaluation.Prelaunch.Winner, Hydra.Evaluation.Prelaunch.begin, Hydra.Evaluation.Prelaunch.prelaunch, Hydra.Evaluation.Prelaunch.terminal")
Begin and prelaunch compete for the first binding of one attempt. Only begin creation grants launch permission. Prelaunch creation binds the source, seals zero reports and records the seal’s origin atomically.

A different source conflicts with either binding. Prelaunch replay additionally requires an identical outcome.
:::

:::theorem "prelaunch-winner" (parent := "evaluation-journal-semantics") (uses := "prelaunch-authority, protected-authority-promotion-history") (lean := "Hydra.Evaluation.Prelaunch.begin_created_iff, Hydra.Evaluation.Prelaunch.prelaunch_won_iff, Hydra.Evaluation.Prelaunch.never_both, Hydra.Evaluation.Prelaunch.protected_stop_blocks_launch")
Begin grants permission iff unused. Prelaunch creates or replays iff the resulting binding records that source and prelaunch outcome. Ordered history extension preserves the first binding and winner, and once protected across promotion, a prelaunch winner permanently excludes fresh launches (whereas fencing an unprotected prelaunch or reading an empty attempt leaves delayed begin possible).
:::

Order both commands at one authority, fence old writers and protect the winner before relying on it. Only begin creation grants permission. If begin wins, {bpref "settlement-covers-pending-starts"}[safe release] must account for the producer and outstanding permission.

## Replacing an interrupted evaluation

Replacement requires capacity for concurrent attempts, a fresh attempt identity and a rule for accepting reports across assignments. Both attempts can use the same journal.

:::theorem "evaluation-replacement-grant" (parent := "scheduling") (uses := "worker-start-replay, atomic-reservation-and-grant, grant-receipt-replay, disjoint-invocation-allocation") (lean := "Hydra.Evaluation.Recovery.replacement_granted, Hydra.Evaluation.Recovery.stale_comparison_refused, Hydra.Evaluation.Recovery.attempt_injective, Hydra.Evaluation.Recovery.replacement_capacity")
Assume the original receipt, matching pending dispatch and all holds. A fresh same-generation operation expecting that assignment with an admissible placement installs the next assignment, records its receipt and adds the disjoint new allocations (requiring capacity for concurrent attempts and strictly increasing attempt numbers per invocation, since an open prefix cannot decide quiescence). Original replay recovers the old assignment without change. A fresh competitor expecting the old assignment fails.
:::

The original producer may still run. Adapters must justify {bpref "worker-execution-refinement"}[continuous allocation ownership] and {bpref "settlement-covers-pending-starts"}[each release].

:::theorem "evaluation-replacement-reports" (parent := "evaluation-journal-semantics") (uses := "evaluation-replacement-grant, report-inbox-exact-retention, canonical-shard-report-citation") (lean := "Hydra.Evaluation.Recovery.other_attempts_preserve, Hydra.Evaluation.Recovery.superseded_reports, Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection.proposed, Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection.registered_iff")
Events appended for other attempts preserve the original replayed inbox. Within one authority history, identify producers by generation and assignment: after replacement, admission against the current pending assignment rejects fresh predecessor reports, while exact retry of an accepted predecessor report recovers its citation. For successor selection (`SuccessorSelection.lean`), comparing the successor prefix against the retained range preserves the original parent registration attempt, ordinal and raw-line evidence across compatible restarts.
:::

# Realization and dynamic outputs
%%%
tag := "design-realization"
%%%

The {ref "realization-interface"}[realization interface] accepts direct requests or job citations. Both resolve a root, a chain of generated outputs and a set of names under the caller’s evidence policy.

:::group "realization"
Named output bundles
:::

:::definition "realization-witness" (parent := "realization") (uses := "evidence-demand, dynamic-output-lookup") (lean := "Hydra.Realization.admissibleResults")
For each answer there exists an allowed interpretation `w`. It resolves the chain from the root to a terminal derivation `d` and supplies all requested names from the bundle at `d`. Explicit chain resolution remains obligatory for the empty selection.
:::

:::definition "realization-acceptance-policy" (parent := "realization") (uses := "realization-witness") (lean := "Hydra.Realization.Acceptance.Evidence, Hydra.Realization.Acceptance.Policy, Hydra.Realization.Acceptance.Accepts, Hydra.Realization.Acceptance.allowed, Hydra.Realization.Acceptance.Supplies")
Fix input identity, root and policy. Each observation binds an input and root to an interpretation with provenance, potentially combining several records. Provenance can identify the address resolver.

Admission requires matching input and root, realization validity, trusted origin and freshness on that same observation. Resolve the chain from this root.
:::

:::theorem "accepted-realization-substitution" (parent := "realization") (uses := "realization-acceptance-policy") (lean := "Hydra.Realization.Acceptance.answer_iff, Hydra.Realization.Acceptance.results_insert, Hydra.Realization.Acceptance.substitute, Hydra.Realization.Acceptance.same_address_insufficient")
An answer qualifies iff one admitted observation resolves the chain and supplies the entire selection. Adding such an observation adds exactly its answer by union. A qualifying import and fresh attempt with equal selected artifacts are interchangeable despite different provenance or unselected outputs, whereas stale, untrusted or wrong-input observations at the same address never qualify; restriction to fewer names preserves admissibility (`restrict_admissibleResults`).
:::

Provenance queries distinguish origins. Adapters must justify address resolution and the policy checks. Publication additionally requires destination usability.

## Citing a discovered job

:::definition "cited-realization-results" (parent := "realization") (uses := "job-membership, evidence-demand, membership-history") (lean := "Hydra.Realization.citedResults")
A cited demand pairs the reported job’s realization answers with the original input observation and job name; positive membership (even during open evaluation) and selection policy justify a citation whose direct erasure recovers the resolved answers at the same evidence. Adapters must establish common resolution, selection and policy.
:::

## Combining named outputs

:::theorem "mixed-output-counterexample" (parent := "realization") (lean := "Hydra.Realization.independent_projections_exact_iff, Hydra.Realization.independent_projections_can_add_outcomes, Hydra.Realization.Interpretation.exists_extension_iff_agree, Hydra.Realization.compatible_reports_without_joint_answer")
Admissible pairs factor as `P = π₁ P × π₂ P` iff every recombination of two admissible pairs is admissible. Two distinct diagonal pairs yield a mixed pair in the product of projections that neither witness supplies, and even partial observations with a common extension can lack any admitted joint interpretation.
:::

## Following a generated derivation

:::definition "dynamic-output-lookup" (parent := "realization") (lean := "Hydra.Realization.Interpretation, Hydra.Realization.Interpretation.output, Hydra.Realization.Interpretation.resolveChain, Hydra.Realization.Interpretation.resolveOutput")
In one interpretation, a step looks up a named output in the current derivation’s bundle and interprets it as the next derivation.
Final lookup reads the terminal bundle. Joint lookup reads all requested names from that bundle.
:::

:::theorem "compose-output-lookups" (parent := "realization") (uses := "dynamic-output-lookup") (lean := "Hydra.Realization.Interpretation.resolveChain_append, Hydra.Realization.Interpretation.resolveOutput_append, Hydra.Realization.Interpretation.resolveChain_stable, Hydra.Realization.Interpretation.resolveOutput_stable")
In one interpretation, `resolve d (xs ++ ys) = (resolve d xs).bind (fun e => resolve e ys)` (Kleisli composition for `Option`). Extending known bundle bindings preserves successful chain and output lookups when generated derivation objects retain their interpretation.
:::

# Availability and publication
%%%
tag := "design-publication"
htmlSplit := .never
%%%

## References and availability

:::group "reference-closures"
References and availability
:::

:::definition "reference-closure" (parent := "reference-closures") (lean := "Hydra.Availability.referenceClosure, Hydra.Availability.usable")
Fix exact object identities and complete references `R`. Write `C S` for the image of roots `S` under reflexive transitive reachability (`C (S ∪ T) = C S ∪ C T`).
For one observation with accessible objects `A`, `usable S ↔ C S ⊆ A ↔ S ⊆ U A` (adjunction with largest usable root set `U A`). Root presence alone never suffices when a transitive dependency is unavailable.
:::

:::theorem "reference-closure-certificate" (parent := "reference-closures") (uses := "reference-closure") (lean := "Hydra.Availability.usable_iff_exists_closed_subset, Hydra.Availability.finite_usable_iff_exists_finite_closed_subset")
Usability is equivalent to a certificate `S ⊆ K ⊆ A` with `K` closed under immediate references.
A finite certificate exists iff the roots are usable and `C S` is finite. Backend references must be complete.
:::

:::definition "addressed-reference-closure" (parent := "reference-closures") (uses := "reference-closure") (lean := "Hydra.AddressedClosure.usable")
One view resolves addresses and identifies accepted artifacts. Exact roots must be accepted and every transitively required address must resolve to an accepted artifact in this view.
:::

:::theorem "addressed-closure-certificate" (parent := "reference-closures") (uses := "addressed-reference-closure, reference-closure-certificate") (lean := "Hydra.AddressedClosure.usable_iff_exists_closed_subset, Hydra.AddressedClosure.not_usable_of_unresolved_root_reference, Hydra.AddressedClosure.usable_of_eqOn, Hydra.AddressedClosure.resolved_root_is_insufficient")
Usability is equivalent to an accepted set containing the roots and a resolution for every address declared by its members (one unresolved root reference suffices for failure). A coherent replacement view preserving declarations and resolutions on a closed certificate covering the roots preserves usability, whereas separate views resolving different dependencies do not compose.
:::

## Publication and retention

:::group "availability"
Publication and retention
:::

:::definition "publication-observation" (parent := "availability") (uses := "dynamic-output-lookup, reference-closure") (lean := "Hydra.Publication.published, Hydra.Publication.retained")
Publication requires every selected name to resolve to a usable root under one realization and one destination observation. The caller’s validity and trust criteria determine which artifacts are acceptable together.
Retention fixes references and requires publication at every promised observation; an output can disappear between observations, so single-view publication never implies retention.
:::

:::theorem "publication-establishes-usability" (parent := "availability") (uses := "publication-observation, reference-closure") (lean := "Hydra.Publication.published_iff, Hydra.Publication.published_union, Hydra.Publication.resolved_publication_iff, Hydra.Realization.admissibleResults_usable_iff")
Publication holds iff every selected lookup succeeds and the destination accepts the joint reference closure (preserving chains and joint outputs for admissible realizations).
With fixed realization and view, the {ref "design-usable-outputs"}[union of two selections] is published exactly when each selection is published.
:::

:::definition "resolved-store-observation" (parent := "availability") (uses := "publication-observation") (lean := "Hydra.StoreObservation, Hydra.StoreObservation.published, Hydra.StoreObservation.retained, Hydra.StoreObservation.retainsExactClosure")
A view pairs complete immediate references between exact identities, including unavailable targets, with the jointly accepted artifacts. Use the {bpref "addressed-closure-certificate"}[addressed criterion] when resolution is required. Multiple services may supply one coherent view.
Retention requires usability of the selection at each promised view. Exact retention also fixes the reachable identities across views.
:::

:::theorem "store-retention-versus-closure" (parent := "availability") (uses := "resolved-store-observation, publication-establishes-usability") (lean := "Hydra.StoreObservation.published_iff, Hydra.StoreObservation.published_fixed_iff, Hydra.StoreObservation.retained_of_exactClosure, Hydra.StoreObservation.retained_publication_does_not_imply_stable_closure")
Publication requires defined outputs and a usable joint closure. Fixed references recover the earlier predicates. For defined roots, exact retention implies publication throughout.
The converse fails. An immutable usable root can reference one stable address resolving to different exact artifacts over time.
:::

:::definition "artifact-publication" (parent := "availability") (uses := "resolved-store-observation, realization-witness, addressed-closure-certificate") (lean := "Hydra.JobPublication.directResults")
One-time publication pairs one allowed realization of all selected names, including generated outputs, with usability of its complete addressed closure at the specified destination view.
:::

Adapter receipts (`NamedDeliveryGrpc.lean`, `NativePublication.lean`, `NativeWorkerAuthority.lean`) bind subscriber issuances, native store captures and joint family checks to one coherent receiving view when protected registrations preserve reachable closures.

:::theorem "publication-acknowledgment-refinement" (parent := "availability") (uses := "artifact-publication, compose-output-lookups, nix-store-interval") (tags := "open-obligation")
*Open obligation.* Relate command success to one-time publication. Establish the selected work, destination, observation time and coherence across closure reads. Specify what a recovered receipt establishes after change.
:::

:::proof "publication-acknowledgment-refinement" (uses := "named-sender-delivery, managed-warm-scheduled-publication")
The Nix recovery check compares a later observation with the original selection. A paired Observe identifies work retained at the receiver’s capture. The named recovery law needs the original successful worker read, an independently provisioned subscriber mapping and a protected pair of files. The deployment must prevent substitution of a different issuance beside identical public acknowledgment bytes and justify coherence across calls.

The {bpref "managed-warm-scheduled-publication"}[indexed gateway] and {bpref "named-sender-delivery"}[sender restart] can independently recover one output at the same protected reference. With the original worker read, paired receiver executions and a faithful interpretation of each capture, each check establishes one-time publication at its own receiving observation exactly when an allowed realization supplies the artifact. The indexed read also binds the winning assignment and the full issued table. Identifying the live authorities and the time of each capture remains external. The gateway’s “Current retention verified for this read” describes the {bpref "managed-warm-scheduled-publication"}[individual output check]. Two checks can succeed on the same page even when the receiver never holds both roots together. A joint publication claim needs a common receiving view, and use after the read needs retention through that use or a check at the point of use.

The {bpref "named-sender-delivery"}[grouped PostgreSQL reader] recovers the registered work, exact order and first receiving reference from a positive read. A paired Observe ties the issued worker table to that receiving capture. The deployment still needs a continuous protected history and an authenticated exchange for this invocation. A historical confirmation alone cannot supply that capture.

The {bpref "named-sender-delivery"}[direct sender] needs the original approved export and its protected confirmation history. Match the sender’s order to that export. Distinct registrations can produce identical orders and acknowledgments.

Native results and {bpref "managed-warm-scheduled-publication"}[scheduled named rows] use the joint family criterion (`Hydra.Store.PublicationRefinement.Joint`): locate each query in the history of one physical receiver and cover every intervening change through one common observation. The named destination labels vary with the source references. A logical receiver name alone cannot identify that history. Require one allowed realization for the full selection.

The {bpref "retained-selection-transfer"}[local family operation] verifies the full selection together and pins its roots independently. The {bpref "retained-selection-transfer"}[local scheduled adapter] checks approved orders against both histories before this capture. The {bpref "retained-selection-transfer"}[worker command] takes those rows from a locked receiver policy. For a recovered independent hold, the {bpref "retained-selection-transfer"}[SQLite issuance result] derives the ordered answer from the checked rows under per-dispatch admission and the stated extension condition. Authenticate the requested selection and producer evidence, interpret the receiving observation and show that the deployed reader used it.

A {bpref "retained-selection-transfer"}[checked joint registry read] identifies the recursive queries and verification input for the selected roots. Transfer requires a coherent origin and the final registrations and verified objects to describe one accepted receiving view. For the {bpref "native-http-historical-publication"}[reserved gateway], match the requested names to the returned builds of one derivation. One allowed realization must supply all the artifacts resolved from those paths at the joint capture.

The {bpref "native-http-historical-publication"}[native recheck] recovers the same closure at two observations when the journal preserves the accepted link and the registry preserves its binding. For acknowledged direct outputs, establish the protected insertion history behind each recorded link, the actual work and receiver identities, the order of the observations and any protection needed to combine them. A receiver can release the root between capture and reply, so availability at a later use needs its own evidence.
:::

## Retention through use

A {ref "receipt-handoff"}[registry acknowledgment] identifies one subject and reference. The {ref "artifact-store-interface"}[store contract] concerns usability through collection and failover. The {ref "managed-publication-checks"}[managed checks] exercise specific routes.

:::definition "publication-retention-contract" (parent := "retention-and-reclamation") (uses := "artifact-publication, store-retention-versus-closure") (lean := "Hydra.RetentionRelease.Promise, Hydra.RetentionRelease.Promise.allows, Hydra.RetentionRelease.Promise.kept")
For each use and owed observation, some permitted route must supply the whole usable selection and any prescribed exact closure. Routes may change or combine coherent services; under availability loss alone, promises survive iff each use has a permitted route whose joint closure remains usable and unaffected by retirement or removal (`kept_iff_retained`). Replacement and reply loss alone never end a promise.
:::

:::theorem "completion-without-publication" (parent := "availability") (uses := "resolved-store-observation") (lean := "Hydra.Completion.Evidenced.completion_survives_unusable_destinations, Hydra.AddressedClosure.usable_iff_resolved_usable_and_total")
Completion can cite an earlier publication despite collection or destination change. Let the reference relation contain exactly the successful resolutions of declared addresses. Addressed usability then holds iff resolved usability holds and every reachable declaration resolves. Fresh publication requires evidence at its own destination and observation.
:::

:::group "retention-and-reclamation"
Retention and reclamation
:::

:::theorem "store-retention-release" (parent := "retention-and-reclamation") (uses := "resolved-store-observation, authorized-demand-withdrawal") (lean := "Hydra.RetentionRelease.protects_image, Hydra.RetentionRelease.loses_protection_iff, Hydra.RetentionRelease.usable_after_collection_iff, Hydra.RetentionRelease.disjoint_at_effect_of_subset")
Each live reason protects its destination roots and transitive dependencies. Last protection ends when every reaching reason withdraws. With fixed references, roots remain usable after removal iff initially usable and their joint closure avoids the removal.
A prior disjointness check suffices if live reasons only shrink before the effect and bindings stay fixed. A new hold on another root can restore protection through a dependency invisible in the root set.
:::

:::theorem "retention-release-authority-refinement" (parent := "retention-and-reclamation") (uses := "store-retention-release, completion-without-publication, publication-retention-contract, named-sender-delivery") (tags := "open-obligation")
*Open obligation.* Relate retirement, admission and physical release at collection time. Establish who may end each promise and how use ends. Readiness requires drained holds and exclusion of new ones. Cover all histories naming the same reference, pending guarded commits, live promises and independent holders. Justify stable bindings and registered protection at every affected route. Check the whole affected closure at the effect or fence conflicting new reasons.

For {bpref "named-sender-delivery"}[SQLite recovery], the reopened commands share the executor checked against the saved identity. The {bpref "named-sender-delivery"}[release plan] reopens every listed history in order before retirement. Preserve the plan and physical release capability across retries. Establish that the roster covers every authority and that each identity still names one writable history through release. A writable copy can preserve the identity.
:::

:::proof "retention-release-authority-refinement" (uses := "named-sender-delivery, retained-selection-transfer, web-native-worker-realization, managed-warm-input-retention")
The {bpref "named-sender-delivery"}[worker handover] concerns a provisional root. The {bpref "web-native-worker-realization"}[native gateway] has no operation to release the retained publication. Reclamation requires separate authority.

For {bpref "managed-warm-input-retention"}[advertised worker inputs], match the protected attachment to the exact execution occurrence. A busy registry can leave the input root in place after the worker confirms quiescence. To retry cleanup, preserve the original binding and prove that no further use can start. Returning capacity alone cannot justify removing the root.

The {bpref "named-sender-delivery"}[managed consumer] checks a durable hold and the exact physical binding before running a synchronous action. Show that every use follows an appropriate guard, that all releasers cooperate and that no use outlives its protection. A durable hold alone can survive the loss of its root in an omitted history.

The {bpref "named-sender-delivery"}[coordinated call] checks retirement in each listed history. Establish that every history able to admit a use or commit the reference participates in that fence, including across recovery. An omitted history can still commit after collection.

The {bpref "named-sender-delivery"}[surviving pin] supplies a fresh registration report for one guarded output after another namespace releases its pin. Establish that this registration protects the closure through collection.

To apply the {bpref "retained-selection-transfer"}[closure criterion], identify every active binding at collection time and supply one coherent observation for them all.

The {bpref "named-sender-delivery"}[cache publisher] uses the worker’s key lock through synchronous process completion, including a nonzero exit. A competing release can succeed after the lock drops even when the sender has no confirmation. Establish who protects the source through retries and who may end that protection.

The {bpref "named-sender-delivery"}[handoff after sender restart] rechecks the saved receiving reference and guards its registered root while releasing the issued worker handle. The worker binding must match the provisioned store selector. The caller still needs permission to end that hold and evidence that the selector continues to name the same physical store.

The {bpref "named-sender-delivery"}[release retry] can finish retiring names after an interruption. A marker observed by a later resume prevents reinstalling the roots through that call. Neither observation establishes when other holders stopped using the closure.

The file adapter exposes the checks and writes between locking and unlocking. A deployment must establish shared lock identity and exclusion and connect the authorized ends of use to collection.
:::

# Request decisions and assignment authority
%%%
tag := "design-completion"
%%%

:::group "requests-and-reports"
Request decisions and assignment authority
:::

:::definition "request-resolution" (parent := "requests-and-reports") (uses := "evidence-demand") (lean := "Hydra.RequestResolution.Request, Hydra.RequestResolution.Attempt, Hydra.RequestResolution.WorkerObservation, Hydra.RequestResolution.Policy, Hydra.RequestResolution.Request.admits")
A request binds a generation, owner and intended answer. Reports carry generation, claimant, assignment and provenance. Success and failure require an exact generation match.

* Success requires admissible positive evidence (input observation and execution start have separate freshness tests).
* Failure requires evidence the policy accepts as definitive (including refusal before execution).
* An unconfirmed worker observation supplies no proposal.
:::

:::theorem "request-evidence-guard" (parent := "requests-and-reports") (uses := "request-resolution, evidenced-terminal-history") (lean := "Hydra.RequestResolution.Request.propose_eq_some_iff, Hydra.RequestResolution.Request.resolve_unconfirmed, Hydra.RequestResolution.Request.resolve_committed, Hydra.RequestResolution.Request.misclassified_cut_changes_pending")
If the policy admits a worker’s proposal and the authority commits it under the reported claimant and assignment, the terminal read returns that decision, including any success reference. A report for the wrong generation or an unconfirmed observation leaves history unchanged. Misclassifying a cut as definitive failure can turn a pending request into a terminal failure.
:::

:::theorem "request-policy-substitution" (parent := "requests-and-reports") (uses := "request-evidence-guard, authorized-demand-withdrawal") (lean := "Hydra.RequestResolution.Request.noExtra_iff, Hydra.RequestResolution.Request.Restricts.trans, Hydra.RequestResolution.Request.resolve_eq_of_mutual, Hydra.RequestResolution.Request.abstention_changes_history")
For every attempt and observation, start both policies from the same authority state. A replacement can abstain or agree exactly on a resolution and can withdraw only reasons the original policy permits. This requires the same generation and authorized principal. Every accepted success must meet the original input and execution bounds and output policy. A matching-generation failure classified as terminal must also be definitive under the original policy.

Mutual agreement preserves the full resolution transition for the same attempt and observations. A one-sided replacement can defer an original terminal failure and later accept a success, giving a different history. Deployment must bind the original policy, classify evidence and authenticate the relevant authority.
:::

:::theorem "joined-attempt-resolution" (parent := "requests-and-reports") (uses := "request-evidence-guard, authority-history-safety") (lean := "Hydra.RequestResolution.Request.settleJoined_authority, Hydra.RequestResolution.Request.settleJoined_steps, Hydra.RequestResolution.Request.settleJoined_commits, Hydra.RequestResolution.Request.settleJoined_grants_successor")
Use matching execution and completion histories. A held attempt with confirmed quiescence settles under its own key and assignment (whole-attempt termination or unused permission retirement). From the same starting history, alternative request policies affect only the decision side of this step; abstention preserves the completion history while letting a fresh operation acquire the successor when placement is admissible.

Adapter-specific policies (`NamedRealizationScope.lean`, `NamedFailure.lean`, `JoinedEvaluationRetry.lean`, `NamedAdmission.lean`) instantiate this boundary for direct `BuildIngress` reuse, managed SQLite `terminalJoinedFailure`, explicit evaluator retry cuts, and PostgreSQL `evaluationFailurePolicy` registrations.
:::

:::theorem "request-policy-refinement" (parent := "requests-and-reports") (uses := "request-evidence-guard, request-policy-substitution, http-gateway-dispatch, joined-attempt-resolution, postgres-evaluation-turnover") (tags := "open-obligation")
*Open obligation.* Validate each adapter against the accepted request and policy. Require provenance and result evidence for success. Treat Nix errors, limits and cuts as failures only with definitive policy evidence. Preserve recovery while the outcome is unknown. The {bpref "http-gateway-dispatch"}[direct shared gateway] pins support across replacement and checks fresh observations. Its registry must still associate the generation with the accepted selection, report and policy throughout execution. Establish the corresponding policy links for evaluator, scheduled and other realization paths, including recovery of unknown outcomes.

For {bpref "http-gateway-dispatch"}[reserved publication], replacement preserves the declared platform set and the gateway rechecks the parent and selection. An inconclusive observation leaves the claim eligible for {bpref "http-gateway-dispatch"}[another inspection]. Establish that the original request authorized that set, that its requirement read was authentic and that every writer preserved the same authority through commitment and replay.

The {bpref "http-gateway-dispatch"}[scalar direct path] preserves a retained pending assignment when its observation is inconclusive. It still needs protected result evidence and a way to recover that original attempt under its accepted policy.

The {bpref "joined-attempt-resolution"}[retirement rule] allows a quiescent evaluator attempt to settle while a retryable result leaves the request pending. Applying it needs a retained classifier for the accepted request and a recovery trigger that survives release of the old hold. For {bpref "postgres-evaluation-turnover"}[PostgreSQL evaluator retries], establish that the {bpref "postgres-evaluation-turnover"}[recovered report] came from the authorized execution and the protected transfer. Establish successor enrollment and Start separately. For the {bpref "postgres-evaluation-turnover"}[successor visitor], show that the execution boundary fences a delayed Start if permission ends after the last dispatch check.
:::

:::proof "request-policy-refinement" (uses := "postgres-evaluation-turnover")
The {bpref "postgres-evaluation-turnover"}[explicit cancellation adapter] checks independent authorization and retirement of the exact successor before requesting cancellation. It asks to release that assignment only after a committed or replayed cancellation. Applying this result requires a durable prelaunch fence with its exact zero-report readback or, if Begin won, a joined terminal with independent confirmation of whole-attempt quiescence. Establish the corresponding guards for other writers separately.
:::

## Decisions under replacement

:::definition "sequential-completion-history" (parent := "requests-and-reports") (lean := "Hydra.Completion.Key, Hydra.Completion.Outcome, Hydra.Completion.Observation, Hydra.Completion.History, Hydra.Completion.History.read, Hydra.Completion.History.reserve, Hydra.Completion.History.resolve")
A history maps each generation to `unknown`, `pending` or `terminal d`. Read returns that value. Reserve moves unknown to pending. Resolve takes a proposed success, failure or cancellation. The caller interprets {bpref "request-resolution"}[worker reports] and cancellation requests before proposing a decision.
:::

:::theorem "completion-preserves-decisions" (parent := "requests-and-reports") (uses := "sequential-completion-history") (lean := "Hydra.Completion.History.resolve_commits, Hydra.Completion.History.resolve_replay, Hydra.Completion.History.resolve_conflict, Hydra.Completion.History.decisions_subset_resolve")
For proposal `d` on a generation, `pending` commits `d`, `unknown` returns unknown, `terminal d` returns already committed, and `terminal e` (`e ≠ d`) conflicts. Resolve changes history only when it commits; reserve and resolve preserve all recorded decisions and other generations’ reads.
:::

:::definition "guarded-completion-history" (parent := "requests-and-reports") (uses := "sequential-completion-history") (lean := "Hydra.Completion.Authorized.State, Hydra.Completion.Authorized.State.history, Hydra.Completion.Authorized.State.reserve, Hydra.Completion.Authorized.State.assign, Hydra.Completion.Authorized.State.resolve")
A pending generation starts unassigned. Grant installs fresh authority for that generation iff the expected assignment matches. The worker supplies its assignment with the decision. A commit records both.
:::

:::theorem "guarded-completion-preserves-decisions" (parent := "requests-and-reports") (uses := "guarded-completion-history, completion-preserves-decisions") (lean := "Hydra.Completion.Authorized.State.resolve_commits_iff, Hydra.Completion.Authorized.State.resolve_stale, Hydra.Completion.Authorized.State.decisions_subset_steps, Hydra.Completion.Authorized.State.stale_after_replacement")
Forgetting assignments commutes with initialization, reservation and nonstale resolution, including the receipt. Replacement permanently invalidates the old assignment (a stale proposal changes nothing, even if its successor commits the same decision), and every finite history preserves prior decisions.
:::

## Recovering a grant receipt

The {ref "completion-interfaces"}[completion interfaces] distinguish three observations.

:::table +header
* * Observation
  * Determines
* * {tech}[grant receipt]
  * Result of one comparison
* * {bpref "current-dispatch-recovery"}[Current dispatch]
  * Authority of a pending assignment at this snapshot
* * Completion read
  * Status and any recorded decision
:::

:::definition "grant-receipt" (parent := "requests-and-reports") (uses := "guarded-completion-history") (lean := "Hydra.Completion.GrantRecovery.Request, Hydra.Completion.GrantRecovery.Receipt, Hydra.Completion.GrantRecovery.State.grant")
Key each comparison by generation and operation identity. First use records claimant, expected assignment, dispatch descriptor and result, including refusal. Success installs the assignment and descriptor atomically.
:::

:::theorem "grant-receipt-replay" (parent := "requests-and-reports") (uses := "grant-receipt, guarded-completion-preserves-decisions") (lean := "Hydra.Completion.GrantRecovery.State.fresh_grant_refines, Hydra.Completion.GrantRecovery.State.replay, Hydra.Completion.GrantRecovery.State.replay_superseded, Hydra.Completion.GrantRecovery.State.lookupGrantReceipt_agrees_with_replay")
A fresh operation agrees with guarded assignment. Every finite grant history projects to a guarded history and preserves recorded comparisons. At a recorded key, exact replay (and read-only lookup) returns the original receipt without change, changed terms conflict for the original claimant, and a different claimant gets a mismatch. After replacement, the original grant still replays while its old terminal proposal is stale.
:::

## Recovering decisions and current assignments

:::theorem "evidenced-terminal-history" (parent := "requests-and-reports") (uses := "guarded-completion-preserves-decisions, grant-receipt-replay") (lean := "Hydra.Completion.Evidenced.State.resolve_committed, Hydra.Completion.Evidenced.State.resolve_replay, Hydra.Completion.Evidenced.State.resolve_conflicting_evidence, Hydra.Completion.Journal.Failover.acknowledged_observations_survive")
Success records an evidence reference; reads return the committed decision and erasure commutes with resolution. Exact evidence replays unchanged while a different success reference conflicts and preserves the original. Across promotion (`C ⪯ P ⪯ M ⪯ S`), terminal decisions and acknowledged grant receipts survive (omitting protection or using stale routing can lose or hide them).
:::

:::theorem "current-dispatch-recovery" (parent := "requests-and-reports") (uses := "grant-receipt-replay, dispatch-obligation") (lean := "Hydra.Completion.GrantRecovery.State.fresh_grant_dispatch, Hydra.Completion.GrantRecovery.State.pending_dispatch_of_steps, Hydra.Completion.GrantRecovery.State.successful_of_steps, Hydra.Completion.GrantRecovery.State.preserves_iff")
A successful fresh grant exposes its dispatch immediately. After any finite history from empty, each pending assignment yields its original operation, claimant, assignment and descriptor, and each successful decision selects that same original tuple through every finite extension.
:::

:::theorem "current-dispatch-keys" (parent := "requests-and-reports") (uses := "current-dispatch-recovery, grant-receipt-replay") (lean := "Hydra.Completion.DispatchDiscovery.mem_eligibleKeys_iff, Hydra.Completion.DispatchDiscovery.mem_eligibleKeys_iff_authority, Hydra.Completion.DispatchDiscovery.observes_iff, Hydra.Completion.DispatchDiscovery.observes_replay_iff")
Scoped enumeration lists each recoverable key once. Membership equals successful dispatch lookup at that snapshot. From empty these are exactly the pending generations with assignments in scope.
Replaying any recorded grant, even a superseded one, preserves enumeration. Recheck authority at dispatch.
:::

# Standing policies and delivery
%%%
tag := "design-standing"
htmlSplit := .never
%%%

## CI judgments and standing obligations

:::group "standing-policies"
CI judgments and standing obligations
:::

:::theorem "finite-jobset-verdict" (parent := "standing-policies") (uses := "finite-evidence-supports, reuse-accepted-evidence") (lean := "Hydra.JobsetObservation.allRequired_succeeded_iff, Hydra.JobsetObservation.allRequired_failed_iff, Hydra.JobsetObservation.allRequired_success_union, Hydra.JobsetObservation.allRequired_conflict_iff")
Each premise needs a citation in scope, and under a fixed policy two-stage premise supply by {ref "design-demand"}[residual demand] yields the same judgments as their union while avoiding cross-invocation pooling. For a finite set of required selections, the evidence supports {ref "design-judgments"}[success] iff discovery is accounted for and every selection is satisfied; the union of two sets succeeds iff both succeed. Failure holds iff discovery failed or a required selection is impossible; no verdict leaves it pending, both yield inconsistency, and simultaneous usability requires one destination observation supporting all selections.
:::

:::definition "ci-judgments-and-releases" (parent := "standing-policies") (uses := "job-membership, artifact-publication, finite-jobset-verdict") (lean := "Hydra.Release.View, Hydra.Release.View.premises, Hydra.Release.View.blocked, Hydra.Release.View.eligible, Hydra.Release.View.display, Hydra.Release.current, Hydra.Release.published")
Fix an invocation, policy and destination observation. Policy specifies an independent job inventory, fatal diagnostics and each job’s request and evidence test. Manifest accounting requires exact name equality. A diagnostic at a required job or its covered absence blocks release. Uncovered silence leaves it unknown.

Eligibility requires one accepted answer per member and no blocking failure. Realization witnesses may vary by job under shared constraints. Current releases have greatest eligible rank in the supplied preorder. Ties survive. Incomparable ranks can leave no greatest element.
:::

:::theorem "aggregate-judgments" (parent := "standing-policies") (uses := "ci-judgments-and-releases, finite-jobset-verdict, absence-requires-coverage, membership-history") (lean := "Hydra.Release.View.display_succeeded_iff, Hydra.Release.mem_published_iff, Hydra.Release.mem_published_foldl_record_iff, Hydra.Release.View.eligible_merge_iff")
The aggregate displays success iff an eligible selection exists, and publication requires exact inventory accounting, no fatal diagnostic, a positive report from that invocation per member, and an admissible realization usable jointly in one destination view. Merging compatible cuts preserves eligible selections iff the second batch adds no blocker and a common reference supports both projections, while an invocation's eligibility survives updates so long as no fatal diagnostic appears and its chosen roots remain jointly usable.

Scan comparisons against an independent policy inventory must enforce exact name equality without duplicates, because omitting a constituent and its edge or failing to check unmentioned diagnostic blockers can make an incomplete release appear valid or leave it silently pending.
:::

:::theorem "registered-release-policy" (parent := "standing-policies") (uses := "aggregate-judgments, realization-registration-replay, standing-evaluation-evidence") (lean := "Hydra.Release.Policy.accepts_iff, Hydra.Release.Policy.publishes, Hydra.Release.Policy.discharges, Hydra.Release.Policy.current_iff")
Fix a nonempty independent selection with one named output per job, a single valid realization registry, a retained history and two batches of accepted completion receipts. The completed scan must identify the same attempt and retained result, including expected source occurrence, effective inputs, provenance, and coverage across every selected job and potential fatal diagnostic.

Under those checks, the merged view and joint policy accept a family iff the scan permutes the duplicate-free selection, no fatal diagnostic is reported, each receipt's generation is bound to the attempt, job, output, canonical ordinal, and admitted interpretation, the family satisfies the joint witness constraint, and all chosen artifacts are usable in one destination view. Acceptance implies publication and permits discharging matching standing demand, while current selection retains every tie at the greatest qualifying rank.
:::

Finite and joint release validators instantiate this registered policy on segmented job names, closed destination certificates, and whole-family witness checks before ranking so lower-ranked admissible families are not lost behind an inadmissible top rank. Across standing evaluation, release replay, delivery assembly, and copy verification, providers must additionally bind completed producer journal ordinals, protected trigger allocations, versioned receipt unions, full discovery previews, and destination metadata tables to independently authenticated histories and epochs.

:::theorem "release-policy-correspondence" (parent := "standing-policies") (uses := "registered-release-policy, standing-evaluation-snapshot-plan, native-registration-transfer, addressed-reference-closure, qualified-acknowledged-range, headless-named-evaluation-consumer") (tags := "open-obligation")
*Open obligation.* Establish the inventory independently of constituent edges. Bind the scan to the recorded invocation and justify the expected source. Validate history, coverage, diagnostics, realization receipts, rank and joint destination view. Require compatible contexts at merge and enforce constraints across selected witnesses.
:::

:::proof "release-policy-correspondence"
Connecting versioned replay to an installed release still requires independent authority for the manifest and current epoch, complete references and evidence that each direct output interpretation describes the actual derivation.

The registered policy takes its selection, candidate attempts, source and rank from the caller. Providers must authenticate the completed scan, history and coverage, the common registry scope, canonical citation function, completion receipts, realization evidence and destination view. The citation uses the original report position even when the scan order changes. Key uniqueness alone cannot establish that position or completion. In the finite fixture, consistently renumbering a report in the scan, registration, receipt and retained copy passes validation. Keeping the original history rejects the change.

The Nixpkgs release journal fixture installs a version 1 source policy on both guests independently of the submitted binding. It assigns the two fixed-output source roots and full Git revisions to invocations one and two in order. From this policy the verifier reconstructs the release file, system, single supported system, full and short revisions, fixed revision count of one, three segmented names, selection expression, Iets executable and ordered arguments after `eval-jobs`, including the GC root directory. Capture and receipt checks require the exact binding. Even a consistent later source and command under the earlier invocation and root directory must fail.

Before capture the driver compares Iets and `nix-eval-jobs` previews. Before opening either SQLite history the verifier uses stock `nix-instantiate --eval` with import from derivation disabled to read the three attributes directly from the pinned release file. It checks the system, derivation and every named output by segmented name. Substituting only the earlier tarball in the later preview must fail without creating a run registry, journal or capture roots, or instantiating the absent derivation. This test assumes trusted installed policy, fixed-output sources, tools and evaluation environment. Agreement on three jobs gives no coverage guarantee for other names. It requires no second evaluation in a production service.

Immediately after capture the driver retains SQLite’s segmented names in numeric report order, checking the stored ordinals from zero. On each full inventory replay, `nixos-tests/NixpkgsReleaseJournal.lean` checks the system on both sides, the diagnostic status, every ordinal and a fresh closed tail for this attempt and offset. It compares the complete output maps with the independent preview. Before emitting a receipt or counting the source toward standing demand, it uses the ordered projection to check the name, derivation and declared `out` path at each recorded position for `hello`, `coreutils` and `tarball`. After listener restart, reversing the preview preserves the receipt. Changing an output map or swapping the first two claimed positions with the preview fixed fails. Relabeling the earlier preview with the later binding fails here because the tarball derivation changed. Equal inventories would leave that substitution undetected.

The two-guest `nixpkgs-release-journal` check passed through cleanup in 56.59 seconds. Both revisions cited `coreutils`, `hello` and `tarball` in that order. Only `hello` was realized and rebuilt. Each signed transfer left a verified five-path closure in a separate receiver store, where the greeting ran after the cache stopped.

The extended fixture fixes `hello.out` before either preview. After each cache stops, `verify-copy` replays all three citations and checks the original ordinal and build result against the selected declaration. It applies the same table comparison to independently verified origin and receiver paths, NAR hashes, sizes and sorted references. Both pins produce the same output. Substituting the other command binding, changing the supplied rank, receiver epoch or a received size, or dropping a referenced row from both tables must fail. The driver supplies the producer identity, command history, preference order and first cut at each separate receiver. The two single-output checks make no ranking decision across those stores.

The joint extension of this fixture requires a protected journal provisioned by `hydra-lean-evaluator`. After the stock check the verifier opens the protected journal under its provisioned identity and requires the requested attempt to be unused. It recovers the two-invocation allocation. The first capture requires both slots to be vacant across all scopes. The second requires a vacant second slot and the first trigger under this authority, with its exact attempt, binding and successful three-report seal. Requesting the second pin first or presenting a wrong journal identity with the first preview must leave both SQLite dumps unchanged. The driver serializes captures and protects both histories. These checks do not make registration and journal attempt creation atomic or recover an interrupted capture.

Before starting Iets the verifier registers a version 2 request holding the effective input and command binding, the ordered job and output selection and the full stock preview. It checks the issued attempt against the requested invocation. After listener restart the verifier must recover both original registrations and read both seals through authority-checked gRPC. It keeps the tarball in discovery and selects `hello.out` and `coreutils.out` for publication. The full replay rechecks all three names and declarations against the bound system and inventory on each enrollment, dispatch and release. Before enrollment the driver crosses only the later tarball with the earlier preview, then changes only its recorded name. Both must fail with no realization registrations. Reversed preview rows must preserve the selected ordinals.

Enrollment, dispatch and family release also require the accepted inventory. With current reports and preview unchanged, separate offline copies of the run registry substitute the earlier tarball, shorten the selection, downgrade to version 1 without the stock check or restore a source-only legacy request. Each must fail enrollment. Standalone preview and copy checks do not recover the registration.

Both pins must qualify at a third, shared receiver. The assembly must return only the later family with its two original keys and ordinals. Crossing the two pins’ equal-content receipts, reversing the ranks, advancing only the claimed receiving epoch or presenting the separate greeting-only closure must fail.

The fixture binds a direct realization worker before registering any runs. Each selected job keeps its invocation, retry, ordinal and output in the registration history. After worker shutdown, assembly requires the original grant and a matching terminal success for each of the four keys. The exact worker path, NAR hash and size must agree with the joint receiver. The unmanaged launches keep their charges. The driver supplies the policy revision, ranks and cut, authenticates the store reads and excludes competing writes and collection during the joint observation. It must protect one unforked history per database. The named scheduler and later release of charges remain separate obligations.

The two-guest run captured and replayed both revisions and registered all four intents. The first `hello` dispatch reached the 120-second command timeout without a verified worker receipt. The later dispatches and the joint signed receiver check remain pending.

The driver still has to choose the right release expression, arguments, environment and independent list of jobs. Evaluation citations alone establish no receiver availability. The separate {ref "check-report-backlog"}[archived inventory and stock Nix comparison] checks producer coverage of the configured names at two pins. Joint destination availability for the full selection and complete discovery remain open.
:::

## Reconciliation and shared work

:::definition "standing-evaluation-evidence" (parent := "standing-policies") (uses := "evidence-demand, discovery-observation") (lean := "Hydra.StandingDemand.discharged, Hydra.StandingDemand.outstanding")
For each accepted jobset request `r`, policy admits pairs `(source occurrence, effective inputs)`. A qualifying result discharges `r` iff its pair is admitted. Citations preserve the original source.
:::

:::theorem "standing-policy-reconciliation" (parent := "standing-policies") (uses := "standing-evaluation-evidence, aggregate-judgments") (lean := "Hydra.StandingDemand.outstanding_union, Hydra.StandingDemand.one_observation_distinguishes_standing_policies, Hydra.StandingDemand.not_outstanding_published_iff, Hydra.JobsetRun.discharge_implication_iff")
Outstanding requests satisfy `O(A ∪ B) = O(A) ∩ O(B)` for evidence batches `A, B`. Under fixed source-input policies, a second qualifying result with the same pair preserves `O`, every discharge of `r` serves `s` iff `r`'s admitted results are a subset of `s`'s, and when policy requires publication a request is discharged iff one recorded invocation has a permitted pair and a {bpref "aggregate-judgments"}[successful release] in the destination view.
:::

:::theorem "authorized-demand-withdrawal" (parent := "standing-policies") (uses := "request-resolution, standing-policy-reconciliation") (lean := "Hydra.RequestResolution.Request.withdrawal_without_authority, Hydra.RequestResolution.Request.withdrawal_reasons, Hydra.RequestResolution.Request.withdrawal_preserves_other_reason, Hydra.StandingPolicy.reasons_withdraw")
Withdrawal subtracts only the owner's authorized generation from each work item's reasons, preserving other generations and changing nothing without authority. Work ceases to be owed iff it loses its last reason, while reconciling batches intersects remaining reasons per work item before projecting work identities.
:::

## Obligations across retries and cancellation

:::definition "standing-obligations" (parent := "standing-policies") (uses := "standing-policy-reconciliation, job-membership, request-resolution, dispatch-obligation") (lean := "Hydra.StandingObligation.Citation, Hydra.StandingObligation.select, Hydra.StandingObligation.Policy, Hydra.StandingObligation.owing")
The {bpref "standing-policy-reconciliation"}[evaluation rule] covers rechecks and revisions. A one-shot delivery citation fixes the source occurrence, effective inputs, job name, reported job, output and destination.

The retry key pairs the subscriber generation with the citation. Within that generation, equal citations coalesce despite provenance differences. Include required distinctions in source identity.
:::

:::theorem "standing-delivery-recovery" (parent := "standing-policies") (uses := "standing-obligations, authorized-demand-withdrawal, worker-settlement-quiescence, guarded-completion-history") (lean := "Hydra.StandingObligation.select_iff, Hydra.StandingObligation.reason_iff, Hydra.StandingObligation.retire_iff, Hydra.StandingObligation.retirement_safe_iff")
One qualifying result must supply both source pair and positive job binding, and batch replay preserves delivery receipts. A subscriber generation protects a work item iff it is active with an unacknowledged occurrence in its window; safe pending-retirement across recovery requires preserving every live `(subscriber generation, occurrence)` pair and prior receipt absences, and only retires a pending permission when interruption is allowed and no live reason remains inside the window.
:::

:::theorem "closed-shared-admission" (parent := "standing-policies") (uses := "standing-delivery-recovery, causal-admission-safety, unary-caller-projection, authority-history-safety") (lean := "Hydra.SharedAdmission.Ledger.registered, Hydra.SharedAdmission.Ledger.withdraw_iff, Hydra.SharedAdmission.Ledger.revoke_iff, Hydra.SharedAdmission.Ledger.interrupt_iff")
Register one closed group before submission with one owner, occurrence, and initial grant call per subscriber generation, comparing the complete roster, withdrawals, and receipts atomically on a single fenced history at admission and interruption. Authenticated owner withdrawals and independently verified receipts replay commutatively per generation and preserve prior issuance, while permitted unused cancellation, held-lease prevention via `Service.offer`/`prevent`, and active-work stopping depend on the exact winning transition order against start and physical quiescence.
:::

:::theorem "shared-work-cancellation" (parent := "standing-policies") (uses := "closed-shared-admission, native-http-historical-publication, bounded-prepared-grant-progress, named-sender-delivery") (tags := "open-obligation")
*Open obligation.* Verify owner authentication, immutable terms, complete sharing and rechecks at the effect. Before revoking because subscribers withdrew, match the exact execution, check permission and establish that no live reason remains. A worker can finish naturally while demand remains. Settlement still requires evidence of quiescence. The {bpref "native-http-historical-publication"}[acquired lease comparison] requires a protected subscriber history and an independent phase observation. A {bpref "bounded-prepared-grant-progress"}[retired grant proposal] alone cannot establish that all subscriber claims have lapsed. Recovery must preserve grant attribution on late reports, subscriber retry keys, accepted evidence, acknowledgments and all live reasons. An authenticated withdrawal still needs separate evidence of stopped use before ending a {bpref "named-sender-delivery"}[consumer hold]. Justify interruption, publication removal, window freshness, continuous retention and eventual delivery separately.
:::

## Dispatch and delivery

:::group "dispatch-and-delivery"
Dispatch and delivery
:::

:::definition "dispatch-obligation" (parent := "dispatch-and-delivery") (lean := "Hydra.Semantics.TwoStageLedger.Journal, Hydra.Semantics.TwoStageLedger.Journal.pending, Hydra.Semantics.TwoStageLedger.Journal.record, Hydra.Semantics.TwoStageLedger.Journal.acknowledge, Hydra.Semantics.TwoStageLedger.Journal.candidates")
An occurrence identity fixes meaning and destination across retries. Acknowledging an unknown identity has no effect. Wake-ups suggest candidates. Journal reads determine their status.
:::

:::theorem "recoverable-dispatch" (parent := "dispatch-and-delivery") (uses := "dispatch-obligation") (lean := "Hydra.Semantics.TwoStageLedger.Journal.record_acknowledge_comm, Hydra.Semantics.TwoStageLedger.Journal.candidates_cover_iff, Hydra.Semantics.TwoStageLedger.no_record_from_pending, Hydra.Semantics.TwoStageLedger.Keyed.foldl_eq_of_permutation")
`Outstanding = committed ∖ acknowledged`. Recording and acknowledging commute on disjoint identities, and per-identity hint batches commute under permutation; at one journal observation, reconciliation finds all outstanding occurrences iff hints cover them, while the difference alone cannot distinguish fresh from acknowledged identities.
:::

:::theorem "exactly-once-recovery-counterexample" (parent := "dispatch-and-delivery") (uses := "recoverable-dispatch") (lean := "Hydra.Semantics.TwoStageLedger.no_exactly_once_from_recovered_pending")
A cut before sending and a cut after one effect before acknowledgment can leave identical queues and occurrence identities. If each successful resend adds an effect, no policy using just those observations guarantees exactly one in both cases.
:::

Preserve journal observations across failures. Eventual delivery needs reconciliation and destination progress. Exactly one effect needs further evidence, such as an atomic receiver record making retries idempotent.

# Measurements and budgets
%%%
tag := "design-measurements"
%%%

:::group "resource-accounting"
Resources and budgets
:::

:::theorem "scoped-cpu-accounting" (parent := "resource-accounting") (lean := "Hydra.EvaluationCost.cpuDelta_eq_some_iff, Hydra.EvaluationCost.cpuDelta_split, Hydra.EvaluationCost.cpuTotal_union_add_inter")
For one CPU counter and epoch, two valid adjacent increments add to the increment over the full interval. Both require readings in clock order with nondecreasing counts. Combining scopes counts each shared charge once when retries preserve its identity and amount.
:::

:::theorem "aligned-memory-samples" (parent := "resource-accounting") (lean := "Hydra.EvaluationCost.observeSampledPeak_eq_some_iff, Hydra.EvaluationCost.sampledPeak_split, Hydra.EvaluationCost.sampledPeak_add_le, Hydra.Scheduler.BudgetSelection.check_eq_true_iff")
A sample peak is an attained upper bound: adjacent windows of one gauge compose by maximum, and simultaneous aligned scopes bound aggregate peak by their sum without equality. Identify phase observations by execution and interval across delivery retries; precedence-constrained budget checks require transitive prerequisite closure and finite estimates per scoped task, leaving feasible launch order and provider choice separate.
:::

# Admission and progress
%%%
tag := "design-admission"
%%%

Schedule evaluation of resolved inputs and realization of selected outputs locally or remotely. An accepted report can enable realization before evaluation ends, as a continuation or separate claim. Admission can cover staging if inputs are usable when consumed.

Evaluation and realization may charge separate or shared limits. After interpreting claims, eligibility and allocations, scheduling can forget handler tags. Replication or restart requires recoverable authority and evidence. The {bpref "scoped-reservation"}[reservation law] covers one scoped transition. Deployment must justify launch, report attribution, recovery and input and output usability across handoffs.

:::group "scheduling"
Admission and capacity
:::

:::definition "realization-intent-registration" (parent := "scheduling") (uses := "job-membership, cited-realization-results, sequential-completion-history") (lean := "Hydra.Realization.Registration.Origin, Hydra.Realization.Registration.Intent, Hydra.Realization.Registration.Binding, Hydra.Realization.Registration.Result, Hydra.Realization.Registration.State, Hydra.Realization.Registration.State.ensure")
Within a scope, `origin = (evaluation attempt, job segments, normalized selection)`. The attempt fixes producer run and input binding. The caller supplies a canonical ordinal and attributed report supporting this selection in that attempt. Registration binds origin and evidence to a completion generation key.
:::

:::theorem "realization-registration-replay" (parent := "scheduling") (uses := "realization-intent-registration") (lean := "Hydra.Realization.Registration.State.ensure_fresh, Hydra.Realization.Registration.State.ensure_replay, Hydra.Realization.Registration.State.ensure_conflict, Hydra.Realization.Registration.distinct_jobs_and_selections")
From empty, bindings persist and distinct origins receive distinct keys. Fresh origins allocate within configured bounds (refusing at exhaustion), exact replay returns the key even at exhaustion, and changed ordinal or evidence reports conflict while preserving the binding.
:::

Recovery can find registration before reservation or assignment. Account for that interruption. Withdrawal may end current demand without erasing intent. Dispatch still needs demand, eligibility, allocation and authority. Output claims require a {bpref "realization-witness"}[realization witness] and any required destination observations.

## Capacity and reservations

:::definition "scoped-capacity" (parent := "scheduling") (lean := "Hydra.Capacity.load, Hydra.Capacity.withinCapacity")
At one observation, each {ref "design-charges"}[resource limit] bounds the sum of charges over the finite set of allocations. One allocation can charge worker and pool. Reservation policy may count pending grants. Physical limits must include replaced attempts still consuming resources.
:::

:::theorem "scoped-capacity-composition" (parent := "scheduling") (uses := "scoped-capacity") (lean := "Hydra.Capacity.withinCapacity_iff, Hydra.Capacity.load_union_add_load_inter, Hydra.Capacity.withinCapacity_insert_iff_headroom, Hydra.PhaseEnvelope.withinCapacity_of_envelope")
For charges in an additive commutative monoid, loads of the union and intersection of two finite allocation sets sum to the two original loads; mutually disjoint batches with disjoint resource support over a baseline compose equivalently to their union. Fresh allocations fit iff each demand fits signed headroom, finite decidable checks match limits pointwise, and conservative phase envelopes bound actual cut load when covering every execution phase and freeze stall.
:::

:::theorem "capacity-projection-counterexamples" (parent := "scheduling") (uses := "scoped-capacity-composition") (lean := "Hydra.Capacity.shared_last_slot_counterexample, Hydra.Capacity.same_peak_different_fit, Hydra.Capacity.disjoint_machines_share_quota")
* Two unit allocations each fit one free slot but compete for it.
* Equal individual peaks allow staggered or simultaneous use. Only the first may fit.
* Placements on different machines can jointly exceed a shared quota despite passing separate checks.
:::

:::definition "scoped-reservation" (parent := "scheduling") (uses := "scoped-capacity") (lean := "Hydra.Reservation.State, Hydra.Reservation.Proposal, Hydra.Reservation.State.admissible, Hydra.Reservation.State.reserve")
In policy context `C` with held set `H`, a claim for identities `B` is admissible iff

* identities are distinct and fresh against `H`,
* current authorization and eligibility permit the proposal, and
* `H ∪ B` fits the limits.
:::

:::theorem "reservation-capacity-preservation" (parent := "scheduling") (uses := "scoped-reservation") (lean := "Hydra.Reservation.State.reserve_succeeds_iff, Hydra.Reservation.State.reserve_preserves_capacity, Hydra.Reservation.State.reserve_cannot_both_succeed, Hydra.Reservation.shared_last_slot_rechecked")
A proposal succeeds iff admissible, yielding `(C, H ∪ B)`. Refusal preserves `(C, H)`. Both preserve capacity from a feasible state. If two proposals together exceed a limit, at most one succeeds in sequence. Either can win the last slot.
:::

:::theorem "atomic-reservation-and-grant" (parent := "scheduling") (uses := "reservation-capacity-preservation, current-dispatch-recovery, evidenced-terminal-history") (lean := "Hydra.ReservedGrant.State.fresh_grant_installs, Hydra.ReservedGrant.State.reserveGrant_preserves_capacity, Hydra.ReservedEvidence.State.settle_resolve_commute, Hydra.GrantProposal.State.retry_recovers_record")
Fresh success installs allocation and dispatch atomically (avoiding split-write crash windows), exact replay recovers the receipt without changing state, reservation refusal remains retryable, and assignment refusal records a receipt without charge. Erasing evidence and independently justified physical settlement commute with guarded resolution, allowing next-assignment grants only against an unsettled or safely settled cut while conflicting references preserve state; retrying an ambiguous grant requires preserving the original expected assignment before lookup.
:::

## Concurrent grants and lost replies

:::definition "concurrent-grant-history" (parent := "scheduling") (uses := "atomic-reservation-and-grant") (lean := "Hydra.ConcurrentGrants.Invocation, Hydra.ConcurrentGrants.Schedule, Hydra.ConcurrentGrants.Agrees, Hydra.ConcurrentGrants.Admits, Hydra.ConcurrentGrants.grant")
Fix one authority, initial reservations and receipts, charging and admission policies, and all interacting resources. In a finite interval containing only grant calls each invocation, including a retry, has a distinct start. Any reply follows or coincides with its start.

One sequential replay must explain all observed replies and the required final observation. Include every answered invocation once and any subset of unanswered invocations once. Respect `reply(i) < start(j) ⇒ i precedes j`. Equal endpoints may overlap.
:::

:::theorem "last-slot-history" (parent := "scheduling") (uses := "concurrent-grant-history") (lean := "Hydra.ConcurrentGrants.grants_preserve_capacity, Hydra.ConcurrentGrants.LastSlot.first_can_win, Hydra.ConcurrentGrants.LastSlot.separate_successes_not_joint, Hydra.ConcurrentGrants.LastSlot.lost_reply_and_retry")
Valid sequential schedules omit no answered call, preserve capacity across every prefix, and arbitrate overlapping slot contenders so at most one wins while an unanswered earlier call (unlike a later one) can explain a refusal and exact retry recovers its receipt.
:::

## Placement and admission
%%%
tag := "design-placement"
%%%

Two alternatives can each fit the last slot in the same {ref "placement-snapshots"}[snapshot]. They cannot both take it. The {ref "reservation-grant-protocol"}[grant protocol] arbitrates.

:::definition "placement-feasibility" (parent := "scheduling") (uses := "scoped-reservation") (lean := "Hydra.Scheduler.Placement.WorkItem, Hydra.Scheduler.Placement.Plan, Hydra.Scheduler.Placement.Feasible, Hydra.Scheduler.Placement.Valid")
A valid plan selects offered placements at most once per work identity. Feasibility replays allocations in order from one snapshot, composing sequentially under concatenation and validating finite first-fit batches where each step is offered and admissible in the preceding state.
:::

:::theorem "snapshot-placement-validation" (parent := "scheduling") (uses := "placement-feasibility, placement-snapshot-interface, atomic-reservation-and-grant, capacity-projection-counterexamples") (lean := "Hydra.Scheduler.Snapshot.validate_iff, Hydra.Scheduler.Snapshot.validate_capacity, Hydra.PlacementAuthority.fresh_grant_of_valid_choice, Hydra.PlacementAuthority.competing_grant_refused_of_overload")
The caller supplies a coherent inventory of local and shared limits, held charges (including unsettled superseded assignments), ordered requests, and eligible offers. Acceptance equals snapshot well-formedness, distinct request IDs matching offers, and resource limits covering held plus selected charges; grant admission still rechecks operation freshness, eligibility, assignment, and capacity at the authority transition, where a competing fresh commit can refuse a stale prepared plan without recording a refusal receipt.
:::

## Permission to launch
%%%
tag := "design-worker-execution"
%%%

:::group "launch-and-settlement"
Launch authority and settlement
:::

The {ref "worker-control-protocol"}[worker protocol] must account for exercisable starts before reusing capacity.

:::theorem "settlement-covers-pending-starts" (parent := "launch-and-settlement") (uses := "reservation-capacity-preservation") (lean := "Hydra.ExecutionAdmission.active_card_le, Hydra.ExecutionAdmission.start_preserves_accounting, Hydra.ExecutionAdmission.erase_preserves_coverage_iff, Hydra.ExecutionAdmission.pending_launch_counterexample")
Count active attempts and exercisable starts together, requiring an injective map from active attempts and pending launch rights to held unit allocations even across retries. Start transfers one occurrence between them, and from a covered state, release preserves coverage iff neither set still refers to that allocation.
:::

:::definition "worker-execution-authority" (parent := "launch-and-settlement") (uses := "settlement-covers-pending-starts") (lean := "Hydra.WorkerExecution.Phase, Hydra.WorkerExecution.Phase.advance, Hydra.WorkerExecution.Phase.outstanding")
Fix a reservation and execution identity. Begin issues pending permission. Start consumes it. Revocation blocks future starts. Active execution needs trusted quiescence evidence. Settlement releases the reservation and keeps the identity retired.
:::

:::theorem "worker-start-replay" (parent := "launch-and-settlement") (uses := "worker-execution-authority, atomic-reservation-and-grant") (lean := "Hydra.WorkerExecution.Phase.retry_without_prior_start, Hydra.WorkerExecution.Phase.lost_start_reply_repeat, Hydra.WorkerExecution.Phase.no_second_start, Hydra.GrantAuthorization.started_live")
A lost call leaves pending permission available for at most one start per finite history, and retry during activity after a lost start reply observes the existing execution without reviving retired identities. Conservatively authorizing start after a fresh grant also requires nonempty allocations and verifying that intervening retries, other grants, and disjoint releases preserved the watched receipt, dispatch, and allocations without slot reuse or replacement.
:::

## Settlement, pause and resumption

:::theorem "worker-settlement-quiescence" (parent := "launch-and-settlement") (uses := "worker-execution-authority, evidenced-terminal-history, managed-worker-recovery-traces") (lean := "Hydra.WorkerExecution.Phase.settle_releases_iff, Hydra.WorkerExecution.observed_outstanding_capacity, Hydra.WorkerRecovery.recovery_releases_iff, Hydra.Usage.Pause.retained")
Completion evidence preserves phase and holds, and revoking active work blocks new starts while keeping the charge until quiescence. Only quiescent work can settle a charged hold: release requires closed fenced routes, current quiescence covering all activity, permissions, and paused live work (including bounded suspension windows before expiry or abandonment), while transferring the unit capacity bound through outstanding execution identities to counted holds.
:::

:::theorem "worker-execution-refinement" (parent := "launch-and-settlement") (uses := "worker-start-replay, worker-settlement-quiescence, joint-worker-command") (tags := "open-obligation")
*Open obligation.* Keep one execution identity across retries and replacement through settlement. Atomically validate grant, intervening history and charges at start. Give every outstanding run or start right a distinct charge covering delegated work. For each {bpref "managed-worker-recovery"}[remote executor], establish {bpref "managed-nix-lifetime"}[one launch history across aliases] and {bpref "managed-nix-lifetime"}[admission and route fences] in the {bpref "remote-executor-correspondence"}[deployment]. Require release evidence covering all consuming descendants and a recovery inventory matching unsettled holds and pending rights across failures. Keep charges while work is suspended; timely resumption requires additional service conditions.
:::

:::proof "worker-execution-refinement" (uses := "managed-nix-lifetime")
Relate each permission decision and recovery observation to one protected history with the same grant and execution identity. Show that repeated admissible handoffs preserve the outstanding charge and that a release prevents further entry and covers every earlier launch and its delegates. The {bpref "managed-nix-lifetime"}[managed Nix entry] and {bpref "managed-worker-recovery"}[recovery sweep] are evidence for particular adapters.

For {bpref "managed-nix-lifetime"}[staged dispatch], distinguish a claim, posting a task and exercising permission at the actual execution boundary. For {bpref "managed-nix-lifetime"}[managed children], pair the physical start with the authorized invocation. Establish the {bpref "managed-nix-lifetime"}[source of any join record] and show every surviving descendant keeps the launch charged. A wrapper exit or recovered result alone cannot justify release.
:::

## Authority and capacity in one history

:::definition "authority-and-capacity" (parent := "launch-and-settlement") (uses := "request-resolution, guarded-completion-history, scoped-reservation, worker-settlement-quiescence") (lean := "Hydra.ExecutionAuthority.Attempt, Hydra.ExecutionAuthority.Policy, Hydra.ExecutionAuthority.State, Hydra.ExecutionAuthority.Admissible, Hydra.ExecutionAuthority.MayUse, Hydra.ExecutionAuthority.Guard, Hydra.ExecutionAuthority.State.change, Hydra.ExecutionAuthority.State.install, Hydra.ExecutionAuthority.State.advance, Hydra.ExecutionAuthority.Step, Hydra.ExecutionAuthority.Safe")
A generation fixes principal and operation. Each assignment fixes one attempt, worker and charges.

* Grant checks authorization and eligibility, compares assignments and reserves atomically. Staging may follow.
* Permission and start each require current pending assignment, hold, authorization, eligibility and usable inputs.
* Policy changes can withdraw permission or lower limits only while preserving all holds within capacity.

Decisions use the assignment guard. Pre-start revocation gives quiescence. Active work needs observed quiescence before settlement. Refusal can leave state unchanged. Writer recovery assumes complete restoration.
:::

:::theorem "authority-history-safety" (parent := "launch-and-settlement") (uses := "authority-and-capacity, settlement-covers-pending-starts") (lean := "Hydra.ExecutionAuthority.safe_history, Hydra.ExecutionAuthority.outstanding_capacity, Hydra.ExecutionAuthority.release_requires_quiescence, Hydra.ExecutionAuthority.release_after_start")
Starting from holds matching charged phases within limits, every finite authority history preserves both invariants, keeping distinct active attempts and outstanding starts bounded and gating every use on current checks. Replacement preserves prior holds while fencing stale assignments, and losing an active hold requires prior quiescence confirmation followed by settlement that decreases load and removes quiescent pending dispatches from the held inventory.
:::

:::theorem "authority-history-correspondence" (parent := "launch-and-settlement") (uses := "authority-history-safety, concurrent-grant-history, scoped-completion-substitution, worker-execution-refinement") (tags := "open-obligation")
*Open obligation.* Exhibit one history per shared scope covering grants, policy, decisions, worker steps and writer recovery. Separate orders require independent resources, authority and eligibility. Restore authentic complete assignments, principals, workers and charges. Model distinct physical attempts separately. Establish usability through each input read and cessation of all activity before releasing a silent worker’s hold.
:::

## Planning from partial evidence

:::group "planning-and-progress"
Planning and progress under partial evidence
:::

:::definition "joint-fulfillment" (parent := "planning-and-progress") (uses := "artifact-publication, mixed-output-counterexample") (lean := "Hydra.Joint.Frame, Hydra.Joint.Effect, Hydra.Joint.step, Hydra.Joint.run, Hydra.Joint.Possible")
A frame pairs context and ordered bundle history. Start with justified history. Each effect checks prerequisites at use. One permitted outcome fixes both next context and optional emission. Fulfillment requires one execution whose final observation and exact history justify the answer. Preserve correlations in bundles and demand. Separate output checks may combine incompatible realizations. Shared pools need {bpref "authority-and-capacity"}[authority checks] in the effects.
:::

:::theorem "plan-execution-refinement" (parent := "planning-and-progress") (uses := "joint-fulfillment, last-slot-history") (lean := "Hydra.Joint.run_append, Hydra.Joint.Refines.possible, Hydra.Joint.accumulation_iff, Hydra.Joint.LastSlot.sequential")
Concatenation composes relations through one frame, and refinements using a common context projection compose while preserving emitted history and possible answers. Under monotone tests and fact accumulation, added evidence preserves possible answers; for shared-slot sequential jobs, release requires each job's receipt and quiescence without losing shared dependencies.
:::

:::definition "causal-policy" (parent := "planning-and-progress") (uses := "prefix-service-policy") (lean := "Hydra.CausalAdmission.Job, Hydra.CausalAdmission.Reports, Hydra.CausalAdmission.Work, Hydra.CausalAdmission.Candidate, Hydra.CausalAdmission.Attempt, Hydra.CausalAdmission.Context, Hydra.CausalAdmission.Scope, Hydra.CausalAdmission.Candidate.call, Hydra.CausalAdmission.Tag, Hydra.CausalAdmission.Frame, Hydra.CausalAdmission.Frame.observe, Hydra.CausalAdmission.Strategy, Hydra.CausalAdmission.visit, Hydra.CausalAdmission.propose")
A strategy sees observations through this tick. It defers or visits one finite roster position for initial assignment. Each position records generation, operation, worker, work and separate readiness and finish flags. A proposal requires an enabled visit and the exact candidate. Source, roster, authority and resource observations must be available then. Strict priority can defer a class forever under continuing arrivals.
:::

:::definition "early-job-admission" (parent := "planning-and-progress") (uses := "job-membership, accepted-report-preservation, causal-policy") (lean := "Hydra.CausalAdmission.Work.present, Hydra.CausalAdmission.authorize, Hydra.CausalAdmission.eligible, Hydra.CausalAdmission.Ready, Hydra.CausalAdmission.enabled, Hydra.CausalAdmission.submit, Hydra.CausalAdmission.Admitted, Hydra.CausalAdmission.decideJob")
First assignment needs a fresh operation and allocation, unassigned pending generation, authorization, compatible worker, usable inputs and residual capacity. Match input and job at the cited invocation and segmented name. The {bpref "selected-job-admission"}[selected output] must be listed but can lack a path. Grant preserves the work. Conflict or failed finish preserves earlier positive evidence. Withdrawal needs policy change. Job decisions require result policy and current dispatch. Aggregate success and absence have separate criteria.

Generation and assignment fix charge in each frame. All initial offers share assignment zero. Cover every eligible placement or restrict the frame to one placement and recheck its charge at grant.
:::

:::theorem "causal-admission-safety" (parent := "planning-and-progress") (uses := "early-job-admission, atomic-reservation-and-grant, worker-start-replay, snapshot-placement-validation") (lean := "Hydra.CausalAdmission.causal, Hydra.CausalAdmission.admit, Hydra.CausalAdmission.proposed_safe, Hydra.CausalAdmission.worker_charge")
Equal tagged prefixes yield equal proposals; atomic submission in that frame installs the exact grant, dispatch, and charge within capacity, while readiness implies `previous load + selected demand ≤ limit` when counted load and charges cover actual demands. With pending permission and no intervening event, start passes and the first guarded decision preserves prior positive evidence independently of finish or coverage.
:::

:::proof "causal-admission-safety"
Restrict the strategy to the observed prefix. Expand the reservation check and apply the fresh grant laws to its single new allocation. The permission check uses the same operation. A conflicting offer preserves the prefix and a finish preserves its reports. Neither grants a verdict on the whole invocation.
:::

## Conditions for progress
%%%
tag := "design-progress"
%%%

Each guarantee needs different evidence under the {bpref "scheduler-progress"}[scheduler obligation].

:::table +header
* * Event
  * Required opportunity
* * Preparation
  * Visit while enabled
* * Grant
  * Contact while admissible
* * Caller settlement
  * Observation of the recorded comparison
:::

:::definition "prefix-service-policy" (parent := "planning-and-progress") (uses := "atomic-reservation-and-grant") (lean := "Hydra.PrefixService.Observation, Hydra.PrefixService.Policy, Hydra.PrefixService.Policy.Prompt, Hydra.PrefixService.PreparesBy")
At each tick observe enabledness, visit and evaluation finish for one candidate. A causal policy agrees on equal prefixes through that tick. A prompt policy selects every enabled visit. An idle caller prepares exactly that call for the next tick on a selected enabled visit and stays idle otherwise.
:::

:::theorem "bounded-prepared-grant-progress" (parent := "planning-and-progress") (uses := "atomic-reservation-and-grant, prefix-service-policy") (lean := "Hydra.SchedulerProgress.commit_during_ready_window, Hydra.SchedulerProgress.settles_within, Hydra.SchedulerProgress.replay_after_policy_change, Hydra.SchedulerProgress.alternating_opportunities_can_miss")
Between cycles, preserve the caller state and this operation’s grant record; readiness requires an admissible grant with the expected assignment. Under prompt preparation and readiness through a serviced contact by offset `s` plus a matching lookup or retry by `s + 1 + r`, the caller recovers the grant by `s + r + 2`, whereas recurring readiness and replies can still starve if free cycles and authority contacts miss each other.
:::

Eager preparation during open evaluation, exact prepared-proposal retirement against delayed submissions, and bounded first-fit page windows extend these bounds to unsealed jobs and held-roster retries, provided capacity, preparation, and authority contacts align on joint windows.

### Ordered page coverage

:::theorem "jobset-recovery-no-skip" (parent := "planning-and-progress") (uses := "bounded-prepared-grant-progress") (lean := "Hydra.Semantics.KeysetScan.confirmed_prefix, Hydra.Semantics.KeysetScan.eventual_coverage, Hydra.Semantics.KeysetScan.Sweep.held_revisit, Hydra.CausalAdmission.Held.stable_roster")
Exact keyset pages over an immutable ordered prefix ignore appends above the cut, advance through confirmed receipts, and terminate over finite sets once an empty eligible page appears, while positive bounded-page sweeps bound revisits of live held grants and serialized polls on protected completions preserve terminal decisions across extensions without rollbacks. Advancing past declined offers or moving cuts can skip rows forever, and fixed-cut rank scans must bind each winning cursor revision to an authentic reader and comparison.
:::

### From selection to decision

:::theorem "maximal-first-fit-dispatch" (parent := "planning-and-progress") (uses := "jobset-recovery-no-skip, causal-admission-safety, registered-worker-start") (lean := "Hydra.Controller.HeldService.Admission.first_fit")
Watch a pending realization on one registration source. Count its winning revisions in the same maximal execution as the retries. Require a successor while pending, at most one local advance per transition and persistence until a winning page covers the row with an affordable submitted offer. If it stays pending forever, require recurring advances and one page window that maintains ordered submission on visits and enough room after predecessor allowances through the rank bound.

The first winning visit satisfying those conditions selects an offered alternative by first fit. Supply the watched key and work and map the turn and alternative to the exact operation and worker. Require the next cut to contain that fresh prepared call under sustained retry assumptions, reaching caller settlement with the matching pending dispatch (with no wall-clock bound).
:::

:::proof "maximal-first-fit-dispatch"
The rank bound gives a covering page. The maximal visit law reaches a qualifying transition. Take the earliest such transition and apply the ordered first-fit bound. Start the retry projection at the next cut. Earlier choices may have cost less than their allowance, so a selection may also have been possible earlier.

Deployment must match the projection to the {bpref "validated-placement-candidates"}[captured call]. Alternative and machine names alone cannot identify the operation and claimant. A refinement can switch placements and an intervening cancellation can prevent preparation. Counting a cursor advance or a failed receipt lookup as successful preparation or observation would invalidate the argument. An alternating one-slot schedule still permits starvation without joint service. Worker contact and physical start require separate evidence.
:::

Contended marker comparisons, reopened interrupted rounds, surviving coordinators after host loss, pending retries after slot release, and expired-without-start work each impose explicit causal-attribution, cut-fencing, and quiescence requirements on maximal executions.

:::theorem "scheduler-progress" (parent := "planning-and-progress") (uses := "maximal-first-fit-dispatch, fresh-admission-after-error, sqlite-held-service, authority-history-correspondence, standing-obligations, plan-execution-refinement, placement-feasibility, snapshot-placement-validation, managed-warm-selection-recovery") (tags := "open-obligation")
*Open obligation.* For each promised class, prove progress on maximal executions under explicit eligibility, capacity, retry and fairness assumptions.

* Establish roster coverage, visits and valid permissions, workers, inputs and charges. Fixed-cut bounds cover visits under eventual winning comparisons. For the {bpref "managed-warm-selection-recovery"}[managed roster], justify the minimum against the retained history, pair every committed revision with its actual comparison and establish eventual wins on each unfinished traversal. Alternating classes can still starve a job.
* After coordinator loss, surviving-coordinator bounds charge the first shared cursor advance to a possible outstanding write, link each later committed comparison to its reader, and establish eligible visits from the surviving set.
* For {bpref "maximal-first-fit-dispatch"}[first fit], establish the registration window, the selected call’s actual preparation and the retry projections on each deployed execution. Account for competitors between observations. Show contact at the authority while capacity fits, receipt recovery and worker start. The {bpref "fresh-admission-after-error"}[second batch] can serve another generation after an authorization error if fresh planning selects it. The {ref "scheduler-capacity-on-visit"}[paired fixture] varies when capacity returns relative to one bounded visit.
* The {bpref "sqlite-held-service"}[held evaluation service law] derives local Start submissions from jointly serviced visits to a protected winning grant. The configured endpoint and current grant must agree. Establish remote receipt and physical start separately.
* Give concurrent fragments a common order preserving bundles. Distinguish expiry from fulfillment. Expiry can resolve a request with no available worker. Fulfillment requires an opportunity to run.
:::

# Administration and accounting
%%%
tag := "design-accounting"
%%%

:::group "administration"
Administration and accounting
:::

:::theorem "configuration-edit-composition" (parent := "administration") (lean := "Hydra.Configuration.apply_append, Hydra.Configuration.swap_iff, Hydra.Configuration.apply_perm")
Each edit checks authorization and validity in the configuration it receives. A batch yields a final configuration only if every check passes. A following batch starts from that result.

When two writes commute, swapping the edits preserves this partial result exactly when both orders succeed or both fail. Any permutation preserves the result if, in every configuration, writes commute pairwise and each allowed edit leaves every other distinct edit’s check unchanged, including a failed check.
:::

The comparison hides intermediate effects and implies no rollback. See {bpref "evaluation-start-binding"}[the retained Start] for a change that invalidates another operation.

## Usage windows and refresh

:::theorem "usage-history-conservation" (parent := "administration") (uses := "scoped-cpu-accounting") (lean := "Hydra.UsageWindow.replay, Hydra.UsageWindow.balance, Hydra.UsageWindow.conserve, Hydra.UsageWindow.ingest_conserve")
Assign distinct keys to attempts or disjoint increments with fixed timestamps and inclusive lower cutoffs; filtering and window-balance updates equal full reconstruction iff arrivals include every qualifying entrant and continuing totals match across refreshes. When per-key owner weights sum to one and deliveries bijectively match live physical events passing the cutoff, incremental ingestion preserves owner bills across rebuilds, permutations, and replays.
:::

## Provider totals and charges

:::theorem "usage-provider-conservation" (parent := "administration") (uses := "usage-history-conservation") (lean := "Hydra.UsageWindow.provider_conserve")
Distinguish queried retries and segments by key and reuse keys for duplicate deliveries. For each additive resource require a partition of all physical increments (agreeing on joint class and window membership) and split spanning records at measured boundaries; incremental replay conserves selected physical use when live meter readings match both owner sums and physical increments.
:::

To lift provider conservation to audited CPU histories, statements, and multi-epoch settlements, deployments must additionally enforce non-overlapping contiguous segment partitions (`Usage.PhaseProfile`, `CpuHistory.audit_iff`, `Settlement.accepted`), consistent clock and pause-time accounting, epoch separation, and entitlement share bounds across resumed streams.

:::theorem "usage-conservation" (parent := "administration") (uses := "usage-provider-conservation") (tags := "open-obligation")
*Open obligation.* Verify identities, segment boundaries, units, clocks and meter epochs. Justify provider partitions, measurement fidelity, coverage before and after sampling and owner allocations. For a positive segment shared across owners, justify the split with finer measurements or an allocation rule. Cumulative share checks still need an authorized rule and authenticated absolute readings. Persist the coherent revision and delivery prefix across concurrent updates and interruption. The {bpref "recording-settled-cpu"}[managed evaluator files] can support an indexed observation. The {bpref "recording-settled-cpu"}[per-reading audit] needs an independent witness for each neighboring observation and its meter epoch. A {bpref "recording-settled-cpu"}[managed build window] checks launch and meter identity at observed cuts. Its {bpref "recording-settled-cpu"}[measured CPU charge] spans the first through last retained reading. Preserve the original pin and justify continuity, nonoverlap across recordings and coverage beyond those checks. Single-meter audits need independent evidence binding absolute readings to the live records and one uninterrupted counter epoch. Statement checks require a protected source of authorized assignments and readings. Bind each supplied epoch and endpoint to the actual retained profile and attempt. Matching labels and differences can survive a replacement even if both inputs to the check agree. Charge timestamps select whole records and need a separate link to the intended time window. Single-meter audits allow elapsed gaps; stricter settlement checks need a complete protected roster, common coordinates within epochs and truthful separation evidence across epochs. The execution journal supplies no committed usage index or owner history. Refresh proofs assume access to that committed state and cannot validate forged cached totals.
:::
