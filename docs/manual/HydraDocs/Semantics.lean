import HydraAdmissionLaws.SharedSubscribers
import HydraEvaluationLaws.Execution.JobPublication.Reads
import HydraSystemLaws.Store.PublicationRefinement.Joint.Interval
import HydraSystemLaws.Web.Jobsets.NativeAttribution.Destination
import HydraSystemLaws.Delivery.NamedDelivery.Publication.Subscriber
import HydraAdmission.SharedSubscribers
import HydraAdmissionSQLiteLaws.Runtime.Subscribers
import HydraAdmissionSQLiteLaws.Runtime.SubscriberController
import HydraRegistry.JobsetRunRegistry.Allocation
import HydraEvaluationShards.ShardAuthority.Registry
import HydraRegistryShardSQLiteLaws.ShardAuthority.Delegation
import HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery
import HydraRegistryShardSQLiteLaws.ShardAuthority.SQLite
import HydraRegistryShardSQLite.Delegation
import HydraRegistryShardSQLiteLaws.ShardAuthority.Refinement
import HydraSystemLaws.Execution.Denotation
import HydraEvaluationLaws.Execution.CausalAdmission
import HydraEvaluationLaws.Execution.CausalAdmission.Recovery
import HydraAuthority.CompletionFailover
import HydraAuthorityLaws.Execution.ConcurrentGrants
import HydraIngestion.EvaluationFailover
import HydraEvaluationLaws.Execution.EvaluationRecovery
import HydraAuthorityLaws.Execution.ExecutionAuthority
import HydraAuthorityLaws.Execution.ExecutionSettlement
import HydraAuthorityLaws.Execution.GrantAuthorization
import HydraAuthorityLaws.Execution.GrantAuthorization.Release
import HydraAuthorityLaws.JobsetRun
import HydraStoreLaws.Execution.JointExecution
import HydraPlacementLaws.Execution.PlacementAuthority
import HydraEvaluationLaws.Prelaunch
import HydraAuthority.PreparedPlacement
import HydraMeteringLaws.PhaseCharges
import HydraMeteringLaws.EvaluationCost
import HydraMeteringLaws.ProviderUsage
import HydraStoreLaws.Execution.PublicationRetention
import HydraEvaluationLaws.Execution.PublishedRelease
import HydraStoreLaws.Execution.RealizationAcceptance
import HydraRegistryLaws.Execution.ReleasePolicy
import HydraRegistryLaws.Execution.ReleaseValidator
import HydraRegistryLaws.Execution.ReleaseValidator.Joint
import HydraAuthorityLaws.Execution.RequestResolution.Refinement
import HydraAuthorityLaws.Execution.RequestResolution.Retirement
import HydraNixExecutionLaws.NixExecutionBoundary.FailurePolicy
import HydraQueueLaws.NamedEvaluationConsumer.JoinedRetry.Refusal
import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.OneShotPolicy
import HydraQueuePostgres.NamedEvaluationConsumer
import HydraQueue.NamedEvaluationMaterialization.Successor.Selection
import HydraStoreApi.AdmissibleRealization
import HydraStoreLaws.AdmissibleRealization
import HydraStoreLaws.Availability
import HydraStoreLaws.Realization
import HydraFoundationProof.Demand
import HydraCompletionLaws.Delivery
import HydraCompletionLaws.Capacity
import HydraCompletionLaws.AuthorizedCompletion
import HydraAuthorityLaws.ExecutionAdmission
import HydraRegistryLaws.Execution.RealizationRegistration
import HydraCompletionLaws.Execution.ReservedEvidence
import HydraAuthorityLaws.Execution.SuccessfulDispatch
import HydraEvaluationLaws.ReportReordering
import HydraEvaluationLaws.Execution.SharedAdmission
import HydraAuthorityLaws.Execution.StandingObligation
import HydraMeteringLaws.UsageHistory
import HydraMeteringLaws.UsageCommit
import HydraMeteringLaws.UsageEndpoints
import HydraMeteringLaws.UsageRefresh
import HydraMeteringLaws.UsageWindow
import HydraNotificationsLaws.Notifications.KeyedUpdate
import HydraAuthority.WorkerExecution
import HydraPlacementLaws.Admission
import HydraPlacementLaws.Admission.Dispatch
import HydraPlacementLaws.Admission.FramedPolling
import HydraQueueLaws.DurableQueue.HeldDecision.Persistence
import HydraSystemLaws.Queue.DurableQueue.HeldService
import HydraSystemLaws.Queue.DurableQueue.HeldService.Admission
import HydraSystemLaws.Queue.DurableQueue.HeldService.Survivor
import HydraQueueNixLaws.NamedRealizationConsumer.Replay
import HydraPlacement.Placement
import HydraPlacement.Placement.Validation
import HydraPlacement.Snapshot
import HydraPlacementLaws.Visits
import HydraRegistryLaws.JobsetRunRegistry.HeldRevisits
import HydraRegistryLaws.JobsetRunRegistry.Recovery
import HydraRegistryLaws.JobsetRunRegistry.Revisits
import HydraRegistryLaws.StandingEvaluation.Release
import HydraRegistryLaws.StandingEvaluation.Release.Journal
import HydraRegistryLaws.StandingEvaluation.Release.Delivery
import HydraPlacement.BudgetSelection
import HydraPlacementLaws.BudgetSelection
import HydraMeteringLaws.Attribution
import HydraSystemLaws.Placement.Pause
import HydraMeteringLaws.ProfileCharge
import HydraAuthorityLaws.Configuration
import HydraDocs.Diagrams.Identity
import VersoBlueprint
import VersoManual
import HydraQueuePostgresLaws.NamedEvaluationConsumer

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

:::definition "evidence-demand" (parent := "demand") (lean := "Hydra.Demand, Hydra.Demand.bind, Hydra.Demand.mem_bind, Hydra.Demand.residual, Hydra.Demand.residual_apply")
A {ref "design-demand"}[demand] maps accepted facts to justified results. A monotone demand preserves every justified result when facts are added. Binding uses the same facts for both stages. A residual supplies some facts in advance.
:::

:::theorem "applicative-evidence-composition" (parent := "demand") (uses := "evidence-demand") (lean := "Hydra.Demand.bind_eq_readerT, Hydra.Demand.image2_eq_readerT, Hydra.Demand.image2_eq_bind")
In a common universe, `bind` agrees with `ReaderT` over the powerset monad `SetM`.
For fixed demands `D, G`, lifting `f` gives `Set.image2 f (D E) (G E)`, equivalently two binds with `G` independent of the first answer.
To exclude {bpref "mixed-output-counterexample"}[mixed outputs], fix the realization witness first or pass it through the bind.
:::

## Finite evidence and reuse

:::definition "finite-evidence-supports" (parent := "demand") (uses := "evidence-demand") (lean := "Hydra.FiniteSupports, Hydra.FiniteSupports.bind, Hydra.Demand.ofSupports")
`S : Result → Set (Finset Fact)` assigns alternative finite supports. Its demand satisfies `r ∈ ofSupports S E ↔ ∃ U ∈ S r, U ⊆ E`.
:::

:::theorem "finite-support-monotonicity" (parent := "demand") (uses := "finite-evidence-supports") (lean := "Hydra.Demand.ofSupports_mono")
`ofSupports S` is monotone for every `S`.
:::

:::theorem "finite-support-characterization" (parent := "demand") (uses := "finite-evidence-supports") (lean := "Hydra.Demand.ofSupports_scottContinuous, Hydra.Demand.finite_witness_of_scottContinuous, Hydra.Demand.scottContinuous_iff_exists_ofSupports")
A demand admits finite supports exactly when it preserves unions of nonempty directed families. Every result at such a union holds at some member and has a finite witness.
[Scott continuity in Mathlib](https://api.cslib.io/docs/Mathlib/Order/ScottContinuity.html)
:::

:::theorem "compose-finite-evidence" (parent := "demand") (uses := "finite-evidence-supports") (lean := "Hydra.Demand.bind_ofSupports")
`ofSupports` preserves `bind`. For each intermediate answer `a`, pair a support for `a` with one for the continuation at `a`. Their union supports the final answer.
:::

:::proof "compose-finite-evidence"
`U ∪ V ⊆ E ↔ U ⊆ E ∧ V ⊆ E`. Both directions use the same intermediate answer.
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

:::definition "discovery-observation" (parent := "evaluation") (lean := "Hydra.Evaluation.Discovery, Hydra.Evaluation.Discovery.lookup, Hydra.Evaluation.InputObservation, Hydra.Evaluation.Result, Hydra.Evaluation.Observation, Hydra.Evaluation.Observation.admissible, Hydra.Evaluation.Result.cite")
A discovery pairs a partial map of names to jobs or diagnostics with a set of covered names. The {ref "design-lookup"}[lookup rules] consult coverage only for unreported names.

An input observation records identity, effective input key and provenance. Each answer cites a discovery and its source observation.
:::

:::definition "report-extension" (parent := "evaluation") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Discovery.ExtendsReports")
Within one evaluation, report extension is inclusion of report graphs.
:::

:::theorem "report-lookup-stability" (parent := "evaluation") (uses := "report-extension") (lean := "Hydra.Evaluation.Discovery.lookup_report_iff, Hydra.Evaluation.Discovery.extendsReports_iff_lookup_eq_on_reports, Hydra.Evaluation.Discovery.lookup_present_of_extendsReports")
Extension holds exactly when lookups agree at all previously reported names, regardless of coverage.
:::

:::theorem "evaluation-reuse" (parent := "evaluation") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Result.cite_admissible_iff, Hydra.Evaluation.Result.cite_lookup, Hydra.Evaluation.Result.cite_observation, Hydra.Evaluation.Result.cite_result")
For admitted evidence, admissibility factors through specification, effective inputs and evaluation context. Reuse at equal values retains the new input observation and original provenance. The caller still checks whether its policy admits this prefix or sealed outcome.
:::

:::theorem "absence-requires-coverage" (parent := "evaluation") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Discovery.lookup_absent_iff, Hydra.Evaluation.Discovery.reports_do_not_determine_absence, Hydra.Evaluation.Discovery.lookup_present_iff, Hydra.Evaluation.Discovery.lookup_error_iff, Hydra.Evaluation.Discovery.lookup_unknown_iff")
Absence requires a covered name with no report. Identical reports with different coverage can give absence and uncertainty.
:::

:::theorem "known-discovery-observation-stability" (parent := "evaluation") (uses := "report-lookup-stability, absence-requires-coverage") (lean := "Hydra.Evaluation.Discovery.lookup_eqOn_known_iff, Hydra.Evaluation.Discovery.extendsReports_can_change_absence")
All known lookups remain stable iff reports extend and every previous absence stays covered and unreported. Even with unchanged coverage, report extension can replace absence with a job.
:::

:::definition "accepted-report-prefix" (parent := "evaluation") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Prefix, Hydra.Evaluation.Prefix.offer, Hydra.Evaluation.Prefix.finish")
A prefix fixes its input observation. While open, a fresh name inserts, an equal normalized answer duplicates and a different answer at the same name conflicts.
Finish seals the reports with a terminal observation and separately justified coverage. Sealed prefixes refuse offers.
:::

:::theorem "accepted-report-preservation" (parent := "evaluation") (uses := "accepted-report-prefix, report-extension, absence-requires-coverage") (lean := "Hydra.Evaluation.Prefix.offer_inserted_iff, Hydra.Evaluation.Prefix.offer_unchanged, Hydra.Evaluation.Prefix.offer_lookup_of_inserted, Hydra.Evaluation.Prefix.offer_extendsReports, Hydra.Evaluation.Prefix.offer_preserves_result_source, Hydra.Evaluation.Prefix.finish_preserves_source_and_reports, Hydra.Evaluation.Prefix.finish_lookup_absent_iff, Hydra.Evaluation.Prefix.finish_idempotent")
Only open, fresh offers change state. They expose exactly the inserted answer and preserve previous bindings and source.
First finish fixes terminal and coverage, preserving reports and source. Unreported names are then absent exactly within coverage. Later finishes have no effect.
:::

A terminal status can precede delayed reports. Certification must account for every report affecting the scope. This model introduces coverage at finish. Earlier subtree certification would require an extension law preserving certified absences.

:::theorem "discovery-restriction" (parent := "evaluation") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Discovery.lookup_restrict")
Restriction to `S` on both reports and coverage preserves lookup inside `S` and yields unknown outside.
:::

## Distributed discovery

:::group "distributed-discovery"
Scoped evaluation
:::

:::theorem "scoped-discovery-restrictions" (parent := "distributed-discovery") (uses := "discovery-restriction") (lean := "Hydra.Evaluation.Distributed.assemble_restrictions, Hydra.Evaluation.Distributed.assemble_union")
For one invocation and source, assembly is a relational image. It preserves unions and ignores duplicates. Assembling restrictions of one discovery gives its restriction to the union of scopes.
:::

:::theorem "scoped-discovery-coverage" (parent := "distributed-discovery") (uses := "scoped-discovery-restrictions, absence-requires-coverage") (lean := "Hydra.Evaluation.Distributed.mem_assemble_iff, Hydra.Evaluation.Distributed.assemble_present_iff, Hydra.Evaluation.Distributed.assemble_absent_iff, Hydra.Evaluation.Distributed.assemble_has_lookup_iff, Hydra.Evaluation.Distributed.assemble_eq_knownGraph_iff")
Matching fragments justify scoped reports and absence only at covered omissions. Assembly defines a partial function iff known answers agree at each name. It equals a reference graph on scope `S` iff every assembled answer lies in `S` and matches the reference, and every known reference answer in `S` occurs.
:::

:::theorem "scoped-discovery-correlation" (parent := "distributed-discovery") (uses := "scoped-discovery-coverage") (lean := "Hydra.Evaluation.Distributed.local_admissibility_does_not_compose")
Disjoint fragments with the same parent and source can each fit a permitted evaluation yet admit no common witness.
:::

:::theorem "scoped-membership-agreement" (parent := "distributed-discovery") (lean := "Hydra.Evaluation.Distributed.scoped_membership_union, Hydra.Evaluation.Distributed.scoped_membership_common_iff")
A common membership set exists iff exact observations agree on covered overlaps. Take the union of covered positives and choose membership freely outside coverage. Evaluation additionally requires a common input and evaluator interpretation.
:::

:::theorem "exact-discovery-inventories" (parent := "distributed-discovery") (uses := "scoped-membership-agreement, absence-requires-coverage") (lean := "Hydra.Evaluation.Distributed.Coverage.discovery, Hydra.Evaluation.Distributed.Coverage.reported, Hydra.Evaluation.Distributed.Coverage.exact_iff_overlap_and_union, Hydra.Evaluation.Distributed.Coverage.lookup_absent_iff")
Inventories list reported names, including diagnostics. Exactness against a retained map is equivalent to overlap agreement plus equality of combined listings and reported names within the union of scopes. Then `absent = (⋃ scopes) ∖ (⋃ listings)`.
:::

:::theorem "discovery-inventory-omissions" (parent := "distributed-discovery") (uses := "exact-discovery-inventories") (lean := "Hydra.Evaluation.Distributed.Coverage.union_does_not_check_overlap, Hydra.Evaluation.Distributed.Coverage.overlap_does_not_check_retained_reports")
A second listing can hide an omission in the union. Two agreeing inventories can both omit a retained job.
:::

:::theorem "common-discovery-reference" (parent := "distributed-discovery") (uses := "exact-discovery-inventories, known-discovery-observation-stability") (lean := "Hydra.Evaluation.Distributed.Coverage.admissible_iff, Hydra.Evaluation.Distributed.Coverage.compatible_partial_reference")
Exact inventories and consistency with one permitted discovery hold iff both conditions hold.

* Every listed name has a retained report.
* One permitted discovery preserves all retained jobs and diagnostics, even outside the scopes, and establishes absence at every scoped omission.

The checked reference covers just a shared omission and preserves a listed job and an out-of-scope diagnostic.
:::

:::theorem "discovery-reference-counterexamples" (parent := "distributed-discovery") (uses := "common-discovery-reference, scoped-discovery-correlation") (lean := "Hydra.Evaluation.Distributed.Coverage.membership_does_not_check_bindings, Hydra.Evaluation.Distributed.Coverage.local_absence_does_not_identify_common_reference")
Equal membership and a shared absence allow an out-of-scope diagnostic to become a job. Per-name witnesses also fail. If the only permitted answers report both jobs or neither, one job paired with one absence has no witness.
:::

:::theorem "discovery-repartition" (parent := "distributed-discovery") (uses := "known-discovery-observation-stability") (lean := "Hydra.Evaluation.Distributed.Coverage.repartition_iff, Hydra.Evaluation.Distributed.Coverage.AgreesWith, Hydra.Evaluation.Distributed.Coverage.lookup_eqOn_union, Hydra.Evaluation.Distributed.Coverage.lookup_eqOn_overlap")
With fixed reports, repartition preserves known answers iff new scopes cover all earlier absences. With different reports, lookups agree on shared coverage if each partition matches one common reference on its scoped reports and the reference covers every scoped omission.
:::

### Combining shard reports

:::group "distributed-evaluator-correspondence"
Distributed evaluator correspondence
:::

:::theorem "checked-shard-citation" (parent := "distributed-evaluator-correspondence") (uses := "shard-report-realization-materialization, iets-journal-route-binding") (lean := "Hydra.Controller.ShardAuthority.Refinement.ReportChecked, Hydra.Controller.ShardAuthority.Refinement.checked_citation")
A successful configured report check reads one row at the cited ordinal from the assigned route. The page matches the attempt and source binding. The chunk owns the segmented name, the row gives the normalized fact and any visible terminal count exceeds the ordinal. The submitted report need only agree on the projected name and fact. A historical cursor for that attempt and source retaining the exact observed row supplies a bound view and citation. Authentic storage and retention remain assumptions.

The authority compares the live assignment separately at the write. Receipt replay can skip the check. In the replacement fixture a required name moves from ordinal zero to one while its registration keeps the first citation. A job outside the manifest remains visible only from an earlier producer.
:::

:::theorem "shard-positive-refinement" (parent := "distributed-evaluator-correspondence") (uses := "iets-finite-request-observations, shard-parent-seal-observations, shard-report-realization-materialization") (lean := "Hydra.Controller.ShardAuthority.Refinement.common_of_directed, Hydra.Controller.ShardAuthority.Refinement.common, Hydra.Controller.ShardAuthority.Refinement.consistent, Hydra.Controller.ShardAuthority.Refinement.independent_is_insufficient, Hydra.Controller.ShardAuthority.Refinement.open_refinement, Hydra.Controller.ShardAuthority.Refinement.recovered, Hydra.Controller.ShardAuthority.Refinement.completed, Hydra.Controller.ShardAuthority.Refinement.missing, Hydra.Controller.ShardAuthority.Refinement.replacement")
Fix an Iets input and partition. For finitely many validated journal prefixes, match workers to assignments and cursor bindings, and positives to owning chunks. Suppose each normalized positive set fits a permitted answer. If the permitted family is nonempty and any pair extends to a permitted answer preserving both sets of positives, one answer explains their union. Equal duplicates are harmless. Conflicts violate the assumptions. Without directedness even disjoint positives may fit only separately.

* *Open parent.* If every canonical citation has such a read, projecting known lookups to facts gives a subgraph of one permitted answer.
* *Finite request.* Require successful manifest and replay checks on the configured parent. Match checked child receipts by exact ordinal to completed cursors. Each requested first citation agrees with settled replay. Merged positives equal one permitted answer on the requested names. A missing positive blocks joint certification. Earlier positives in this family retain their normalized values across replacement.
:::

:::theorem "shard-assembly-with-history" (parent := "distributed-evaluator-correspondence") (uses := "job-membership, scoped-discovery-coverage, exact-discovery-inventories") (lean := "Hydra.Evaluation.Distributed.assemble_with_history_iff, Hydra.Evaluation.Distributed.assignment_does_not_certify_absence")
Combine the parent’s recorded jobs and diagnostics with matching shard answers. Exclude earlier absences. This union gives exactly the known answers of a candidate with the same source and proposed coverage iff

* history accepts the candidate and all shard answers agree with it,
* every new job or diagnostic comes from a matching shard, and
* every covered omission has a matching shard that certifies the absence.

Assigning a silent shard the second name leaves just the first job in evidence. Claiming its scope as coverage adds an unsupported absence.
:::

:::theorem "distributed-evaluator-refinement" (parent := "distributed-evaluator-correspondence") (uses := "shard-positive-refinement, shard-assembly-with-history, common-discovery-reference, discovery-repartition, evaluation-shard-publication, evaluation-replacement-reports") (tags := "open-obligation")
*Open obligation.* Establish a common interpretation for actual evaluator results, including inventory scopes, provisioning, immutable reads and replay. Check authority at first admission despite late reports. Relate any completion of accepted predecessor bytes to that admission and preserve the original attribution. A historical grant alone cannot resolve a replacement race. A checked candidate may lack a committed seal. Positive facts retain segmented names, normalized derivations and outputs. Prove absence, diagnostic agreement, exhaustive coverage and aggregate correctness separately, including ancestor failures and unresolved shards.
:::

:::proof "distributed-evaluator-refinement" (uses := "sqlite-report-admission, postgres-first-report-admission, managed-warm-selection-recovery, shard-joint-recovery")
*Proof plan.* Relate the two guarded admissions and the explicit managed selection repair to real journal and registry histories. Establish that joint shard recovery preserves the same attribution and accounts for every assigned scope before interpreting a seal. A compatible successor must recover the original citation and key when reusing a reported fact.
:::

:::theorem "scoped-shard-frontier" (parent := "distributed-discovery") (uses := "scoped-discovery-coverage") (lean := "Hydra.Evaluation.ShardAuthority.State.perform_accounted, Hydra.Evaluation.ShardAuthority.State.settle_installs, Hydra.Evaluation.ShardAuthority.State.stale_settlement_refused, Hydra.Evaluation.ShardAuthority.State.perform_replay, Hydra.Evaluation.ShardAuthority.State.readyToSeal_iff")
Settlement atomically replaces one obligation by its certified portion and finite successors, preserving the union of certified, failed and outstanding scopes. Stale children cannot settle. Exact replay preserves receipt and state.
:::

:::theorem "canonical-shard-report-citation" (parent := "distributed-discovery") (uses := "job-membership, realization-registration-replay, scoped-shard-frontier") (lean := "Hydra.Evaluation.ShardReportIdentity.State.extends_of_steps, Hydra.Evaluation.ShardReportIdentity.State.compatible_reuses_registration, Hydra.Evaluation.ShardReportAuthority.claim_fences_reports, Hydra.Evaluation.ShardReportAuthority.fresh_accepted_authorized, Hydra.Evaluation.ShardReportAuthority.replay_receipt")
The first accepted positive fixes its citation. After replacement, exact retry recovers its receipt. A compatible successor answer reuses citation and realization key. Fresh unauthorized reports add nothing.
:::

:::theorem "shard-delegation-checkpoint" (parent := "distributed-evaluator-correspondence") (uses := "scoped-shard-frontier, canonical-shard-report-citation, shard-settlement-receipt, shard-report-receipt-session") (lean := "Hydra.Controller.ShardAuthority.Delegation.Config, Hydra.Controller.ShardAuthority.Delegation.Partition, Hydra.Controller.ShardAuthority.Ledger.partitionsNames, Hydra.Controller.ShardAuthority.Delegation.checked_partition, Hydra.Controller.ShardAuthority.Delegation.by_owner, Hydra.Controller.ShardAuthority.Delegation.overlap, Hydra.Controller.ShardAuthority.Delegation.Allowed, Hydra.Controller.ShardAuthority.Delegation.Event, Hydra.Controller.ShardAuthority.Delegation.applyEvent, Hydra.Controller.ShardAuthority.Delegation.Valid, Hydra.Controller.ShardAuthority.Delegation.Later, Hydra.Controller.ShardAuthority.Delegation.Progress, Hydra.Controller.ShardAuthority.Delegation.recover, Hydra.Controller.ShardAuthority.Delegation.checkpoint, Hydra.Controller.ShardAuthority.Delegation.Valid.producer, Hydra.Controller.ShardAuthority.Delegation.Progress.retry, Hydra.Controller.ShardAuthority.Delegation.Progress.fenced, Hydra.Controller.ShardAuthority.Delegation.Progress.reuse")
Fix one parent, scope interpretation, certificate policy, input check and finite roster of eligible obligation and producer pairs. The authority admits claims from that roster and checks that successors partition the uncertified remainder. Routing each delegated name to its Iets bucket suffices for unique ownership when covered names are excluded. Checking the union alone permits two distinct successors with the same scope.

For enumerated names, the finite checker requires a permutation of the original names without repetition. Given faithful scope decoding and an exact successor map, this establishes both coverage and disjointness. The SQLite restart fixture rejects repeated names, overlap with the certified portion and missing names. Reordering the same successors replays the receipt. The generic registry delegates scope interpretation to the configured verifier.

Start with one waiting root. Serialize frontier operations and report admissions together. Recover both histories at one exact checkpoint and replay the ordered suffix under that configuration. The result equals uninterrupted replay. Certified, failed and outstanding scopes account for the root. At most one outstanding obligation owns each name. Every fresh accepted positive comes from a roster member. An obligation with no eligible worker can remain pending.

Exact command and report retries recover the stored receipts. Retired identifiers and superseded epochs cannot settle or add fresh reports. An authorized replacement reporting the same fact reuses the original citation and realization key if the registration survives. Substituting its own distinct citation conflicts.
:::

:::theorem "shard-joint-recovery" (parent := "distributed-evaluator-correspondence") (uses := "shard-delegation-checkpoint, protected-authority-promotion-history") (lean := "Hydra.Controller.ShardAuthority.Ledger.Roster, Hydra.Controller.ShardAuthority.Ledger.Roster.admits, Hydra.Controller.ShardAuthority.Ledger.Committed, Hydra.Controller.ShardAuthority.Delegation.Joint.Bound, Hydra.Controller.ShardAuthority.Delegation.Joint.children_exact, Hydra.Controller.ShardAuthority.Delegation.Joint.action, Hydra.Controller.ShardAuthority.Delegation.Joint.advance, Hydra.Controller.ShardAuthority.Delegation.Joint.restore, Hydra.Controller.ShardAuthority.Delegation.Joint.ScopeCheck, Hydra.Controller.ShardAuthority.Delegation.Joint.Compared, Hydra.Controller.ShardAuthority.Delegation.Joint.Checked, Hydra.Controller.ShardAuthority.Delegation.Joint.Checked.recovery, Hydra.Controller.ShardAuthority.Delegation.Joint.Checked.command, Hydra.Controller.ShardAuthority.Delegation.Joint.Checked.settled, Hydra.Controller.ShardAuthority.Delegation.Joint.Checked.report, Hydra.Controller.ShardAuthority.Delegation.Joint.protected_recovery")
For one dynamic root, fix the input, scope and certificate interpretation, policy identifier and ordered list of eligible obligation and worker pairs. Compare each first command or physical report receipt with the preceding joint state. A refused command consumes its operation without changing the frontier. This includes rejected settlements with overlapping successors. Only successful settlements require a partition. Distinct successor identifiers make the stored array an exact successor map.

Under these comparisons a successful settlement certifies the current assignment’s scope with all uncovered successors installed waiting at that cut. Each physical publication came from an eligible producer with the required input and scope at its effect. Its physical receipt and first logical citation survive the suffix. A replacement serving after modeled promotion retains the protected prefix of both receipt histories and the original root accounting. The earlier fencing and realization reuse results apply to this progress when the realization binding survives.
:::

:::theorem "sqlite-shard-joint-checkpoint" (parent := "distributed-evaluator-correspondence") (uses := "shard-joint-recovery") (lean := "Hydra.Controller.ShardAuthority.SQLite.openRegistry, Hydra.Controller.ShardAuthority.SQLite.roster_claim, Hydra.Controller.ShardAuthority.SQLite.Checkpoint, Hydra.Controller.ShardAuthority.SQLite.Checkpoint.permitted, Hydra.Controller.ShardAuthority.SQLite.readCheckpoint, Hydra.Controller.ShardAuthority.SQLite.read_permitted, Hydra.Controller.ShardAuthority.SQLite.read_recovery, Hydra.Controller.ShardAuthority.Sealing.openDecisionStore")
To enable the joint checkpoint, supply a roster when provisioning a new SQLite dynamic root. A claim through this port requires the exact obligation and worker pair, even for retry. Reopen with the same parent, ordered roster and policy identifier. Existing unconfigured roots and fixed partitions keep their original mode. An existing root cannot acquire or drop a roster. Writers and seal checkers must use the corresponding mode.

For pre-roster databases, follow the {ref "upgrade-shard-registry"}[SQLite registry upgrade steps] before using the seal store.

The authority writes one ordered entry in the same transaction as each new command receipt or accepted physical report. Exact replay adds no entry. One query reads the frontier, canonical reports and ordered receipts. The query requires the stored roster to match. The reader checks the returned parent and worker assignments against the supplied roster, including the workers behind superseded reports. The recovery proof additionally requires the actual per-entry comparisons, protected order and serving position. It concerns replay of the decoded log. Comparing every persisted table with that replay remains a storage obligation.

The four-process SQLite fixture replaces the root producer during an outstanding report check, delegates two successors, waits for the missing worker and recovers all fifteen entries including four refusal receipts. It rejects roster drift, an unlisted producer, cross-scope claims and unconfigured access. Aborting or suppressing a history insert rolls back both a claim and a physical publication in separate trials.
:::

:::theorem "durable-shard-delegation" (parent := "distributed-evaluator-correspondence") (uses := "distributed-evaluator-refinement, durable-evaluation-journal, scoped-shard-frontier, canonical-shard-report-citation, shard-settlement-receipt, shard-delegation-checkpoint, sqlite-shard-joint-checkpoint") (tags := "open-obligation")
*Open obligation.* Show that recovered frontier operations and citations belong to the same protected parent history. Bind assignment identities to the eligible roster and certified scopes to the accepted inputs. A replacement must see the original obligation or its settlement with all uncovered successors. Preserve exact receipts, physical evidence and the first realization binding across recovery. An earlier journal check cannot authorize a fresh effect after supersession.

The SQLite child replay fixture reopens a provisioned journal across three processes and rejects the wrong identity. A completed cursor can still miss a fork beyond its probe. Establish that the {bpref "sqlite-shard-joint-checkpoint"}[configured joint checkpoint] covers the actual effects. A matching policy identifier cannot authenticate callback behavior, effective inputs or exclusive storage. These remain part of {bpref "durable-shard-runtime-refinement"}[runtime correspondence].
:::

## Membership and report replay

:::definition "job-membership" (parent := "evaluation") (uses := "discovery-observation, report-extension") (lean := "Hydra.Evaluation.Result.membership, Hydra.Evaluation.MembershipHistory, Hydra.Evaluation.MembershipHistory.lookup, Hydra.Evaluation.MembershipHistory.Accepts, Hydra.Evaluation.MembershipHistory.record")
`(invocation, name) ↦ (source, job)` retains the whole positive report, including any derivation and named outputs. Updates at that invocation must preserve source and extend reports. Incompatible proposals have no effect.
:::

:::theorem "membership-history" (parent := "evaluation") (uses := "job-membership, accepted-report-preservation") (lean := "Hydra.Evaluation.Result.membership_iff_lookup, Hydra.Evaluation.MembershipHistory.lookup_record_of_accepts, Hydra.Evaluation.MembershipHistory.lookup_record_of_ne, Hydra.Evaluation.MembershipHistory.accepts_offer_of_recorded, Hydra.Evaluation.MembershipHistory.accepts_finish_of_recorded, Hydra.Evaluation.MembershipHistory.lookup_record_preserved, Hydra.Evaluation.MembershipHistory.lookup_foldl_record_preserved")
Compatible records expose the reported memberships and leave other invocations unchanged. Offers and finish are compatible prefix updates. Finite sequences of proposed records preserve every positive lookup.
:::

:::theorem "input-does-not-identify-membership" (parent := "evaluation") (uses := "membership-history") (lean := "Hydra.Evaluation.MembershipHistory.input_observation_does_not_determine_membership")
The same input observation and name can yield different jobs across invocations. Input alone cannot recover both.
:::

Adapters must preserve attribution and history. Absence requires coverage. Current results require an invocation selection policy.

:::group "evaluation-journal-semantics"
Evaluation replay and checkpoints
:::

:::theorem "disjoint-invocation-allocation" (parent := "evaluation-journal-semantics") (uses := "journal-invocation-namespace") (lean := "Hydra.Controller.JobsetRunRegistry.InvocationRange, Hydra.Controller.JobsetRunRegistry.Separate, Hydra.Controller.JobsetRunRegistry.Allocation.reserve, Hydra.Controller.JobsetRunRegistry.Allocation.exists_reserve, Hydra.Controller.JobsetRunRegistry.Allocation.reserve_owner, Hydra.Controller.JobsetRunRegistry.Allocation.reserve_key_injective, Hydra.Controller.JobsetRunRegistry.Allocation.reserve_disjoint")
One successful check binds the registry to both the assignment and its listed owner interval. Each allocated number identifies a unique entry. Distinct owners in the assignment have disjoint inclusive intervals.
:::

Separate checks can assign `1–17` to A and B. Allocators sharing a journal must agree on ownership and retain each allocation history. Number order across owners implies no commit order.

:::theorem "attempt-scoped-report-replay" (parent := "evaluation-journal-semantics") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Journal.replay, Hydra.Evaluation.Journal.replay_append")
At fixed invocation `i`, replay of finite receipts satisfies `replay i c (xs ++ ys) = replay i (replay i c xs) ys`. Checkpoint `c` includes the report inbox and retained terminal marker.
:::

:::theorem "evaluation-replay-ablations" (parent := "evaluation-journal-semantics") (uses := "attempt-scoped-report-replay, input-does-not-identify-membership") (lean := "Hydra.Evaluation.Journal.prefix_does_not_determine_continuation, Hydra.Evaluation.Journal.mixing_attempts_can_seal")
Identical discovery prefixes with and without a pending marker can diverge on absence after a late report. Combining one invocation’s marker with another’s report can falsely certify absence, even at equal sources.
:::

:::theorem "report-action-trace-composition" (parent := "evaluation-journal-semantics") (uses := "attempt-scoped-report-replay, evaluation-replay-ablations") (lean := "Hydra.Evaluator.ReportDelivery.State.trace_append")
For receiver checkpoint `c`, `c.trace (xs ++ ys) = c.trace xs ++ (c.run xs).trace ys`. The second chunk inherits retained positions and terminal marker.
:::

:::theorem "compatible-report-reordering" (parent := "evaluation-journal-semantics") (uses := "accepted-report-preservation, attempt-scoped-report-replay") (lean := "Hydra.Evaluator.ReportDelivery.State.project_two_reports_comm, Hydra.Evaluator.ReportDelivery.State.conflicting_reports_change_projection")
At a fixed invocation and terminal marker or open range, fresh admissible reports at distinct positions commute on discovery if equal names imply equal answers. Actions may differ. Conflicting answers at one name expose whichever arrived first.
:::

:::theorem "report-inbox-exact-retention" (parent := "evaluation-journal-semantics") (uses := "compatible-report-reordering, report-action-trace-composition") (lean := "Hydra.Evaluator.ReportDelivery.State.Retains, Hydra.Evaluator.ReportDelivery.State.Witnesses, Hydra.Evaluator.ReportDelivery.State.retains_iff_mem, Hydra.Evaluator.ReportDelivery.State.exact_retention_iff, Hydra.Evaluator.ReportDelivery.State.project_eq_of_same_events, Hydra.Evaluator.ReportDelivery.State.ready_iff_all_positions, Hydra.Evaluator.ReportDelivery.State.positions_matter")
Fix a finite inventory of deliveries for one invocation. Start empty and allow arbitrary omissions, repeats and order. The inbox retains exactly the distinct events delivered in every such history iff one inbox can hold all the inventory’s rows and markers and every row lies below each supplied marker’s count. Repeated positions must agree on name and answer, repeated names on answer, and markers on all fields including coverage.

Under these conditions equal event membership gives equal final discovery at the same source. Offers can occur in different orders. A marker is ready exactly when it and a report at every position below its count have arrived.

The same name and answer at position zero alone or at position one alone give equal open discovery. Append position one and a marker of count two to both histories. Only the first can seal. A checkpoint must distinguish the positions.
:::

:::theorem "evaluation-promotion-observations" (parent := "evaluation-journal-semantics") (uses := "attempt-scoped-report-replay, evaluation-replay-ablations") (lean := "Hydra.Evaluation.Journal.Failover.acknowledged_report_survives, Hydra.Evaluation.Journal.Failover.acknowledged_marker_survives, Hydra.Evaluation.Journal.Failover.acknowledged_seal_survives")
Fix invocation, input and checkpoint. Let the serving history extend the promoted history, itself extending the protected acknowledged prefix. Reports survive at their positions with the same named jobs or diagnostics. Exact replay changes nothing and emits no action. The first retained marker survives. With its full report range acknowledged, the entire sealed inbox survives.

A retained marker can have gaps. The adapter must justify the protected prefix from its serving snapshot and checkpoint.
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

:::theorem "prelaunch-winner" (parent := "evaluation-journal-semantics") (uses := "prelaunch-authority") (lean := "Hydra.Evaluation.Prelaunch.begin_created_iff, Hydra.Evaluation.Prelaunch.prelaunch_won_iff, Hydra.Evaluation.Prelaunch.Extends, Hydra.Evaluation.Prelaunch.replay, Hydra.Evaluation.Prelaunch.replay_extends, Hydra.Evaluation.Prelaunch.never_both")
Begin grants permission iff unused. Prelaunch creates or replays iff the resulting binding records that source and prelaunch outcome. Ordered history extension preserves the first binding and winner.

Successful prelaunch excludes ordinary creation anywhere in that history for this attempt, including earlier unused permission and delayed begins from other sources.
:::

:::theorem "prelaunch-promotion" (parent := "evaluation-journal-semantics") (uses := "prelaunch-winner, protected-authority-promotion-history") (lean := "Hydra.Evaluation.Prelaunch.protected_stop_blocks_launch, Hydra.Evaluation.Prelaunch.protected_begin_blocks_stop, Hydra.Evaluation.Prelaunch.protected_retry_after_promotion")
Once protected, the winner survives finite appends, protections and promotions at every authoritative snapshot. Exact winner retry replays despite reply loss. A prelaunch winner excludes new permission. A begin winner makes same-source prelaunch occupied for every outcome.

The checked successor retains a protected prelaunch followed by a delayed begin. Prelaunch retry still replays.
:::

:::theorem "prelaunch-omissions" (parent := "evaluation-journal-semantics") (uses := "prelaunch-promotion") (lean := "Hydra.Evaluation.Prelaunch.same_terminal_different_origin, Hydra.Evaluation.Prelaunch.empty_read_permits_begin, Hydra.Evaluation.Prelaunch.unprotected_stop_can_disappear")
An unused read or prelaunch elsewhere leaves delayed begin possible. Identical zero-report terminals can mean occupied or replay depending on origin. Fencing alone permits a successor to lose an unprotected prelaunch and admit the producer.
:::

Order both commands at one authority, fence old writers and protect the winner before relying on it. Only begin creation grants permission. If begin wins, {bpref "settlement-covers-pending-starts"}[safe release] must account for the producer and outstanding permission.

## Replacing an interrupted evaluation

Replacement requires capacity for concurrent attempts, a fresh attempt identity and a rule for accepting reports across assignments. Both attempts can use the same journal.

:::theorem "open-evaluation-quiescence" (parent := "evaluation-journal-semantics") (uses := "attempt-scoped-report-replay, worker-settlement-quiescence") (lean := "Hydra.Evaluation.Recovery.open_prefix_does_not_decide_quiescence")
A positive at position zero and no terminal can accompany either activity or confirmed quiescence. Settlement retains the hold in the first case and releases it in the second. The inbox cannot distinguish them.
:::

:::theorem "evaluation-replacement-grant" (parent := "scheduling") (uses := "live-grant-history, atomic-reservation-and-grant, grant-receipt-replay") (lean := "Hydra.Evaluation.Recovery.replacement_granted, Hydra.Evaluation.Recovery.stale_comparison_refused")
Assume the original receipt, matching pending dispatch and all holds. A fresh same-generation operation expecting that assignment with an admissible placement installs the next assignment, records its receipt and adds exactly the disjoint new allocations. Original replay recovers the old assignment without change. A fresh competitor expecting the old assignment fails.
:::

The original producer may still run. Adapters must justify {bpref "grant-reuse-and-replacement"}[continuous allocation ownership] and {bpref "settlement-covers-pending-starts"}[each release].

:::theorem "evaluation-attempt-freshness" (parent := "evaluation-journal-semantics") (uses := "journal-invocation-namespace") (lean := "Hydra.Evaluation.Recovery.attempt_injective")
In one journal, assume disjoint allocator ranges and one finite grant sequence per invocation with strictly increasing attempt numbers. Each allocated `(invocation, attempt number)` identifies a unique position.
:::

:::theorem "evaluation-replacement-omissions" (parent := "scheduling") (uses := "evaluation-replacement-grant, evaluation-attempt-freshness") (lean := "Hydra.Evaluation.Recovery.replacement_capacity, Hydra.Evaluation.Recovery.assignment_does_not_freshen_attempt")
With unit demands, one slot refuses replacement and preserves the grant. Two slots allow assignment one, retain both holds and replay assignment zero.

Three distinct assignments and allocations with descriptor attempt numbers `0, 1, 0` reuse the first journal key despite adjacent inequality.
:::

:::theorem "evaluation-replacement-reports" (parent := "evaluation-journal-semantics") (uses := "evaluation-replacement-grant, evaluation-attempt-freshness, attempt-scoped-report-replay, canonical-shard-report-citation") (lean := "Hydra.Evaluation.Recovery.other_attempts_preserve, Hydra.Evaluation.Recovery.superseded_reports")
Events appended for other attempts preserve the original replayed inbox.

Within one authority history, identify producers by generation and assignment. After replacement, admission against the current pending assignment rejects fresh predecessor reports. Exact retry of an accepted predecessor report recovers its citation. Neither changes authority state.
:::

:::theorem "evaluation-successor-selection" (parent := "evaluation-journal-semantics") (uses := "evaluation-replacement-reports, replacement-report-prefix-comparison") (lean := "Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection.Proposal, Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection.paired, Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection.extendsPrefix, Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection.citation, Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection.rekey, Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection.propose, Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection.proposed, Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection.attributed, Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection.continued, Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection.registered_iff")
For the first conditional assignment, keep two identities. The successor supplies the positive report, including its actual attempt, journal, source, operation, ordinal and raw line. The realization registry groups requests by the original invocation and generation, segmented job name and output. Changing the registration attempt to that parent leaves the ordinal and evidence intact. An exact retry must reproduce both.

Assume a consistent, previously accepted open prefix, faithful line decoding and offer rendering, and an authenticated rule, policy and replacement pair. Compare the successor prefix from zero against the entire retained range. Neither prefix may contain the selected name. The next page must contain one positive answer for that name and exactly one occurrence of the requested output. It must preserve any successor seal already seen. Only an open observation or successful completion permits a fresh proposal.

In `SuccessorSelection.lean` two producers for the same parent give the same registration origin and different evidence. Submitting under each producer’s own attempt could allocate two child keys. Reusing the predecessor citation could falsely identify a changed producer as an exact retry. Even adding whitespace to a raw line changes the evidence. A crossed source, a different profile binding, an earlier diagnostic at the selected name and a changed or failed seal each block the proposal.

This comparison is pure. The writer must still check the current assignment, preserve the accepted bytes across interruption and confirm the registered key. The {bpref "report-materialization-runtime"}[storage obligation] includes fencing writable copies after failover.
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

:::theorem "accepted-realization-substitution" (parent := "realization") (uses := "realization-acceptance-policy") (lean := "Hydra.Realization.Acceptance.answer_iff, Hydra.Realization.Acceptance.results_insert, Hydra.Realization.Acceptance.substitute")
An answer qualifies iff one admitted observation resolves the chain and supplies the entire selection. Adding such an observation adds exactly its answer by union. A qualifying import and fresh attempt with equal selected artifacts are interchangeable despite different provenance or unselected outputs.
:::

Provenance queries distinguish origins. Publication additionally requires destination usability.

:::theorem "same-address-insufficient" (parent := "realization") (uses := "accepted-realization-substitution") (lean := "Hydra.Realization.Acceptance.same_address_insufficient")
For address `out`, take a trusted stale observation, a fresh untrusted one and a trusted fresh one for another input. None qualifies. A trusted fresh observation for the requested input supplies the answer.
:::

Adapters must justify address resolution and the policy checks.

:::theorem "restrict-realization-witness" (parent := "realization") (uses := "realization-witness") (lean := "Hydra.Realization.restrict_admissibleResults, Hydra.Realization.mem_restrict_admissibleResults_iff")
Fix policy, evidence and chain. Restriction to fewer names preserves admissibility. A smaller answer extends iff one allowed witness for it defines every additional output.
:::

## Citing a discovered job

:::definition "cited-realization-results" (parent := "realization") (uses := "job-membership, evidence-demand") (lean := "Hydra.Realization.citedResults")
A cited demand pairs the reported job’s realization answers with the original input observation and job name.
:::

:::theorem "realization-citation-from-membership" (parent := "realization") (uses := "membership-history") (lean := "Hydra.Realization.Citation.fromHistory_eq_some_iff, Hydra.Realization.Citation.fromHistory_record_preserved")
At a given invocation and name, positive membership and selection policy justify a citation retaining the job and input attribution. Compatible records preserve it under fixed selection. Activation and dispatch authority can change.
:::

:::theorem "received-report-cited-demand" (parent := "realization") (uses := "cited-realization-results, discovery-observation") (lean := "Hydra.Evaluation.Journal.cited_results_of_received")
A received positive exposes exactly the job’s attributed realization answers under the supplied interpretation and evidence, even during open evaluation.
:::

:::theorem "cited-and-direct-realization" (parent := "realization") (uses := "cited-realization-results") (lean := "Hydra.Realization.image_citedResults_of_present, Hydra.Realization.citedResults_eq_empty_of_no_member")
For positive membership, forgetting the citation yields exactly the resolved direct answers at the same evidence. Without positive membership the cited answer set is empty. Adapters must establish common resolution, selection and policy.
:::

## Combining named outputs

:::theorem "independent-output-queries" (parent := "realization") (lean := "Hydra.Realization.independent_projections_exact_iff")
For admissible pairs `P`, equality `P = π₁ P × π₂ P` holds iff every recombination of two admissible pairs is admissible.
:::

:::theorem "mixed-output-counterexample" (parent := "realization") (lean := "Hydra.Realization.independent_projections_can_add_outcomes")
Two distinct diagonal pairs yield a mixed pair in the product of projections that neither witness supplies.
:::

:::theorem "compatible-output-observations" (parent := "realization") (uses := "independent-output-queries") (lean := "Hydra.Realization.Interpretation.exists_extension_iff_agree, Hydra.Realization.compatible_reports_without_joint_answer")
Partial output observations have a common extension exactly when they agree wherever both define an output for the same derivation. An extension can lie outside the admissible set. Two admitted total interpretations can each supply one reported name, while no admitted interpretation supplies their combination.
:::

## Following a generated derivation

:::definition "dynamic-output-lookup" (parent := "realization") (lean := "Hydra.Realization.Interpretation, Hydra.Realization.Interpretation.output, Hydra.Realization.Interpretation.resolveChain, Hydra.Realization.Interpretation.resolveOutput")
In one interpretation, a step looks up a named output in the current derivation’s bundle and interprets it as the next derivation.
Final lookup reads the terminal bundle. Joint lookup reads all requested names from that bundle.
:::

:::theorem "compose-output-lookups" (parent := "realization") (uses := "dynamic-output-lookup") (lean := "Hydra.Realization.Interpretation.resolveChain_append, Hydra.Realization.Interpretation.resolveOutput_append")
In one interpretation, `resolve d (xs ++ ys) = (resolve d xs).bind (fun e => resolve e ys)`. Final output lookup likewise continues from `e`.
This is Kleisli composition for `Option` by `List.foldlM_append` and `Option.bind_assoc`.
:::

:::theorem "output-lookup-stability" (parent := "realization") (uses := "dynamic-output-lookup") (lean := "Hydra.Realization.Interpretation.Extends, Hydra.Realization.Interpretation.extends_iff, Hydra.Realization.Interpretation.resolveChain_stable, Hydra.Realization.Interpretation.resolveOutput_stable")
Extending known bundle bindings preserves successful chain and output lookups when generated derivation objects retain their interpretation.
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
Fix exact object identities and complete references `R`. Write `C S` for the image of roots `S` under reflexive transitive reachability.
For one observation with accessible objects `A`, `usable S ↔ C S ⊆ A`.
:::

:::theorem "usable-root-adjunction" (parent := "reference-closures") (uses := "reference-closure") (lean := "Hydra.Availability.usableRoots, Hydra.Availability.usable_iff_subset_usableRoots")
`C S ⊆ A ↔ S ⊆ U A`, where `U A` is the largest usable root set.
This adjunction specializes Mathlib’s `SetRel.image_subset_iff` to reflexive transitive closure.
:::

:::theorem "reference-closure-union" (parent := "reference-closures") (uses := "reference-closure") (lean := "Hydra.Availability.referenceClosure_union, Hydra.Availability.usable_union")
`C (S ∪ T) = C S ∪ C T`. Joint usability is equivalent to both individual checks in one interpretation and store observation.
:::

:::theorem "reference-closure-certificate" (parent := "reference-closures") (uses := "reference-closure") (lean := "Hydra.Availability.usable_iff_exists_closed_subset, Hydra.Availability.finite_usable_iff_exists_finite_closed_subset")
Usability is equivalent to a certificate `S ⊆ K ⊆ A` with `K` closed under immediate references.
A finite certificate exists iff the roots are usable and `C S` is finite. Backend references must be complete.
:::

:::theorem "root-presence-insufficient" (parent := "reference-closures") (uses := "reference-closure") (lean := "Hydra.Availability.root_presence_is_insufficient")
One present root with one unavailable dependency refutes usability from root presence alone.
:::

:::definition "addressed-reference-closure" (parent := "reference-closures") (uses := "reference-closure") (lean := "Hydra.AddressedClosure.usable")
One view resolves addresses and identifies accepted artifacts. Exact roots must be accepted and every transitively required address must resolve to an accepted artifact in this view.
:::

:::theorem "addressed-closure-certificate" (parent := "reference-closures") (uses := "addressed-reference-closure, reference-closure-certificate") (lean := "Hydra.AddressedClosure.usable_iff_exists_closed_subset, Hydra.AddressedClosure.not_usable_of_unresolved_root_reference")
Usability is equivalent to an accepted set containing the roots and a resolution for every address declared by its members. One unresolved root reference suffices for failure.
:::

:::theorem "addressed-closure-view-agreement" (parent := "reference-closures") (uses := "addressed-closure-certificate") (lean := "Hydra.AddressedClosure.usable_of_eqOn, Hydra.AddressedClosure.separate_resolutions_are_insufficient")
If the roots are usable in an accepted region, a replacement view preserves usability by accepting that region and agreeing on its declarations and the addresses they mention. Mathlib’s `Set.EqOn` limits comparison to that region and the addresses declared there. A closed certificate covering the roots suffices as the region.
Each required address can resolve somewhere while every individual view misses a dependency. The law applies to one coherent replacement view at a time.
:::

:::theorem "unresolved-reference-counterexample" (parent := "reference-closures") (uses := "addressed-closure-certificate") (lean := "Hydra.AddressedClosure.resolved_root_is_insufficient")
An accepted root can resolve at its own address yet declare an unresolved dependency. Keeping only successful resolutions falsely certifies usability.
:::

## Publication and retention

:::group "availability"
Publication and retention
:::

:::definition "publication-observation" (parent := "availability") (uses := "dynamic-output-lookup, reference-closure") (lean := "Hydra.Publication.published, Hydra.Publication.retained")
Publication requires every selected name to resolve to a usable root under one realization and one destination observation. The caller’s validity and trust criteria determine which artifacts are acceptable together.
Retention fixes references and requires publication at every promised observation.
:::

:::theorem "publication-establishes-usability" (parent := "availability") (uses := "publication-observation, usable-root-adjunction") (lean := "Hydra.Publication.published_iff, Hydra.Publication.published_union")
Publication holds iff every selected lookup succeeds and the destination accepts the joint reference closure.
With fixed realization and view, the {ref "design-usable-outputs"}[union of two selections] is published exactly when each selection is published.
:::

:::theorem "generated-output-publication" (parent := "availability") (uses := "dynamic-output-lookup, publication-establishes-usability") (lean := "Hydra.Publication.resolved_publication_iff, Hydra.Publication.resolved_publication_empty_iff")
For a nonempty selection, resolving the chain and publishing its terminal outputs is equivalent to successful chain lookup for each selected name plus acceptance of their joint closure in one view. Fix one interpretation throughout.
An empty selection vacuously satisfies output obligations. Explicit chain resolution still requires a derivation.
:::

:::theorem "admissible-answer-publication" (parent := "availability") (uses := "realization-witness, publication-establishes-usability") (lean := "Hydra.Realization.admissibleResults_usable_iff")
Admissibility and destination usability of one answer hold iff one allowed interpretation supplies and publishes that answer, preserving chain and joint outputs.
:::

:::theorem "publication-without-retention" (parent := "availability") (uses := "publication-observation") (lean := "Hydra.Publication.publication_does_not_imply_retention")
With fixed realization and references, an output can disappear between observations. Publication at the first fails to guarantee retention across both.
:::

:::definition "resolved-store-observation" (parent := "availability") (uses := "publication-observation") (lean := "Hydra.StoreObservation, Hydra.StoreObservation.published, Hydra.StoreObservation.retained, Hydra.StoreObservation.retainsExactClosure")
A view pairs complete immediate references between exact identities, including unavailable targets, with the jointly accepted artifacts. Use the {bpref "addressed-closure-certificate"}[addressed criterion] when resolution is required. Multiple services may supply one coherent view.
Retention requires usability of the selection at each promised view. Exact retention also fixes the reachable identities across views.
:::

:::theorem "store-retention-versus-closure" (parent := "availability") (uses := "resolved-store-observation, publication-establishes-usability") (lean := "Hydra.StoreObservation.published_iff, Hydra.StoreObservation.published_fixed_iff, Hydra.StoreObservation.retained_fixed_iff, Hydra.StoreObservation.retained_of_exactClosure, Hydra.StoreObservation.retained_publication_does_not_imply_stable_closure")
Publication requires defined outputs and a usable joint closure. Fixed references recover the earlier predicates. For defined roots, exact retention implies publication throughout.
The converse fails. An immutable usable root can reference one stable address resolving to different exact artifacts over time.
:::

:::definition "artifact-publication" (parent := "availability") (uses := "resolved-store-observation, realization-witness, addressed-closure-certificate") (lean := "Hydra.JobPublication.directResults, Hydra.JobPublication.mem_directResults_iff")
One-time publication pairs one allowed realization of all selected names, including generated outputs, with usability of its complete addressed closure at the specified destination view.
:::

:::theorem "named-publication-payment" (parent := "availability") (uses := "shared-subscriber-commands, named-publication-read") (lean := "Hydra.Controller.NamedDelivery.Publication.Subscriber.bind_iff, Hydra.Controller.NamedDelivery.Publication.Subscriber.captured, Hydra.Controller.NamedDelivery.Publication.Subscriber.delivered_iff, Hydra.Controller.NamedDelivery.Publication.Subscriber.paid_binding, Hydra.Controller.NamedDelivery.Publication.Subscriber.payment_after_recovery")
The delivery agent recovers a receipt for one subscriber generation and occurrence. If the subscriber authority accepts the receipt through the named delivery verifier, the selected trigger, invocation, segmented job name, output, receiver, successful dispatch, attempt and exact artifact still agree with recovery. The verifier checks the registered launch and report evidence against the protected issue event. It also checks the first receiving reference under the expected source and directory.

Two synthetic issuances in `NamedDeliveryGrpc.lean` export identical orders and acknowledgment bytes for different triggers and jobs. One job has a literal dot in its name. The other has two segments. An incomplete confirmation cannot pay either subscriber. Each successful retry requires its own protected association. A saved receipt can justify historical payment after a later observation fails.
:::

:::theorem "named-publication-at-capture" (parent := "availability") (uses := "artifact-publication, named-publication-payment, retained-selection-transfer, named-delivery-worker-read") (lean := "Hydra.Controller.NamedDelivery.Publication.Subscriber.issued_dispatch, Hydra.Controller.NamedDelivery.Publication.Subscriber.recovered, Hydra.Controller.NamedDelivery.Publication.Subscriber.published")
Fix a historical job lookup and one admitted realization for all selected names. For each name require successful recovery at the exact output, the protected worker read at issuance and the actual receiving callback for that order. The worker read identifies the terminal dispatch and joined result at its assignment. Recovery binds the original issuance and first confirmation under the acknowledgment lock and observes the same root at the pinned receiving reference.

Assume the registry and trigger identify that invocation and job, the protected associations are authentic, and the receiver serves the authorized destination. If one worker view and one receiving view account for the respective tables together, the selected answer belongs to the cited one-time publication results. Each output retains its own issue event and winning handle. The observation point is the receiver’s verified capture. Separate captures need evidence that their tables describe one view.
:::

:::theorem "native-acknowledged-publication" (parent := "availability") (uses := "artifact-publication, native-publication-recheck, nix-store-protection") (lean := "Hydra.Controller.NativePublication.Issued, Hydra.Controller.NativePublication.Journal.replied, Hydra.Controller.NativePublication.Issued.reply, Hydra.Controller.NativePublication.Issued.capture, Hydra.Web.Jobsets.NativeAttribution.LinkEvidence, Hydra.Web.Jobsets.NativeAttribution.linked, Hydra.Web.Jobsets.NativeAttribution.Acknowledged, Hydra.Web.Jobsets.NativeAttribution.acknowledged, Hydra.Web.Jobsets.NativeAttribution.acknowledged_inserted, Hydra.Web.Jobsets.NativeAttribution.Acknowledged.at_capture, Hydra.Web.Jobsets.NativeAttribution.acknowledged_publication_iff")
Fix a completed native result and destination. A successful `publish` that read no link obtained a verified receiving capture and journal acceptance. Acceptance can include a concurrent commit. A replay checks the recorded reference against the dispatch and selected artifact. Its capture belongs to the original command.

A protected history can supply the earlier positive reply for that reference. If the reply was lost, identify the original insertion separately. Require the history to associate the retained row with the exact commit call for the same result and destination. The command prefix reaching that call establishes the missing-link read, verified capture and exact reference before the adapter returns. The publisher passes through the adapter’s result, including an I/O error. Neither an error nor a matching row identifies the writer. A competing insertion can leave a later comparison with nothing to write.

Interpret verification and the final recursive query together at each capture. At that observation the destination resolved the recorded closure and accepted every reachable artifact. For several direct outputs, match each result to the requested derivation and output name. Use one receiving view, either at capture or with {bpref "nix-store-protection"}[protected registrations and references] from each capture to that view. The answer belongs to {bpref "artifact-publication"}[one-time publication] iff one allowed realization supplies all the results and the common view accepts every artifact in each recorded closure. An empty selection still needs an allowed realization.

In `NativePublication.lean`, an aborted SQLite insertion leaves a prepared reference. Inserting that reference beside the genuine terminal result in a copied database permits replay while the original journal remains empty. On the original database, a trigger records the sole writer’s exact insertion. The client drops the reply after SQLite commits. A fresh process with the source offline replays the link with further insertions forbidden. Removing the receiving root and collecting both the output and its dependency preserves successful replay of the same reference. A live observation returns no result.
:::

:::theorem "native-singleton-publication" (parent := "availability") (uses := "native-acknowledged-publication") (lean := "Hydra.Web.Jobsets.NativeAttribution.InsertionHistory, Hydra.Web.Jobsets.NativeAttribution.advanceWorker_publication, Hydra.Web.Jobsets.NativeAttribution.publish_singleton_iff")
Fix a dynamic native pool with an evidence store and publication configured. A successful `advanceWorker` on either the planned or direct route can observe a status other than terminal success and return without a completed result. In `NativeWorkerAuthority.lean`, both routes finish a failed job after release of its hold. SQLite records no publication.

On terminal success the worker step reads a completed result for the selected call and gets a positive `publish` reply for that result. When the exact launch descriptor round trips, the receipt names the requested derivation and output. Supply the protected insertion history for replay and interpret the verified receiving capture. At that capture the singleton answer belongs to direct results iff an allowed realization supplies that artifact. A replay can refer to an earlier capture. Combining outputs still requires a common view.
:::

:::theorem "protected-publication-family" (parent := "availability") (uses := "artifact-publication, compatible-output-observations, nix-store-replay, nix-store-protection") (lean := "Hydra.JobPublication.usable_range_iff, Hydra.JobPublication.incompatible_singletons, Hydra.Store.PublicationRefinement.Joint.VerifiedRead.coherent, Hydra.Store.PublicationRefinement.Joint.ProtectedUntil, Hydra.Store.PublicationRefinement.Joint.ProtectedUntil.present, Hydra.Store.PublicationRefinement.Joint.protected_direct_iff")
Take one Nix receipt with a single root for each direct output of a requested derivation. Interpreting the final query and verification of a retained read establishes coherence of its observed table. Starting with each receipt’s reachable objects registered with their recorded references, follow a finite sequence of protected steps to one receiving view. The active roots and number of steps can differ for each receipt.

At that view the answer is a direct publication iff one allowed realization supplies every requested artifact and the receiver accepts the union of the captured reachable closures. A shared root or dependency counts once. Even with both leaves usable together, two names can yield incompatible answers. If the allowed bundles assign the same leaf to both names, either name can separately return its own leaf but the mixed pair cannot be published.

The deployment must identify the actual store and simultaneous observation represented by the common view. Equal views at different times can hide a gap in protection.
:::

:::theorem "native-shared-publication" (parent := "availability") (uses := "native-acknowledged-publication, nix-store-protection, protected-publication-family") (lean := "Hydra.Web.Jobsets.NativeAttribution.ProtectedUntil, Hydra.Web.Jobsets.NativeAttribution.ProtectedUntil.present, Hydra.Web.Jobsets.NativeAttribution.acknowledged_shared_cut_iff, Hydra.Web.Jobsets.NativeAttribution.Acknowledged.dropped, Hydra.Web.Jobsets.NativeAttribution.Acknowledged.temporary_loss")
Match each acknowledged native result to its requested derivation and output. The acknowledgment supplies the verified read of the exact retained singleton. Interpret its final query to establish the initial registrations and acceptance. The {bpref "protected-publication-family"}[family criterion] then applies to any common receiving view reached by {bpref "nix-store-protection"}[protected steps] from every capture.

The caller must establish when the observations occurred and which steps cover the actual transitions. Two historical reads alone cannot do so. Equal endpoint views admit an empty path, yet losing one required registration between them rules out a protected path through that intermediate view even if the receiver accepts every artifact there.
:::

:::theorem "publication-acknowledgment-refinement" (parent := "availability") (uses := "artifact-publication, named-publication-at-capture, native-acknowledged-publication, native-singleton-publication") (tags := "open-obligation")
*Open obligation.* Relate command success to one-time publication. Establish the selected work, destination, observation time and coherence across closure reads. Specify what a recovered receipt establishes after change.
:::

:::proof "publication-acknowledgment-refinement" (uses := "managed-group-journal-observation, protected-publication-family, native-shared-publication, scheduled-shared-publication, direct-sender-publication, scheduled-publication-rows, scheduled-publication-capture, named-sender-publication, reserved-display-capture, nix-publication-recovery, named-receiver-observe, native-publication-acknowledgment, native-publication-recheck, retained-selection-transfer, retained-family-capture, scheduled-retained-family, named-family-command, named-family-recovered-publication")
The Nix recovery check compares a later observation with the original selection. A paired Observe identifies work retained at the receiver’s capture. The {bpref "named-publication-at-capture"}[named recovery law] needs the original successful worker read, an independently provisioned subscriber mapping and a protected pair of files. The deployment must prevent substitution of a different issuance beside identical public acknowledgment bytes and justify coherence across calls.

The {bpref "scheduled-publication-capture"}[indexed gateway] and {bpref "named-sender-publication"}[sender restart] can independently recover one output at the same protected reference. With the original worker read, paired receiver executions and a faithful interpretation of each capture, each check establishes one-time publication at its own receiving observation exactly when an allowed realization supplies the artifact. The indexed read also binds the winning assignment and the full issued table. Identifying the live authorities and the time of each capture remains external. The gateway’s “Current retention verified for this read” describes the {bpref "scheduled-publication-rows"}[individual output check]. Two checks can succeed on the same page even when the receiver never holds both roots together. A joint publication claim needs a common receiving view, and use after the read needs retention through that use or a check at the point of use.

The {bpref "managed-group-journal-observation"}[grouped PostgreSQL reader] recovers the registered work, exact order and first receiving reference from a positive read. A paired Observe ties the issued worker table to that receiving capture. The deployment still needs a continuous protected history and an authenticated exchange for this invocation. A historical confirmation alone cannot supply that capture.

The {bpref "direct-sender-publication"}[direct sender] needs the original approved export and its protected confirmation history. Match the sender’s order to that export. Distinct registrations can produce identical orders and acknowledgments.

The {bpref "native-shared-publication"}[native results] and {bpref "scheduled-shared-publication"}[scheduled named rows] use the {bpref "protected-publication-family"}[family criterion]. Locate each query in the history of one physical receiver and cover every intervening change through one common observation. The named destination labels vary with the source references. A logical receiver name alone cannot identify that history. Require one allowed realization for the full selection.

The {bpref "retained-family-capture"}[local family operation] verifies the full selection together and pins its roots independently. The {bpref "scheduled-retained-family"}[local scheduled adapter] checks approved orders against both histories before this capture. The {bpref "named-family-command"}[worker command] takes those rows from a locked receiver policy. For a recovered independent hold, the {bpref "named-family-recovered-publication"}[SQLite issuance result] derives the ordered answer from the checked rows under per-dispatch admission and the stated extension condition. Authenticate the requested selection and producer evidence, interpret the receiving observation and show that the deployed reader used it.

A {bpref "retained-selection-transfer"}[checked joint registry read] identifies the recursive queries and verification input for the selected roots. Transfer requires a coherent origin and the final registrations and verified objects to describe one accepted receiving view. For the {bpref "reserved-display-capture"}[reserved gateway], match the requested names to the returned builds of one derivation. One allowed realization must supply all the artifacts resolved from those paths at the joint capture.

The {bpref "native-publication-recheck"}[native recheck] recovers the same closure at two observations when the journal preserves the accepted link and the registry preserves its binding. For {bpref "native-acknowledged-publication"}[acknowledged direct outputs], establish the protected insertion history behind each recorded link, the actual work and receiver identities, the order of the observations and any protection needed to combine them. A receiver can release the root between capture and reply, so availability at a later use needs its own evidence.
:::

## Retention through use

A {ref "receipt-handoff"}[registry acknowledgment] identifies one subject and reference. The {ref "artifact-store-interface"}[store contract] concerns usability through collection and failover. The {ref "managed-publication-checks"}[managed checks] exercise specific routes.

:::definition "publication-retention-contract" (parent := "retention-and-reclamation") (uses := "artifact-publication, store-retention-versus-closure, publication-without-retention") (lean := "Hydra.RetentionRelease.Promise, Hydra.RetentionRelease.Promise.allows, Hydra.RetentionRelease.Promise.kept")
For each use and owed observation, some permitted route must supply the whole usable selection and any prescribed exact closure. Routes may change or combine coherent services. Empty observation sets impose no obligations. The caller must cover actual use through its end. Replacement and reply loss alone never end a promise.
:::

:::theorem "retained-routes" (parent := "retention-and-reclamation") (uses := "publication-retention-contract, store-retention-release") (lean := "Hydra.RetentionRelease.kept_iff_retained, Hydra.RetentionRelease.kept_iff_exact, Hydra.RetentionRelease.selections, Hydra.RetentionRelease.remaining, Hydra.RetentionRelease.kept_after_iff, Hydra.RetentionRelease.separate_routes")
A fixed destination recovers retention or exact retention. Under availability loss alone, promises survive iff each use has a permitted assignment meeting its closure policy and each route’s assigned outputs were jointly usable before removal and the removal misses their joint closure. Count shared losses at every affected route. Extra protection grants no permission. Two routes can each serve one output yet neither serve both.
:::

:::theorem "fenced-retention" (parent := "retention-and-reclamation") (uses := "retained-routes") (lean := "Hydra.RetentionRelease.kept_after_retirement")
Assign each use a permitted route and backing reference. At retirement require no remaining use of that reference and complete accounting for any reliance during affected observations, including possible guarded commits and independent holds. Promises survive if all other backings and the retiring one outside those observations have joint usability before collection and lose no required dependency or root. Other backings may gain users.
:::

:::theorem "completion-without-publication" (parent := "availability") (uses := "resolved-store-observation") (lean := "Hydra.Completion.Evidenced.completion_survives_unusable_destinations, Hydra.AddressedClosure.usable_iff_resolved_usable_and_total")
Completion can cite an earlier publication despite collection or destination change. Let the reference relation contain exactly the successful resolutions of declared addresses. Addressed usability then holds iff resolved usability holds and every reachable declaration resolves. Fresh publication requires evidence at its own destination and observation.
:::

:::group "retention-and-reclamation"
Retention and reclamation
:::

:::theorem "store-retention-release" (parent := "retention-and-reclamation") (uses := "resolved-store-observation, shared-work-reasons") (lean := "Hydra.RetentionRelease.protects_image, Hydra.RetentionRelease.loses_protection_iff, Hydra.RetentionRelease.usable_after_collection_iff, Hydra.RetentionRelease.disjoint_at_effect_of_subset, Hydra.RetentionRelease.stale_collection_can_break_dependency")
Each live reason protects its destination roots and transitive dependencies. Last protection ends when every reaching reason withdraws. With fixed references, roots remain usable after removal iff initially usable and their joint closure avoids the removal.
A prior disjointness check suffices if live reasons only shrink before the effect and bindings stay fixed. A new hold on another root can restore protection through a dependency invisible in the root set.
:::

:::theorem "retention-release-authority-refinement" (parent := "retention-and-reclamation") (uses := "store-retention-release, completion-without-publication, fenced-retention, managed-use-drain, managed-release-retry, sqlite-retention-reopen, sqlite-retention-release-plan") (tags := "open-obligation")
*Open obligation.* Relate retirement, admission and physical release at collection time. Establish who may end each promise and how use ends. Readiness requires drained holds and exclusion of new ones. Cover all histories naming the same reference, pending guarded commits, live promises and independent holders. Justify stable bindings and registered protection at every affected route. Check the whole affected closure at the effect or fence conflicting new reasons.

For {bpref "sqlite-retention-reopen"}[SQLite recovery], the reopened commands share the executor checked against the saved identity. The {bpref "sqlite-retention-release-plan"}[release plan] reopens every listed history in order before retirement. Preserve the plan and physical release capability across retries. Establish that the roster covers every authority and that each identity still names one writable history through release. A writable copy can preserve the identity.
:::

:::proof "retention-release-authority-refinement" (uses := "managed-release-roster, managed-release-peer-guard, managed-nix-use, retention-lock-calls, retained-closure-loss, named-output-handover-calls, native-retained-publication, named-delivery-push, named-delivery-source-handoff, retention-release-replay, managed-warm-input-retention")
The {bpref "named-output-handover-calls"}[worker handover] concerns a provisional root. The {bpref "native-retained-publication"}[native gateway] has no operation to release the retained publication. Reclamation requires separate authority.

For {bpref "managed-warm-input-retention"}[advertised worker inputs], match the protected attachment to the exact execution occurrence. A busy registry can leave the input root in place after the worker confirms quiescence. To retry cleanup, preserve the original binding and prove that no further use can start. Returning capacity alone cannot justify removing the root.

The {bpref "managed-nix-use"}[managed consumer] checks a durable hold and the exact physical binding before running a synchronous action. Show that every use follows an appropriate guard, that all releasers cooperate and that no use outlives its protection. A durable hold alone can survive the loss of its root in an omitted history.

The {bpref "managed-release-roster"}[coordinated call] checks retirement in each listed history. Establish that every history able to admit a use or commit the reference participates in that fence, including across recovery. An omitted history can still commit after collection.

The {bpref "managed-release-peer-guard"}[surviving pin] supplies a fresh registration report for one guarded output after another namespace releases its pin. Establish that this registration protects the closure through collection.

To apply the {bpref "retained-closure-loss"}[closure criterion], identify every active binding at collection time and supply one coherent observation for them all.

The {bpref "named-delivery-push"}[cache publisher] uses the worker’s key lock through synchronous process completion, including a nonzero exit. A competing release can succeed after the lock drops even when the sender has no confirmation. Establish who protects the source through retries and who may end that protection.

The {bpref "named-delivery-source-handoff"}[handoff after sender restart] rechecks the saved receiving reference and guards its registered root while releasing the issued worker handle. The worker binding must match the provisioned store selector. The caller still needs permission to end that hold and evidence that the selector continues to name the same physical store.

The {bpref "retention-release-replay"}[release retry] can finish retiring names after an interruption. A marker observed by a later resume prevents reinstalling the roots through that call. Neither observation establishes when other holders stopped using the closure.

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

* Success requires admissible positive evidence. Input observation and execution start have separate freshness tests.
* Failure requires evidence the policy accepts as definitive. This can include a refusal before execution.
* An unconfirmed worker observation supplies no proposal.
:::

:::theorem "request-freshness-distinction" (parent := "requests-and-reports") (uses := "request-resolution") (lean := "Hydra.RequestResolution.Request.fresh_input_does_not_imply_fresh_execution")
With start at 1, input observation and cutoff at 2 and an accepted output, input freshness permits reuse. Execution freshness rejects it.
:::

:::theorem "request-evidence-guard" (parent := "requests-and-reports") (uses := "request-resolution, evidenced-terminal-history") (lean := "Hydra.RequestResolution.Request.propose_eq_some_iff, Hydra.RequestResolution.Request.resolve_unconfirmed, Hydra.RequestResolution.Request.resolve_wrong_generation, Hydra.RequestResolution.Request.resolve_committed, Hydra.RequestResolution.Request.misclassified_cut_changes_pending")
If the policy admits a worker’s proposal and the authority commits it under the reported claimant and assignment, the terminal read returns that decision, including any success reference. A report for the wrong generation or an unconfirmed observation leaves history unchanged. Misclassifying a cut as definitive failure can turn a pending request into a terminal failure.
:::

:::theorem "request-policy-substitution" (parent := "requests-and-reports") (uses := "request-evidence-guard, authorized-demand-withdrawal") (lean := "Hydra.RequestResolution.Request.noExtra_iff, Hydra.RequestResolution.Request.Restricts.trans, Hydra.RequestResolution.Request.resolve_eq_of_mutual, Hydra.RequestResolution.Request.same_grant_changes_decision, Hydra.RequestResolution.Request.abstention_changes_history")
For every attempt and observation, start both policies from the same authority state. A replacement can abstain or agree exactly on a resolution and can withdraw only reasons the original policy permits. This requires the same generation and authorized principal. Every accepted success must meet the original input and execution bounds and output policy. A matching-generation failure classified as terminal must also be definitive under the original policy.

Mutual agreement preserves the full resolution transition for the same attempt and observations. A one-sided replacement can defer an original terminal failure and later accept a success, giving a different history. Deployment must bind the original policy, classify evidence and authenticate the relevant authority.
:::

:::theorem "joined-attempt-resolution" (parent := "requests-and-reports") (uses := "request-evidence-guard, held-release-effect, assignment-grant-recovery") (lean := "Hydra.RequestResolution.Request.settleJoined, Hydra.RequestResolution.Request.settleJoined_authority, Hydra.RequestResolution.Request.settleJoined_steps, Hydra.RequestResolution.Request.settleJoined_retires, Hydra.RequestResolution.Request.settleJoined_without_quiescence, Hydra.RequestResolution.Request.settleJoined_abstains, Hydra.RequestResolution.Request.settleJoined_commits, Hydra.RequestResolution.Request.settleJoined_grants_successor")
Use matching execution and completion histories. A held attempt with confirmed quiescence settles under its own key and assignment. A provider establishes that phase by confirming whole-attempt termination or retiring an unused permission. From the same starting history, alternative request policies affect only the decision side of this step. The same release occurs on abstention or a report for a different key or assignment. A matching proposal needs admission under the request policy and a successful claimant and assignment check to commit.

Abstention preserves the completion history. If the retiring assignment remains the pending winner, a fresh operation comparing its stamp can acquire the successor when placement is admissible. Its receipt and the execution history agree on the new stamp. The old attempt stays retired. The deployment supplies the mapping from each grant to the intended worker and work, and a durable way to revisit pending requests after their old holds disappear.
:::

:::theorem "exit-diagnostic-policy" (parent := "requests-and-reports") (uses := "joined-attempt-resolution") (lean := "Hydra.RequestResolution.Request.same_exit_changes_outcome")
For the same nonzero exit, a one-shot policy with matching provenance commits failure. A retrying policy leaves the generation pending. Both retire the same quiescent attempt. If provenance is missing, the one-shot policy also abstains. For either policy, a diagnostic observed during active work supplies no quiescence evidence and the hold remains.
:::

:::theorem "named-request-policy" (parent := "requests-and-reports") (uses := "request-evidence-guard, named-recovered-proposal, named-output-start-boundary, build-ingress-confirmation, nix-realization-observations") (lean := "Hydra.Controller.NamedRealizationConsumer.Replay.Selected, Hydra.Controller.NamedRealizationConsumer.Replay.Fits, Hydra.Controller.NamedRealizationConsumer.Replay.matches_iff, Hydra.Controller.NamedRealizationConsumer.Replay.reuse, Hydra.Controller.NamedRealizationConsumer.Replay.report, Hydra.Controller.NamedRealizationConsumer.Replay.Linked, Hydra.Controller.NamedRealizationConsumer.Replay.Linked.proposes, Hydra.Controller.NamedRealizationConsumer.Replay.Responds, Hydra.Controller.NamedRealizationConsumer.Replay.advance_iff, Hydra.Controller.NamedRealizationConsumer.Replay.completion_iff_approved, Hydra.Controller.NamedRealizationConsumer.Replay.inconclusive, Hydra.Controller.NamedRealizationConsumer.Replay.path_unconstrained, Hydra.Controller.NamedRealizationConsumer.Replay.label_not_determined, Hydra.Controller.NamedRealizationConsumer.Replay.native_proposal")
When does the named worker comparison implement the caller’s acceptance rule? Consider a local BuildIngress request that permits reuse without time cutoffs. Pair the accepted generation and attempt with the exact grant, including its claimant and assignment. Require the work decoded from that grant to preserve the logical store directory, derivation, output name and optional path. Keep independent approval of this caller identity, full build and grant under the original policy.

For an advance returning a final worker snapshot, the native client follows the checked bind, optional start and observation sequence. Its completion leg agrees exactly with this reuse policy. It sends the successful evidence for a matching derivation, output name and any specified path. A local error or missing local reply supplies no proposal and leaves the modeled completion history unchanged. A returned completion reply can still be an abstention.

When the client receives a reply to its completion command, the observed evidence qualifies exactly when the retained association is approved. Given a matching singleton projection from a checked native build report, the proposed path belongs to that report under the requested name. The selected result keeps the report’s store client, directory and derivation entry. A missing path restriction permits different reported paths. It cannot supply a missing output. The deployment must attribute the actual report and declaration to the intended worker and store. Equal evidence alone cannot establish that origin.
:::

:::proof "named-request-policy"
Invert the client’s observed advance. Its final policy check compares only the three output fields. Pair that comparison with the original request and matching attempt. Invert the native evidence projection to recover the single reported binding. For two requests with different policy labels, a rule allowing one label can give opposite answers for the same work and output evidence. A classifier of those worker fields alone cannot implement both.

In `NamedRealizationScope.lean`, submit two tokens with distinct approved labels to the SQLite ingress. Remove both approvals on reopen. The original submissions replay, changing a label conflicts and a fresh token is refused. The named queue assigns two keys with identical dispatches. Both receive the same scripted active results. The worker route abstains on every completion request. Repeated sweeps keep both assignments pending and charged. A diagnostic, absent local result or crossed derivation or output name causes no completion command. Two paths from synthetic native reports both pass with an omitted expected path. Only one passes with the expected path set. Separate checks reject an undeclared output and a selection missing from the report.
:::

:::theorem "managed-joined-exit-policy" (parent := "requests-and-reports") (uses := "nix-joined-failure-record, request-evidence-guard, exit-diagnostic-policy") (lean := "Hydra.Agent.ExecutionAuthority.Worker.JoinedExit, Hydra.Agent.ExecutionAuthority.Worker.joinedPolicy, Hydra.Agent.ExecutionAuthority.Worker.FailureReceipt.policy_iff, Hydra.Agent.ExecutionAuthority.Worker.joined_transition_iff, Hydra.Agent.ExecutionAuthority.Worker.retry_abstains, Hydra.Agent.ExecutionAuthority.Worker.negative_page")
When does an ordinary managed SQLite worker’s `terminalJoinedFailure` decision agree with the accepted request? Start with a committed or replayed failure receipt from the {bpref "nix-joined-failure-record"}[configured Nix callback]. The request policy proposes failure exactly when the generation, claimant, assignment, full dispatch, execution identity and resolved selection match, the caller approved this grant and occurrence, the retained exit is authentic and the caller counts that code as definitive. In that case the modeled transition is precisely the guarded failure transition for the worker’s handle. Otherwise the modeled request abstains.

The runtime option applies to every matching joined nonzero exit, including infrastructure errors. It does not consult a per-request classifier. A caller allowing retry can therefore disagree even on an authentic record. Deployment must preserve the original approval, the ledger and directory histories and the link from the manager to the actual command. A failure receipt can precede independent confirmation of whole-attempt quiescence and release.
:::

:::proof "managed-joined-exit-policy"
Trace the permission, record and resolution calls. A negative callback on a one-row page for the current claimed dispatch returns `busy` at the callback’s return, before resolution or retirement.

In `lean-tests/gateways/NamedFailure.lean`, the fixture supplies retained records. Changing only the expected path or origin store preserves the same pending, charged assignment across two cold inspections. The default worker retires a matching joined failure without a terminal decision. With the terminal option, a cut after commit leaves failure visible while the charge is still held.
:::

:::theorem "evaluation-retry-attribution-cut" (parent := "requests-and-reports") (uses := "joined-evaluation-retry-command, joined-attempt-resolution") (lean := "Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.refused_at_predecessor, Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.predecessor_read_failed")
The explicit evaluator retry first recovers the original grant, checks that the exact successor has no receipt and reads the pending predecessor assignment. An open or rejected journal observation ends the call there. A read error propagates with the state at that observation. A joined failure rejected by the retained instruction also ends at the read. These paths call neither the quiescence check nor the comparison that transfers the charge.

`JoinedEvaluationRetry.lean` keeps the same instruction while separate scheduler processes encounter an unavailable protected reader, then an open attempt, then a joined failure. The first two cuts preserve the original dispatch, stamp and charge without a successor receipt. A late exit with a different code and the same diagnostic also preserves them. In the matching case the late seal permits transfer to the next assignment with the request still pending. A late proposal against the predecessor is stale. Restart recovers the exact successor receipt. The fixture supplies the join record. The trusted operator retains the original instruction, and the deployment must authenticate the journal and establish physical quiescence. Receipt replay reports a past grant independently of the supplied exit fields.
:::

:::theorem "one-shot-evaluation-policy" (parent := "requests-and-reports") (uses := "postgres-held-evaluation, joined-attempt-resolution, exit-diagnostic-policy") (lean := "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.one_shot_command_failure, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.CommandFailure, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.CommandFailure.report, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.one_shot_proposal_iff, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.one_shot_retires, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.retry_disagrees")
Follow an ordinary PostgreSQL visit through route selection, retained enrollment and exact grant recovery. An attributed command failure reaches the quiescence callback. A negative result ends the visit at that observation. A positive result proposes failure under the original key, claimant and assignment, then asks to release that hold. The provider can answer stale or deny release. This path needs no earlier Start reply.

The model presents the whole attributed seal to the accepted policy. The default proposal agrees exactly when the generation and definitive evidence rule match. Given matching histories and independently confirmed quiescence of the charged occurrence, the modeled settlement retires that occurrence and projects to the same guarded decision transition. If the guard can commit and the accepted policy allows retry instead, default failure closes the generation while the retrying settlement leaves its decision history unchanged.

The legacy visit uses the one-shot rule on enrollments without an explicit classifier. The {bpref "retained-evaluator-failure-policy"}[receipt-bound adapter] supplies a rule explicitly accepted at registration.
:::

:::theorem "retained-evaluator-failure-policy" (parent := "requests-and-reports") (uses := "one-shot-evaluation-policy, postgres-registration-source-identity") (lean := "Hydra.Controller.RemoteEvaluationWork.FailureAt, Hydra.Controller.RemoteEvaluationWork.FailurePolicy, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.retained_command_failure, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.enrollment_checked, Hydra.Controller.NamedEvaluationConsumer.Postgres.policy_selected, Hydra.Controller.NamedEvaluationConsumer.Postgres.policy_refused")
The original registration writer selects the rule for a fresh trigger. The evaluator consumer recovers one expectation for the exact held grant and compares its original submission and binding bytes with the protected source. It interprets the policy only from that binding. The legacy visitor requires the field to be absent. The explicit visitor requires a valid field and declines to contact the evaluator if the policy read fails. A replaced consumer needs the original registration and ledger histories.

The classifier receives an attributed command failure indexed by the original call and assignment, after positive quiescence. A definitive answer enters the guarded failure and release calls. Abstention returns a distinct withheld decision and retains the charge. Releasing an abstaining occurrence requires a durable way to revisit the request. The adapter leaves the ordinary success and separate prelaunch paths under their existing rules.

The PostgreSQL adapter accepts the `evaluationFailurePolicy` registration field with `oneShot` or `abstain`. The shipped gateway and reconciler use legacy registrations. Fence older consumers that can ignore the field before accepting marked registrations. Supply authentic joins and protected history continuity through each separate comparison. `NamedAdmission.lean` reads supplied joins through the protected evaluator, compares opposite policies for the same exit and verifies refusal when a policy is absent, malformed or changed from the retained expectation. Trigger replay preserves the original rule even when the candidate now supplies another rule.
:::

:::theorem "request-policy-refinement" (parent := "requests-and-reports") (uses := "managed-joined-exit-policy, named-request-policy, request-evidence-guard, request-policy-substitution, shared-direct-policy, reserved-publication-policy, reserved-publication-recovery-result, realization-decision-status, direct-scalar-request-resolution, joined-attempt-resolution, exit-diagnostic-policy, evaluation-retry-attribution-cut, one-shot-evaluation-policy, retained-evaluator-failure-policy, postgres-evaluation-turnover, evaluation-retry-receipt-recovery, postgres-evaluation-turnover-successor") (tags := "open-obligation")
*Open obligation.* Validate each adapter against the accepted request and policy. Require provenance and result evidence for success. Treat Nix errors, limits and cuts as failures only with definitive policy evidence. Preserve recovery while the outcome is unknown. The {bpref "shared-direct-policy"}[direct shared gateway] pins support across replacement and checks fresh observations. Its registry must still associate the generation with the accepted selection, report and policy throughout execution. Establish the corresponding policy links for evaluator, scheduled and other realization paths, including recovery of unknown outcomes.

For {bpref "reserved-publication-policy"}[reserved publication], replacement preserves the declared platform set and the gateway rechecks the parent and selection. An inconclusive observation leaves the claim eligible for {bpref "reserved-publication-recovery-result"}[another inspection]. Establish that the original request authorized that set, that its requirement read was authentic and that every writer preserved the same authority through commitment and replay.

The {bpref "direct-scalar-request-resolution"}[scalar direct path] preserves a retained pending assignment when its observation is inconclusive. It still needs protected result evidence and a way to recover that original attempt under its accepted policy.

The {bpref "joined-attempt-resolution"}[retirement rule] allows a quiescent evaluator attempt to settle while a retryable result leaves the request pending. Applying it needs a retained classifier for the accepted request and a recovery trigger that survives release of the old hold. For {bpref "postgres-evaluation-turnover"}[PostgreSQL evaluator retries], establish that the {bpref "evaluation-retry-receipt-recovery"}[recovered report] came from the authorized execution and the protected transfer. Establish successor enrollment and Start separately. For the {bpref "postgres-evaluation-turnover-successor"}[successor visitor], show that the execution boundary fences a delayed Start if permission ends after the last dispatch check.
:::

:::proof "request-policy-refinement" (uses := "postgres-evaluation-successor-retirement")
The {bpref "postgres-evaluation-successor-retirement"}[explicit cancellation adapter] checks independent authorization and retirement of the exact successor before requesting cancellation. It asks to release that assignment only after a committed or replayed cancellation. Applying this result requires a durable prelaunch fence with its exact zero-report readback or, if Begin won, a joined terminal with independent confirmation of whole-attempt quiescence. Establish the corresponding guards for other writers separately.
:::

## Decisions under replacement

:::definition "sequential-completion-history" (parent := "requests-and-reports") (lean := "Hydra.Completion.Key, Hydra.Completion.Outcome, Hydra.Completion.Observation, Hydra.Completion.History, Hydra.Completion.History.read, Hydra.Completion.History.reserve, Hydra.Completion.History.resolve")
A history maps each generation to `unknown`, `pending` or `terminal d`. Read returns that value. Reserve moves unknown to pending. Resolve takes a proposed success, failure or cancellation. The caller interprets {bpref "request-resolution"}[worker reports] and cancellation requests before proposing a decision.
:::

:::theorem "completion-preserves-decisions" (parent := "requests-and-reports") (uses := "sequential-completion-history") (lean := "Hydra.Completion.History.resolve_commits, Hydra.Completion.History.resolve_unknown, Hydra.Completion.History.resolve_replay, Hydra.Completion.History.resolve_conflict, Hydra.Completion.History.read_reserve_of_ne, Hydra.Completion.History.read_resolve_of_ne, Hydra.Completion.History.decisions_subset_reserve, Hydra.Completion.History.decisions_subset_resolve")
For proposal `d` on a generation,

* `pending` commits `d` and makes it visible,
* `unknown` returns unknown,
* `terminal d` returns already committed,
* `terminal e` with `e ≠ d` returns conflict.

Resolve changes history only when it commits.
Reserve and resolve preserve all recorded decisions and all other generations’ reads.
:::

:::definition "guarded-completion-history" (parent := "requests-and-reports") (uses := "sequential-completion-history") (lean := "Hydra.Completion.Authorized.State, Hydra.Completion.Authorized.State.history, Hydra.Completion.Authorized.State.reserve, Hydra.Completion.Authorized.State.assign, Hydra.Completion.Authorized.State.resolve")
A pending generation starts unassigned. Grant installs fresh authority for that generation iff the expected assignment matches. The worker supplies its assignment with the decision. A commit records both.
:::

:::theorem "guarded-completion-preserves-decisions" (parent := "requests-and-reports") (uses := "guarded-completion-history, completion-preserves-decisions") (lean := "Hydra.Completion.Authorized.State.history_empty, Hydra.Completion.Authorized.State.history_reserve, Hydra.Completion.Authorized.State.history_assign, Hydra.Completion.Authorized.State.resolve_history, Hydra.Completion.Authorized.State.resolve_commits_iff, Hydra.Completion.Authorized.State.resolve_stale, Hydra.Completion.Authorized.State.resolve_recorded, Hydra.Completion.Authorized.State.decisions_subset_steps")
Forgetting assignments commutes with initialization, reservation and nonstale resolution, including the receipt. Grant and replacement preserve the projection. A stale proposal changes nothing.
First commitment requires the current assignment. Under the recorded assignment, the same decision replays and a different decision conflicts.
Every finite history of these operations preserves prior decisions.
:::

:::theorem "stale-attempt-after-replacement" (parent := "requests-and-reports") (uses := "guarded-completion-preserves-decisions") (lean := "Hydra.Completion.Authorized.State.stale_after_replacement, Hydra.Completion.Authorized.State.stale_through_steps, Hydra.Completion.Authorized.State.unguarded_history_after_takeover")
Replacement permanently invalidates the old assignment, even if its successor commits the same decision.
Erasing authority before validation admits the old proposal while the generation remains pending.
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

:::theorem "grant-receipt-replay" (parent := "requests-and-reports") (uses := "grant-receipt, stale-attempt-after-replacement") (lean := "Hydra.Completion.GrantRecovery.State.fresh_grant_refines, Hydra.Completion.GrantRecovery.State.replay, Hydra.Completion.GrantRecovery.State.conflict, Hydra.Completion.GrantRecovery.State.claimant_mismatch, Hydra.Completion.GrantRecovery.State.records_survive_steps, Hydra.Completion.GrantRecovery.State.authority_steps, Hydra.Completion.GrantRecovery.State.replay_superseded")
A fresh operation agrees with guarded assignment. Every finite grant history projects to a guarded history and preserves recorded comparisons. At a recorded key, exact replay returns the original receipt without change. Changed terms conflict for the original claimant. A different claimant gets a mismatch.
After replacement, the original grant still replays but its claimant’s old terminal proposal is stale. A new comparison needs a fresh key.
:::

:::theorem "read-only-grant-receipt" (parent := "requests-and-reports") (uses := "grant-receipt-replay") (lean := "Hydra.Completion.GrantRecovery.State.lookupGrantReceipt, Hydra.Completion.GrantRecovery.State.lookupGrantReceipt_agrees_with_replay, Hydra.Completion.GrantRecovery.State.lookupGrantReceipt_survives_steps, Hydra.Completion.GrantRecovery.State.lookupGrantReceipt_new_grant")
Lookup performs no comparison. A present receipt agrees with replay and persists. Absence permits a later grant. Withdrawal needs a separate guard to prevent that grant.
:::

## Recovering decisions and current assignments

:::theorem "completion-promotion-observations" (parent := "requests-and-reports") (uses := "completion-preserves-decisions, read-only-grant-receipt") (lean := "Hydra.Completion.Journal.Failover.acknowledged_observations_survive, Hydra.Completion.Journal.Failover.acknowledged_grant_survives")
Let `C ⪯ P ⪯ M ⪯ S` be journal prefixes in one history. The covered prefix `C` includes acknowledged commands and decisions exposed by authoritative reads, possibly also commands with lost replies. Protection `P`, promotion `M` and serving snapshot `S` preserve that order.

Reconstructed replies at `S` extend those at `C`. Terminal decisions persist. Lookup and exact replay recover each acknowledged grant receipt without change. Deployment must establish protection, authority succession, fencing and read routing.
:::

:::theorem "completion-promotion-gap" (parent := "requests-and-reports") (uses := "completion-promotion-observations") (lean := "Hydra.Completion.Journal.Failover.acknowledgement_beyond_protection_can_be_lost, Hydra.Completion.Journal.Failover.stale_read_can_hide_acknowledgement, Hydra.Completion.Journal.Failover.protected_prefix_permits_conflicting_writers")
* Lost suffix. Protect a reservation but omit its acknowledged grant. A competitor can win after promotion. Lookup misses the receipt and retry records a refusal.
* Stale routing. An earlier snapshot can hide even a promoted receipt.
* Fork. Two writers extending the same protected grant can commit different decisions.
:::

:::theorem "evidenced-terminal-history" (parent := "requests-and-reports") (uses := "guarded-completion-preserves-decisions, grant-receipt") (lean := "Hydra.Completion.Evidenced.Decision, Hydra.Completion.Evidenced.Observation, Hydra.Completion.Evidenced.State, Hydra.Completion.Evidenced.State.read, Hydra.Completion.Evidenced.State.resolve, Hydra.Completion.Evidenced.State.read_status, Hydra.Completion.Evidenced.State.resolve_forget, Hydra.Completion.Evidenced.State.resolve_committed, Hydra.Completion.Evidenced.State.resolve_replay, Hydra.Completion.Evidenced.State.resolve_conflicting_evidence, Hydra.Completion.Evidenced.State.status_erasure_receipt_counterexample")
Success records an evidence reference. Reads return the committed decision. Erasure commutes with reads and with the state change of guarded resolution.
Receipts distinguish more than status. For an authorized status replay, exact evidence replays unchanged. A different success reference conflicts and preserves the original, just as a changed status would.
The caller validates evidence. Recovery must preserve access to the historical record as promised. Availability now, retention and authority to republish need independent evidence.
:::

:::theorem "current-dispatch-recovery" (parent := "requests-and-reports") (uses := "grant-receipt, dispatch-obligation") (lean := "Hydra.Completion.GrantRecovery.State.pendingDispatch, Hydra.Completion.GrantRecovery.State.fresh_grant_dispatch, Hydra.Completion.GrantRecovery.State.pending_dispatch_of_steps, Hydra.Completion.GrantRecovery.State.pending_dispatch_candidate_iff")
A successful fresh grant exposes its dispatch immediately. After any finite history from empty, each pending assignment yields its original operation, claimant, assignment and descriptor.
If journal occurrences match successful grant identities, a current dispatch qualifies for delivery iff its occurrence lacks an accepted acknowledgment. Eligibility at a snapshot leaves destination effects to the delivery contract.
:::

:::theorem "successful-dispatch-history" (parent := "requests-and-reports") (uses := "grant-receipt-replay, guarded-completion-preserves-decisions") (lean := "Hydra.Completion.GrantRecovery.State.successfulDispatch, Hydra.Completion.GrantRecovery.State.successful_of_steps, Hydra.Completion.GrantRecovery.State.successful_authority, Hydra.Completion.GrantRecovery.State.observation, Hydra.Completion.GrantRecovery.State.observation_after, Hydra.Completion.GrantRecovery.State.preserves_iff, Hydra.Completion.GrantRecovery.State.replaced_observation")
In a grant history from empty, each successful decision selects the same original operation, claimant, assignment and descriptor through every finite extension. All previously available answers survive exactly when the reader preserves those values at the dispatches that had already won.

Replace a grant with another for the same claimant and descriptor. If the replacement succeeds but only the earlier grant has a result record, the original receipt survives and the successful invocation still has no observed result.
:::

:::theorem "current-dispatch-keys" (parent := "requests-and-reports") (uses := "current-dispatch-recovery, grant-receipt-replay") (lean := "Hydra.Completion.DispatchDiscovery.eligibleKeys, Hydra.Completion.DispatchDiscovery.Observes, Hydra.Completion.DispatchDiscovery.mem_eligibleKeys_iff, Hydra.Completion.DispatchDiscovery.mem_eligibleKeys_iff_authority, Hydra.Completion.DispatchDiscovery.observes_iff, Hydra.Completion.DispatchDiscovery.observes_replay_iff")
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

:::theorem "scoped-jobset-judgments" (parent := "standing-policies") (uses := "finite-evidence-supports, reuse-accepted-evidence") (lean := "Hydra.JobsetObservation.mem_premises_iff, Hydra.JobsetObservation.reportsAt_union, Hydra.JobsetObservation.judgments_union, Hydra.JobsetObservation.judgments_mono, Hydra.JobsetObservation.pending_batches_can_complete, Hydra.JobsetObservation.removing_scope_changes_judgment")
Each premise needs a citation in scope. Under a fixed policy, supplying in-scope premises in two stages by {ref "design-demand"}[residual demand] gives the same judgments as supplying their union. Support grows with evidence, possibly to conflict.

Two pending batches can jointly support success. Status alone loses their premises. Pooling across invocations can admit the wrong output.
:::

:::theorem "finite-jobset-verdict" (parent := "standing-policies") (uses := "scoped-jobset-judgments") (lean := "Hydra.JobsetObservation.allRequired_succeeded_iff, Hydra.JobsetObservation.allRequired_failed_iff, Hydra.JobsetObservation.allRequired_success_union, Hydra.JobsetObservation.allRequired_pending_of_open, Hydra.JobsetObservation.allRequired_conflict_iff")
For a finite set of required selections, the evidence supports {ref "design-judgments"}[success] exactly when discovery is accounted for and every selection is satisfied. The same evidence supports success for the union of two sets exactly when it supports success for each. It supports failure exactly when discovery failed or a required selection is impossible.

No supported verdict means pending. Support for both means inconsistency.

Simultaneous usability requires one destination observation supporting all selections.
:::

:::definition "ci-judgments-and-releases" (parent := "standing-policies") (uses := "job-membership, artifact-publication, finite-jobset-verdict") (lean := "Hydra.Release.View, Hydra.Release.View.premises, Hydra.Release.View.blocked, Hydra.Release.View.eligible, Hydra.Release.View.display, Hydra.Release.current, Hydra.Release.published")
Fix an invocation, policy and destination observation. Policy specifies an independent job inventory, fatal diagnostics and each job’s request and evidence test. Manifest accounting requires exact name equality. A diagnostic at a required job or its covered absence blocks release. Uncovered silence leaves it unknown.

Eligibility requires one accepted answer per member and no blocking failure. Realization witnesses may vary by job under shared constraints. Current releases have greatest eligible rank in the supplied preorder. Ties survive. Incomparable ranks can leave no greatest element.
:::

:::theorem "aggregate-judgments" (parent := "standing-policies") (uses := "ci-judgments-and-releases, finite-jobset-verdict, absence-requires-coverage") (lean := "Hydra.Release.View.display_succeeded_iff, Hydra.Release.View.pending_of_open, Hydra.Release.current_nonempty_iff, Hydra.Release.usable_iUnion, Hydra.Release.mem_published_iff, Hydra.Release.fatal_diagnostic, Hydra.Release.omitted_member, Hydra.Release.separate_destinations")
The aggregate displays success iff an eligible selection exists. Publication requires exact inventory accounting, no fatal diagnostic and, per member, a positive report from that invocation and an admissible realization supplying the answer. In one destination view, usability of the union of roots equals usability for every member. Extra jobs are allowed. No seal is required.

A passing job suffices under a one-job policy. Against an inventory requiring two, that same manifest stays pending without definite failure. A fatal diagnostic blocks release. With the full manifest, it yields failure while the second answer is missing and inconsistency if both answers have support. Even reference-free artifacts can be usable separately and never together.
:::

:::theorem "release-eligibility-across-cuts" (parent := "standing-policies") (uses := "aggregate-judgments, membership-history") (lean := "Hydra.Release.mem_published_foldl_record_iff, Hydra.Release.late_fatal_report")
Fix the invocation, inventory, selection and policy. Suppose a bundle is eligible. Assume the invocation still has a recorded result after finitely many proposed updates and its chosen answers remain admissible. The same bundle is then eligible exactly when no reported diagnostic is fatal and its roots are jointly usable at the later observation.

A fatal diagnostic at another name can invalidate a one-job release while the required job, its evidence and destination stay unchanged.
:::

:::theorem "merge-release-evidence" (parent := "standing-policies") (uses := "aggregate-judgments") (lean := "Hydra.Release.View.merge, Hydra.Release.View.premises_merge, Hydra.Release.View.SupportedBy, Hydra.Release.View.merge_supportedBy_iff, Hydra.Release.View.eligible_merge_iff, Hydra.Release.View.SupportedBy.eligible_iff, Hydra.Release.incompatible_cuts")
Merged premises are the union of both projections. A common reference supports all merged claims and answers iff it supports each batch. An eligible first-batch selection survives iff the second adds no blocker. Transfer also requires absence of blockers in the reference. Unchecked pooling of two pending batches from different contexts can fabricate success.
:::

:::theorem "release-manifest-scan" (parent := "standing-policies") (uses := "aggregate-judgments") (lean := "Hydra.Release.scan_names_iff, Hydra.Release.scan_published_iff, Hydra.Release.missing_constituent, Hydra.Controller.StandingEvaluation.matchesInventory, Hydra.Controller.StandingEvaluation.matchesInventory_iff")
Fix the expected source occurrence and effective inputs separately from the scan. Suppose the observed names are distinct, each belongs to the selected list and the lengths agree. Then the selection itself has no duplicates and only the order may differ. A repeated name cannot stand in for a missing one.

The inventory comparison used by the release fixture succeeds exactly when the binding agrees, the selection and both lists have distinct names, the offered names equal the selection as a set and the scan contains precisely the offered name and job pairs. Reordering the offer leaves the original scan order intact. Changing the derivation or output map for one selected name breaks agreement.

For a recorded result at that source, publication of the scanned names additionally requires exact agreement with the independent policy inventory, no fatal report and a jointly usable family of admissible answers. The scan alone supplies none of those guarantees.

If a constituent and its edge both disappear, the surviving list can pass against itself. Whenever that smaller inventory gives success, testing the same manifest and evidence against a policy requiring the omitted name gives pending. Only the inventory comparison changes. The omitted name has not been added to the list checked for blockers.
:::

:::theorem "registered-release-policy" (parent := "standing-policies") (uses := "release-manifest-scan, merge-release-evidence, realization-registration-replay, standing-release") (lean := "Hydra.Release.Constituent, Hydra.Release.Policy, Hydra.Release.Policy.supplies, Hydra.Release.Policy.batch, Hydra.Release.Policy.bound, Hydra.Release.Policy.accepts, Hydra.Release.Policy.qualifies, Hydra.Release.Policy.accepts_iff, Hydra.Release.Policy.recorded, Hydra.Release.Policy.exact_scan, Hydra.Release.Policy.publishes, Hydra.Release.Policy.discharges, Hydra.Release.Policy.omitted, Hydra.Release.Policy.crossed, Hydra.Release.Policy.wrong_artifact, Hydra.Release.Policy.unavailable, Hydra.Release.Policy.current, Hydra.Release.Policy.current_iff")
Fix a nonempty independent selection with one named output per job. Use a single valid realization registry, a retained history and two batches of accepted completion receipts. The completed scan must identify the same attempt and retained result, including the expected source occurrence, effective inputs and provenance. Coverage must include every selected job and every name where a diagnostic could be fatal.

Under those checks, the merged view and joint policy accept a family exactly when the scan permutes the duplicate-free selection, no fatal diagnostic is reported and the following conditions hold. Each receipt comes from either batch. Its generation is bound to the attempt, job and output with the canonical report ordinal and evidence. Its admitted interpretation resolves the requested chain and supplies that output. The whole family meets the joint constraint on the actual witnesses and all chosen artifacts are usable in one destination view.

Omitting a selected name, crossing a generation from another origin, claiming the wrong artifact or losing joint usability rules out that family. Its acceptance implies publication of those same artifacts. Any permitted accepted attempt can discharge standing demand. Current selection compares only jointly qualifying families and retains every tie at a greatest rank when one exists.
:::

:::theorem "finite-release-validation" (parent := "standing-policies") (uses := "registered-release-policy") (lean := "Hydra.Release.Validator.Path, Hydra.Release.Validator.Attempt, Hydra.Release.Validator.Source, Hydra.Release.Validator.Manifest, Hydra.Release.Validator.Job, Hydra.Release.Validator.Scan, Hydra.Release.Validator.Origin, Hydra.Release.Validator.Evidence, Hydra.Release.Validator.Binding, Hydra.Release.Validator.Registry, Hydra.Release.Validator.Receipt, Hydra.Release.Validator.Batch, Hydra.Release.Validator.Destination, Hydra.Release.Validator.Observations, Hydra.Release.Validator.result, Hydra.Release.Validator.Receipt.witness, Hydra.Release.Validator.attempts, Hydra.Release.Validator.names, Hydra.Release.Validator.closed, Hydra.Release.Validator.policy, Hydra.Release.Validator.choose, Hydra.Release.Validator.eligible, Hydra.Release.Validator.current, Hydra.Release.Validator.selected, Hydra.Release.Validator.accepted, Hydra.Release.Validator.eligible_of_accepts, Hydra.Release.Validator.publishes, Hydra.Release.Validator.mem_current, Hydra.Release.Validator.greatest, Hydra.Release.Validator.validate, Hydra.Release.Validator.validate_attempts, Hydra.Release.Validator.mem_validate")
For direct outputs, the executable validator takes an independent manifest of segmented job names, output names, candidate attempts, source bindings, ranks, registry scope and destination identity and epoch. It compares each successful scan with its retained history, checks coverage and distinct report positions, and searches two batches of successful receipts using the registered generation for each selected output. A diagnostic at any selected name blocks acceptance.

The destination certificate lists immutable artifact identifiers and their direct references. The validator requires distinct identifiers and checks closure of the entire supplied certificate, including dependencies of dependencies. All receipts use this same certificate. This profile follows no generated derivations and imposes no additional constraint across jobs.

A candidate passes exactly when the instantiated registered policy accepts some family. The receipts chosen in manifest order publish together. The validator returns every attempt tied at the greatest qualifying rank. In `lean-tests/control/ReleaseValidator.lean`, two singleton releases succeed at different epochs while their combined selection fails at both. The fixture also rejects crossed registry scopes, an incorrect output name, a stale epoch, a duplicated ordinal and the loss of both a job and its receipt.
:::

:::theorem "joint-release-validation" (parent := "standing-policies") (uses := "finite-release-validation, addressed-closure-view-agreement") (lean := "Hydra.Release.Validator.Joint.Check, Hydra.Release.Validator.Joint.Family, Hydra.Release.Validator.Joint.rows, Hydra.Release.Validator.Joint.constrained, Hydra.Release.Validator.Joint.family, Hydra.Release.Validator.Joint.unique, Hydra.Release.Validator.Joint.candidates, Hydra.Release.Validator.Joint.mem_candidates, Hydra.Release.Validator.Joint.observed, Hydra.Release.Validator.Joint.validate, Hydra.Release.Validator.Joint.mem_validate, Hydra.Release.Validator.Joint.validated, Hydra.Release.Validator.Joint.received")
A caller can test a candidate attempt and its complete receipt list in manifest order. For a direct output, the attributed report fixes the job, the registry fixes the completion key and the policy fixes the interpretation. Resolution then fixes the terminal derivation and artifact. Every admissible family is therefore the one found by the search, even when the same receipt appears in both batches.

Check the whole family before ranking. The search returns all ties at the greatest rank among jointly qualifying families. In `lean-tests/control/ReleaseValidator.lean` the latest attempt has every receipt but its pair of keys fails the joint rule. Filtering after ranking loses both acceptable earlier attempts.

Every qualifying list, including one below the greatest rank, gives roots usable together at a receiving view if the receiver accepts the certificate, agrees on all declared references there and resolves those references identically. Deleting both an edge and its missing dependency can leave a locally closed certificate. The fixture shows why the receiver must establish agreement independently.
:::

:::theorem "standing-release-sources" (parent := "standing-policies") (uses := "joint-release-validation, standing-evaluation-snapshot-plan") (lean := "Hydra.Controller.StandingEvaluation.Release.results, Hydra.Controller.StandingEvaluation.Release.snapshot, Hydra.Controller.StandingEvaluation.Release.sources, Hydra.Controller.StandingEvaluation.Release.outstanding")
To answer accepted standing requests, project the occurrence and effective inputs of every jointly qualifying scan before ranking. Each pair comes from one such result and every qualifying result contributes its pair. Applying the standing evaluator's permission check leaves exactly the requests that none of those results can discharge. A lower-ranked revision can still answer its own pinned request.

The caller supplies the accepted requests from the same configured scope as the release policy. Providers must authenticate the producer history, registry and receiving view.
:::

:::theorem "standing-release-citations" (parent := "standing-policies") (uses := "standing-release-sources, joint-release-validation, release-manifest-scan, resumed-report-prefix") (lean := "Hydra.Controller.StandingEvaluation.Release.Seal, Hydra.Controller.StandingEvaluation.Release.Read, Hydra.Controller.StandingEvaluation.Release.Cited, Hydra.Controller.StandingEvaluation.Release.citations, Hydra.Controller.StandingEvaluation.Release.citations_iff, Hydra.Controller.StandingEvaluation.Release.negative_iff, Hydra.Controller.StandingEvaluation.Release.unavailable_iff, Hydra.Controller.StandingEvaluation.Release.confirmed, Hydra.Controller.StandingEvaluation.Release.qualifies_iff, Hydra.Controller.StandingEvaluation.Release.mem_validate_iff, Hydra.Controller.StandingEvaluation.Release.outstanding_iff, Hydra.Controller.StandingEvaluation.citeOutput, Hydra.Controller.StandingEvaluation.orderedOutputs, Hydra.Controller.StandingEvaluation.Release.Preview, Hydra.Controller.StandingEvaluation.Release.inventory, Hydra.Controller.StandingEvaluation.Release.citation, Hydra.Controller.StandingEvaluation.Release.project, Hydra.Controller.StandingEvaluation.Release.project_checked, Hydra.Controller.StandingEvaluation.Release.project_positions, Hydra.Controller.StandingEvaluation.Release.project_citations_iff")
A scan and every retained copy can agree on the wrong report position. For direct outputs, supply an independent projection of each completed producer journal. Keep every position, including an explicit absence where there is no direct output for this projection. Fix the journal authority and epoch separately from the receiving cut.

To extract a projection from a completed cursor, fix a successful outcome, an independent preview of the selected jobs and the interpretation of reports and direct outputs. Check the invocation and retry, the exact cursor binding and the candidate’s expected source. Every selected name must occur exactly once and agree with the preview. A selected diagnostic or a changed output map fails this comparison. Preserve the cursor’s full order, leaving a hole for every unselected report or unavailable direct output. Each newly polled report appears at its original ordinal, including after resumption.

The optional citation check has three outcomes. A missing projection, wrong journal cut, attempt or source, or disagreement between terminal count and list length gives no answer. Otherwise a negative answer identifies at least one receipt whose ordinal is out of bounds or lacks the claimed segmented path, derivation, output and realized artifact there. A positive answer requires all selected receipts to match the same projection.

Conjoin a positive answer with the existing family check. Exactly the original qualifying families with these citations survive. The ordinary policy still binds the scan to the expected occurrence, effective inputs and provenance. Ranking returns every greatest tie among surviving families. An accepted request remains outstanding exactly when no surviving family at any rank supplies a permitted source pair.
:::

:::proof "standing-release-citations"
Split the journal read and its identity and length checks. Invert the test over all receipts. Only the final joint condition changes in the registered policy, so the original rank comparison and standing projection apply to the surviving families.

The inventory comparison filters by selected name, while citation extraction maps the whole cursor. The {bpref "resumed-report-prefix"}[completed prefix] fixes its terminal count and the position of every fresh report. Lookup through the map gives the exact report required by each receipt.

In `lean-tests/control/ReleaseValidator.lean`, the scan lists position eight before position four. Moving the report at eight to nine throughout the validator's observations fails against the original projection. Rewriting the independent projection too makes it pass with the same count. Without the higher-ranked journal, both earlier ties survive and the later pinned request stays open. Restoring that journal changes the winners while both revisions still discharge their requests.

The same fixture writes ten Iets records to a protected SQLite journal. It reads the open prefix, seals it, reopens the journal read-only and polls in pages of three. The segmented names `["a.b"]` and `["a", "b"]` occupy positions four and eight among unselected diagnostics. The open and partial cursors supply no projection. A crossed retry, changed binding or extra output in the preview also leaves the projection unavailable. At completion the original family passes and the consistently renumbered family fails against the fixed journal.

The caller must bind the producer to the journal cut, the expected source to its encoded binding and the preview to the independent selection. A reported output path alone does not establish realization or receiver retention. Polling permits reader changes. Authenticate every page and any resumed prefix against the same protected journal at the accepted cut. Matching a count and ordinal cannot authenticate a journal or detect a coherent rewrite. An unavailable read must omit the projection. Encoding a read failure as an absent job would instead assert evidence against a citation.
:::

:::theorem "standing-release-trigger" (parent := "standing-policies") (uses := "standing-release-citations, standing-evaluation-snapshot-plan, reserved-registration-history") (lean := "Hydra.Controller.StandingEvaluation.registerPinned, Hydra.Controller.StandingEvaluation.checkPin, Hydra.Controller.StandingEvaluation.Release.registered_iff, Hydra.Controller.StandingEvaluation.Release.discharged, Hydra.Controller.StandingEvaluation.Release.protected_pin")
At a supplied release observation, the opt-in standing registration returns an accepted or replayed run exactly when the trigger and request occur together, no jointly qualifying cited family discharges them, the proposed source pair is permitted and the registry returns that run with the same submission and complete input binding. A discharging family skips the registry entirely.

Suppose the original run is protected under one allocation and the replacement delivers the reply from that owner’s recovered history. A generic retry can return the original attempt even for a changed resolution. For an eligible standing retry, an injective encoding of the resolved input makes a changed source, provenance or specification conflict. An unchanged pin recovers the original run.
:::

In `ReleaseValidator.lean` a SQLite trigger registry supplies the actual attempt and binding for the release journal. Crossing two accepted occurrences, the source identifier or the effective inputs prevents allocation. After reopening, a different request conflicts. Changing only provenance or specification passes the generic retry and fails the standing check. Once the completed journal supplies its citations, the current sample skips registration. Reusing the earlier sample still replays the original attempt.

This interface has no production scheduler caller. Authenticate the accepted sample, permitted sources, encoding, registry owner and producer journal independently. Recheck demand and execution authority before dispatch. A matching binding cannot authenticate the returned attempt by itself.

:::theorem "registered-release-replay" (parent := "standing-policies") (uses := "standing-release-trigger, standing-release-citations, protected-journal-prefixes, authority-indexed-evaluator, protected-journal-pull") (lean := "Hydra.Controller.StandingEvaluation.Release.Replay.readSeal, Hydra.Controller.StandingEvaluation.Release.Replay.complete")
Start at ordinal zero with the attempt and binding from a retained trigger. Read bounded pages through one authority-indexed reader. Require the preview’s cut and producer to match the route and its manifest source to encode to the registered binding. An incomplete cursor, unexpected terminal bytes or undecodable report supplies no seal. An IO failure propagates.

Suppose every returned page has a storage explanation at one protected cut and that authority can serve the journal at the specified epoch. The first poll supplies the protected binding. A successful projection identifies the producer, invocation, retry and source, and compares all selected jobs with the independent preview. Its count is the served journal length. Its citations map the complete journal in physical order, keeping empty positions for unselected diagnostics. The terminal can arrive before the final report.
:::

In `ReleaseValidator.lean` four pages of up to three rows recover ten records. Three pages leave the cursor incomplete. A separately provisioned journal with identical bytes fails the original authority check. A writable copy retaining the identifier can move a job from eight to nine without changing the inventory. The new projection rejects the original position and accepts a consistently rewritten claim. Only the original journal discharges the fixture’s original standing request.

Use the protected trigger registry and an independently authenticated producer route. SQLite checks the authority identifier on each page. The operator must establish the active epoch and preserve one history without writable forks. The fixture supplies the epoch and expects the exact unmanaged Iets success marker. A faithful source encoding, trustworthy payload interpretation, complete manifest and diagnostic policy remain external.

:::theorem "standing-release-copy" (parent := "standing-policies") (uses := "standing-release-citations, joint-release-validation") (lean := "Hydra.Controller.StandingEvaluation.matchesCopy, Hydra.Controller.StandingEvaluation.Release.CopyBinding, Hydra.Controller.StandingEvaluation.Release.Copy, Hydra.Controller.StandingEvaluation.Release.copied, Hydra.Controller.StandingEvaluation.Release.copied_selection")
For one direct output, apply the copy check and the {bpref "standing-release-citations"}[journal check] before ranking. Each selected receipt matches its original report position, registered key, attempt, expected source, rank and receiving cut. The receiver supplies exactly the destination rows used for eligibility. The received table agrees with the origin up to row order, contains the root once and resolves every listed reference.
:::

:::proof "standing-release-copy"
In `lean-tests/control/ReleaseValidator.lean`, restrict the scan and its history to one declared output at its original position. Three attempts yield the same artifact. The unconstrained validator prefers the later attempt. A copy for the first key qualifies only the first attempt. Crossing its retry, key, rank or epoch loses the selection. Supplying the later binding in full restores the later choice.

The provider must protect both observations and their association with the registered receipt. Preserve canonical reference lists and verify contents independently. If both providers erase the same reference and its dependency, the remaining tables can agree and appear closed.
:::

:::theorem "versioned-release-families" (parent := "standing-policies") (uses := "registered-release-policy, merge-release-evidence, release-manifest-scan") (lean := "Hydra.Release.Policy.Delivery, Hydra.Release.Policy.delivered, Hydra.Release.Policy.Compatible, Hydra.Release.Policy.Visible, Hydra.Release.Policy.Compatible.accepts_iff, Hydra.Release.Policy.Compatible.complete_iff, Hydra.Release.Policy.Compatible.published")
Fix an independently admitted release policy at one version. Its inventory, source and rank for each attempt, retained scans, coverage, fatal diagnostics, registration history, realization semantics, joint constraint and destination stay fixed. A delivery replaces only the two receipt sets. Require both versions to match and both interpreted views to be supported by the same reference at every bound attempt.

Exactly the accepted reference families whose every witness arrived survive. This includes generated outputs and distinct interpretations with the same reported artifact. Preserving all accepted families is equivalent to delivering every witness in each of those families. An accepted delivery therefore identifies the original attempt, retained result and registered source and publishes its chosen artifacts together.
:::

:::proof "versioned-release-families"
Merge the two support proofs. The common diagnostic policy and retained result give the same blockers. Transfer eligibility for the same chosen witnesses. In the other direction keep every reference check and use the delivered receipts for membership. Apply the publication law to that original family.
:::

:::theorem "versioned-release-ranks" (parent := "standing-policies") (uses := "versioned-release-families, registered-release-policy") (lean := "Hydra.Release.Policy.Compatible.current_iff, Hydra.Release.Policy.Compatible.ties_iff")
A delivered winner remains current exactly when every missing admissible family has rank at most that winner’s. A missing incomparable rank can also defeat greatestness.

Suppose at least one greatest reference family exists. The complete set of winners agrees exactly when every tied reference family is visible. Agreement at the top alone cannot establish discharge of a standing request pinned to a lower revision.
:::

:::proof "versioned-release-ranks"
Split comparisons into visible and missing families. If all greatest families are visible, a delivered winner dominates one of them and hence every reference family by transitivity. Conversely every reference winner preserved by the delivery supplies all its own receipts.
:::

:::theorem "versioned-release-assembly" (parent := "standing-policies") (uses := "versioned-release-families, versioned-release-ranks, finite-release-validation, joint-release-validation, standing-release-citations, addressed-closure-view-agreement") (lean := "Hydra.Controller.StandingEvaluation.Release.Contribution, Hydra.Controller.StandingEvaluation.Release.Assembly, Hydra.Controller.StandingEvaluation.Release.Assembly.receipts, Hydra.Controller.StandingEvaluation.Release.Assembly.coherent, Hydra.Controller.StandingEvaluation.Release.Assembly.Agrees, Hydra.Controller.StandingEvaluation.Release.Assembly.validate, Hydra.Controller.StandingEvaluation.Release.Assembly.observed, Hydra.Controller.StandingEvaluation.Release.Assembly.delivery, Hydra.Controller.StandingEvaluation.Release.Assembly.complete, Hydra.Controller.StandingEvaluation.Release.Assembly.winners, Hydra.Controller.StandingEvaluation.Release.Assembly.received")
For a bounded direct release supply an independent manifest, observations, whole-family check, journal cut and release revision. Compare both deliveries with that revision. Require the exact selection and candidate, source and rank tables up to permutation. Check registry scopes and validity, one closed receiving certificate at its declared cut, and matching scan, source, history and selected coverage for every candidate. The union of delivered receipts must equal the protected receipt set. Duplicate deliveries are harmless.

Every otherwise jointly qualifying family needs a definite journal answer before ranking. An unavailable reconstruction differs from an empty winner list. On success the delivered policy accepts exactly the reference families. Preserve the protected manifest order for the joint check and return all greatest ties among families with positive citations. Every winning receipt appears in a delivery. If an actual receiver accepts the certificate and agrees on references and resolution, all roots of each winning family are usable together there.
:::

:::proof "versioned-release-assembly"
The two receipt inclusions give equality of the unions of interpreted witnesses. Apply the complete family criterion. Apply the cited search to the protected order and transfer the whole list to the receiving view.

In `lean-tests/control/ReleaseValidator.lean`, the order-sensitive joint rule accepts two earlier ties and rejects the later pair. Reversing the submitted inventory and candidate order and swapping deliveries preserves both ties. Changing one rank or source, renaming a path, losing a tied receipt or deleting a constituent with its receipt and a dependency edge makes reconstruction unavailable. Two separate singleton receptions cannot supply the common certificate. With the joint restriction lifted, losing the later journal makes the answer unavailable. A covered diagnostic on a selected path instead rules out that attempt.

The caller authenticates the revision and supplies complete scans and receipts. An incomplete read must not be represented as a known failed scan. Ranking is relative to this certificate. Extra artifacts at a receiver can enable additional families.
:::

:::theorem "registered-release-winner" (parent := "standing-policies") (uses := "versioned-release-assembly, registered-release-replay, standing-release-citations") (lean := "Hydra.Controller.StandingEvaluation.Release.Replay.winner")
For a returned family, let the bounded read of the registered attempt supply its actual journal lookup. Require the protected page history and serving epoch of {bpref "registered-release-replay"}[registered replay]. The winning attempt identifies the producer, invocation and retry. The source encodes to the retained binding. Each receipt’s original ordinal indexes raw bytes in the same successful journal. Decoding that report and looking up the manifest output gives the cited job path, derivation and artifact.
:::

:::proof "registered-release-winner"
The winning citations force a successful seal. Substitute the served report sequence at each receipt’s ordinal and invert decoding and named output selection.

In the SQLite portion of `ReleaseValidator.lean`, replay after reopening the registered trigger returns keys one and two at positions four and eight. The writable fork with the same identity gives a negative answer at eight. A different journal authority with identical reports or no read gives no answer. This exercises the trigger and producer journal with a supplied release roster, ranks, completion registry, realization receipts and receiver data.
:::

:::theorem "registered-release-delivery" (parent := "standing-policies") (uses := "registered-release-winner, versioned-release-assembly, standing-release-copy") (lean := "Hydra.Controller.StandingEvaluation.Release.Assembly.Usable, Hydra.Controller.StandingEvaluation.Release.Assembly.at_receiver, Hydra.Controller.StandingEvaluation.Release.Assembly.objects, Hydra.Controller.StandingEvaluation.Release.Assembly.metadata, Hydra.Controller.StandingEvaluation.Release.Replay.delivered")
Take a winner from a successful assembly and the protected registered read supplying its lookup, as in {bpref "registered-release-winner"}[winner replay]. Require one successful copy check for a root at the manifest destination, comparing the full origin and receiving tables. Dropping only the metadata column from the receiving table must give the assembly’s receiver.

The returned names follow the manifest order. No jointly confirmed candidate has a greater rank. Each receipt occurs in the submitted batches. At its original report position the decoded job equals the preview lookup by segmented name and gives the cited direct output. Each selected artifact has identical metadata and direct references in both copy tables. All selected artifacts are usable together under the submitted receiver’s references and identity resolution.
:::

:::proof "registered-release-delivery"
The inventory comparison checks distinct names before transporting the decoded job to the preview. Unique addresses likewise preserve lookups through a permutation of the closed certificate. Transport usability to the receiving table, then use root membership and full copy agreement to recover each selected row. One checked root suffices for table agreement because the check compares every row.

In `lean-tests/control/ReleaseValidator.lean` the registered replay accepts reordered receiving rows. Removing just the library’s reference to the runtime leaves all addresses and a closed table, yet assembly fails. Changing only the runtime metadata preserves the projected winner and fails the copy check. The Nixpkgs driver supplies hash and size as metadata. Neither comparison authenticates the tables or detects a reference consistently omitted at both ends.
:::

:::theorem "registered-release-discovery" (parent := "standing-policies") (uses := "registered-release-replay, registered-release-winner") (lean := "Hydra.Controller.StandingEvaluation.Release.Replay.Inventory, Hydra.Controller.StandingEvaluation.Release.Replay.readFull, Hydra.Controller.StandingEvaluation.Release.Replay.full_inventory, Hydra.Controller.StandingEvaluation.Release.Replay.full_winner")
Fix the discovery names, a complete positive preview and a separately retained list of names in journal order. The publication manifest can select fewer jobs. Under the protected history and serving assumptions of {bpref "registered-release-replay"}[registered replay], a successful full read yields the same selected seal as ordinary replay. Its recorded order contains each required name exactly once. Each preview job occurs at the corresponding original ordinal with bytes decoding to that name and job, and every decoded job there belongs to the preview.

When this read supplies the lookup for a {bpref "registered-release-winner"}[winning family], each receipt cites its physical position in that same discovery. The preview job at that position supplies the selected output’s derivation and artifact.
:::

:::proof "registered-release-discovery"
Compare all decoded rows from the same cursor before filtering for publication. The inventory check equates the ordered names and compares whole jobs up to permutation. A diagnostic cannot match a positive job. The extra check is pure, so removing it preserves the successful selected read. Apply the winner theorem at each receipt ordinal.

In `ReleaseValidator.lean`, the unselected middle job leaves an empty citation between two selected reports. Changing its derivation, dropping or duplicating it in the preview, or inventing another name at that position prevents full replay. Reversing the preview succeeds. This checks the supplied observations under the chosen decoder. It cannot establish that the preview came from the claimed source or that the discovery roster is complete for an external policy.
:::

:::theorem "accepted-release-positions" (parent := "standing-policies") (uses := "registered-release-discovery, standing-release-trigger") (lean := "Hydra.Controller.StandingEvaluation.Release.Replay.readAccepted, Hydra.Controller.StandingEvaluation.Release.Replay.accepted_positions")
Fix the accepted run at the journal identity and occurrence in a protected allocation prefix. Require the recovered registration to reflect a served view of that allocation after any intervening authority steps. Independently require the {bpref "registered-release-replay"}[journal replay premises].

A successful read recovers the original invocation, retry and source binding. The decoded submission gives the expected source, ordered publication selection and all submitted discovery jobs up to permutation. For each name and job, membership in that submission is equivalent to finding bytes decoding to the job at the name’s first index in the checked report order, with the corresponding citation at that same index. The order contains each accepted name once. Unselected jobs occupy their original positions with empty citations.
:::

:::proof "accepted-release-positions"
Apply protected registration replay at the scoped trigger. Check the decoded request before polling. A successful read supplies the {bpref "registered-release-discovery"}[full discovery] on the original run. Distinct names turn the position recovered from that read into the index used for enrollment.

In `ReleaseValidator.lean`, a writable SQLite copy retains the journal identity and binding but changes only the unselected tarball. Presenting a matching changed preview passes full discovery on that copy and yields identical selected citations. Reopening the independent registration rejects the substitution. Reversing just the preview on the original history preserves the selected positions.

The provider must protect both histories and justify the submission decoder. The check cannot authenticate the preview before acceptance, exclude a coordinated replacement of both histories or establish that the declaration describes a real derivation.
:::

:::theorem "release-policy-correspondence" (parent := "standing-policies") (uses := "accepted-release-positions, registered-release-discovery, registered-release-delivery, registered-release-winner, versioned-release-assembly, versioned-release-ranks, release-manifest-scan, merge-release-evidence, release-eligibility-across-cuts, standing-release, registered-release-policy, finite-release-validation, standing-release-sources, standing-release-citations, standing-release-copy, standing-release-trigger, registered-release-replay") (tags := "open-obligation")
*Open obligation.* Establish the inventory independently of constituent edges. Bind the scan to the recorded invocation and justify the expected source. Validate history, coverage, diagnostics, realization receipts, rank and joint destination view. Require compatible contexts at merge and enforce constraints across selected witnesses.
:::

:::proof "release-policy-correspondence"
Connecting the {bpref "registered-release-winner"}[versioned replay] to an installed release still requires independent authority for the manifest and current epoch, complete references and evidence that each direct output interpretation describes the actual derivation.

The registered policy takes its selection, candidate attempts, source and rank from the caller. Providers must authenticate the completed scan, history and coverage, the common registry scope, canonical citation function, completion receipts, realization evidence and destination view. The citation uses the original report position even when the scan order changes. Key uniqueness alone cannot establish that position or completion. In the finite fixture, consistently renumbering a report in the scan, registration, receipt and retained copy passes validation. Keeping the original history rejects the change.

The Nixpkgs release journal fixture installs a version 1 source policy on both guests independently of the submitted binding. It assigns the two fixed-output source roots and full Git revisions to invocations one and two in order. From this policy the verifier reconstructs the release file, system, single supported system, full and short revisions, fixed revision count of one, three segmented names, selection expression, Iets executable and ordered arguments after `eval-jobs`, including the GC root directory. Capture and receipt checks require the exact binding. Even a consistent later source and command under the earlier invocation and root directory must fail.

Before capture the driver compares Iets and `nix-eval-jobs` previews. Before opening either SQLite history the verifier uses stock `nix-instantiate --eval` with import from derivation disabled to read the three attributes directly from the pinned release file. It checks the system, derivation and every named output by segmented name. Substituting only the earlier tarball in the later preview must fail without creating a run registry, journal or capture roots, or instantiating the absent derivation. This test assumes trusted installed policy, fixed-output sources, tools and evaluation environment. Agreement on three jobs gives no coverage guarantee for other names. It requires no second evaluation in a production service.

Immediately after capture the driver retains SQLite’s segmented names in numeric report order, checking the stored ordinals from zero. On each full inventory replay, `nixos-tests/NixpkgsReleaseJournal.lean` checks the system on both sides, the diagnostic status, every ordinal and a fresh closed tail for this attempt and offset. It compares the complete output maps with the independent preview. Before emitting a receipt or counting the source toward standing demand, it uses the {bpref "standing-release-citations"}[same ordered projection] to check the name, derivation and declared `out` path at each recorded position for `hello`, `coreutils` and `tarball`. After listener restart, reversing the preview preserves the receipt. Changing an output map or swapping the first two claimed positions with the preview fixed fails. Relabeling the earlier preview with the later binding fails here because the tarball derivation changed. Equal inventories would leave that substitution undetected.

At `df8db2a2`, the two-guest `nixpkgs-release-journal` check passed through cleanup in 56.59 seconds. Both revisions cited `coreutils`, `hello` and `tarball` in that order. Only `hello` was realized and rebuilt. Each signed transfer left a verified five-path closure in a separate receiver store, where the greeting ran after the cache stopped.

The extended fixture fixes `hello.out` before either preview. After each cache stops, `verify-copy` replays all three citations and checks the original ordinal and build result against the selected declaration. It applies the {bpref "standing-release-copy"}[same table comparison] to independently verified origin and receiver paths, NAR hashes, sizes and sorted references. Both pins produce the same output. Substituting the other command binding, changing the supplied rank, receiver epoch or a received size, or dropping a referenced row from both tables must fail. The driver supplies the producer identity, command history, preference order and first cut at each separate receiver. The two single-output checks make no ranking decision across those stores.

The joint extension of this fixture requires a protected journal provisioned by `hydra-lean-evaluator`. After the stock check the verifier opens the protected journal under its provisioned identity and requires the requested attempt to be unused. It recovers the two-invocation allocation. The first capture requires both slots to be vacant across all scopes. The second requires a vacant second slot and the first trigger under this authority, with its exact attempt, binding and successful three-report seal. Requesting the second pin first or presenting a wrong journal identity with the first preview must leave both SQLite dumps unchanged. The driver serializes captures and protects both histories. These checks do not make registration and journal attempt creation atomic or recover an interrupted capture.

Before starting Iets the verifier registers a version 2 request holding the effective input and command binding, the ordered job and output selection and the full stock preview. It checks the issued attempt against the requested invocation. After listener restart the verifier must recover both original registrations and read both seals through authority-checked gRPC. It keeps the tarball in discovery and selects `hello.out` and `coreutils.out` for publication. The {bpref "registered-release-discovery"}[full replay] rechecks all three names and declarations against the bound system and inventory on each enrollment, dispatch and release. Before enrollment the driver crosses only the later tarball with the earlier preview, then changes only its recorded name. Both must fail with no realization registrations. Reversed preview rows must preserve the selected ordinals.

Enrollment, dispatch and family release also require the {bpref "accepted-release-positions"}[accepted inventory]. With current reports and preview unchanged, separate offline copies of the run registry substitute the earlier tarball, shorten the selection, downgrade to version 1 without the stock check or restore a source-only legacy request. Each must fail enrollment. Standalone preview and copy checks do not recover the registration.

Both pins must qualify at a third, shared receiver. The {bpref "versioned-release-assembly"}[assembly] must return only the later family with its two original keys and ordinals. Crossing the two pins’ equal-content receipts, reversing the ranks, advancing only the claimed receiving epoch or presenting the separate greeting-only closure must fail.

The fixture binds a direct realization worker before registering any runs. Each selected job keeps its invocation, retry, ordinal and output in the registration history. After worker shutdown, assembly requires the original grant and a matching terminal success for each of the four keys. The exact worker path, NAR hash and size must agree with the joint receiver. The unmanaged launches keep their charges. The driver supplies the policy revision, ranks and cut, authenticates the store reads and excludes competing writes and collection during the joint observation. It must protect one unforked history per database. The named scheduler and later release of charges remain separate obligations.

At `ab9e2ada`, the two-guest run captured and replayed both revisions and registered all four intents. The first `hello` dispatch reached the 120-second command timeout without a verified worker receipt. The later dispatches and the joint signed receiver check remain pending.

The driver still has to choose the right release expression, arguments, environment and independent list of jobs. Evaluation citations alone establish no receiver availability. The separate {ref "check-report-backlog"}[archived inventory and stock Nix comparison] checks producer coverage of the configured names at two pins. Joint destination availability for the full selection and complete discovery remain open.
:::

## Reconciliation and shared work

:::definition "standing-evaluation-evidence" (parent := "standing-policies") (uses := "evidence-demand, discovery-observation") (lean := "Hydra.StandingDemand.discharged, Hydra.StandingDemand.outstanding")
For each accepted jobset request `r`, policy admits pairs `(source occurrence, effective inputs)`. A qualifying result discharges `r` iff its pair is admitted. Citations preserve the original source.
:::

:::theorem "standing-policy-reconciliation" (parent := "standing-policies") (uses := "standing-evaluation-evidence") (lean := "Hydra.StandingDemand.outstanding_union, Hydra.StandingDemand.one_observation_distinguishes_standing_policies")
Outstanding requests satisfy `O(A ∪ B) = O(A) ∩ O(B)` for evidence batches `A, B`. A later revision meeting two cutoffs can discharge both rechecks. Requiring each exact revision leaves the earlier request open.
:::

:::theorem "replacement-standing-demand" (parent := "standing-policies") (uses := "standing-policy-reconciliation") (lean := "Hydra.Evaluation.Recovery.same_inputs_same_standing")
Under a policy depending only on this pair, a second qualifying result with the same pair preserves `O` even if reports differ. Qualification still needs an evidence test.
:::

:::theorem "standing-release" (parent := "standing-policies") (uses := "standing-evaluation-evidence, aggregate-judgments") (lean := "Hydra.StandingDemand.publishedResults, Hydra.StandingDemand.not_outstanding_published_iff, Hydra.StandingDemand.publication_from_earlier_source")
When policy requires publication, an accepted request is discharged iff one recorded invocation has a permitted source pair and supplies a {bpref "aggregate-judgments"}[successful release] in the given destination view.

Two runs share effective inputs. Only the run with a source before the cutoff publishes. The second meets the cutoff but leaves the required job unknown. The request remains outstanding.
:::

:::theorem "shared-work-reasons" (parent := "standing-policies") (uses := "standing-policy-reconciliation") (lean := "Hydra.StandingPolicy.reasons_withdraw, Hydra.StandingPolicy.outstandingWork_removed_iff, Hydra.StandingPolicy.mem_outstandingWork_union_iff, Hydra.StandingPolicy.work_projection_loses_withdrawal, Hydra.StandingPolicy.work_projection_loses_reconciliation")
For each work item, withdrawal subtracts withdrawn generations from its reasons. Work ceases to be owed iff it loses its last reason. Reconciliation intersects reasons across batches. Projection to work identities before either operation can give the wrong answer.
:::

:::theorem "authorized-demand-withdrawal" (parent := "standing-policies") (uses := "request-resolution, shared-work-reasons") (lean := "Hydra.RequestResolution.Request.authorizesWithdrawal, Hydra.RequestResolution.Request.withdrawal_without_authority, Hydra.RequestResolution.Request.withdrawal_reasons, Hydra.RequestResolution.Request.withdrawal_preserves_other_reason")
Authorized withdrawal removes only the owner’s exact generation, even before assignment. Other generations can keep the work outstanding. Unauthorized withdrawal changes nothing.
:::

:::theorem "jobset-trigger-coalescing" (parent := "standing-policies") (uses := "standing-policy-reconciliation") (lean := "Hydra.JobsetRun.discharge_implication_iff, Hydra.JobsetRun.outstanding_at_fixed_source, Hydra.JobsetRun.earlier_run_leaves_recheck_outstanding")
Every discharge of request `r` serves `s` iff the qualifying results admitted for `r` form a subset of those admitted for `s`. At fixed inputs the batch must contain qualifying evidence for a permitted source occurrence and revision.

A second cutoff after the source observation excludes that run even at the same revision. Returning an active process-local run observes it. A fresh recheck still needs acceptance and qualifying evidence.
:::

## Obligations across retries and cancellation

:::definition "standing-obligations" (parent := "standing-policies") (uses := "replacement-standing-demand, job-membership, request-resolution, dispatch-obligation") (lean := "Hydra.StandingObligation.Citation, Hydra.StandingObligation.select, Hydra.StandingObligation.Policy, Hydra.StandingObligation.owing")
The {bpref "standing-policy-reconciliation"}[evaluation rule] covers rechecks and revisions. A one-shot delivery citation fixes the source occurrence, effective inputs, job name, reported job, output and destination.

The retry key pairs the subscriber generation with the citation. Within that generation, equal citations coalesce despite provenance differences. Include required distinctions in source identity.
:::

:::theorem "standing-delivery-recovery" (parent := "standing-policies") (uses := "standing-obligations, authorized-demand-withdrawal") (lean := "Hydra.StandingObligation.select_iff, Hydra.StandingObligation.replacement_iff, Hydra.StandingObligation.reason_iff, Hydra.StandingObligation.pending_record, Hydra.StandingObligation.pending_ack, Hydra.StandingObligation.selected_shared, Hydra.StandingObligation.expired, Hydra.StandingObligation.withdrawn")
One qualifying result must supply both source pair and positive job binding. Under fixed terms, a single replacement preserves a selected citation iff both still match. Batch replay preserves receipts.

A subscriber generation protects a work item exactly when it is active and some recorded, unacknowledged occurrence for that generation is within its window and linked by policy to that item. The window includes opening and excludes expiry.

If one of two subscribers acknowledges and withdraws, recovery retains its receipt and the other’s pending occurrence. The active subscriber protects shared work during its window. Late batches cannot revive withdrawals. Pending delivery can outlast every supporting window.
:::

:::theorem "standing-execution-races" (parent := "standing-policies") (uses := "standing-delivery-recovery, worker-settlement-quiescence, guarded-completion-history") (lean := "Hydra.StandingObligation.reconcile, Hydra.StandingObligation.retire_iff, Hydra.StandingObligation.other_retained, Hydra.StandingObligation.arrival_race, Hydra.StandingObligation.start_race, Hydra.StandingObligation.decision_race")
Recheck all reasons at cancellation. Authorized withdrawal retires a pending permission iff interruption is allowed and every prior reason belongs to the withdrawn generation, including when none remain. A start before withdrawal can leave work stopping and charged. Earlier revocation prevents start. A stale empty check can retire permission despite a new subscriber. Later checks cannot revive it.

Withdrawing demand supplies neither a grant nor interruption authority. In the guarded race between cancellation and qualifying success, the first decision stands and the other conflicts.
:::

:::theorem "shared-work-recovery" (parent := "standing-policies") (uses := "standing-execution-races") (lean := "Hydra.StandingObligation.liveReasons, Hydra.StandingObligation.retire_after_ack_iff, Hydra.StandingObligation.retirement_safe_iff, Hydra.StandingObligation.survivor_keeps_phase, Hydra.StandingObligation.same_subscribers_lost_start")
Fix one execution and observation time. Suppose interruption is permitted. Two conditions are equivalent.

* For every subset of subscribers that remain active and every common set of acknowledgments, the recovered check retires a pending permission only if the original check does.
* Recovery preserves every live pair of subscriber generation and occurrence supporting this execution.

Necessity uses a batch acknowledging every recovered live pair. When these conditions hold, a surviving live pair outside the batch keeps the execution phase unchanged. Extra reasons can delay retirement.

Two journals list the same subscribers. One loses the second occurrence for a subscriber. After the other subscriber withdraws and the survivor acknowledges its first occurrence, only the complete journal still permits launch.
:::

:::theorem "shared-work-recovery-suffixes" (parent := "standing-policies") (uses := "shared-work-recovery, dispatch-obligation") (lean := "Hydra.StandingObligation.pending_after_replay_iff, Hydra.StandingObligation.retirement_after_replay_iff, Hydra.StandingObligation.surplus_loses_start, Hydra.StandingObligation.pending_after_known_replay_iff")
Fix policy terms and allow any subset of the active subscribers to survive. To preserve safe pending retirement at every later time under arbitrary common records and acknowledgment attempts, recovery must match occurrence membership and preserve the absence of a receipt for each potentially live pair unpaid in the original. A speculative pending occurrence can accept a receipt early and suppress a later genuine reason after another subscriber withdraws.

If acknowledgments must name occurrences already known to the original journal, initial inclusion of original pending occurrences and inclusion of recovered receipts in the original receipts characterize preservation of pending inclusion.
:::

:::theorem "shared-work-stop-window" (parent := "standing-policies") (uses := "shared-work-recovery, standing-execution-races") (lean := "Hydra.StandingObligation.stop_iff_no_live, Hydra.StandingObligation.stop_through_iff, Hydra.StandingObligation.withdrawal_window")
A check finds no live reason for one execution. Fix the policy, require permission to interrupt at the effect and allow only subsets of the active generations and pending occurrences seen at the check. The check remains valid for every effect through a deadline exactly when no pending occurrence of an active generation supporting the work has a nonempty window that opens after the check and by the deadline.

At time zero an owner withdraws. The remaining subscriber’s recorded window opens at time one. With the same journal, retiring the pending start at zero loses it even if the survivor is recognized at one. Stopping an active run at zero retains its charge.
:::

:::theorem "closed-shared-admission" (parent := "standing-policies") (uses := "shared-work-recovery, standing-execution-races, causal-admission-safety") (lean := "Hydra.SharedAdmission.Subscriber, Hydra.SharedAdmission.Ledger, Hydra.SharedAdmission.Ledger.register, Hydra.SharedAdmission.Ledger.registered, Hydra.SharedAdmission.Ledger.withdraw, Hydra.SharedAdmission.Ledger.withdraw_iff, Hydra.SharedAdmission.Ledger.refused, Hydra.SharedAdmission.Ledger.reasons, Hydra.SharedAdmission.Ledger.reasons_iff, Hydra.SharedAdmission.Ledger.check, Hydra.SharedAdmission.Ledger.revoke_iff, Hydra.SharedAdmission.Ledger.compareGrant, Hydra.SharedAdmission.Ledger.suppressed, Hydra.SharedAdmission.Ledger.survivor, Hydra.SharedAdmission.Ledger.two_generations")
Register one closed group before submission. Each subscriber generation has one owner and one occurrence. Every entry must identify the same initial grant call for a separate execution generation. The adapter authenticates owners and establishes that the execution meets each subscriber’s terms.

At the effect, require the roster to contain exactly the recorded occurrences supporting that execution in open windows. Recover all accepted receipts and withdrawals. The ledger then computes the live reasons. Withdrawing one generation removes only its reasons. Pending revocation requires permission and no live reason.

For two such generations, withdraw the first and acknowledge its occurrence. Even with equal occurrence tokens, the second keeps the pending launch. Given readiness, guarded admission adds the execution’s assignment-zero hold to the prior holdings. Retrying after a lost reply returns the same receipt and leaves the whole authority unchanged. Withdraw the second generation and the guard suppresses submission. On the original ready scope a stale call without the guard would still grant.
:::

This comparison uses one authority view. A deployment must preserve a single registration across retries and recheck demand atomically with admission and pending revocation. The {bpref "headless-named-realization-consumer"}[named consumer] currently handles separate grants for independent keys. It has no shared subscriber ledger.

:::theorem "closed-shared-interruption" (parent := "standing-policies") (uses := "closed-shared-admission, shared-work-recovery") (lean := "Hydra.SharedAdmission.Ledger.binding, Hydra.SharedAdmission.Ledger.interrupt, Hydra.SharedAdmission.Ledger.interrupt_mismatch, Hydra.SharedAdmission.Ledger.interrupt_pending, Hydra.SharedAdmission.Ledger.interrupt_iff, Hydra.SharedAdmission.Ledger.owner_matters")
Compare the execution key and its exact initial dispatch at the interruption effect. A mismatch leaves the phase alone. For the matching pending permission the result agrees with the closed group’s admission check. When interruption is permitted, agreement with the independently authorized demand across all phases is equivalent to agreement on whether any live reason remains at this cut.

Two groups can have the same prepared call, subscriber keys and occurrences. The first owner asks to withdraw both generations and a delayed receipt pays the first. With separate owners the second generation survives. With a common owner both withdrawals succeed. Even the full dispatch and phase cannot distinguish those cases. In the latter case permitted revocation disables a pending start or puts active work into stopping. Both retain the charge.
:::

## Replaying subscriber withdrawals

:::theorem "shared-withdrawal-replay" (parent := "standing-policies") (uses := "closed-shared-interruption, request-policy-substitution") (lean := "Hydra.SharedAdmission.Ledger.withdrawal_trace, Hydra.SharedAdmission.Ledger.withdrawal_needs_reasons, Hydra.RequestResolution.Request.Restricts.withdraw_eq")
At the interruption effect, fix the journal, time, sharing relation and receipts. Before replaying the withdrawals, match every live reason for this execution in both directions. For each registered generation the request at its key must name that key and its registered owner.

Replay any finite list of generation and principal pairs against the ledger and the requests, including retries and refusals. The binding stays fixed and the remaining reasons still match exactly. For the same permission and current binding the interruption agrees with reconciliation in every phase. A provider satisfying the one-sided request restriction preserves the entire withdrawal operation even when it can abstain on a completion.

Compare two subscribers with neither paid against the same group with only the second paid. The initial interruption agrees in every phase. After the first withdraws, the unpaid sibling keeps active work running in one history. In the other, permitted interruption starts stopping the work. Saving only whether any reason remains loses this distinction.
:::

:::theorem "shared-receipt-replay" (parent := "standing-policies") (uses := "shared-withdrawal-replay, standing-delivery-recovery") (lean := "Hydra.SharedAdmission.Ledger.Change, Hydra.SharedAdmission.Ledger.applyChange, Hydra.SharedAdmission.Ledger.subscriber_replay, Hydra.SharedAdmission.Ledger.replay_reason")
Fix the closed roster and recorded occurrences. Interleave withdrawal attempts by authenticated principals with verified receipts. Reordering or repeating these changes preserves each subscriber’s withdrawal and payment status. For each registered and recorded occurrence, recovery preserves prior acknowledgments and adds exactly the receipts for that generation and occurrence. Withdrawal by the registered owner removes demand without creating a receipt.

For example, two generations share a build and use the same occurrence token. Withdraw the first generation twice and replay its receipt. The still active and unpaid second generation protects the original call, even if the first owner also tried to withdraw it without authority. Paying the second generation later leaves both receipts recoverable. A receipt for another occurrence under the second key cannot pay this one.

At the interruption check, require the receipt list to agree with the recovered journal on the surviving occurrence. The comparison needs no assumption about other entries in that list. While it remains unpaid and its generation has not withdrawn, every phase stays unchanged. The {bpref "shared-gateway-lease-withdrawals"}[gateway] still lacks a deployed subscriber ledger and withdrawal command. A notification inbox receipt alone does not establish the required subscriber effect.
:::

:::theorem "shared-revocation-and-capacity" (parent := "standing-policies") (uses := "shared-withdrawal-replay, authority-history-safety") (lean := "Hydra.SharedAdmission.Ledger.interrupt_holds_iff, Hydra.SharedAdmission.Ledger.safe_history_without_interruption_check")
For every phase, the ledger’s interruption check preserves whether the execution is charged. Capacity accounting alone leaves a separate question open. Does a withdrawal justify revoking this launch?

Two owners register the same call under distinct generations with equal occurrence tokens. The first withdraws and its receipt arrives. Even with permission to interrupt, the ledger keeps the start pending for the second owner.

Follow the same execution key, assignment zero, worker and descriptor from an empty authority through reservation, grant and permission to start. The execution authority alone admits revocation of this unused permission. The resulting quiescent attempt still holds the slot. A separate settlement removes it and preserves capacity safety, even though the ledger would have kept the permission.
:::

:::theorem "shared-start-interruption-order" (parent := "standing-policies") (uses := "shared-receipt-replay, shared-revocation-and-capacity") (lean := "Hydra.SharedAdmission.Ledger.Discharged, Hydra.SharedAdmission.Ledger.replay_empty_iff, Hydra.SharedAdmission.Ledger.replay_start_race, Hydra.SharedAdmission.Ledger.natural_finish, Hydra.SharedAdmission.Ledger.stopping_without_confirmation")
Fix one protected history and a complete closed roster of recorded occurrences. Replay authenticated withdrawal attempts and verified receipts. At the effect, require the receipt list to match the recovered journal for every member. No reason remains exactly when every generation has withdrawn through its owner or has its own receipt. Each receipt survives independently, including for a withdrawn generation.

Start with a pending permission. Compare interruption just before the physical start with interruption just after it, using the same subscriber cut. Lose the start reply in both orders. The phases differ exactly when the execution key and complete dispatch match, interruption is permitted and no reason remains. In that case interruption first prevents the start and leaves the attempt quiescent. Start first leaves it stopping. Otherwise both orders leave it active. All outcomes retain the charge.

After a start, verified natural quiescence before or after the interruption check leaves the attempt quiescent and charged, even if demand remains. Without confirmation, a stopping attempt stays stopping through any finite sequence of execution events, including logical completion and settlement attempts.
:::

:::proof "shared-start-interruption-order"
Apply the replay law to each generation and its occurrence. The edits preserve the original binding and roster. Compare the two start orders on the current phase. Only the guarded revocation distinguishes them. Induct over later events to preserve the stopping phase until confirmation.

In `SharedRealization.lean`, use the grant from a real lease to evaluate both orders in the phase model. A stale pending phase would incorrectly report quiescence after a start. Separately, two generations withdraw after an uncertain executor response. The fixture’s synthetic receiver rejects evidence for the other generation and accepts one late receipt. A replacement controller sees that receipt alone, the pending decision and the original hold.

The typed controller edits demand. An issued call can still start after the final withdrawal. This comparison assumes that an execution authority rechecks the complete cut, binding, permission and phase at the interruption effect. The fixture supplies no physical interruption or external delivery evidence.
:::

:::theorem "closed-subscriber-issuance" (parent := "standing-policies") (uses := "closed-shared-admission, shared-receipt-replay") (lean := "Hydra.Controller.SharedRealization.Group.mayIssue_iff, Hydra.Controller.SharedRealization.Group.empty_prevents_issue")
For a closed group the launch check passes exactly when the call has never been issued and at least one reason remains. With fixed members and accumulating withdrawals and receipts, an empty check rules out every later issue. Reopening a window or adding a subscriber would invalidate that argument.
:::

:::theorem "shared-subscriber-commands" (parent := "standing-policies") (uses := "closed-subscriber-issuance, shared-withdrawal-replay, unary-caller-projection") (lean := "Hydra.Controller.SharedSubscribers.register_iff, Hydra.Controller.SharedSubscribers.withdraw_iff, Hydra.Controller.SharedSubscribers.acknowledge_iff, Hydra.Controller.SharedSubscribers.submit_success_iff, Hydra.Controller.SharedSubscribers.submit_projected, Hydra.Controller.SharedSubscribers.Executor.decision_iff")
The typed controller checks the history, initial grant call and closed roster. Registration requires an authenticated principal, permission to admit the group and standing permission to cancel unused work. A withdrawal must authenticate the registered owner for that generation. A receipt requires the exact generation and occurrence and independent verification of delivery.

Every returned authorization reply has a {bpref "unary-caller-projection"}[projected request and response]. A positive reply requires successful application of that command for the authenticated principal. The executor decision requires one observation that both establishes quiescence and supports the accepted decision for this attempt.
:::

The SQLite adapter for the direct evidenced pool compares the complete subscriber journal at issuance. In `SharedRealization.lean` a replacement withdraws the first subscriber after the tentative claim. Another controller recovers the pending handle for the same held grant. The sibling preserves one Nix build. Losing the start reply leaves its slot charged. An older generation’s completion cannot settle the new attempt. Further replacements recover both receipts independently.

The direct controller assumes one fenced history, exclusive use of the adapter, faithful authentication and evidence providers, and complete compatible one-shot terms. Quiescence must rule out delayed starts. If issuance commits and the executor never observes the call, progress needs independent evidence. The typed controller supplies no public gateway route for these commands.

:::theorem "held-subscriber-withdrawal" (parent := "standing-policies") (uses := "shared-subscriber-commands, shared-gateway-lease-withdrawals") (lean := "Hydra.Controller.SharedSubscribers.authorizeHeld_iff, Hydra.Controller.SharedSubscribers.held_reasons, Hydra.Controller.SharedSubscribers.Service.HeldEdit, Hydra.Controller.SharedSubscribers.Service.withdrawHeld_success, Hydra.Controller.SharedSubscribers.Service.withdrawHeld_projected")
A supervisor can condition a withdrawal on the exact issued dispatch with `Service.withdrawHeld`. A successful reply requires the configured authenticator to return the registered owner of this subscriber generation. It also requires the complete registered scope and initial dispatch. The caller sees the ordered reasons from the accepted edit with exactly this generation removed. Repeating the withdrawal preserves the other generations, including ones with the same occurrence. The edit preserves issuance and independent receipts. A miss carries no observation. After a lost reply, read the subscriber journal before deciding whether to retry.

The proof follows the read and guarded write calls. Under the pinned SQLite transaction semantics, the update compares the entire snapshot, fixed terms, pending winning operation, claimant, assignment, descriptor, launch claim and slot hold together. A conflicting edit can cause a miss. The update only writes subscriber demand. A charged dispatch can still be waiting to start or have finished without settlement.

In `SharedRealization.lean`, one controller withdraws a reason while the Nix builder waits. A suppressed write and a crossed dispatch cannot acknowledge withdrawal. In a separate run the executor loses its start reply. Both generations of one request withdraw while the builder waits. With no reasons left, a replacement still sees a pending result and a charged slot. The builder finishes normally after the fixture opens the gate.

A SQLite trigger then suppresses slot release after the successful result commits. A fresh controller process recovers the exact result, the charge and just the earlier generation’s receipt. The same occurrence on the other generation needs its own receipt. Even after both receipts arrive, an older execution generation, missing confirmation of quiescence or a conflicting result leaves the slot charged. Replaying the exact confirmed success releases it. Repeating that replay preserves both receipts and the result.

This check uses a private local Nix store and synthetic executor and receiver attestations. Withdrawal grants no authority to stop a worker. The fixture does not establish physical interruption or external delivery.
:::

:::theorem "subscriber-issuance-cut" (parent := "standing-policies") (uses := "held-subscriber-withdrawal, closed-subscriber-issuance, shared-subscriber-commands") (lean := "Hydra.Controller.SharedSubscribers.Service.Cut, Hydra.Controller.SharedSubscribers.Service.Cut.reasons, Hydra.Controller.SharedSubscribers.Service.Cut.Extends, Hydra.Controller.SharedSubscribers.Service.Applied, Hydra.Controller.SharedSubscribers.Service.Edit, Hydra.Controller.SharedSubscribers.Service.Aligned, Hydra.Controller.SharedSubscribers.Service.opened, Hydra.Controller.SharedSubscribers.Service.withdraw_success, Hydra.Controller.SharedSubscribers.Service.Issued, Hydra.Controller.SharedSubscribers.Service.issue_success, Hydra.Controller.SharedSubscribers.Service.Issued.not_after_empty, Hydra.Controller.SharedSubscribers.Service.ReadCut, Hydra.Controller.SharedSubscribers.Service.cancelUnused_issued, Hydra.Controller.SharedSubscribers.Service.Settled, Hydra.Controller.SharedSubscribers.Service.cancelUnused_success, Hydra.Controller.SharedSubscribers.Service.last_withdrawal, Hydra.Controller.SharedSubscribers.Service.Inspected, Hydra.Controller.SharedSubscribers.Service.Reconciled, Hydra.Controller.SharedSubscribers.Service.reconcile_success")
Can a tentative claim still launch when the last subscriber withdraws? The direct SQLite controller opens the registered roster in order. A successful ordinary withdrawal authenticates the owner for that generation. The accepted edit removes exactly that key from remaining demand and preserves all receipts and the issuance bit. A returned lease requires a positive claim check and a successful update from an unissued snapshot with a live reason.

Assume faithful pinned transactions on one fenced history and exclusive use of the subscriber adapter. Order the accepted edits on that history. Keep members and execution fixed, withdrawals and receipts growing, and issuance irreversible. If the withdrawal leaves no reason, issuance cannot follow it, even from an older pending handle. If both succeed, issuance won first. Every later read on that history then prevents unused cancellation, including while the executor’s start reply is uncertain.

Successful unused cancellation requires an empty, unissued read. Successful executor reconciliation of issued work requires the configured executor’s inspection of the matching attempt. The same evidence must pass quiescence and decision checks. Both paths require the resolver to pass its commit or replay check and the release call to return for that assignment. A repeated release can report no change.
:::

:::proof "subscriber-issuance-cut"
The retry loop retains an erased witness to a successful iteration. Invert that read and conditional write to recover the accepted snapshot edit. Apply the owner filter and the closed-group issuance rule. The launch claim check precedes the subscriber write. Keeping that claim valid between them requires the protected adapter history. The order on cuts does not authenticate that history.

In `SharedRealization.lean`, two generations share a request number and occurrence. A test receiver supplies a receipt for the first. A different owner cannot withdraw the second. Pause SQLite before the issuance update and let the last owner withdraw. The stale update reports a conflict, the retry sees no demand and the controller cancels the unused grant and releases the slot without starting. Pause instead after commit but before the reply. The same withdrawal now leaves issuance intact. The executor is called once after demand disappears and its reply is lost. A replacement sees the charge until the fixture confirms quiescence. Both orders preserve the first receipt and reject a second launch from a stale handle. The fixture controls the executor and receiver. Physical interruption and external delivery need separate evidence.
:::

:::theorem "unused-subscriber-cancellation" (parent := "standing-policies") (uses := "subscriber-issuance-cut") (lean := "Hydra.Controller.SharedSubscribers.Service.Bound, Hydra.Controller.SharedSubscribers.Service.opened_authorized, Hydra.Controller.SharedSubscribers.Service.Cut.Step, Hydra.Controller.SharedSubscribers.Service.withdrawal_step, Hydra.Controller.SharedSubscribers.Service.HeldEdit.step, Hydra.Controller.SharedSubscribers.Service.Verified, Hydra.Controller.SharedSubscribers.Service.receipt_step, Hydra.Controller.SharedSubscribers.Service.Issued.step, Hydra.Controller.SharedSubscribers.Service.Cut.unused_through, Hydra.Controller.SharedSubscribers.Service.cancelUnused_effect, Hydra.Controller.SharedSubscribers.Service.Cancelled, Hydra.Controller.SharedSubscribers.Service.Observed, Hydra.Controller.SharedSubscribers.Service.ResolvedUnused, Hydra.Controller.SharedSubscribers.Service.cancelled_authorized")
The direct SQLite controller fixes the submitted roster for one initial execution. Opening it checks the registrar, the policy’s permission to cancel unused work for the lifetime of the group, the exact grant request and the pool history identity. Assume trustworthy authentication, a complete roster of compatible subscribers and a stable policy. Restrict edits to authorized controllers. Its raw group operations do not check credentials.

Consider a successful unused cancellation inside this controller. Its initial journal read found no outstanding reason and no issued lease. The resolver for the admitted attempt reported a commit or an existing decision, followed by a release call for that assignment. Release can report no change.

Assume that the journal, launch claim and reservation follow one fenced history with faithful transactions. Include every committed subscriber edit between that read and the effect, even after a lost reply. Withdrawals and receipts can only remove reasons. Issuance requires a live reason in the compared snapshot. Thus every intervening cut remains empty and unissued. This argument uses the sealed roster and the order of edits. There is no second subscriber read inside the resolver.

In `SharedRealization.lean` the fixture pauses the reply to that read. The same group refuses an extra member. A replacement repeats a withdrawal and records another receipt before the cancellation settles. Both receipts survive. In a separate run, the fixture restores an older subscriber snapshot under the same history identity. A reason returns and an old handle obtains a lease. A fresh cancellation refuses, yet the paused one settles and frees the slot. This rollback violates the history premise. Neither run stops an executor.
:::

:::theorem "offered-subscriber-prevention" (parent := "standing-policies") (uses := "prelaunch-winner, subscriber-issuance-cut, held-subscriber-withdrawal") (lean := "Hydra.Controller.SharedSubscribers.Handoff.binding, Hydra.Controller.SharedSubscribers.Handoff.choose_iff, Hydra.Controller.SharedSubscribers.Handoff.exclusive, Hydra.Controller.SharedSubscribers.Service.Offered, Hydra.Controller.SharedSubscribers.Service.offer_success, Hydra.Controller.SharedSubscribers.Service.Chosen, Hydra.Controller.SharedSubscribers.Service.Chosen.begin_live, Hydra.Controller.SharedSubscribers.Service.prevent_success, Hydra.Controller.SharedSubscribers.Service.prevent_projected, Hydra.Controller.SharedSubscribers.Service.Started, Hydra.Controller.SharedSubscribers.Service.StartError, Hydra.Controller.SharedSubscribers.Service.beginOffered_success, Hydra.Controller.SharedSubscribers.Service.beginOffered_error, Hydra.Controller.SharedSubscribers.Service.PreventedSettlement, Hydra.Controller.SharedSubscribers.Service.recoverPrevented_success")
Can a supervisor still prevent a delayed start after issuance? In the direct SQLite controller, use `Service.offer` to issue without giving a producer permission to launch. The offer requires a live reason. It competes with ordinary issuance. If an ordinary lease wins first, the supervisor cannot prevent it.

For a successful offer, `beginOffered` and `prevent` compete for a single decision on the exact attempt. A fresh Begin requires a live occurrence in the snapshot accepted by the same write. Once withdrawal or payment removes the last reason, even a delayed Begin that previously saw live demand must fail. If Begin won first, the producer can still start after the last withdrawal. Read `handoff` after a lost reply.

Prevention requires the separate standing permission `Policy.preventOffered`, disabled by default, and an empty set of reasons at the accepted edit. An empty offer without that permission stays pending and charged until an authorized supervisor intervenes. A miss gives no authority.

Both winners retain the charge. After prevention, `recoverPrevented` requires an issued, empty journal with the prevention decision and resolves cancellation before calling release. A producer still needs independent quiescence and accepted evidence through `reconcile`. No command here interrupts running work.
:::

:::proof "offered-subscriber-prevention"
Apply the first-binding rule to the issued offer. The controller compares the original snapshot, including the handoff, against the pinned history, fixed group terms, pending request, winning dispatch, launch claim and charge. Assume faithful transactions on one fenced history, a fixed permission policy and exclusive use of this adapter. The occurrence justifying Begin was present at every earlier cut because the roster is fixed and withdrawals and receipts accumulate. Subscriber edits preserve the handoff. Each winner excludes both later creations. This gives never-start evidence only if every physical launch obeys the winning permission.

Before relying on the live-demand check, fence earlier controller versions and their in-flight writes. They can read the same journal and create a producer without checking demand. Retain prior producer decisions and ordinary leases even when their subscribers have all withdrawn.

In `SharedRealization.lean` pause Begin after reading a live offer. In one run the final owner withdraws. In another a producer wins while demand is unchanged. The paused command must miss both times. A separate run pays the last occurrence without withdrawing its generation. With no live reason, Begin fails even before prevention. A replacement replays cancellation after a suppressed release. When Begin wins first, the final owner withdraws before the fixture starts work. A lost start reply leaves the producer charged until confirmed success.
:::

:::theorem "shared-work-cancellation" (parent := "standing-policies") (uses := "offered-subscriber-prevention, unused-subscriber-cancellation, shared-start-interruption-order, held-subscriber-withdrawal, shared-subscriber-commands, shared-revocation-and-capacity, shared-withdrawal-replay, shared-gateway-lease-withdrawals, shared-work-recovery, shared-work-recovery-suffixes, shared-work-stop-window, managed-use-drain") (tags := "open-obligation")
*Open obligation.* Verify owner authentication, immutable terms, complete sharing and rechecks at the effect. Before revoking because subscribers withdrew, match the exact execution, check permission and establish that no live reason remains. A worker can finish naturally while demand remains. Settlement still requires evidence of quiescence. The {bpref "shared-gateway-lease-withdrawals"}[acquired lease comparison] requires a protected subscriber history and an independent phase observation. A {bpref "exact-prepared-proposal-retirement"}[retired grant proposal] alone cannot establish that all subscriber claims have lapsed. Recovery must preserve grant attribution on late reports, subscriber retry keys, accepted evidence, acknowledgments and all live reasons. An authenticated withdrawal still needs separate evidence of stopped use before ending a {bpref "managed-use-drain"}[consumer hold]. Justify interruption, publication removal, window freshness, continuous retention and eventual delivery separately.
:::

## Dispatch and delivery

:::group "dispatch-and-delivery"
Dispatch and delivery
:::

:::definition "dispatch-obligation" (parent := "dispatch-and-delivery") (lean := "Hydra.Delivery.Journal, Hydra.Delivery.Journal.pending, Hydra.Delivery.Journal.record, Hydra.Delivery.Journal.acknowledge, Hydra.Delivery.Journal.candidates")
An occurrence identity fixes meaning and destination across retries. Acknowledging an unknown identity has no effect. Wake-ups suggest candidates. Journal reads determine their status.
:::

:::theorem "recoverable-dispatch" (parent := "dispatch-and-delivery") (uses := "dispatch-obligation") (lean := "Hydra.Delivery.Journal.record_acknowledge_comm, Hydra.Delivery.Journal.candidates_cover_iff, Hydra.Delivery.no_record_from_pending")
`Outstanding = committed ∖ acknowledged`. Recording and acknowledging commute on disjoint identities.
At one journal observation, reconciliation finds all outstanding occurrences iff the hints cover them.
The difference alone loses replay information. Fresh and acknowledged identities are both absent. Recording should add only the fresh one.
:::

:::theorem "independent-notification-orders" (parent := "dispatch-and-delivery") (uses := "recoverable-dispatch") (lean := "Hydra.KeyedUpdate.foldl_eq_of_permutation")
Each accepted command reads and changes only its own journal entry. With at most one distinct command per identity, every batch permutation yields the same journal. Identical repetitions are allowed. Different authorities may host the entries.
With complete pending inventory and independent receipt evidence, hints may reorder the sweep without changing its final journal. Scheduling, receiver effect order and uncertain acknowledgments require separate contracts.
:::

:::theorem "exactly-once-recovery-counterexample" (parent := "dispatch-and-delivery") (uses := "recoverable-dispatch") (lean := "Hydra.Delivery.no_exactly_once_from_recovered_pending")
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

:::theorem "aligned-memory-samples" (parent := "resource-accounting") (lean := "Hydra.EvaluationCost.observeSampledPeak_eq_some_iff, Hydra.EvaluationCost.observeSampledPeak_eq_none_iff, Hydra.EvaluationCost.sampledPeak_split, Hydra.EvaluationCost.sampledPeak_add_le, Hydra.EvaluationCost.same_individual_peaks_different_overlap")
A sample peak is an attained upper bound. Adjacent windows of one gauge compose by maximum. For simultaneous scopes with aligned samples and disjoint charges, the sum of peaks bounds the aggregate peak but need not equal it.
:::

Identify a phase observation by physical execution and position or interval. Delivery retries keep that identity. Reruns have distinct observations. Compare retained profiles under compatible inputs, workers and accounting. Sampling, truncation and gaps limit forecasts. Independent evidence can support admission without history.

:::theorem "precedence-constrained-budget" (parent := "resource-accounting") (lean := "Hydra.Scheduler.BudgetSelection.check_eq_true_iff, Hydra.Scheduler.BudgetSelection.Closed.mem_of_prerequisite_chain, Hydra.Scheduler.BudgetSelection.Fits.finite_estimate, Hydra.Scheduler.BudgetSelection.Fits.least_closure, Hydra.Scheduler.BudgetSelection.estimatedWork_union_add_inter, Hydra.Scheduler.BudgetSelection.shared_prerequisite_example")
The checker requires all requested tasks and their transitive prerequisites. Each included task needs a known prerequisite row and a finite estimate. Count each scoped task once and check the total against the budget.

Fix the graph, estimates and requirements. If one proposal fits, the tasks reachable from the requirements form the smallest closed proposal containing them. It fits the same budget and costs no more than any closed proposal covering the requirements. Extra tasks with zero cost can tie. A cycle can pass the check. Finding a proposal, choosing providers and establishing a feasible launch order remain separate tasks.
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

:::theorem "realization-registration-replay" (parent := "scheduling") (uses := "realization-intent-registration") (lean := "Hydra.Realization.Registration.State.Valid, Hydra.Realization.Registration.State.valid_empty, Hydra.Realization.Registration.State.ensure_fresh, Hydra.Realization.Registration.State.ensure_replay, Hydra.Realization.Registration.State.ensure_conflict, Hydra.Realization.Registration.State.ensure_exhausted, Hydra.Realization.Registration.State.binding_preserved, Hydra.Realization.Registration.State.ensure_preserves_valid, Hydra.Realization.Registration.State.last_id_then_exhausted, Hydra.Realization.Registration.distinct_jobs_and_selections")
From empty, bindings persist and distinct origins receive distinct keys.

* Fresh origin. Allocate within configured and representable bounds or refuse on exhaustion.
* Same origin, ordinal and evidence. Replay the key even at exhaustion.
* Changed ordinal or evidence. Report conflict and preserve the binding.
Two outputs from one report get distinct keys, as do `["ci.job"]` and `["ci", "job"]`. Changing the first ordinal turns replay into conflict.
:::

Recovery can find registration before reservation or assignment. Account for that interruption. Withdrawal may end current demand without erasing intent. Dispatch still needs demand, eligibility, allocation and authority. Output claims require a {bpref "realization-witness"}[realization witness] and any required destination observations.

## Capacity and reservations

:::definition "scoped-capacity" (parent := "scheduling") (lean := "Hydra.Capacity.load, Hydra.Capacity.withinCapacity, Hydra.Capacity.withinCapacity_iff")
At one observation, each {ref "design-charges"}[resource limit] bounds the sum of charges over the finite set of allocations. One allocation can charge worker and pool. Reservation policy may count pending grants. Physical limits must include replaced attempts still consuming resources.
:::

:::theorem "scoped-capacity-composition" (parent := "scheduling") (uses := "scoped-capacity") (lean := "Hydra.Capacity.load_union, Hydra.Capacity.load_union_add_load_inter, Hydra.Capacity.withinCapacity_union_iff_of_disjoint_support, Hydra.Capacity.withinCapacity_union_iff_of_disjoint_support_over_baseline")
For charges in an additive commutative monoid, the loads of the union and intersection of two finite allocation sets sum to the two original loads. Loads on disjoint sets therefore add.
For canonically ordered charges, take fresh, mutually disjoint batches with disjoint resource support. Checking each against the same baseline is equivalent to checking their union with that baseline counted once.
:::

:::theorem "capacity-projection-counterexamples" (parent := "scheduling") (uses := "scoped-capacity-composition") (lean := "Hydra.Capacity.shared_last_slot_counterexample, Hydra.Capacity.same_peak_different_fit, Hydra.Capacity.disjoint_machines_share_quota")
* Two unit allocations each fit one free slot but compete for it.
* Equal individual peaks allow staggered or simultaneous use. Only the first may fit.
* Placements on different machines can jointly exceed a shared quota despite passing separate checks.
:::

:::theorem "named-capacity-headroom" (parent := "scheduling") (uses := "scoped-capacity") (lean := "Hydra.Capacity.withinCapacity_insert_iff_headroom")
For a fresh allocation, prospective capacity holds iff each demand fits `limit − load` in signed arithmetic. A bounded backend can avoid forming the prospective sum.
:::

:::theorem "conservative-phase-envelope" (parent := "scheduling") (uses := "scoped-capacity, aligned-memory-samples, capacity-projection-counterexamples") (lean := "Hydra.PhaseEnvelope.envelope, Hydra.PhaseEnvelope.withinCapacity_of_envelope, Hydra.PhaseEnvelope.envelope_iff_independent_phases, Hydra.PhaseEnvelope.correlated_phases_can_fit")
At one cut, sum each allocation’s maximum phase bound per resource. The envelope bounds actual load if each actual phase is covered and obeys its bound. With nonempty independent phase choices the envelope equals the largest sum of bounds. Joint constraints can lower it. Two allocations can each burst to three but only alongside a charge of one. Four then suffices despite a marginal sum of six.

An interval guarantee needs coverage at every cut, including delays, stalls and memory retained during freezes. Running-time profiles inform placement. Future overlap and limits require separate justification.
:::

:::theorem "finite-scoped-capacity-check" (parent := "scheduling") (uses := "scoped-capacity") (lean := "Hydra.Capacity.checkWithinCapacity, Hydra.Capacity.checkWithinCapacity_eq_true_iff")
For finite resources and decidable charge comparisons, the Boolean check accepts iff every load fits its limit.
:::

:::definition "scoped-reservation" (parent := "scheduling") (uses := "scoped-capacity, finite-scoped-capacity-check") (lean := "Hydra.Reservation.State, Hydra.Reservation.Proposal, Hydra.Reservation.State.admissible, Hydra.Reservation.State.reserve")
In policy context `C` with held set `H`, a claim for identities `B` is admissible iff

* identities are distinct and fresh against `H`,
* current authorization and eligibility permit the proposal, and
* `H ∪ B` fits the limits.
:::

:::theorem "reservation-capacity-preservation" (parent := "scheduling") (uses := "scoped-reservation") (lean := "Hydra.Reservation.State.reserve_succeeds_iff, Hydra.Reservation.State.reserve_state_of_success, Hydra.Reservation.State.reserve_unchanged_of_rejection, Hydra.Reservation.State.reserve_preserves_capacity, Hydra.Reservation.State.reserve_cannot_both_succeed, Hydra.Reservation.shared_last_slot_rechecked")
A proposal succeeds iff admissible, yielding `(C, H ∪ B)`. Refusal preserves `(C, H)`. Both preserve capacity from a feasible state. If two proposals together exceed a limit, at most one succeeds in sequence. Either can win the last slot.
:::

:::theorem "atomic-reservation-and-grant" (parent := "scheduling") (uses := "reservation-capacity-preservation, current-dispatch-recovery") (lean := "Hydra.ReservedGrant.State.reserveGrant, Hydra.ReservedGrant.State.fresh_grant_installs, Hydra.ReservedGrant.State.reserveGrant_preserves_capacity, Hydra.ReservedGrant.State.retry_after_comparison, Hydra.ReservedGrant.State.split_write_counterexample")
* Fresh success installs allocation and dispatch together. Separate writes expose a crash gap in either order.
* Exact replay returns the same receipt without changing allocations or dispatch.
* Reservation refusal leaves the operation retryable.
* Assignment refusal records a receipt without charge.
:::

:::theorem "reserved-evidence-settlement" (parent := "scheduling") (uses := "atomic-reservation-and-grant, evidenced-terminal-history") (lean := "Hydra.ReservedEvidence.State.resolve_forget, Hydra.ReservedEvidence.State.settle_resolve_commute, Hydra.ReservedEvidence.State.conflicting_evidence_preserves_state")
Erasing evidence commutes with guarded resolution and preserves inventory. Given independently justified exact physical settlement, settlement and resolution commute in state and receipts. A conflicting reference changes neither state component. Logical completion alone cannot justify settlement.
:::

:::theorem "settled-attempt-succession" (parent := "scheduling") (uses := "reserved-evidence-settlement") (lean := "Hydra.ReservedEvidence.State.successor_before_result, Hydra.ReservedEvidence.State.result_before_successor")
After independently justified settlement, the original assignment can still be pending. Compare a fresh, admissible grant against that assignment in the same request generation. Its only requested allocation is the next assignment’s slot.

* If the authorized result commits first, the comparison records rejection and preserves the exact decision and inventory.
* If the grant wins first, it installs the next dispatch and its slot together. The old proposal is stale.

Both orders preserve prior receipts. Replaying the comparison leaves the state unchanged. The SQLite fixture in `lean-tests/control/ReservedEvidence.lean` exercises both orders without launching a worker. The proofs assume the old hold is absent. A caller must justify release through a join or equivalent exclusion covering delegated work. An unreachable worker supplies no such evidence. Each provider still needs to establish both the physical exclusion and the correspondence of its transactions to these comparisons.
:::

## Concurrent grants and lost replies

:::theorem "ambiguous-grant-retry" (parent := "scheduling") (uses := "atomic-reservation-and-grant") (lean := "Hydra.GrantProposal.Call, Hydra.GrantProposal.State.retry_after_unsettled_history, Hydra.GrantProposal.State.retry_recovers_record, Hydra.GrantProposal.refreshing_expected_conflicts")
Persist generation, operation identity, expected assignment, claimant and descriptor before calling. If recorded, an exact retry retrieves the receipt without change. If the original expected no assignment and won, substituting its now-current assignment on retry conflicts.
:::

:::definition "concurrent-grant-history" (parent := "scheduling") (uses := "atomic-reservation-and-grant, ambiguous-grant-retry") (lean := "Hydra.ConcurrentGrants.Invocation, Hydra.ConcurrentGrants.Schedule, Hydra.ConcurrentGrants.Agrees, Hydra.ConcurrentGrants.Admits, Hydra.ConcurrentGrants.grant")
Fix one authority, initial reservations and receipts, charging and admission policies, and all interacting resources. In a finite interval containing only grant calls each invocation, including a retry, has a distinct start. Any reply follows or coincides with its start.

One sequential replay must explain all observed replies and the required final observation. Include every answered invocation once and any subset of unanswered invocations once. Respect `reply(i) < start(j) ⇒ i precedes j`. Equal endpoints may overlap.
:::

:::theorem "grant-history-capacity" (parent := "scheduling") (uses := "concurrent-grant-history") (lean := "Hydra.ConcurrentGrants.Schedule.occurrences, Hydra.ConcurrentGrants.grants_preserve_capacity")
Valid orders omit no answered call, invent no call and repeat no start. Every prefix preserves capacity from feasible initial holds.
:::

:::theorem "last-slot-history" (parent := "scheduling") (uses := "grant-history-capacity") (lean := "Hydra.ConcurrentGrants.LastSlot.first_can_win, Hydra.ConcurrentGrants.LastSlot.second_can_win, Hydra.ConcurrentGrants.LastSlot.separate_successes_not_joint, Hydra.ConcurrentGrants.LastSlot.separate_observations_not_joint")
For two generations competing for one slot, either can win overlapping calls. No order admits both successes. Two missing replies permit no charge or either single charge. Combining the two possible wins exceeds capacity.
:::

:::theorem "unanswered-grant-history" (parent := "scheduling") (uses := "concurrent-grant-history, ambiguous-grant-retry") (lean := "Hydra.ConcurrentGrants.LastSlot.lost_reply_and_retry, Hydra.ConcurrentGrants.LastSlot.later_pending_cannot_explain_refusal, Hydra.ConcurrentGrants.LastSlot.mismatched_retries")
An earlier unanswered grant can explain a one-slot refusal. A call started after that refusal cannot. Exact retry recovers the original assignment with one charge and a pending dispatch. Changed work conflicts. Changed claimant gives a mismatch. Both preserve state.
:::

## Placement and admission
%%%
tag := "design-placement"
%%%

Two alternatives can each fit the last slot in the same {ref "placement-snapshots"}[snapshot]. They cannot both take it. The {ref "reservation-grant-protocol"}[grant protocol] arbitrates.

:::definition "placement-feasibility" (parent := "scheduling") (uses := "scoped-reservation") (lean := "Hydra.Scheduler.Placement.WorkItem, Hydra.Scheduler.Placement.Plan, Hydra.Scheduler.Placement.Feasible, Hydra.Scheduler.Placement.Valid")
A valid plan selects offered placements at most once per work identity. Feasibility replays allocations in order from one snapshot. Each step requires admissibility in the preceding state.
:::

:::theorem "placement-feasibility-composition" (parent := "scheduling") (uses := "placement-feasibility") (lean := "Hydra.Scheduler.Placement.feasible_append_iff, Hydra.Scheduler.Placement.Feasible.withinCapacity")
Replay of concatenation equals relational composition through one intermediate state and preserves capacity from feasible inputs. Check offer membership and work uniqueness across the whole plan.
:::

:::theorem "finite-placement-validation" (parent := "scheduling") (uses := "placement-feasibility, placement-feasibility-composition") (lean := "Hydra.Scheduler.Placement.plan_valid, Hydra.Scheduler.Placement.validate_iff")
A batch passes exactly when it selects distinct work identities and each selection is offered and admissible after prior simulated reservations. The finite planner satisfies this rule by taking the first fitting offer per identity in input order.
:::

:::theorem "snapshot-placement-validation" (parent := "scheduling") (uses := "finite-placement-validation, placement-snapshot-interface") (lean := "Hydra.Scheduler.Snapshot.Valid, Hydra.Scheduler.Snapshot.validate_iff, Hydra.Scheduler.Snapshot.plan_valid, Hydra.Scheduler.Snapshot.validate_selections, Hydra.Scheduler.Snapshot.validate_capacity")
The caller supplies a coherent inventory of local and shared limits, held charges, ordered evaluation or realization requests and eligible offers. The caller includes unsettled superseded assignments in held load.

Acceptance is equivalent to a well-formed snapshot, matching reply identifier and valid allocation starting from held load. Successful reference plans pass. Selected request IDs are distinct and each kind, machine and demand matches its offer. For every resource, held plus selected charges stay within its limit. Grant admission rechecks current eligibility and capacity.
:::

:::theorem "validated-placement-grant" (parent := "scheduling") (uses := "placement-feasibility, atomic-reservation-and-grant") (lean := "Hydra.PlacementAuthority.fresh_grant_of_valid_choice")
A single valid current offer supplies the placement premise for that exact call. The authority must establish operation freshness and successful assignment comparison in the same state.
:::

:::theorem "stale-placement-race" (parent := "scheduling") (uses := "validated-placement-grant, ambiguous-grant-retry, capacity-projection-counterexamples") (lean := "Hydra.PlacementAuthority.competing_grant_refused_of_overload, Hydra.PlacementAuthority.independent_last_slot_plans")
After a fresh commit, a competing fresh call exceeding the remaining capacity receives reservation refusal. The dispatch persists. No refusal receipt is recorded.
Either of two generations prepared against one empty slot can win. The winner recovers a lost reply by exact replay. The loser can retry its unchanged submission.

Require one shared scope and transition. Physical accounting needs the {bpref "worker-execution-refinement"}[execution correspondence].
:::

## Permission to launch
%%%
tag := "design-worker-execution"
%%%

:::group "launch-and-settlement"
Launch authority and settlement
:::

The {ref "worker-control-protocol"}[worker protocol] must account for exercisable starts before reusing capacity.

:::theorem "unit-capacity-for-physical-attempts" (parent := "launch-and-settlement") (uses := "reservation-capacity-preservation") (lean := "Hydra.ExecutionAdmission.active_card_le, Hydra.ExecutionAdmission.shared_allocation_counterexample")
An injection from active attempts to held unit allocations transfers the capacity bound. Two starts for the same assignment can name one valid hold and violate it. Admission must establish injectivity even on retries.
:::

:::theorem "settlement-covers-pending-starts" (parent := "launch-and-settlement") (uses := "unit-capacity-for-physical-attempts") (lean := "Hydra.ExecutionAdmission.start_preserves_accounting, Hydra.ExecutionAdmission.erase_preserves_coverage_iff, Hydra.ExecutionAdmission.active_only_exclusivity_counterexample, Hydra.ExecutionAdmission.pending_launch_counterexample")
Count active attempts and exercisable starts together. Start transfers one occurrence between them, preserving exclusive accounting. From a covered state, release preserves coverage iff neither set refers to that allocation. Counting only active work permits duplicate authorization or premature release. Queued candidates can compete when permission is issued.
:::

:::definition "worker-execution-authority" (parent := "launch-and-settlement") (uses := "settlement-covers-pending-starts") (lean := "Hydra.WorkerExecution.Phase, Hydra.WorkerExecution.Phase.advance, Hydra.WorkerExecution.Phase.outstanding")
Fix a reservation and execution identity. Begin issues pending permission. Start consumes it. Revocation blocks future starts. Active execution needs trusted quiescence evidence. Settlement releases the reservation and keeps the identity retired.
:::

:::theorem "worker-start-replay" (parent := "launch-and-settlement") (uses := "worker-execution-authority") (lean := "Hydra.WorkerExecution.Phase.retry_without_prior_start, Hydra.WorkerExecution.Phase.lost_start_reply_repeat, Hydra.WorkerExecution.Phase.no_second_start, Hydra.WorkerExecution.Phase.delayed_start_after_retirement")
A lost call leaves a pending permission available for its first start. After a lost reply to an effective start, retry during activity observes the existing execution.
Each finite history admits at most one start for that identity. Further begins, completion observations and settlement cannot revive a retired identity.
:::

:::theorem "live-grant-history" (parent := "launch-and-settlement") (uses := "atomic-reservation-and-grant, ambiguous-grant-retry") (lean := "Hydra.GrantAuthorization.Event, Hydra.GrantAuthorization.step, Hydra.GrantAuthorization.Independent, Hydra.GrantAuthorization.Live, Hydra.GrantAuthorization.live_through_history, Hydra.GrantAuthorization.Live.load_eq, Hydra.GrantAuthorization.Live.fresh_disjoint")
After a fresh successful grant, allow exact retries, other generations’ grant attempts and releases disjoint from the original allocations. Every finite such history preserves the receipt, pending dispatch, context and original holds, even under contention.

In the original context, total load equals original plus remaining load per resource. Fresh successes use disjoint identities.
:::

:::theorem "grant-authorized-start" (parent := "launch-and-settlement") (uses := "live-grant-history, worker-start-replay") (lean := "Hydra.GrantAuthorization.start, Hydra.GrantAuthorization.started_live, Hydra.GrantAuthorization.interference_blocks_start")
The conservative start guard requires a fresh successful grant, nonempty allocations and the intervening history of exact retries, other generations’ grants and disjoint releases. Charges may be zero. Release and reuse of a watched allocation blocks start, as does any different call for that generation, even a refused replacement. Success consumes pending permission with dispatch and holds intact.
:::

:::theorem "grant-reuse-and-replacement" (parent := "launch-and-settlement") (uses := "grant-authorized-start") (lean := "Hydra.GrantAuthorization.competing_grants")
In a two-slot pool, another generation may take and release its own slot. Original replay preserves start permission. Reusing a released original slot instead can leave its receipt, pending dispatch and allocation visible again. Both dispatches cite one allocation. The release bars the old start.

Replacement can leave both allocations held. Replay returns assignment zero while one is current. Zero cannot start.
:::

:::theorem "grant-replay-without-charge" (parent := "launch-and-settlement") (uses := "bounded-prepared-grant-progress, live-grant-history") (lean := "Hydra.GrantAuthorization.replay_without_charge")
A grant can win a slot, lose its reply and lose its hold before replay. The pending dispatch and recovered assignment then coexist with zero allocations.
:::

## Settlement, pause and resumption

:::theorem "worker-settlement-quiescence" (parent := "launch-and-settlement") (uses := "worker-execution-authority, evidenced-terminal-history") (lean := "Hydra.WorkerExecution.Phase.completion_keeps_phase, Hydra.WorkerExecution.Phase.revoke_active_retains_capacity, Hydra.WorkerExecution.Phase.settle_releases_iff, Hydra.WorkerExecution.observed_outstanding_capacity")
Completion evidence preserves phase and holds. Revoking active work prevents new starts but keeps the charge until quiescence. Only quiescent work can settle a charged hold.
The unit bound transfers through two injections, from active attempts and exercisable starts to outstanding execution identities, then to counted holds.
:::

:::theorem "worker-replacement-settlement" (parent := "launch-and-settlement") (uses := "worker-start-replay, worker-settlement-quiescence") (lean := "Hydra.WorkerRecovery.Observation.adoptable_iff, Hydra.WorkerRecovery.confirm_wrong_attempt, Hydra.WorkerRecovery.confirm_preserves_attempt, Hydra.WorkerRecovery.stale_confirmation_after_install, Hydra.WorkerRecovery.recovery_releases_iff, Hydra.WorkerRecovery.recovery_release_sound, Hydra.WorkerRecovery.consumed_permission_remains_held, Hydra.WorkerRecovery.partial_empty_inventory_counterexample")
Adoption requires positive observation of the exact execution. Release requires a closed launch boundary and current quiescence evidence covering all activity and permissions for the retained attempt at the effect. Stale, incomplete or other-attempt evidence preserves the hold, even within one epoch.
:::

:::theorem "routed-worker-quiescence" (parent := "launch-and-settlement") (uses := "worker-replacement-settlement") (lean := "Hydra.WorkerRecovery.RoutedQuiescence.NoNewOutstanding, Hydra.WorkerRecovery.RoutedQuiescence.quiet_persists, Hydra.WorkerRecovery.RoutedQuiescence.quiet_of_closed_routes, Hydra.WorkerRecovery.RoutedQuiescence.staggered_quiet_without_fences")
Fences preventing new occurrences keep observed scopes quiet. If those scopes cover every occurrence at settlement, no work or start right remains. Without fencing, exact empty reads at different times can miss a late permission in an earlier scope.
:::

:::theorem "paused-hold" (parent := "launch-and-settlement") (uses := "managed-worker-recovery-traces") (lean := "Hydra.Usage.Pause.retained, Hydra.Usage.Pause.omitted_pause")
With complete coverage and faithful retained evidence at recovery’s end, suspended live work keeps its hold and cannot reuse its consumed permission. Runnable-only inventory can omit it, allowing false quiescence and settlement.
:::

:::theorem "paused-resumption" (parent := "launch-and-settlement") (uses := "paused-hold, paused-accounting") (lean := "Hydra.Usage.Pause.requested, Hydra.Usage.Pause.Responsive, Hydra.Usage.Pause.suspension_bound, Hydra.Usage.Pause.resume_or_abandon, Hydra.Usage.Pause.eligible_bound, Hydra.Usage.Pause.renewal_starves")
Use one bounded suspension window per invocation. Early clearing may shorten it. Assume each physical suspension tick has a request within the preceding response lag `L`. After expiry plus `L`, the same recovery conditions imply absence or eligibility with the hold intact. Absence cannot settle other work. Aligned suspension accounting excludes at most `budget + L` ticks from elapsed time.

Renewing one tick on every restart permits perpetual suspension even at zero lag. The Linux arbiter relies on independently scheduled watchdog service, exclusive freezer control and physical thaw within the modeled lag. CPU service and completion require further guarantees.
:::

:::theorem "worker-execution-refinement" (parent := "launch-and-settlement") (uses := "grant-reuse-and-replacement, grant-replay-without-charge, worker-settlement-quiescence, worker-replacement-settlement, routed-worker-quiescence, joint-worker-alias-fence, paused-hold") (tags := "open-obligation")
*Open obligation.* Keep one execution identity across retries and replacement through settlement. Atomically validate grant, intervening history and charges at start. Give every outstanding run or start right a distinct charge covering delegated work. For each {bpref "remote-execution-boundary"}[remote executor], establish {bpref "remote-run-accounting"}[one launch history across aliases] and {bpref "remote-executor-retirement"}[admission and route fences] in the {bpref "remote-executor-correspondence"}[deployment]. Require release evidence covering all consuming descendants and a recovery inventory matching unsettled holds and pending rights across failures. Keep charges while work is suspended. {bpref "paused-resumption"}[Timely resumption] requires additional service conditions.
:::

:::proof "worker-execution-refinement" (uses := "managed-nix-lifetime")
Relate each permission decision and recovery observation to one protected history with the same grant and execution identity. Show that repeated admissible handoffs preserve the outstanding charge and that a release prevents further entry and covers every earlier launch and its delegates. The {bpref "managed-nix-claim-entry"}[managed Nix entry] and {bpref "scoped-worker-recovery-sweep"}[recovery sweep] are evidence for particular adapters.

For {bpref "named-staged-task"}[staged dispatch], distinguish a claim, posting a task and exercising permission at the actual execution boundary. For {bpref "managed-nix-lifetime"}[managed children], pair the physical start with the authorized invocation. Establish the {bpref "managed-nix-disposition"}[source of any join record] and show every surviving descendant keeps the launch charged. A wrapper exit or recovered result alone cannot justify release.
:::

## Authority and capacity in one history

:::definition "authority-and-capacity" (parent := "launch-and-settlement") (uses := "request-resolution, guarded-completion-history, scoped-reservation, worker-settlement-quiescence") (lean := "Hydra.ExecutionAuthority.Attempt, Hydra.ExecutionAuthority.Policy, Hydra.ExecutionAuthority.State, Hydra.ExecutionAuthority.Admissible, Hydra.ExecutionAuthority.MayUse, Hydra.ExecutionAuthority.Guard, Hydra.ExecutionAuthority.State.change, Hydra.ExecutionAuthority.State.install, Hydra.ExecutionAuthority.State.advance, Hydra.ExecutionAuthority.Step, Hydra.ExecutionAuthority.Safe")
A generation fixes principal and operation. Each assignment fixes one attempt, worker and charges.

* Grant checks authorization and eligibility, compares assignments and reserves atomically. Staging may follow.
* Permission and start each require current pending assignment, hold, authorization, eligibility and usable inputs.
* Policy changes can withdraw permission or lower limits only while preserving all holds within capacity.

Decisions use the assignment guard. Pre-start revocation gives quiescence. Active work needs observed quiescence before settlement. Refusal can leave state unchanged. Writer recovery assumes complete restoration.
:::

:::theorem "authority-history-safety" (parent := "launch-and-settlement") (uses := "authority-and-capacity, settlement-covers-pending-starts") (lean := "Hydra.ExecutionAuthority.Admissible.iff, Hydra.ExecutionAuthority.safe_history, Hydra.ExecutionAuthority.outstanding_capacity, Hydra.ExecutionAuthority.start_guarded, Hydra.ExecutionAuthority.release_requires_quiescence, Hydra.ExecutionAuthority.replacement_fence, Hydra.ExecutionAuthority.first_lifetime, Hydra.ExecutionAuthority.stale_permission")
Assume holds match charged phases exactly and satisfy all limits. Every finite history preserves both invariants. Any finite set of distinct active attempts and outstanding starts fits. Use requires current checks. Only quiescence permits release.

Replacement preserves the prior hold if present and adds another. The old assignment fails every future use check. A valid first grant with usable inputs admits permission, start, confirmed quiescence and settlement restoring the original holds. Withdrawal of authorization between permission and start blocks a locally possible start.
:::

:::theorem "execution-settlement-history" (parent := "launch-and-settlement") (uses := "authority-history-safety") (lean := "Hydra.ExecutionAuthority.release_after_start, Hydra.ExecutionAuthority.no_regrant, Hydra.ExecutionAuthority.released_iff, Hydra.ExecutionAuthority.missing_assignment")
Start a finite authority history with safe accounting and an active or stopping attempt. If its hold is absent at the end, the same history contains a quiescence confirmation for that attempt followed by its settlement. Logical completion and replacement alone cannot discharge it.

If the initial authority also records that assignment, the converse holds. Once released, the identity stays uncharged. Without that premise, a safe snapshot can show active work against an unassigned generation and allow the same identity to start again after settlement. Confirmation is trusted. A missing report supplies no such evidence.
:::

:::theorem "held-release-effect" (parent := "launch-and-settlement") (uses := "authority-history-safety, execution-settlement-history") (lean := "Hydra.ExecutionAuthority.release_effect, Hydra.ExecutionAuthority.current_release_hides_dispatch")
In one safe authority step, losing a hold is settlement of that assignment. Each resource load decreases by its exact charge. The inventory of pending assignments with holds is preserved exactly when the released assignment has ceased to be the pending winner.

The model permits a quiescent assignment to remain pending and current. Settling it then removes it from this inventory while leaving the request authority unchanged.
:::

:::theorem "authority-history-correspondence" (parent := "launch-and-settlement") (uses := "execution-settlement-history, authority-history-safety, concurrent-grant-history, grant-handoff-capacity, worker-execution-refinement") (tags := "open-obligation")
*Open obligation.* Exhibit one history per shared scope covering grants, policy, decisions, worker steps and writer recovery. Separate orders require independent resources, authority and eligibility. Restore authentic complete assignments, principals, workers and charges. Model distinct physical attempts separately. Establish usability through each input read and cessation of all activity before releasing a silent worker’s hold.
:::

## Planning from partial evidence

:::group "planning-and-progress"
Planning and progress under partial evidence
:::

:::definition "joint-fulfillment" (parent := "planning-and-progress") (uses := "artifact-publication, mixed-output-counterexample") (lean := "Hydra.Joint.Frame, Hydra.Joint.Effect, Hydra.Joint.step, Hydra.Joint.run, Hydra.Joint.Possible")
A frame pairs context and ordered bundle history. Start with justified history. Each effect checks prerequisites at use. One permitted outcome fixes both next context and optional emission. Fulfillment requires one execution whose final observation and exact history justify the answer. Preserve correlations in bundles and demand. Separate output checks may combine incompatible realizations. Shared pools need {bpref "authority-and-capacity"}[authority checks] in the effects.
:::

:::theorem "plan-execution-refinement" (parent := "planning-and-progress") (uses := "joint-fulfillment") (lean := "Hydra.Joint.run_append, Hydra.Joint.history_prefix, Hydra.Joint.at_use, Hydra.Joint.Refines, Hydra.Joint.Refines.append, Hydra.Joint.Refines.possible, Hydra.Joint.incompatible_cut")
Concatenation composes relations through one frame. Refinement preserves successful endpoints under context projection and the entire emitted history. Refinements using the same projection compose and preserve possible answers for observers using it. Erasing history can join incompatible pairs. An always-blocking implementation refines vacuously.
:::

:::theorem "monotone-plan-evidence" (parent := "planning-and-progress") (uses := "plan-execution-refinement") (lean := "Hydra.Joint.guarded, Hydra.Joint.guarded_cons, Hydra.Joint.contribute, Hydra.Joint.Ready, Hydra.Joint.accumulation_iff, Hydra.Joint.accumulation_mono")
Suppose each effect unions fixed facts into context and emits a fixed optional bundle. Execution succeeds iff all tests hold on their preceding facts and the endpoint contains exactly the accumulated union and ordered history extension. Monotone tests and demand preserve possible answers under added evidence. Consumption, release and unavailable dependencies need other transitions.
:::

:::theorem "joint-last-slot" (parent := "planning-and-progress") (uses := "joint-fulfillment, last-slot-history") (lean := "Hydra.Joint.LastSlot.start, Hydra.Joint.LastSlot.publish, Hydra.Joint.LastSlot.settle, Hydra.Joint.LastSlot.publication, Hydra.Joint.LastSlot.sequential, Hydra.Joint.LastSlot.overlap_rejected, Hydra.Joint.LastSlot.restored_too_late, Hydra.Joint.LastSlot.loss_history, Hydra.Joint.LastSlot.loss_rejected")
Two jobs share one slot sequentially. Demand requires both ordered receipts and joint final usability. Assume truthful input and quiescence observations. Release needs the job’s receipt and quiescence. Restoring a common dependency after the second start cannot justify that start. Losing it after release defeats joint closure despite both roots and receipts.
:::

:::definition "causal-policy" (parent := "planning-and-progress") (uses := "prefix-service-policy") (lean := "Hydra.CausalAdmission.Job, Hydra.CausalAdmission.Reports, Hydra.CausalAdmission.Work, Hydra.CausalAdmission.Candidate, Hydra.CausalAdmission.Attempt, Hydra.CausalAdmission.Context, Hydra.CausalAdmission.Scope, Hydra.CausalAdmission.Candidate.call, Hydra.CausalAdmission.Tag, Hydra.CausalAdmission.Frame, Hydra.CausalAdmission.Frame.observe, Hydra.CausalAdmission.Strategy, Hydra.CausalAdmission.visit, Hydra.CausalAdmission.propose")
A strategy sees observations through this tick. It defers or visits one finite roster position for initial assignment. Each position records generation, operation, worker, work and separate readiness and finish flags. A proposal requires an enabled visit and the exact candidate. Source, roster, authority and resource observations must be available then. Strict priority can defer a class forever under continuing arrivals.
:::

:::definition "early-job-admission" (parent := "planning-and-progress") (uses := "job-membership, accepted-report-preservation, causal-policy, open-evaluation-service") (lean := "Hydra.CausalAdmission.Work.present, Hydra.CausalAdmission.authorize, Hydra.CausalAdmission.eligible, Hydra.CausalAdmission.Ready, Hydra.CausalAdmission.enabled, Hydra.CausalAdmission.submit, Hydra.CausalAdmission.Admitted, Hydra.CausalAdmission.decideJob")
First assignment needs a fresh operation and allocation, unassigned pending generation, authorization, compatible worker, usable inputs and residual capacity. Match input and job at the cited invocation and segmented name. The {bpref "selected-job-admission"}[selected output] must be listed but can lack a path. Grant preserves the work. Conflict or failed finish preserves earlier positive evidence. Withdrawal needs policy change. Job decisions require result policy and current dispatch. Aggregate success and absence have separate criteria.

Generation and assignment fix charge in each frame. All initial offers share assignment zero. Cover every eligible placement or restrict the frame to one placement and recheck its charge at grant.
:::

:::theorem "causal-admission-safety" (parent := "planning-and-progress") (uses := "early-job-admission, atomic-reservation-and-grant, grant-authorized-start") (lean := "Hydra.CausalAdmission.causal, Hydra.CausalAdmission.Work.present_iff, Hydra.CausalAdmission.present_after_insert, Hydra.CausalAdmission.conflict_and_failure, Hydra.CausalAdmission.enabled_iff, Hydra.CausalAdmission.admit, Hydra.CausalAdmission.proposed_safe, Hydra.CausalAdmission.decision_safe, Hydra.CausalAdmission.finish_independent, Hydra.CausalAdmission.shared_open_slot")
Equal tagged prefixes yield equal proposals. Atomic submission in that frame installs the exact grant, dispatch and charge within capacity. With pending permission and no intervening event, start passes. The first guarded decision records an approved outcome and preserves reservations. Finish and coverage alone cannot change readiness, though strategies may wait for a seal. In the open example the evaluator holds one slot. Either job fits the other. Once granted, its competitor cannot fit. Changed provenance or missing output defeats readiness.
:::

:::proof "causal-admission-safety"
Restrict the strategy to the observed prefix. Expand the reservation check and apply the fresh grant laws to its single new allocation. The permission check uses the same operation. A conflicting offer preserves the prefix and a finish preserves its reports. Neither grants a verdict on the whole invocation.
:::

:::theorem "early-placement-charge" (parent := "planning-and-progress") (uses := "causal-admission-safety, snapshot-placement-validation") (lean := "Hydra.CausalAdmission.Ready.covers, Hydra.CausalAdmission.worker_charge")
If counted load bounds previous load and charge bounds selected demand per resource, readiness implies `previous load + selected demand ≤ limit`.

Two one-slot workers share a job offer. The second is busy. Charging only the first lets either alternative pass separately. Snapshot validation with actual placement demands rejects the second. The {bpref "worker-execution-refinement"}[worker correspondence] must justify execution charges.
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

:::theorem "rotating-admission" (parent := "planning-and-progress") (uses := "causal-admission-safety, prefix-service-progress") (lean := "Hydra.CausalAdmission.rotating, Hydra.CausalAdmission.seal_independent, Hydra.CausalAdmission.turn, Hydra.CausalAdmission.watch, Hydra.CausalAdmission.recurring, Hydra.CausalAdmission.Serves, Hydra.CausalAdmission.Waiting, Hydra.CausalAdmission.within_rotation, Hydra.CausalAdmission.delayed_service")
Round-robin covers every position in one rotation. At fixed candidates and readiness, finish flags do not affect its proposal. Assume each next snapshot reflects immediate submission. Stable position and readiness through the first turn then give a live grant in the following snapshot, even with a stalled evaluator.

For delayed contact, fix the position and candidate in one authority history. Start idle and ready, prepare eagerly and maintain readiness until the first visit. The retry and observation opportunities of {bpref "prefix-service-progress"}[prefix service] ensure the caller learns the assignment. The hold may already have been released.
:::

:::proof "rotating-admission"
Bound the first turn by modular arithmetic. Apply the grant law at that tick. For delayed contact, project the slot to prefix service and use recurring visits followed by the service and observation windows. An external permission that waits for a seal could still block admission.
:::

:::theorem "grant-retry-window" (parent := "planning-and-progress") (uses := "rotating-admission, ambiguous-grant-retry") (lean := "Hydra.CausalAdmission.Opportunity, Hydra.CausalAdmission.Reconciles, Hydra.CausalAdmission.Window, Hydra.CausalAdmission.Window.outcome, Hydra.CausalAdmission.rotating_recovery, Hydra.CausalAdmission.observed_too_early")
For a pending call with unused operation, retry exactly. Intervening work must preserve caller state and watched record but can take the last slot. Require a serviced contact passing reservation checks and an unassigned pending generation at such contacts until recorded.

Let `i` be the first such opportunity and `j` the last tick. Contact at `i` installs assignment zero. Caller settlement at `j + 1` holds iff it observes a contact in `[i,j]`, including local settlement on a matching receipt. Observing a full pool before a release cannot compensate for losing the subsequent grant reply.

In one authority history, an idle eager caller needs the candidate in position and ready only at its turn within one rotation. The subsequent retry window with observed final contact gives recovery despite roster changes. Receipt can outlive authority.
:::

:::theorem "paged-grant-recovery-window" (parent := "planning-and-progress") (uses := "paged-first-fit-progress, grant-retry-window, snapshot-placement-validation, early-placement-charge") (lean := "Hydra.CausalAdmission.Covered.ready, Hydra.CausalAdmission.Retry.outcome, Hydra.CausalAdmission.paged_recovery, Hydra.CausalAdmission.stale_budget")
From the restored cursor, a bounded first-fit visit selects the watched realization. Interpret it as the original prepared call on the correct authority and preserve the caller and retained grant across cuts. At every unrecorded tick in the service window, require exact identity, permission, compatibility and usable inputs. The actual charge must fit the selected offer, and actual load must stay within the snapshot holdings plus the other selected charges. Authority limits must cover the snapshot limits.

With service within `s` ticks of resume and observation within `d` ticks after that window, the caller learns the exact historical assignment by `resume + s + d + 1`. A grant can have committed before the cut. In the one-slot counterexample, a rival takes the unit after planning and the watched call receives a reservation refusal. A recovered assignment supplies historical evidence. Dispatch and live capacity require further observations.
:::

:::theorem "bounded-prepared-grant-progress" (parent := "planning-and-progress") (uses := "atomic-reservation-and-grant") (lean := "Hydra.SchedulerProgress.Follows, Hydra.SchedulerProgress.Ready, Hydra.SchedulerProgress.commit_during_ready_window, Hydra.SchedulerProgress.settles_within, Hydra.SchedulerProgress.replay_after_policy_change, Hydra.SchedulerProgress.alternating_opportunities_can_miss, Hydra.SchedulerProgress.recurring_contacts_without_grant")
Between cycles, preserve the caller state and this operation’s grant record. Readiness requires an admissible grant with the expected assignment. For a fresh pending call, readiness until a serviced retry commits the grant. Count cycles from the start of the service window. With service by offset `s` and an observed retry or matching lookup in offsets `s + 1` through `s + 1 + r`, the caller knows the original grant by offset `s + r + 2`. Eligibility can change after commitment.

Recurring readiness and recurring replies alone permit starvation. If another allocation occupies the sole slot on every observed cycle and no submission reaches the authority on the intervening free cycles, the same call can stay pending forever without a receipt.
:::

:::theorem "watched-dispatch-decision" (parent := "planning-and-progress") (uses := "paged-grant-recovery-window, atomic-reservation-and-grant") (lean := "Hydra.CausalAdmission.Retry.first_grant, Hydra.CausalAdmission.Preserves.live, Hydra.CausalAdmission.Retry.live, Hydra.CausalAdmission.Continuing, Hydra.CausalAdmission.Polls.decision, Hydra.CausalAdmission.Retry.decision, Hydra.CausalAdmission.missed_report")
Track the recovered grant through complete authority event batches. Exact retries, grants for different keys and disjoint releases preserve its dispatch and hold. If the dispatch would remain current and pending forever, require arbitrarily late service contacts and eventually continuous policy-accepted report availability for that dispatch. A matching contact then commits its terminal decision and preserves the hold. Service may stop after the decision.

Recurring reports and recurring contacts can miss each other forever. The counterexample alternates them while the same dispatch stays live. Deployment must supply complete events, faithful reports and the stated service assumptions. Physical execution and release have separate premises.
:::

### Ordered page coverage

:::theorem "jobset-recovery-no-skip" (parent := "planning-and-progress") (lean := "Hydra.Controller.JobsetRunRegistry.Recovery.confirmed_prefix, Hydra.Controller.JobsetRunRegistry.Recovery.resume_at_cut, Hydra.Controller.JobsetRunRegistry.Recovery.page_at_cut_empty_iff, Hydra.Controller.JobsetRunRegistry.Recovery.eventual_coverage, Hydra.Controller.JobsetRunRegistry.Recovery.advance_after_refusal_skips, Hydra.Controller.JobsetRunRegistry.Recovery.moving_cut_can_prevent_wraparound, Hydra.Controller.JobsetRunRegistry.Recovery.page_at_cut")
Exact keyset pages over an immutable ordered prefix ignore appends above the cut. Advancing through confirmed receipts preserves the ordered remainder. An empty eligible page at positive limit proves exhaustion. Eventual confirmation of a nonempty prefix of each nonempty remainder gives finite traversal.

Advancing past two offers after the first declines loses both. A moving cut can outrun one confirmation per page forever.
:::

:::theorem "registration-attempt-rank" (parent := "planning-and-progress") (uses := "jobset-recovery-no-skip") (lean := "Hydra.Controller.JobsetRunRegistry.Recovery.page_of_least, Hydra.Controller.JobsetRunRegistry.Recovery.winsBefore, Hydra.Controller.JobsetRunRegistry.Recovery.attempted_at_cut, Hydra.Controller.JobsetRunRegistry.Recovery.attempted_of_least, Hydra.Controller.JobsetRunRegistry.Recovery.skipped_least")
Fix one traversal of a strictly ordered registration history. Retain the original rows through the cut. Later arrivals must have higher keys. Order all comparisons on this cursor by their effect at the authority, counting a committed advance even when the reply was lost. Idle slots and lost comparisons leave the cursor unchanged. Project later traversals to idle slots after this one finishes.

An original row after the cursor whose key matches a lower bound on every remaining key is the exact width-one page, even with later appends. This suffices for the page premise without consecutive invocation numbers.

Each win must advance to the least remaining row on the exact width-one page and have an attempted visit to that same registration. Require continued calls that eventually produce another win whenever a suffix remains. The winning rows then recover the entire initial suffix in order. For a row at zero-based rank `k`, the winning visit has exactly `k` earlier wins. Losses and elapsed time are unbounded.

For the {bpref "managed-warm-trigger-roster"}[scheduled trigger scan], pair each winner with its actual callback, even on a failed visit. Establish the common revision order, correspondence of committed updates including lost replies, and fidelity of the row and minimum observations separately. With invocations 7 and 42, a page returning only 42 from the beginning passes width, membership and bound checks. Both point reads of 42 can agree while that advance skips 7. Coverage of attempts gives no grant, release or physical start.
:::

:::theorem "finite-report-sweep" (parent := "planning-and-progress") (uses := "jobset-recovery-no-skip") (lean := "Hydra.Controller.JobsetRunRegistry.Recovery.coverage_at_finite_cut")
Fix a finite set of possible keys for one round. Each read may see a different strictly ordered subset. Take a positive page limit and advance to the last key of each nonempty page. With `N` possible keys, at most `N` advances precede the first empty suffix. Every key initially ahead and continuously visible through that read occurs on a returned page.
:::

:::theorem "held-grant-revisit" (parent := "planning-and-progress") (uses := "finite-report-sweep") (lean := "Hydra.Controller.JobsetRunRegistry.Recovery.Sweep, Hydra.Controller.JobsetRunRegistry.Recovery.Sweep.rows, Hydra.Controller.JobsetRunRegistry.Recovery.held_revisit, Hydra.Controller.JobsetRunRegistry.Recovery.absent_at_restart")
Suppose each round reads strictly ordered snapshots from a finite set of possible keys. Use a positive page limit and advance to the last key returned. At the first empty suffix, start a new round below the target key. In this new round, the target must be visible on every read that starts below it.

The new round reaches the target. Count nonempty pages from the current cursor up to but excluding the page that reaches it in the new round. This count is bounded by the number of possible keys above the current cursor in this round plus the number below the target in the new round.

If key 1 disappears on the first read after restart, a page ending at 2 can skip it even if it reappears immediately.
:::

:::theorem "held-page-dispatch-decision" (parent := "planning-and-progress") (uses := "watched-dispatch-decision, held-grant-revisit") (lean := "Hydra.CausalAdmission.Held.Window.hit, Hydra.CausalAdmission.Held.Service.continuing, Hydra.CausalAdmission.Held.decision, Hydra.CausalAdmission.Held.missed_page")
For a perpetually pending dispatch, supply old and fresh cuts from one history of winning page calls. In each round the target must remain visible in the new cut, and a returned target key must carry the exact dispatch. At most the number of keys after the old cursor plus the number before the target in the new round can precede the target call. Service must cover those calls and the target call itself.

If arbitrarily late service windows cover those revisits and an acceptable report remains available, the recovered grant reaches a terminal policy decision while its reservation stays held. In two alternating one-key pages, service that stops just before the bound can always miss the target despite a retained report.
:::

:::theorem "framed-polling-progress" (parent := "planning-and-progress") (uses := "watched-dispatch-decision, held-page-dispatch-decision") (lean := "Hydra.CausalAdmission.FramedPolls, Hydra.CausalAdmission.Polls.framed, Hydra.CausalAdmission.other_decision_live, Hydra.CausalAdmission.FramedPolls.joint, Hydra.CausalAdmission.FramedPolls.decision, Hydra.CausalAdmission.FramedPolls.finite_decisions")
Start with a fixed finite roster of live dispatches at assignment zero on one authority. Serialize decisions for distinct keys. Each successful poll applies its exact guarded transition. On a miss the next cut must preserve the watched grant record, pending dispatch, reservation context and allocation membership. The independent grant and release batches above suffice. A guarded decision for another key also preserves these facts.

For each dispatch that would stay pending throughout, require arbitrarily late contacts and eventually continuous availability of policy-accepted evidence. The dispatches can receive service on different turns. Beyond some finite cut each has a past commit that left its reservation unchanged at that step.

The cuts alone cannot rule out release and reuse between samples. Deployment must account for intervening events. Later persistence requires a protected history. Physical settlement and a bound on waiting time remain separate obligations.
:::

:::theorem "held-decision-persistence" (parent := "planning-and-progress") (uses := "held-page-dispatch-decision, recoverable-completion-store, concurrent-grant-history") (lean := "Hydra.CausalAdmission.live_binding, Hydra.CausalAdmission.Held.Ordered, Hydra.CausalAdmission.Held.Recorded, Hydra.CausalAdmission.Held.Ordered.persistent, Hydra.CausalAdmission.Held.Recorded.replay, Hydra.CausalAdmission.Held.stable_decision, Hydra.CausalAdmission.Held.rollback")
After the watched grant at assignment zero reaches a terminal decision, require each successive sampled completion state to extend the previous one by valid grant and resolution steps. Every later sample preserves the terminal decision, original grant record and last operation. Retrying the same grant returns its receipt. Retrying resolution with the same outcome returns `alreadyCommitted`. Pending dispatch stays absent.

With the same reports and service windows, a rollback to the pending state can let every other visit commit the same grant again. The deployment must justify the protected history between samples. Physical settlement remains a separate operation.
:::

:::theorem "held-roster-persistence" (parent := "planning-and-progress") (uses := "framed-polling-progress, held-decision-persistence") (lean := "Hydra.CausalAdmission.Held.stable_roster")
Keep the finite roster, serialized decisions and service assumptions of framed polling. For each watched candidate, require every sample after a terminal decision to extend the preceding completion state by legal steps on the same authority.

From a common cut onward, every sample contains all the watched decisions. Each candidate has its own earlier commit turn and accepted outcome. Its full key still selects that outcome at assignment zero, the original operation and the grant record for the exact worker and descriptor. The grant and resolution replay checks therefore apply together at each such sample.

The reservation is unchanged at each commit. Later holds may change. The result supplies neither physical release nor available outputs. Applying it to separate database reads requires evidence that they reflect the protected history.
:::

### Retrying a prepared proposal

:::definition "prefix-service-policy" (parent := "planning-and-progress") (uses := "ambiguous-grant-retry") (lean := "Hydra.PrefixService.Observation, Hydra.PrefixService.Policy, Hydra.PrefixService.Policy.Prompt, Hydra.PrefixService.PreparesBy")
At each tick observe enabledness, visit and evaluation finish for one candidate. A causal policy agrees on equal prefixes through that tick. A prompt policy selects every enabled visit. An idle caller prepares exactly that call for the next tick on a selected enabled visit and stays idle otherwise.
:::

:::theorem "prefix-service-progress" (parent := "planning-and-progress") (uses := "prefix-service-policy, bounded-prepared-grant-progress") (lean := "Hydra.PrefixService.eventually_pending, Hydra.PrefixService.RetryWindow, Hydra.PrefixService.eventually_settled")
Start idle and enabled. Assume recurring visits, persistent enabledness at idle steps without visits, prompt choice and the preparation rule. Some enabled visit then leaves the exact call pending next tick.

Require fresh operation, exact retries, readiness while unrecorded through serviced contact and later reply observation. Caller and authority eventually agree on the grant, independently of evaluation finish and without a deadline relative to it.
:::

:::theorem "open-evaluation-service" (parent := "planning-and-progress") (uses := "prefix-service-progress") (lean := "Hydra.PrefixService.eager, Hydra.PrefixService.eager_prompt, Hydra.PrefixService.eager_recovers_while_open, Hydra.PrefixService.waitForSeal, Hydra.PrefixService.seal_wait_starves")
During open evaluation, eager preparation for one allocation can recover a lost grant reply by replay. Waiting for a seal is also causal and can keep the caller idle forever despite enabled visits every tick.
:::

:::theorem "exact-prepared-proposal-retirement" (parent := "planning-and-progress") (uses := "atomic-reservation-and-grant") (lean := "Hydra.ProposalRetirement.retire_fresh, Hydra.ProposalRetirement.retire_preserves_authority, Hydra.ProposalRetirement.submit_preserves_coherence, Hydra.ProposalRetirement.grant_then_retire, Hydra.ProposalRetirement.retire_then_alternative")
Missing receipts permit delayed submissions. If exact retirement wins it bars the grant and a separately keyed alternative can compete. If grant wins, retirement returns its receipt and preserves allocation. Persist retirement and consult it on delayed admission.
:::

:::theorem "prepared-placement-policy-change" (parent := "planning-and-progress") (uses := "exact-prepared-proposal-retirement, bounded-prepared-grant-progress") (lean := "Hydra.PreparedPlacement.Caller.unobserved_preserves, Hydra.PreparedPlacement.Caller.observes_preserve_resolution, Hydra.PreparedPlacement.committed_offer_recovers_after_withdrawal, Hydra.PreparedPlacement.withdrawn_offer_unblocks_alternative")
Wait out temporary ineligibility or withdraw the operation permanently. Unavailable reads and absent receipts leave preparation unresolved. A matching comparison or exact retirement settles it permanently.

Grant first preserves receipt, dispatch and allocation through retirement and recovery reads. Retirement first permits recovery of a lost retirement reply by reading the fence. The caller can clear preparation. Another operation can win that generation. Renewed eligibility cannot revive the old operation.
:::

### From selection to decision

:::theorem "paged-first-fit-progress" (parent := "planning-and-progress") (uses := "snapshot-placement-validation") (lean := "Hydra.Scheduler.Visits.Page, Hydra.Scheduler.Visits.Page.visits, Hydra.Scheduler.Visits.Step, Hydra.Scheduler.Visits.Page.delay, Hydra.Scheduler.Visits.decrease, Hydra.Scheduler.Visits.bounded, Hydra.Scheduler.Visits.slot, Hydra.Scheduler.Visits.slot_mod, Hydra.Scheduler.Visits.peak, Hydra.Scheduler.Visits.Room, Hydra.Scheduler.Visits.Listed, Hydra.Scheduler.Visits.Selected, Hydra.Scheduler.Visits.selected, Hydra.Scheduler.Visits.Watch, Hydra.Scheduler.Visits.Watch.submitted, Hydra.Scheduler.Visits.Watch.window, Hydra.Scheduler.Visits.within, Hydra.Scheduler.Visits.recurring")
Count committed advances in a fixed source rotation after registration. For either work class, index rows by immutable append rank from zero. Each source turn consumes a positive prefix through its cut. Wrap includes prior rows and the target. The bound on intervening source turns is the target’s offset in the suffix, or the remaining suffix length plus target rank if outside it.

Assume eligible visits include the exact fresh request in a well-formed batch. Per dimension, sum the maximum offer charge of each preceding request. On every source turn through the bound, require some eligible alternative to fit alongside holds and this allowance. Alternatives may vary. Reference first fit selects an offer of the target request and kind within the interval, even with skipped predecessors. A cheaper order may need less.

Recurring qualifying intervals imply recurring selections over unbounded advances. Deployments must justify advances, cuts, stable identities, offers and budget windows. Pending proposals retry separately. The bound excludes exhausted revisions, wall time, arbitrary validating planners, admission conflicts and worker service.
:::

:::theorem "paged-live-service" (parent := "planning-and-progress") (uses := "paged-first-fit-progress, paged-grant-recovery-window, watched-dispatch-decision") (lean := "Hydra.CausalAdmission.FirstSince, Hydra.CausalAdmission.paged_live_service")
Watch one realization from a chosen source turn. Allow earlier misses. Starting at a later or equal turn `b`, require page progress, submission on eligible visits and room after budgeting for predecessors through the rank bound, through the selecting turn if reached earlier. The first visit selecting the request under first fit occurs by `b + delay`, counting committed turns of that source.

The adapter must map the selected offer to the worker and operation of the freshly prepared call for the watched generation and work. Count retries from preparation. Require service by `resume + s` and observation within `d` ticks of the first serviced contact `u` at or after resume. Preserve caller and receipt across retries, keep the generation pending while unrecorded and track complete batches of independent events after grant. If still unrecorded at `u`, the offer and snapshot must cover the actual charges and load at that contact, with permission and usable inputs.

Admission occurs by `u`, possibly before recovery. The caller knows assignment zero in the state after the first observation at or after `u`, by `u + d + 1`. The dispatch, original charge context and hold stay live from grant through that state. Worker start needs separate evidence.
:::

:::proof "paged-live-service"
If no selection occurred through the bound, the whole page window would be available and first fit would select the request there. Take the earliest selecting visit, then the earliest serviced and observed contacts in their respective intervals. Apply the live retry result with a one-tick service window at `u`. Separate recurring {bpref "missed-page-budget"}[capacity and visits] or {bpref "bounded-prepared-grant-progress"}[readiness and replies] can miss each other forever.
:::

:::theorem "recurring-watched-decision" (parent := "planning-and-progress") (uses := "paged-first-fit-progress, grant-retry-window, paged-grant-recovery-window, watched-dispatch-decision") (lean := "Hydra.CausalAdmission.RecurringRetry, Hydra.CausalAdmission.RecurringRetry.settles, Hydra.CausalAdmission.recurring_decision, Hydra.CausalAdmission.separated_capacity")
Watch one realization from a chosen source turn. If first fit never selects it, require continuing page progress and submission on eligible visits. In arbitrarily late windows through the rank bound, require room on visits after budgeting for predecessors. The adapter must map the first selection to a fresh preparation for the same generation and work.

Retry time starts at preparation. A joint opportunity requires authority contact while the reservation passes the permission, input and capacity checks. Require recurring joint opportunities if the caller stays pending with no comparison, and recurring observations if a grant stays recorded but unheard. Preserve the focused caller and receipt, protect the initial assignment comparison at fresh opportunities and account for independent events after grant through recovery.

The first joint opportunity grants assignment zero. The first observation from then on settles the call. Hand that exact live authority to the {bpref "watched-dispatch-decision"}[polling trace]. If a perpetually current dispatch would receive recurring polls and eventually retain acceptable evidence, a policy decision commits while the charge remains held. The three clocks give no common deadline.
:::

:::proof "recurring-watched-decision"
Without selection the page bound forces a visit with room. Without a joint opportunity every retry leaves the call pending and unrecorded. Without a later or simultaneous observation the granted call would stay pending. Each case contradicts the corresponding service premise.

In the one-slot counterexample first fit selects the realization. An observed retry always meets a competing hold. Every free turn lacks contact. The caller and receipt projections agree with every retry, but no grant occurs. This models the competing load at each sample. It leaves the competitor’s own history open.
:::

:::theorem "maximal-held-service" (parent := "planning-and-progress") (uses := "held-evaluation-service, sqlite-held-service, named-held-service") (lean := "Hydra.Controller.HeldService.Maximal, Hydra.Controller.HeldService.Reached, Hydra.Controller.HeldService.Watch, Hydra.Controller.HeldService.Watch.Visit, Hydra.Controller.HeldService.Watch.Fair, Hydra.Controller.HeldService.Keeps, Hydra.Controller.HeldService.Watch.Fair.visit, Hydra.Controller.HeldService.evaluationHit, Hydra.Controller.HeldService.evaluation, Hydra.Controller.HeldService.realizationHit, Hydra.Controller.HeldService.realization, Hydra.Controller.HeldService.Misses, Hydra.Controller.HeldService.out_of_phase, Hydra.Controller.DurableQueue.HeldRound.Submitted, Hydra.Controller.DurableQueue.HeldRound.consider_submitted, Hydra.Controller.HeldService.Round, Hydra.Controller.HeldService.Round.Won, Hydra.Controller.HeldService.Round.Submits, Hydra.Controller.HeldService.Round.Won.submitted, Hydra.Controller.HeldService.held_submission, Hydra.Controller.HeldService.superseded_grant")
Watch one pending held grant on a maximal execution. Its consumer counts winning cursor revisions. Other steps may leave that count unchanged. While pending, require an enabled step and keep the watch pending until an eligible visit. If it stays pending forever, require recurring single advances of this consumer and one winning window starting at or after the initial revision. The target must stay eligible across misses through the cursor bound. With authentic rows, an eligible visit occurs within a valid execution prefix.

For either role, supply one pinned ledger history extending the recorded grant. Match ordered pages across the retained suffix and restart to its receipts and held charges. Identify each winning revision with the actual read, task joins, verification and successful cursor comparison. A losing comparison gives no such witness. The eligible page submits a task for the exact grant, even if a visit fails and the one-shot call reports an error. Replaying an old grant after replacement still leaves its completion stale. Task submission alone promises neither worker contact nor retirement.

For evaluation, attribute eligible visits to configured actors running the exact row. Assume open settlement, a matching receipt and current dispatch, and a typed Start response. The held task calls the protected client with the descriptor’s attempt, profile, binding and operation. A typed failure still witnesses the attempt.

For realization, require an executed poll on the selected transport, successful Bind, accepted active output, a matching worker observation and a pending dispatch at the guard. Place that guard effect before the next sample in the same protected history as the scan. The worker and client confirm commitment. Every subsequent extension retains success and the original grant receipt.

Exact alternation can give both consumers a target every second revision while every eligible revision misses it. A held charge alone supplies neither service nor physical launch. The argument begins after grant and gives no wall-clock bound.
:::

:::theorem "contended-held-submissions" (parent := "planning-and-progress") (uses := "maximal-held-service, postgres-held-round") (lean := "Hydra.Controller.HeldService.Comparison, Hydra.Controller.HeldService.Comparison.after, Hydra.Controller.HeldService.Comparison.Valid, Hydra.Controller.HeldService.Comparison.Serial, Hydra.Controller.HeldService.Comparison.Serial.covered, Hydra.Controller.HeldService.Comparison.overlap, Hydra.Controller.HeldService.Opportunity, Hydra.Controller.HeldService.serial_submissions")
Count acknowledged marker comparisons on one protected cursor. Each reader observes at or after the preceding comparison, including across process replacement. Under the lock, a winner sees its observed revision and increments it. A loser finds a strictly higher revision. Even a reader losing every time covers at least as many shared advances as comparisons. Exclude empty pages, uncertain replies, rollback and revision exhaustion.

Partition that guaranteed span into consecutive blocks. In each block allow enough advances to drain the retained suffix and pass all possible predecessors after wrap, plus one for the target. Match the actual ordered pages to both cuts. Keep the target visible ahead of the fresh cursor and eligibility through misses within that bound. Require one pinned history with the original grant receipt, faithful charged rows and a distinct genuine winning round at each intervening revision, whoever won. A bare marker write supplies no visit.

Each block then contains an eligible winning revision with a task submission for the exact original request, operation and assignment. The selected revisions strictly increase. At each such revision the ledger replays the original grant unchanged, even if the assignment has since been superseded. Apply this separately to evaluation and realization with each role’s own roster, pool, mode and ledger pin. The {bpref "managed-warm-scheduler-polling"}[managed poller] drives only realization. It must reach these comparisons despite admission failures and waiting for tasks. A submission can skip a foreign claimant or fail a challenge. Local Start needs the matching authorized client. Remote receipt and physical launch need further evidence.

In `ManagedWarmAdmission.lean`, four overlapping readers of one marker produce one advance and three losses. Four subsequent fresh rounds each lose to a competing reader and together cover four advances. Both grants recur twice in those winning pages. All challenges fail and the two original charges remain.
:::

:::theorem "reopened-held-submission" (parent := "planning-and-progress") (uses := "contended-held-submissions, postgres-held-round") (lean := "Hydra.Controller.HeldService.Round.Compared, Hydra.Controller.HeldService.Round.Interrupted, Hydra.Controller.HeldService.Round.Compared.submitted, Hydra.Controller.HeldService.Round.Interrupted.not_won, Hydra.Controller.HeldService.readback_submission")
A lost comparison reply can follow a committed marker. Use two protected reads of the revision and exact marker on the same ledger, pool, limits, mode, role and roster. Allow enough intervening advances for one {bpref "contended-held-submissions"}[opportunity], including eligibility through misses. Require one extending grant history, the original receipt at the first cut and authentic charged rows on every page.

Independently identify the actual writer for each consumed revision. Match its observed and submitted markers to consecutive cuts in this history. Include the operation and frozen upper bound. An error supplies no such attribution. Even identical submitted markers can come from competing writers, and a bare marker update need not follow any visit.

An eligible page submitted a task for the original grant. Its comparison either returned a win or propagated an error through the round. In the latter case it cannot supply an acknowledged win. The exact receipt still replays at the closing cut. This gives no worker contact guarantee. Count neither poll attempts blocked in admission nor advances on another cursor.
:::

:::proof "reopened-held-submission" (uses := "held-cursor-after-refusal")
The ordered suffix and wrap reach the target position. Preserved receipts identify the complete grant behind that position. The joined tasks include its submission before verification and the comparison. The same callback cannot return both an error and a win.

In `ManagedWarmAdmission.lean`, the managed page runner sees the same error before a PostgreSQL write and after commit. Reopening after the first interruption repeats the first row at revision eight. After the second it resumes at the next row from revision nine. Revision ten repeats the marker from eight but refuses the old comparison. Both grants stay charged and failed route challenges prevent any worker command.
:::

:::theorem "survivor-held-submission" (parent := "planning-and-progress") (uses := "reopened-held-submission, contended-held-submissions") (lean := "Hydra.Controller.HeldService.survivor_submission, Hydra.Controller.HeldService.Comparison.lost_reader")
Fix one protected held cursor and a fault revision. No coordinator outside the surviving set observed a newer revision. A comparison started before host loss may still advance the cursor once. Require fresh serial comparisons starting at or above the fault revision and a protected readback covering their effects. Each acknowledged comparison guarantees at least one distinct shared advance, even when another reader wins. Set aside the first advance for an outstanding write. Require enough comparisons to cover the remaining span through any positive number of consecutive eligible traversal windows.

Supply the recorded grant at the fault cut, one extending history and authentic charged pages. For every intervening revision, independently attribute the exact committing invocation to its coordinator, observed revision and joined round. Its markers must connect the adjacent cuts. This attribution must cover lost replies. Equal markers or matching round data alone cannot establish it.

Each window contains a winning round in which a survivor submitted a task for the exact grant. The grant was charged and eligible at that page’s cut. The selected revisions strictly increase. The grant receipt replays at the final readback. The comparison can lose its reply and the task can fail. This orders cursor effects and leaves task timing, worker contact, settlement and continued service open.
:::

:::proof "survivor-held-submission"
Serial coverage places the windows inside the protected history. Preserve the grant up to each window and apply the reopened submission bound. Each selected writer observed a revision strictly above the fault cut, which excludes every failed reader.

At revision eight, three coordinators observe the same cursor. Reader two loses at revision nine whether the outstanding write from failed coordinator zero wins or survivor one wins. The same losing comparison and final revision therefore allow a history with no surviving winner. A losing reader may still have submitted its own tasks.
:::

:::theorem "pending-retry-after-release" (parent := "planning-and-progress") (uses := "release-then-grant, ambiguous-grant-retry") (lean := "Hydra.GrantAuthorization.ReleaseProbe.blocked, Hydra.GrantAuthorization.ReleaseProbe.retry")
Consider a pending call for one new unit in a full pool. Assume no recorded comparison for this operation, a successful assignment check and permission after the proposed release. The full authority refuses the reservation without changing the ledger. The caller still has the exact operation, expectation, claimant and placement for retry.

Release one allocation and retry immediately at the same authority. Exactly when that allocation was held, the caller settles on the grant, the new allocation replaces the released one, the corresponding dispatch is pending and immediate exact replay preserves the entire state. This assumes the caller receives the replies. Establish safety of the release separately. A transient vacancy before another competitor wins gives no such guarantee.
:::

:::proof "pending-retry-after-release"
Adding a fresh unit exceeds the full pool. A reservation refusal leaves the proposal pending. Apply the release comparison to the unchanged state. A stale release leaves the proposal pending again. A successful comparison installs the dispatch and retains the receipt that answers replay.

In the SQLite registration fixture a loopback planner selects a registered evaluation. Before the reply a second writer grants a registered realization the sole slot. The cold scheduler reports capacity refusal. Resolution alone and a release with the wrong assignment both leave the charge in place. The next process recovers the evaluation on the realization turn. Releasing just before this retry gives the grant. Releasing just after it leaves an observed refusal and the same pending call until another process retries. Both histories check the exact receipt, dispatch and single charge. The fixture drives the competing writer and release directly and makes no worker start claim.
:::

:::theorem "maximal-grant-recovery" (parent := "planning-and-progress") (uses := "held-decision-persistence, maximal-held-service, recurring-watched-decision, grant-retry-window, watched-dispatch-decision, paged-grant-recovery-window") (lean := "Hydra.CausalAdmission.Reconciles.pending_or_granted, Hydra.Controller.HeldService.Admission.Projection, Hydra.Controller.HeldService.Admission.suffix, Hydra.Controller.HeldService.Admission.Waiting, Hydra.Controller.HeldService.Admission.Fair, Hydra.Controller.HeldService.Admission.Recovered, Hydra.Controller.HeldService.Admission.Fair.recovered, Hydra.Controller.HeldService.Admission.Recovered.dispatch")
Start at a reached cut of a maximal execution with an unused operation and its exact pending call for a selected first-fit alternative. Project caller and authority from states, contacts and intervening events from transitions. Until the first observation at or after a serviced reservation opportunity, reconcile each retry and track independent effects after grant. Keep the generation unassigned at fresh opportunities. A reached pending caller must have an enabled transition until recovery.

On an infinite execution, if the caller stays pending with no comparison, require arbitrarily late intervals with a contact inside each. Throughout each interval the initial assignment must be available and the selected placement must cover actual charges, competing load, limits, permission, compatibility and inputs. If the caller instead stays pending with the grant recorded from some point onward, require recurring observations of the exact call.

The first serviced opportunity grants assignment zero. The first observation from that transition onward settles the caller. At the following cut the original receipt, pending dispatch and allocation are present together. The observation occurs before every terminal cut.
:::

:::proof "maximal-grant-recovery"
On an infinite execution apply the selected alternative’s capacity bound at a contact inside each joint interval. This supplies the service premise for recurring retry. An earlier observed refusal cannot recover a later lost grant.

For a finite execution consider reached prefixes up to and including the first observation of a grant. At each such cut either the caller remains pending with no observation of a granted operation or the observed grant remains live through that cut. In the first prefix with an observed grant the final transition must be the observation. Otherwise the caller would still be pending at the terminal cut, contradicting enabledness. Neither proof reads a contact beyond termination.
:::

:::theorem "maximal-first-fit-dispatch" (parent := "planning-and-progress") (uses := "maximal-grant-recovery, maximal-held-service, paged-first-fit-progress, recurring-watched-decision") (lean := "Hydra.Controller.HeldService.Admission.registration, Hydra.Controller.HeldService.Admission.Wins, Hydra.Controller.HeldService.Admission.first_fit")
Watch a pending realization on one registration source. Count its winning revisions in the same maximal execution as the retries. Require a successor while pending, at most one local advance per transition and persistence until a winning page covers the row with an affordable submitted offer. If it stays pending forever, require recurring advances and one page window that maintains ordered submission on visits and enough room after predecessor allowances through the rank bound.

The first winning visit satisfying those conditions selects an offered alternative by first fit. Supply the watched key and work and map the turn and alternative to the exact operation and worker. Require the next cut to contain that fresh prepared call with the retry assumptions of {bpref "maximal-grant-recovery"}[maximal grant recovery]. Then this execution reaches caller settlement with the matching pending dispatch. There is no wall-clock bound.
:::

:::proof "maximal-first-fit-dispatch"
The rank bound gives a covering page. The maximal visit law reaches a qualifying transition. Take the earliest such transition and apply the ordered first-fit bound. Start the retry projection at the next cut. Earlier choices may have cost less than their allowance, so a selection may also have been possible earlier.

Deployment must match the projection to the {bpref "validated-placement-candidates"}[captured call]. Alternative and machine names alone cannot identify the operation and claimant. A refinement can switch placements and an intervening cancellation can prevent preparation. Counting a cursor advance or a failed receipt lookup as successful preparation or observation would invalidate the argument. The {bpref "recurring-watched-decision"}[alternating one-slot example] still permits starvation without joint service. Worker contact and physical start require separate evidence.
:::

:::theorem "expired-without-start" (parent := "planning-and-progress") (uses := "standing-delivery-recovery, standing-execution-races, worker-settlement-quiescence") (lean := "Hydra.Controller.HeldService.Admission.expired_without_start")
Record a selected, unacknowledged occurrence. If every supporting reason for the work has expired at the cut, recovery still lists that occurrence as pending. With retirement enabled, reconciling a pending worker phase and trying to start returns unavailable and quiescent. A pending journal row alone cannot establish continuing eligibility or fulfillment.
:::

:::theorem "scheduler-progress" (parent := "planning-and-progress") (uses := "maximal-first-fit-dispatch, fresh-admission-after-error, expired-without-start, reopened-held-submission, pending-retry-after-release, registration-attempt-rank, one-row-registration-service, contended-held-submissions, survivor-held-submission, maximal-held-service, recurring-watched-decision, held-evaluation-service, paged-live-service, grant-retry-window, watched-dispatch-decision, held-page-dispatch-decision, framed-polling-progress, held-decision-persistence, held-roster-persistence, authority-history-correspondence, standing-obligations, plan-execution-refinement, placement-feasibility-composition, stale-placement-race, managed-warm-trigger-roster, managed-warm-trigger-recovery") (tags := "open-obligation")
*Open obligation.* For each promised class, prove progress on maximal executions under explicit eligibility, capacity, retry and fairness assumptions.

* Establish roster coverage, visits and valid permissions, workers, inputs and charges. The {bpref "registration-attempt-rank"}[fixed-cut bound] covers visits under eventual winning comparisons. For the {bpref "managed-warm-trigger-recovery"}[managed roster], justify the minimum against the retained history, pair every committed revision with its actual comparison and establish eventual wins on each unfinished traversal. Alternating classes can still starve a job.
* After coordinator loss, the {bpref "survivor-held-submission"}[surviving coordinator bound] charges the first shared cursor advance to a possible outstanding write. For later windows, link each committed comparison to its reader and establish eligible visits from the surviving set.
* For {bpref "maximal-first-fit-dispatch"}[first fit], establish the registration window, the selected call’s actual preparation and the retry projections on each deployed execution. Account for competitors between observations. Show contact at the authority while capacity fits, receipt recovery and worker start. The {bpref "fresh-admission-after-error"}[second batch] can serve another generation after an authorization error if fresh planning selects it. The {ref "scheduler-capacity-on-visit"}[paired fixture] varies when capacity returns relative to one bounded visit.
* The {bpref "held-evaluation-service"}[held evaluation service law] derives local Start submissions from jointly serviced visits to a protected winning grant. The configured endpoint and current grant must agree. Establish remote receipt and physical start separately.
* Give concurrent fragments a common order preserving bundles. Distinguish expiry from fulfillment. Expiry can resolve a request with no available worker. Fulfillment requires an opportunity to run.
:::

# Administration and accounting
%%%
tag := "design-accounting"
%%%

:::group "administration"
Administration and accounting
:::

:::theorem "configuration-edit-composition" (parent := "administration") (lean := "Hydra.Configuration.Edit, Hydra.Configuration.step, Hydra.Configuration.apply, Hydra.Configuration.apply_append, Hydra.Configuration.swap_iff, Hydra.Configuration.apply_perm")
Each edit checks authorization and validity in the configuration it receives. A batch yields a final configuration only if every check passes. A following batch starts from that result.

When two writes commute, swapping the edits preserves this partial result exactly when both orders succeed or both fail. Any permutation preserves the result if, in every configuration, writes commute pairwise and each allowed edit leaves every other distinct edit’s check unchanged, including a failed check.
:::

The comparison hides intermediate effects and implies no rollback. See {bpref "evaluation-start-profile-edit"}[the retained Start] for a change that invalidates another operation.

## Usage windows and refresh

:::theorem "usage-window-identity" (parent := "administration") (lean := "Hydra.UsageWindow.window, Hydra.UsageWindow.replay, Hydra.UsageWindow.retained_iff, Hydra.UsageWindow.timestamp_collision")
Assign distinct keys to attempts or disjoint increments. A window filters observed keys by membership. At a fixed observation with unchanged membership rule, replay preserves the set even after expiry.

Filtering old window plus arrivals equals filtering updated history iff arrivals include every discarded key that now qualifies, even at zero cost.

Simultaneous starts costing 10 and 20 seconds total 30 despite replay. Expiring both clears the charge. Keeping only 20 at their timestamp leaves 10 charged after subtraction.
:::

:::theorem "usage-window-balance" (parent := "administration") (uses := "usage-window-identity, scoped-cpu-accounting") (lean := "Hydra.UsageWindow.balance, Hydra.UsageWindow.advance, Hydra.UsageWindow.advance_iff, Hydra.UsageWindow.cpu_advance, Hydra.UsageWindow.advance_window, Hydra.UsageWindow.hidden_entrant")
Compare finite windows `A, B`. Arrivals are `B ∖ A`, departures `A ∖ B`. Fixed costs on `A ∩ B` imply `old + arrivals = new + departures` in total costs.

For natural costs, subtract old departures from the exact old total and add new arrivals. This recovers the new total iff continuing costs have equal sums. Individual changes can cancel. Fixed CPU increments satisfy the law on measured keys. Missing readings yield no keys.

With fixed costs and {bpref "usage-window-identity"}[complete incoming keys], updating agrees with reconstruction. If key 3 costs 10 and was excluded by `key < 3`, widening to `key < 4` without redelivery leaves zero cached instead of 10.
:::

:::theorem "usage-owner-conservation" (parent := "administration") (lean := "Hydra.UsageWindow.conserve")
For finite keys and owners, costs form a module over the weight semiring. Let `bill(o) = ∑ k, weight(o,k) • cost(k)`. If owner weights sum to one per key, bills sum to total cost. Positivity and correct attribution remain independent.
:::

:::theorem "usage-window-refresh" (parent := "administration") (uses := "usage-window-balance, usage-owner-conservation") (lean := "Hydra.UsageWindow.refresh, Hydra.UsageWindow.refresh_empty, Hydra.UsageWindow.refresh_iff, Hydra.UsageWindow.Snapshot, Hydra.UsageWindow.Snapshot.Covers, Hydra.UsageWindow.replayUpdates, Hydra.UsageWindow.replayUpdates_exact, Hydra.UsageWindow.replayUpdates_restart, Hydra.UsageWindow.replayUpdates_conserve, Hydra.UsageWindow.owner_change")
For natural owner charges, subtract old departures and refreshed continuing charges from the exact old bill. Add new arrivals and revised charges. Reconstruction agrees iff unrefreshed continuing charges have the same total for that owner.

Start exact and flag every continuing key changing any owner’s charge. Totals remain exact after every finite prefix. Rebuilding there preserves subsequent results. Final owner shares summing to one per key conserve recorded use.

Costs 10 and 20 become 17 and 13 as owners swap. Stale bills still total 30. Refresh restores bills 13 and 17.
:::

:::theorem "usage-history-conservation" (parent := "administration") (uses := "usage-window-balance, usage-owner-conservation") (lean := "Hydra.UsageWindow.Batch, Hydra.UsageWindow.Batch.merge, Hydra.UsageWindow.Cache, Hydra.UsageWindow.rebuild, Hydra.UsageWindow.ingest, Hydra.UsageWindow.ingest_exact, Hydra.UsageWindow.ingest_perm, Hydra.UsageWindow.ingest_replay, Hydra.UsageWindow.ingest_conserve, Hydra.UsageWindow.missing_retry")
Fix one timestamp and owner charges per attempt or disjoint increment. Each batch supplies keys and an inclusive lower cutoff. Retain the greatest cutoff. Observed history fixes the upper boundary.

From a rebuild, debit expirations and credit new live keys. After every finite prefix, keys and bills equal reconstruction from the union of deliveries. Rebuild, reordering and replay preserve the result, even after expiry.

A bijection between live physical events and delivered keys passing the cutoff, preserving weighted charges per owner, gives each listed owner its physical share. Weights summing to one per live event conserve physical use.

At the cutoff two attempts cost 10 and 20 CPU units. Receiving the first twice and missing the retry yields 10. A zero-cost retry hides the omission in the total.
:::

## Provider totals and charges

:::theorem "usage-provider-partitions" (parent := "administration") (lean := "Hydra.UsageWindow.Partitions, Hydra.UsageWindow.partitions_iff, Hydra.UsageWindow.Partitions.union_iff, Hydra.UsageWindow.Partitions.restrict, Hydra.UsageWindow.offsetting_omissions")
Fix the increments represented by each meter key. Summed records recover every natural-valued physical measure iff each physical increment has exactly one covering record and there are no extra increments. Two such feeds combine correctly iff every common increment has a common covering key.

Two providers double-count one execution and omit its retry, each costing 11. The total agrees by accident. Measuring only the first yields 22 instead of 11.
:::

:::theorem "usage-provider-conservation" (parent := "administration") (uses := "usage-provider-partitions, usage-history-conservation") (lean := "Hydra.UsageWindow.selectedCharge, Hydra.UsageWindow.provider_conserve")
Distinguish queried retries and segments by key. Reuse keys for duplicate deliveries. For each additive resource require a partition of all physical increments, even expired ones. Each increment must agree with its record on joint class and window membership. Split spanning records at measured boundaries as needed.

On selected live records require `sum of owner charges = meter reading = physical sum`. Incremental replay then conserves selected physical use at the greatest inclusive cutoff, separately per unit. Peak addition and fairness do not follow.
:::

:::theorem "usage-profile-cpu" (parent := "administration") (uses := "consecutive-phase-accounting, scoped-cpu-accounting") (lean := "Hydra.Usage.PhaseProfile.RetainedProfile.cpuFor, Hydra.Usage.PhaseProfile.RetainedProfile.cpuFor_eq_some_iff, Hydra.Usage.PhaseProfile.RetainedProfile.retry_mismatch")
Given a sampler chain, the CPU query returns the endpoint increase iff the retained profile validates, attribution fields are nonempty, scope, clock, execution, kind, worker and key match, and the nonempty chain has present nondecreasing counters. A distinct retry occurrence fails that match. Names alone cannot authenticate incarnation or segment.
:::

:::theorem "usage-subtotal" (parent := "administration") (uses := "usage-provider-partitions") (lean := "Hydra.UsageWindow.Agrees, Hydra.UsageWindow.Partitions.subtotal_iff")
Fix a partition of physical increments. Allow any natural costs consistent with the available readings, and assume at least one such assignment exists. The readings determine a selected subtotal exactly when every record touching the selection is measured and either wholly selected or measured at zero.
:::

:::theorem "usage-owner-attribution" (parent := "administration") (uses := "usage-subtotal, usage-profile-cpu") (lean := "Hydra.Usage.PhaseProfile.owner_totals_iff, Hydra.Usage.PhaseProfile.handoff_observations")
For one execution, assign each increment to one owner. Under the same assumptions, segment CPU charges alone determine all owner totals exactly when every nonempty segment is measured and each positive segment belongs to one owner.

A counter rises from 0 to 10. A handoff reading of 1 or 9 distinguishes two splits with that same total. A missing handoff reading leaves both adjacent charges unavailable. Adding the coarse charge to its two parts gives 20 and cannot describe a single chain between those endpoints.
:::

:::theorem "paused-accounting" (parent := "administration") (uses := "usage-profile-cpu") (lean := "Hydra.Usage.Pause.durations, Hydra.Usage.Pause.accounting")
For consecutive elapsed readings with an accepted split, `elapsed = paused + eligible`. Lock waits can count as eligible throughout. CPU charge still requires an unbroken counter chain and equals its endpoint increase.

Align cumulative pause readings to one incarnation. Reject increases exceeding elapsed time. Completed-pause meters must withhold readings during open pauses. Counting a pause from 2 to 7 at completion adds five between 5 and 15 despite only two overlapping.
:::

:::theorem "usage-committed-refresh" (parent := "administration") (uses := "usage-window-refresh, usage-history-conservation, usage-profile-cpu") (lean := "Hydra.UsageWindow.CpuHistory, Hydra.UsageWindow.CpuCut, Hydra.UsageWindow.CpuCut.merge, Hydra.UsageWindow.CpuHistory.meter, Hydra.UsageWindow.CpuHistory.meter_eq_some_iff, Hydra.UsageWindow.CpuHistory.live, Hydra.UsageWindow.CpuHistory.charge, Hydra.UsageWindow.CpuHistory.recover, Hydra.UsageWindow.CpuHistory.commit, Hydra.UsageWindow.CpuHistory.run, Hydra.UsageWindow.CpuHistory.exact_of_run, Hydra.UsageWindow.CpuHistory.restart, Hydra.UsageWindow.CpuHistory.replay")
Fix a timestamp and expected source per segment key. Each revision names one immutable view of all retained profiles and owner assignments. Merge overlapping batches by union of keys, greatest revision and greatest inclusive cutoff. At every cut require the selected revision to supply every live key, including late arrivals. Each profile must match the expected incarnation, pass the {bpref "usage-profile-cpu"}[CPU check] and have positive interval durations.

After any successful prefix, the bills equal reconstruction at its merged cut. Restarting there preserves every suffix result, including refusal. Repeating any earlier delivery before that suffix has no effect, even after correction or expiry.
:::

:::proof "usage-committed-refresh"
Compare the readings and owners on the intersection of the two live sets. Refresh all changed contributions. Every unchanged key then has identical charges for every owner. Induct over successful commits starting at a rebuild. Merging an earlier delivery again leaves both maxima and the key set unchanged.

In `lean-tests/compute/PhaseSampler.lean`, two segments charged at time seven cost 10 and 9 in the first revision. Correcting the first to 11 and swapping owners gives bills 9 and 11. Replay after restart preserves those bills. A cutoff of eight clears them. Removing the second reading at the new revision blocks correction followed by expiry. Expiry followed by correction succeeds. The same final summary does not imply the same intermediate availability.
:::

:::theorem "usage-committed-conservation" (parent := "administration") (uses := "usage-committed-refresh, usage-owner-attribution, usage-provider-conservation") (lean := "Hydra.UsageWindow.CpuHistory.conserve")
At any successful cut, require the delivered keys to partition the physical increments and agree with them on window membership. Live readings must equal physical CPU sums in microseconds. Each positive segment belongs entirely to its assigned owner. Zero segments may cross owners. List every live assignment in the roster.

Every owner’s refreshed bill equals that owner’s live physical CPU sum. The roster total equals the whole live physical sum.
:::

:::proof "usage-committed-conservation"
Restrict the partition to the window. Sum each owner’s increments within each segment. A zero reading forces every such subtotal to vanish. A positive reading contributes to exactly its assigned owner. Sum over the roster, counting each assigned owner once.

Supplying the same 11-microsecond profile under two distinct keys still yields two charges in the fixture. Overlapping deliveries can reuse keys. Overlapping physical intervals on the same population need distinct disjoint increments or a common key for the overlap. Matching labels alone cannot justify a partition.
:::

:::theorem "usage-endpoint-conservation" (parent := "administration") (uses := "usage-committed-conservation, consecutive-phase-accounting, scoped-cpu-accounting") (lean := "Hydra.UsageWindow.CpuHistory.Endpoints, Hydra.UsageWindow.CpuHistory.meter_delta, Hydra.UsageWindow.CpuHistory.agrees_of_endpoints")
Fix each segment’s start and stop independently of its revision and charge timestamp. Require the retained points to come from consecutive readings on that interval. Bind the first and last CPU readings to an independent counter in one epoch. Each successful charge equals that counter’s increase. If the physical increments assigned to each live segment sum to its counter increase, this establishes the reading premise of {bpref "usage-committed-conservation"}[owner conservation].

Agreement at the endpoints suffices for the total. A new revision can change the interior samples. A missing CPU counter or a decrease between retained readings still prevents a charge.
:::

:::theorem "usage-counter-coverage" (parent := "administration") (uses := "usage-committed-refresh, usage-provider-partitions") (lean := "Hydra.UsageWindow.CpuHistory.Span, Hydra.UsageWindow.CpuHistory.Span.Valid, Hydra.UsageWindow.CpuHistory.Span.Before, Hydra.UsageWindow.CpuHistory.Span.units, Hydra.UsageWindow.CpuHistory.SameMeter, Hydra.UsageWindow.CpuHistory.Covers, Hydra.UsageWindow.CpuHistory.Covers.partition, Hydra.UsageWindow.CpuHistory.audit, Hydra.UsageWindow.CpuHistory.audit_iff, Hydra.UsageWindow.CpuHistory.audit_total, Hydra.UsageWindow.CpuHistory.audit_owner")
Supply independent sampler readings at the boundaries of one meter interval and each surviving segment. After replay, the audit checks the final live profiles against one execution, incarnation, worker, work key, scope, clock and kind. Each segment must match its measured duration and CPU increase. The segments must lie inside the outer interval, advance in time without overlap and respect counter order. Require present, nondecreasing CPU readings and a sum of increases equal to the outer increase.

Every CPU microsecond between the outer counter values then belongs to exactly one live segment. A roster containing all live owners pays the outer increase. If an independent allocation assigns each such microsecond to its segment’s recorded owner, each owner pays exactly their assigned count.
:::

:::proof "usage-counter-coverage"
Represent each increase by the integers from the opening counter inclusive to the closing counter exclusive. Order gives disjointness. The union lies inside the outer range and has the same cardinality, hence equals it. Sum the owner indicators over this partition using the recovered bills. The executable test compares pairs of segments and sums widths without enumerating microseconds.

The sampler fixture records increases from 100 to 111 and 111 to 120. After correction and stale replay the bills are 9 and 11. Shifting the second pair to 110 and 119 preserves both amounts but duplicates unit 110 and loses 119. The audit refuses it. After expiration an empty live set can certify an unchanged counter over advancing time. A missing or reset closing reading still fails.
:::

:::theorem "usage-statement" (parent := "administration") (uses := "usage-counter-coverage") (lean := "Hydra.UsageWindow.CpuHistory.Statement, Hydra.UsageWindow.CpuHistory.Span.Matches, Hydra.UsageWindow.CpuHistory.Authorized, Hydra.UsageWindow.CpuHistory.auditStatement, Hydra.UsageWindow.CpuHistory.auditStatement_iff, Hydra.UsageWindow.CpuHistory.statement_owner")
An independent statement names the revision, inclusive cutoff, live keys, meter contract, counter epoch and outer readings. For each live key it gives the charge timestamp, owner and both absolute readings with their clock times and incarnations. After replay and the coverage check, compare the final window with this statement. Look up the epoch for the outer readings even when no key survives. Require the same epoch for each live record.

Each returned owner bill equals the sum of CPU increases assigned to that owner by the statement. Different successful histories under one statement give the same bills. This checks the final live set only. Earlier assignments and the order of deliveries can differ.
:::

:::proof "usage-statement"
Use the equality of live key sets to sum the recovered charges over the statement keys. For each key, coverage gives the CPU difference. Equality of the endpoints and owner then gives the corresponding summand.

Swapping the two owners in the sampler fixture changes the bills from 9 and 11 to 11 and 9. Raising all absolute counters by one preserves even the individual bills. Both histories pass coverage and fail the original statement. Missing or changed epoch evidence also fails, including for the outer readings after expiry.
:::

:::theorem "usage-settlement" (parent := "administration") (uses := "usage-statement, usage-provider-partitions") (lean := "Hydra.UsageWindow.CpuHistory.Replay, Hydra.UsageWindow.CpuHistory.Replay.run, Hydra.UsageWindow.CpuHistory.Span.times, Hydra.UsageWindow.CpuHistory.Span.CoveredBy, Hydra.UsageWindow.CpuHistory.Span.CoveredBy.partitions, Hydra.UsageWindow.CpuHistory.Settlement, Hydra.UsageWindow.CpuHistory.Settlement.Accepts, Hydra.UsageWindow.CpuHistory.Settlement.combine, Hydra.UsageWindow.CpuHistory.Settlement.accepted, Hydra.UsageWindow.CpuHistory.Settlement.segments, Hydra.UsageWindow.CpuHistory.Settlement.total, Hydra.UsageWindow.CpuHistory.Settlement.owner")
Supply the complete statement roster and an independent window for each physical counter epoch. The optional settlement check replays every statement. It requires elapsed clocks, matching incarnations within an epoch and affirmative evidence in both directions that distinct epochs charge disjoint populations. Each epoch must identify a common absolute counter and time origin across executions. The caller must establish this even when workers or scopes differ.

Within each epoch, statement intervals partition both elapsed time and CPU increments. Live charges partition each statement in both coordinates, including idle time. A complete roster of owners pays the sum of the outer counter increases. If an independent assignment of each epoch’s CPU microseconds agrees with the authorized segment owners, each owner pays exactly the count assigned across those windows. Any accepted subdivision or merger preserving those windows and that assignment preserves every bill.
:::

:::proof "usage-settlement"
Group the actual replayed bills by epoch. For both partitions, check order and containment and sum interval widths. The check never lists individual microseconds. Use the statement audits for the roster sum. For each owner, sum their indicator over the CPU partition of each epoch.

In the sampler fixture, changing the execution occurrence in both the expected and retained profiles gives two valid bills of 20 for the same interval. The combined check refuses them. A complete subdivision at 111 preserves the bills of 9 and 11. A seven-microsecond elapsed gap inside one statement or between two statements fails even with unchanged CPU coverage. An empty live set cannot cover advancing time here.

The same numerical readings on separately identified epochs give 18 and 22 only with affirmative separation evidence. Missing or negative evidence fails. Falsely labeling a repeated reading this way also passes. Nested counters require independent proof that their charged populations exclude any shared work.
:::

:::theorem "usage-cumulative-shares" (parent := "administration") (uses := "resumed-phase-history, resumed-cpu-endpoints") (lean := "Hydra.Usage.PhaseRecording.Allocation.checksShares, Hydra.Usage.PhaseRecording.Allocation.Applied.owner_bill, Hydra.Usage.PhaseRecording.Allocation.reset_rounding")
Fix one resumed stream, roster and meter epoch. At each elapsed offset from the reference event, consult an independent cumulative CPU reading in microseconds. Fix a rule giving each listed owner’s cumulative entitlement at each CPU counter value. Check the first allocation and every returned cursor. Require both readings, a counter increase equal to the sum of shares, and an entitlement increase equal to each listed owner’s share.

After any accepted history passing these additional checks, the unexpired cache charges the roster exactly the increase between the outer readings. Each listed owner pays exactly their entitlement increase between those same readings. Replaying or subdividing the interval preserves those bills whenever both histories pass with the same rule, roster and outer counter values. A rule can fail to admit a subdivision. No check constrains unlisted owners.
:::

:::proof "usage-cumulative-shares"
Reconstruct the returned allocations by offset. Sum the counter changes once per distinct offset. Repeat the same argument on the counter composed with each owner’s entitlement function. Contiguous segments share a boundary reading. A replay adds no offset.

Give the first owner half of cumulative CPU rounded up and the second half rounded down. When CPU rises from 111 to 120, the shares are 4 and 5. Rounding the nine-unit increment separately gives 5 and 4. Both pass the ordinary resume guard against the same predecessor. Only the first passes the additional check. Shifting both counters by one reverses the split while preserving total CPU, so authenticating the increase alone is insufficient.
:::

:::theorem "usage-conservation" (parent := "administration") (uses := "usage-owner-attribution, usage-provider-conservation, usage-window-refresh, usage-committed-conservation, usage-endpoint-conservation, usage-counter-coverage, usage-statement, usage-settlement, usage-cumulative-shares, managed-usage-replay, managed-cpu-series, pinned-realization-recording, pinned-realization-cpu") (tags := "open-obligation")
*Open obligation.* Verify identities, segment boundaries, units, clocks and meter epochs. Justify provider partitions, measurement fidelity, coverage before and after sampling and owner allocations. For a positive segment shared across owners, justify the split with finer measurements or an allocation rule. The {bpref "usage-cumulative-shares"}[cumulative share check] still needs an authorized rule and authenticated absolute readings. Persist the coherent revision and delivery prefix across concurrent updates and interruption. The {bpref "managed-usage-replay"}[managed evaluator files] can support an indexed observation. The {bpref "managed-cpu-series"}[per-reading audit] needs an independent witness for each neighboring observation and its meter epoch. A {bpref "pinned-realization-recording"}[managed build window] checks launch and meter identity at observed cuts. Its {bpref "pinned-realization-cpu"}[measured CPU charge] spans the first through last retained reading. Preserve the original pin and justify continuity, nonoverlap across recordings and coverage beyond those checks. The {bpref "usage-counter-coverage"}[single-meter audit] needs independent evidence binding absolute readings to the live records and one uninterrupted counter epoch. The {bpref "usage-statement"}[statement check] requires a protected source of authorized assignments and readings. Bind each supplied epoch and endpoint to the actual retained profile and attempt. Matching labels and differences can survive a replacement even if both inputs to the check agree. Charge timestamps select whole records and need a separate link to the intended time window. The single-meter audit allows elapsed gaps. The stricter {bpref "usage-settlement"}[settlement check] needs a complete protected roster, common coordinates within epochs and truthful separation evidence across epochs. The execution journal supplies no committed usage index or owner history. The {bpref "usage-committed-refresh"}[refresh proof] assumes access to that committed state and cannot validate forged cached totals.
:::
