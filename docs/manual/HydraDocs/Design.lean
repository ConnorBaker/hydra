import Hydra.Controller.JobsetRunRegistry.Allocation
import Hydra.Controller.ShardAuthority.Refinement
import Hydra.Denotation
import Hydra.Denotation.CausalAdmission
import Hydra.Denotation.CausalAdmission.Recovery
import Hydra.Denotation.CompletionFailover
import Hydra.Denotation.ConcurrentGrants
import Hydra.Denotation.EvaluationFailover
import Hydra.Denotation.EvaluationRecovery
import Hydra.Denotation.ExecutionAuthority
import Hydra.Denotation.GrantAuthorization
import Hydra.Denotation.JobsetRun
import Hydra.Denotation.JointExecution
import Hydra.Denotation.PlacementAuthority
import Hydra.Denotation.Prelaunch
import Hydra.Denotation.PreparedPlacement
import Hydra.Denotation.ProviderUsage
import Hydra.Denotation.PublicationRetention
import Hydra.Denotation.PublishedRelease
import Hydra.Denotation.RealizationAcceptance
import Hydra.Denotation.RealizationRegistration
import Hydra.Denotation.ReservedEvidence
import Hydra.Denotation.ReportReordering
import Hydra.Denotation.StandingObligation
import Hydra.Denotation.UsageHistory
import Hydra.Denotation.UsageRefresh
import Hydra.Denotation.UsageWindow
import Hydra.Denotation.WorkerExecution
import Hydra.Scheduler.Admission
import Hydra.Scheduler.BudgetSelection
import Hydra.Usage.Pause
import Hydra.Usage.ProfileCharge
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Request semantics" =>
%%%
tag := "design"
%%%

Start with the {ref "design-questions"}[questions a caller can ask]. The {ref "design-semantics"}[mathematical model] gives those questions precise meanings. The {ref "design-laws"}[laws of composition] explain when several answers justify a new one.

# Scope
%%%
tag := "design-questions"
%%%

Can a job start while evaluation is still running? Can a replacement controller recover the decision after a lost reply? Can a caller still fetch the outputs after a change of backend?

Hydra must support early use of eligible jobs and recovery of promised observations after controller loss. Changing backends must preserve Nix object identity, the provenance of accepted discoveries and the guarantees made to callers. Nix supplies the evaluation and realization relations and the criteria for valid store objects.

## Caller observations
%%%
tag := "design-observations"
%%%

* *Discovery.* Which resolved inputs and evaluation justify this job? An {ref "design-evaluation"}[accepted positive report] can justify one job before the evaluator has covered all names.
* *Outputs.* Do `out` and `dev` come from {ref "design-realization"}[one realization]? Can the caller use both at the {ref "design-publication"}[destination], and for how long?
* *Decisions.* Which {ref "design-completion"}[terminal decision] will a retry recover? Concurrent decisions for one request generation must agree with one authoritative history for that key. Distinct generations need no common decision order.
* *Future work.* Which changes trigger new work? A {ref "design-standing"}[standing policy] specifies eligibility, freshness and any promised ordering or delivery. The {ref "design-admission"}[scheduler] needs evidence of eligibility and capacity to admit work.

Local and remote evaluators, worker placement, storage, queue order and transport can vary within these guarantees. The Rust and Perl implementation supplies compatibility cases such as historical job queries. Each API compatibility claim needs a correspondence for the operations it covers. Performance and resource use need {ref "design-measurements"}[measurements] and {ref "design-accounting"}[accounting rules].

# Evidence and composition

## Mathematical semantics
%%%
tag := "design-semantics"
%%%

Give each logical request a meaning in terms of the results and effects its caller can observe. The {bpref "evidence-demand"}[demand model] maps each set of accepted facts to the set of results those facts justify.

For a deterministic operation, interpreting the constructed value must agree with applying the operation to the meanings of its inputs. Inputs with equal meanings must be interchangeable in that operation.

When the environment has a choice, specify the allowed joint outcomes and show that every reported outcome belongs to that relation. A {ref "design-progress"}[progress guarantee] also needs a strategy under stated, satisfiable assumptions.

The {ref "interfaces"}[interfaces] identify the operations to preserve. The {ref "protocols"}[protocols and sessions] describe exchanges and recovery. Protobuf, gRPC, HTTP and in-process calls are representation and transport choices whose adapters must preserve those observations.

A card marked *Open specification* describes an observation or policy that still needs a Lean definition. An *Open obligation* states a law or correspondence still to prove.

## When answers compose
%%%
tag := "design-laws"
%%%

Suppose one realization supplies `out` and another supplies `dev`. Returning them together can produce a {bpref "mixed-output-counterexample"}[pair that neither supplies]. Even a coherent pair can pass separate store checks at different times without ever being usable together.

Check what the stages share. Finite evidence composition uses the same intermediate result, output lookup uses one realization interpretation, and closure composition uses one store observation. Applying a law to a running system requires evidence for that shared context.

:::group "demand"
Evidence and composition
:::

:::definition "evidence-demand" (parent := "demand") (lean := "Hydra.Demand, Hydra.Demand.bind, Hydra.Demand.mem_bind, Hydra.Demand.residual, Hydra.Demand.residual_apply")
A demand maps a set of accepted facts to a set of justified results. Both sets are ordered by inclusion. Call a demand monotone if adding accepted facts preserves its results.
Dependent composition uses a single evidence context for both stages. A result from the first stage becomes an input to the second stage. Supplying facts early means evaluating in their union with the later facts.
:::

:::theorem "applicative-evidence-composition" (parent := "demand") (uses := "evidence-demand") (lean := "Hydra.Demand.bind_eq_readerT, Hydra.Demand.image2_eq_readerT, Hydra.Demand.image2_eq_bind")
At a common universe, dependent demand composition agrees with the bind of `ReaderT` over Mathlib's powerset monad `SetM`. Both parts read the same accepted facts.
When both demands are fixed in advance, applicative lifting of a binary function agrees with applying `Set.image2` to their answer sets in each evidence context. This also agrees with dependent composition whose second demand is fixed independently of the first answer.
For a query about one coherent realization, fix or carry its witness through both demands before projecting out the result tuple. The {bpref "mixed-output-counterexample"}[mixed-output example] shows what independent witness selection can lose.
:::

## Finite evidence and reuse

:::definition "finite-evidence-supports" (parent := "demand") (uses := "evidence-demand") (lean := "Hydra.FiniteSupports, Hydra.FiniteSupports.bind, Hydra.Demand.ofSupports")
A finite support is a sufficient set of facts for one result. Each result can have arbitrarily many alternative supports. Interpreting the representation gives the results with at least one support contained in the accepted facts.
:::

:::theorem "finite-support-monotonicity" (parent := "demand") (uses := "finite-evidence-supports") (lean := "Hydra.Demand.ofSupports_mono")
Positive results represented this way are monotone as accepted facts are added within that context.
:::

:::theorem "finite-support-characterization" (parent := "demand") (uses := "finite-evidence-supports") (lean := "Hydra.Demand.ofSupports_scottContinuous, Hydra.Demand.finite_witness_of_scottContinuous, Hydra.Demand.scottContinuous_iff_exists_ofSupports")
A demand has an exact finite-support representation if and only if it is Scott-continuous on the powerset of accepted facts. A result justified at the union of a nonempty directed family is already justified at one member. In particular, each result has a finite witness among the accepted facts.
[Mathlib Scott continuity](https://api.cslib.io/docs/Mathlib/Order/ScottContinuity.html)
:::

:::theorem "compose-finite-evidence" (parent := "demand") (uses := "finite-evidence-supports") (lean := "Hydra.Demand.bind_ofSupports")
Interpreting a dependent composition of finite supports gives the same results as composing the interpretations.
For each intermediate result, combine one support for that result with one for the continuation applied to that same result.
A final result is justified if any resulting union is contained in the accepted facts.
:::

:::proof "compose-finite-evidence"
A union lies in the accepted facts exactly when both of its component supports do.
The existential witness for the intermediate result is shared across both directions of the equality.
:::

:::theorem "reuse-accepted-evidence" (parent := "demand") (uses := "evidence-demand") (lean := "Hydra.Demand.residual_empty, Hydra.Demand.residual_union, Hydra.Demand.residual_bind")
Supply already accepted facts before or after dependent composition and obtain the same remaining demand.
Both component demands see the same union of supplied facts and further evidence.
Supplying the empty set leaves a demand unchanged. Supplying two batches successively agrees with supplying their union.
:::

:::proof "reuse-accepted-evidence"
Evaluate both sides in an arbitrary further evidence context.
Each side uses the same union at both lookups in the dependent composition.
:::

# Evaluation and provenance
%%%
tag := "design-evaluation"
%%%

For a job seen during evaluation, follow the {ref "evaluation-interface"}[discovery interface] from an accepted report to a lookup. For a missing job, check which names the evaluator has covered before concluding absence.

:::group "evaluation"
Job discovery and provenance
:::

:::definition "discovery-observation" (parent := "evaluation") (lean := "Hydra.Evaluation.Discovery, Hydra.Evaluation.Discovery.lookup, Hydra.Evaluation.InputObservation, Hydra.Evaluation.Result, Hydra.Evaluation.Observation, Hydra.Evaluation.Observation.admissible, Hydra.Evaluation.Result.cite")
A discovery retains reports and the names they cover. Lookup returns a present job or an explicit error from a report, absence for a covered name with no report, and uncertainty elsewhere.
An input observation has an identity, effective input key, and provenance.
An answer cites a discovery result with its own source observation.
:::

:::definition "report-extension" (parent := "evaluation") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Discovery.ExtendsReports")
A discovery view extends the reports of an earlier view if it preserves every previously accepted named report. This condition concerns reports in the same evaluation.
:::

:::theorem "report-lookup-stability" (parent := "evaluation") (uses := "report-extension") (lean := "Hydra.Evaluation.Discovery.lookup_report_iff, Hydra.Evaluation.Discovery.extendsReports_iff_lookup_eq_on_reports, Hydra.Evaluation.Discovery.lookup_present_of_extendsReports")
Report extension is equivalent to lookup agreement on the names already reported, independent of coverage. A compatible later view still observes each previously reported job.
:::

:::theorem "evaluation-reuse" (parent := "evaluation") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Result.cite_admissible_iff, Hydra.Evaluation.Result.cite_lookup, Hydra.Evaluation.Result.cite_observation, Hydra.Evaluation.Result.cite_result")
Once discovery evidence is admitted, admissibility factors through the specification, effective inputs, and evaluation context. A request with those same values may cite the result while retaining both its own input observation and the original discovery provenance. A caller's evidence rule must still establish whether this prefix or sealed outcome meets the requested policy.
:::

:::theorem "absence-requires-coverage" (parent := "evaluation") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Discovery.lookup_absent_iff, Hydra.Evaluation.Discovery.reports_do_not_determine_absence")
Lookup reports absence exactly when the name is covered and has no report.
Two discoveries with identical reports can give absence and uncertainty respectively when their coverage differs.
:::

:::theorem "known-discovery-observation-stability" (parent := "evaluation") (uses := "report-lookup-stability, absence-requires-coverage") (lean := "Hydra.Evaluation.Discovery.lookup_eqOn_known_iff, Hydra.Evaluation.Discovery.extendsReports_can_change_absence")
Agreement on every previously known lookup is equivalent to preserving the reported bindings and keeping each previously absent name unreported and covered. Report extension alone preserves positive bindings. It can change an absence into a present job while leaving the coverage sets equal.
:::

:::definition "accepted-report-prefix" (parent := "evaluation") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Prefix, Hydra.Evaluation.Prefix.offer, Hydra.Evaluation.Prefix.finish")
One evaluation has a fixed input observation and at most one accepted answer per name. An open prefix accepts an answer for a previously unreported name. Offering the same normalized answer is a duplicate, and offering a different answer at that name is a conflict.
Finishing the open discovery seals the prefix and records the supplied terminal observation and any separately justified coverage certificate. Offers to a sealed prefix are closed.
:::

:::theorem "accepted-report-preservation" (parent := "evaluation") (uses := "accepted-report-prefix, report-extension, absence-requires-coverage") (lean := "Hydra.Evaluation.Prefix.offer_inserted_iff, Hydra.Evaluation.Prefix.offer_unchanged, Hydra.Evaluation.Prefix.offer_lookup_of_inserted, Hydra.Evaluation.Prefix.offer_extendsReports, Hydra.Evaluation.Prefix.offer_preserves_result_source, Hydra.Evaluation.Prefix.finish_preserves_source_and_reports, Hydra.Evaluation.Prefix.finish_lookup_absent_iff, Hydra.Evaluation.Prefix.finish_idempotent")
Every offer preserves earlier bindings and the input observation. An offer inserts exactly when the prefix is open and the name is fresh. Lookup then observes the inserted answer. Every other disposition leaves the prefix unchanged.
The first finish preserves the reports and input observation. After it, a missing report establishes absence exactly for a name in the supplied certificate. Later finishes preserve the first terminal observation and certificate.
:::

Terminal status describes how evaluation ended. Certifying a scope requires evidence that every report that could affect a name in that scope has been accounted for. In particular, a delayed report can leave a name unknown even after a receiver learns the terminal status. This prefix model introduces coverage at its finish. Exposing certified subtrees while the rest of the evaluation continues would need a law for extending coverage and preserving the absence already established.

:::theorem "discovery-restriction" (parent := "evaluation") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Discovery.lookup_restrict")
Restricting both reports and coverage to a set of names commutes with observing them.
Lookup agrees inside that set and returns unknown elsewhere.
:::

## Distributed discovery

:::group "distributed-discovery"
Scoped evaluation
:::

:::theorem "scoped-discovery-restrictions" (parent := "distributed-discovery") (uses := "discovery-restriction") (lean := "Hydra.Evaluation.Distributed.assemble_restrictions, Hydra.Evaluation.Distributed.assemble_union")
For one invocation and source, assembly takes the relational image of admitted fragments and preserves unions. Projecting a reference discovery to several scopes and assembling those projections agrees with projecting it to the union of those scopes. Repeating the same fragment adds no observation.
:::

:::theorem "scoped-discovery-coverage" (parent := "distributed-discovery") (uses := "scoped-discovery-restrictions, absence-requires-coverage") (lean := "Hydra.Evaluation.Distributed.mem_assemble_iff, Hydra.Evaluation.Distributed.assemble_present_iff, Hydra.Evaluation.Distributed.assemble_absent_iff, Hydra.Evaluation.Distributed.assemble_has_lookup_iff, Hydra.Evaluation.Distributed.assemble_eq_knownGraph_iff")
An admitted fragment can justify a positive report or diagnostic within its scope. A missing report requires coverage. The assembly gives one partial lookup exactly when all known answers for the same name agree. Exact equality with a reference view requires agreement and evidence for every known reference answer.
:::

:::theorem "scoped-discovery-correlation" (parent := "distributed-discovery") (uses := "scoped-discovery-coverage") (lean := "Hydra.Evaluation.Distributed.local_admissibility_does_not_compose")
Two disjoint fragments can share the parent and source and each agree with an admissible evaluation, while their assembly agrees with none. Use one common witness for correlated outcomes.
:::

:::theorem "scoped-membership-agreement" (parent := "distributed-discovery") (lean := "Hydra.Evaluation.Distributed.scoped_membership_union, Hydra.Evaluation.Distributed.scoped_membership_common_iff")
Exact membership observations on several scopes admit a common set precisely when they agree on every covered overlap. The union of covered positives supplies a witness. The observations leave membership outside the covered scopes unconstrained. For evaluation, a common set of names still needs a joint input and evaluator interpretation.
:::

:::theorem "exact-discovery-inventories" (parent := "distributed-discovery") (uses := "scoped-membership-agreement, absence-requires-coverage") (lean := "Hydra.Evaluation.Distributed.Coverage.discovery, Hydra.Evaluation.Distributed.Coverage.reported, Hydra.Evaluation.Distributed.Coverage.exact_iff_overlap_and_union, Hydra.Evaluation.Distributed.Coverage.lookup_absent_iff")
An inventory lists the names reported within its scope, including diagnostics. Given a retained report map, the inventories are exact precisely when they agree on every overlap and their combined listings match report membership throughout the union of scopes. With exact inventories, a name is absent precisely when some scope covers it and no scope lists it.
:::

:::theorem "discovery-inventory-omissions" (parent := "distributed-discovery") (uses := "exact-discovery-inventories") (lean := "Hydra.Evaluation.Distributed.Coverage.union_does_not_check_overlap, Hydra.Evaluation.Distributed.Coverage.overlap_does_not_check_retained_reports")
Checking the union alone misses an omission when a second inventory lists the shared name. Checking overlaps alone accepts two inventories that both omit a retained job.
:::

:::theorem "common-discovery-reference" (parent := "distributed-discovery") (uses := "exact-discovery-inventories, known-discovery-observation-stability") (lean := "Hydra.Evaluation.Distributed.Coverage.admissible_iff, Hydra.Evaluation.Distributed.Coverage.compatible_partial_reference")
When are inventories exact and all known answers consistent with one permitted discovery? Every scoped listing must have a retained report. One permitted discovery must preserve every retained job and diagnostic, including those outside the scopes, and show absence at every scoped omission. Together these conditions suffice and each is necessary.

In the checked example two scopes share an omission. One also lists a job. The reference covers just the omission and agrees on both the job and a diagnostic outside the scopes.
:::

:::theorem "discovery-reference-counterexamples" (parent := "distributed-discovery") (uses := "common-discovery-reference, scoped-discovery-correlation") (lean := "Hydra.Evaluation.Distributed.Coverage.membership_does_not_check_bindings, Hydra.Evaluation.Distributed.Coverage.local_absence_does_not_identify_common_reference")
Even agreement on membership everywhere and on a covered absence allows a job to replace a diagnostic outside the scopes. Choosing a separate reference for each name also fails. Permit exactly two reference lookups. One reports both jobs and the other declares both absent. A job at one name and absence at the other each have a witness, but the pair has none.
:::

:::theorem "discovery-repartition" (parent := "distributed-discovery") (uses := "known-discovery-observation-stability") (lean := "Hydra.Evaluation.Distributed.Coverage.repartition_iff, Hydra.Evaluation.Distributed.Coverage.AgreesWith, Hydra.Evaluation.Distributed.Coverage.lookup_eqOn_union, Hydra.Evaluation.Distributed.Coverage.lookup_eqOn_overlap")
With a fixed report map, changing the scopes preserves all previously known answers exactly when the new scopes still cover every previous absence. With different maps, suppose each agrees with the same reference on report values within its scopes and the reference covers every omission there. The resulting lookups agree wherever both partitions supply coverage.
:::

### Combining shard reports

:::group "distributed-evaluator-correspondence"
Distributed evaluator correspondence
:::

:::theorem "shard-positive-refinement" (parent := "distributed-evaluator-correspondence") (uses := "iets-finite-request-observations, shard-parent-seal-observations, shard-report-realization-materialization") (lean := "Hydra.Controller.ShardAuthority.Refinement.common, Hydra.Controller.ShardAuthority.Refinement.consistent, Hydra.Controller.ShardAuthority.Refinement.independent_is_insufficient, Hydra.Controller.ShardAuthority.Refinement.open_refinement, Hydra.Controller.ShardAuthority.Refinement.recovered, Hydra.Controller.ShardAuthority.Refinement.completed, Hydra.Controller.ShardAuthority.Refinement.missing, Hydra.Controller.ShardAuthority.Refinement.replacement")
Fix one Iets input and partition. Take a finite family of validated journal prefixes. Match each supplied worker to its assignment and cursor binding and each positive report to its owning chunk. Assume each prefix’s normalized positive facts fit some permitted answer for this input. Assume the permitted family is nonempty and any two permitted answers extend to a permitted answer preserving both sets of positives. Then one permitted answer explains all these jobs. Repeated equal facts do not matter. Conflicts refute the premises. Even two disjoint positives may otherwise be permitted only separately.

For an open parent, link every canonical citation to such a read. The known lookup graph, after projecting citations to facts, is included in one permitted graph. For the finite requested names, require both the manifest and replay checks to succeed on the configured parent. Link each checked child’s positive receipts to their exact ordinals in a matching completed cursor. Each first citation for a requested name then agrees with a settled replay. The merged positive facts agree exactly with one permitted answer on those names. If a requested name has no positive in the family, backed joint certification is impossible. An earlier positive from the same family keeps its normalized value across replacement.
:::

:::theorem "distributed-evaluator-refinement" (parent := "distributed-evaluator-correspondence") (uses := "shard-positive-refinement, common-discovery-reference, discovery-repartition, evaluation-shard-publication, evaluation-replacement-reports") (tags := "open-obligation")
*Open obligation.* Establish that the actual evaluator results admit the common interpretation above. Justify the inventory scopes, provisioning, immutable journal reads and replay. Check authority at admission when replacement races a late report. A historical grant alone cannot settle that race, and a checked candidate need not have committed a seal. The positive facts preserve segmented names and normalized derivations and outputs. Establish absence, diagnostic agreement, exhaustive coverage and aggregate correctness separately, including ancestor failures and unresolved shards.
:::

:::theorem "scoped-shard-frontier" (parent := "distributed-discovery") (uses := "scoped-discovery-coverage") (lean := "Hydra.Evaluation.ShardAuthority.State.perform_accounted, Hydra.Evaluation.ShardAuthority.State.settle_installs, Hydra.Evaluation.ShardAuthority.State.stale_settlement_refused, Hydra.Evaluation.ShardAuthority.State.perform_replay, Hydra.Evaluation.ShardAuthority.State.readyToSeal_iff")
The parent accounts for names through certified coverage, explicit failure, or outstanding scopes. A valid settlement replaces one obligation with its certified portion and the declared finite successors in one transition. The union of accounted names is preserved. A stale child cannot settle its former obligation. Exact replay preserves both the recorded receipt and the current state.
:::

:::theorem "canonical-shard-report-citation" (parent := "distributed-discovery") (uses := "job-membership, realization-registration-replay, scoped-shard-frontier") (lean := "Hydra.Evaluation.ShardReportIdentity.State.extends_of_steps, Hydra.Evaluation.ShardReportIdentity.State.compatible_reuses_registration, Hydra.Evaluation.ShardReportAuthority.claim_fences_reports, Hydra.Evaluation.ShardReportAuthority.fresh_accepted_authorized, Hydra.Evaluation.ShardReportAuthority.replay_receipt")
Once a positive answer is accepted, its original child report citation remains visible. An exact historical retry can recover its receipt after replacement. Fresh unauthorized reports cannot add a binding. A compatible answer from a new child uses the first accepted citation and recovers the existing realization key.
:::

:::theorem "durable-shard-delegation" (parent := "distributed-evaluator-correspondence") (uses := "distributed-evaluator-refinement, durable-evaluation-journal, scoped-shard-frontier, canonical-shard-report-citation, shard-settlement-receipt") (tags := "open-obligation")
*Open obligation.* Show that the frontier and citation laws hold together across authority replacement and recovery. An unresolved region keeps an outstanding obligation until certified coverage or explicit failure accounts for it. A guarded settlement can discharge an obligation and install successor obligations for its uncovered regions in one transition. A replacement authority sees either the original obligation or the recorded outcome and all successors. Exact retries recover the original receipts, and a superseded child cannot extend the authoritative coverage. When an accepted positive later reappears under a different child attempt, the logical realization intent keeps its original accepted binding and key. Physical execution can outlive that authority change.
:::

## Membership and report replay

:::definition "job-membership" (parent := "evaluation") (uses := "discovery-observation, report-extension") (lean := "Hydra.Evaluation.Result.membership, Hydra.Evaluation.MembershipHistory, Hydra.Evaluation.MembershipHistory.lookup, Hydra.Evaluation.MembershipHistory.Accepts, Hydra.Evaluation.MembershipHistory.record")
A historical job lookup addresses an invocation and a job name. A positive result retains the original input observation and the whole reported job, including its derivation and named outputs when supplied. For a previously recorded invocation, an update must keep its source and extend its accepted reports. The operation leaves the history unchanged when the update is incompatible.
:::

:::theorem "membership-history" (parent := "evaluation") (uses := "job-membership, accepted-report-preservation") (lean := "Hydra.Evaluation.Result.membership_iff_lookup, Hydra.Evaluation.MembershipHistory.lookup_record_of_accepts, Hydra.Evaluation.MembershipHistory.lookup_record_of_ne, Hydra.Evaluation.MembershipHistory.accepts_offer_of_recorded, Hydra.Evaluation.MembershipHistory.accepts_finish_of_recorded, Hydra.Evaluation.MembershipHistory.lookup_record_preserved, Hydra.Evaluation.MembershipHistory.lookup_foldl_record_preserved")
Positive lookup returns the reported job and its source. Recording a compatible result exposes its memberships at that invocation and leaves lookups at other invocations unchanged. Report offers and finishing are compatible updates of an already recorded prefix. Every finite sequence of proposed records preserves each earlier positive lookup.
:::

:::theorem "input-does-not-identify-membership" (parent := "evaluation") (uses := "membership-history") (lean := "Hydra.Evaluation.MembershipHistory.input_observation_does_not_determine_membership")
Two invocations can have the same input observation and report different jobs at the same name. A lookup keyed by the input observation alone cannot recover both answers.
:::

The model takes attributed invocations and sources as input. A runtime correspondence must preserve that attribution and the history it promises to recover. Absence queries use a discovery view and its coverage. A current-result query also needs a policy for selecting an invocation.

:::group "evaluation-journal-semantics"
Evaluation replay and checkpoints
:::

:::theorem "disjoint-invocation-allocation" (parent := "evaluation-journal-semantics") (uses := "journal-invocation-namespace") (lean := "Hydra.Controller.JobsetRunRegistry.InvocationRange, Hydra.Controller.JobsetRunRegistry.Separate, Hydra.Controller.JobsetRunRegistry.Allocation.reserve, Hydra.Controller.JobsetRunRegistry.Allocation.exists_reserve, Hydra.Controller.JobsetRunRegistry.Allocation.reserve_owner, Hydra.Controller.JobsetRunRegistry.Allocation.reserve_key_injective, Hydra.Controller.JobsetRunRegistry.Allocation.reserve_disjoint")
Every allocation carries evidence that one successful range check produced both its bounds and the binding recorded by the registry. When a registry accepts an assignment of inclusive invocation ranges, it returns the interval listed for the requested owner. Every number in an assigned range identifies a unique entry. Under the same assignment two distinct owners receive disjoint intervals, including their endpoints.
:::

The check covers one assignment. For example, one list gives numbers 1 through 17 to registry A. A second list gives those numbers to registry B. Both lists pass when checked separately. All allocators sharing a journal must agree on ownership, and each owner must preserve its own allocation history. Numeric order across owners says nothing about the order of their commits.

:::theorem "attempt-scoped-report-replay" (parent := "evaluation-journal-semantics") (uses := "discovery-observation") (lean := "Hydra.Evaluation.Journal.replay, Hydra.Evaluation.Journal.replay_append")
For a finite sequence of receipts attributed to invocations, replaying the chosen invocation's prefix into a checkpoint gives the same inbox after replaying the suffix as consuming the whole sequence. The checkpoint carries the retained terminal marker and its report inbox.
:::

:::theorem "evaluation-replay-ablations" (parent := "evaluation-journal-semantics") (uses := "attempt-scoped-report-replay, input-does-not-identify-membership") (lean := "Hydra.Evaluation.Journal.prefix_does_not_determine_continuation, Hydra.Evaluation.Journal.mixing_attempts_can_seal")
The same visible discovery prefix can arise with and without a pending terminal marker. A late report then gives different absence answers. Two invocations with the same source also have independent gaps. Combining a marker from the first with a report from the second can falsely certify absence.
:::

:::theorem "report-action-trace-composition" (parent := "evaluation-journal-semantics") (uses := "attempt-scoped-report-replay, evaluation-replay-ablations") (lean := "Hydra.Evaluator.ReportDelivery.State.trace_append")
The action trace of two concatenated delivery chunks is the first chunk's trace followed by the second chunk's trace from the full receiver checkpoint reached after the first. Thus the list concatenation law threads the retained positions and terminal marker.
:::

:::theorem "compatible-report-reordering" (parent := "evaluation-journal-semantics") (uses := "accepted-report-preservation, attempt-scoped-report-replay") (lean := "Hydra.Evaluator.ReportDelivery.State.project_two_reports_comm, Hydra.Evaluator.ReportDelivery.State.conflicting_reports_change_projection")
For one invocation and fixed terminal marker or open range, two fresh admissible reports at distinct positions preserve the final discovery under exchange if they agree whenever their names coincide. In the counterexample two distinct positions report conflicting answers at one name. Lookup observes the first accepted answer and changes when their order changes. The observation law concerns the projected discovery and allows different action traces.
:::

:::theorem "evaluation-promotion-observations" (parent := "evaluation-journal-semantics") (uses := "attempt-scoped-report-replay, evaluation-replay-ablations") (lean := "Hydra.Evaluation.Journal.Failover.acknowledged_report_survives, Hydra.Evaluation.Journal.Failover.acknowledged_marker_survives, Hydra.Evaluation.Journal.Failover.acknowledged_seal_survives")
Fix an invocation, its input observation, and its replay checkpoint. The acknowledged journal prefix is protected, the promoted history extends that protected prefix, and the serving snapshot extends the promoted history. The serving inbox then preserves each accepted report at its original position and returns its named job or diagnostic. Exact report replay leaves that inbox unchanged and emits no new action. The first retained terminal marker also survives. When the acknowledged inbox contains the marker's full report range, the entire sealed inbox survives.

A surviving marker can still have outstanding report positions. The serving path must establish that its snapshot and checkpoint justify the protected prefix before applying these laws.
:::

## Preventing a delayed evaluator launch

A controller withdraws an evaluation while its start request may still be in flight. What can establish that no producer acquired permission for this attempt?

:::definition "prelaunch-authority" (parent := "evaluation-journal-semantics") (lean := "Hydra.Evaluation.Prelaunch.Winner, Hydra.Evaluation.Prelaunch.begin, Hydra.Evaluation.Prelaunch.prelaunch, Hydra.Evaluation.Prelaunch.terminal")
Two commands compete for the first binding of one attempt. Ordinary begin binds the source and grants permission to launch only on creation. Prelaunch binds the source, seals the attempt with zero reports and records the origin of that seal in one decision.

A different source conflicts. For the same source, ordinary begin replays either binding without granting permission. Prelaunch returns occupied if ordinary begin won, even if the producer never ran. If prelaunch won, the same outcome replays and a different outcome conflicts.
:::

:::theorem "prelaunch-winner" (parent := "evaluation-journal-semantics") (uses := "prelaunch-authority") (lean := "Hydra.Evaluation.Prelaunch.begin_created_iff, Hydra.Evaluation.Prelaunch.prelaunch_won_iff, Hydra.Evaluation.Prelaunch.Extends, Hydra.Evaluation.Prelaunch.replay, Hydra.Evaluation.Prelaunch.replay_extends, Hydra.Evaluation.Prelaunch.never_both")
Ordinary begin creates permission exactly when the attempt is unused. Prelaunch returns creation or replay exactly when the resulting binding records a prelaunch decision for that source and outcome. Extending the ordered command history preserves each attempt's first binding, including which command won.

In one such history a successful prelaunch excludes ordinary creation for that attempt anywhere in the history. This rules out both a delayed begin and an earlier permission awaiting use, even if the two commands name different sources.
:::

:::theorem "prelaunch-promotion" (parent := "evaluation-journal-semantics") (uses := "prelaunch-winner, protected-authority-promotion-history") (lean := "Hydra.Evaluation.Prelaunch.protected_stop_blocks_launch, Hydra.Evaluation.Prelaunch.protected_begin_blocks_stop, Hydra.Evaluation.Prelaunch.protected_retry_after_promotion")
Suppose the protected prefix includes the winning command. After any finite sequence of appends, protections and writer promotions, every authoritative snapshot retains the winner. If prelaunch won, its exact retry replays and no ordinary begin can create permission. If ordinary begin won, its exact retry replays and prelaunch for that source returns occupied for every outcome. Neither conclusion requires delivery of the original reply.

In the checked example the successor serves a journal containing the protected prelaunch decision followed by a delayed ordinary begin. The prelaunch retry still recovers the original decision.
:::

:::theorem "prelaunch-omissions" (parent := "evaluation-journal-semantics") (uses := "prelaunch-promotion") (lean := "Hydra.Evaluation.Prelaunch.same_terminal_different_origin, Hydra.Evaluation.Prelaunch.empty_read_permits_begin, Hydra.Evaluation.Prelaunch.unprotected_stop_can_disappear")
Reading an unused attempt leaves a delayed begin free to acquire permission, even if prelaunch won for another attempt. A zero-report terminal can look identical whether a producer or prelaunch supplied it, yet the same prelaunch request returns occupied in one case and replay in the other. Even a successor that fences the old writer can discard an unprotected prelaunch decision and admit the delayed producer.
:::

An adapter must order both commands at one authority, fence former writers and protect the winner before acting on it. Only ordinary creation may issue launch permission. If ordinary begin won, establishing {bpref "settlement-covers-pending-starts"}[safe release of the hold] still requires accounting for the producer and any permission it can exercise.

## Replacing an interrupted evaluation

A producer has stopped sending reports. Can a successor continue the same request while the first producer might still run? The scheduler needs capacity for the successor. The journal must distinguish the two attempts, and the controller must decide which reports it can still accept.

:::theorem "open-evaluation-quiescence" (parent := "evaluation-journal-semantics") (uses := "attempt-scoped-report-replay, worker-settlement-quiescence") (lean := "Hydra.Evaluation.Recovery.open_prefix_does_not_decide_quiescence")
Two executions deliver the same positive report at position zero and no terminal marker. One producer remains active. The other has confirmed quiescence. No test of the report inbox can distinguish these states, yet settlement retains the first hold and releases the second.
:::

:::theorem "evaluation-replacement-grant" (parent := "scheduling") (uses := "live-grant-history, atomic-reservation-and-grant, grant-receipt-replay") (lean := "Hydra.Evaluation.Recovery.replacement_granted, Hydra.Evaluation.Recovery.stale_comparison_refused")
Suppose the current snapshot shows the original receipt, its matching pending dispatch and all original allocations held. A fresh operation for the same generation expects the current assignment. If its placement is admissible with those holds, the grant installs the next assignment, records its receipt and adds exactly the new allocations. They are disjoint from the original ones. Replaying the original grant returns its old assignment and leaves the new state unchanged. A competing fresh operation still expecting that old assignment cannot obtain a grant in the new state.
:::

This comparison requires no evidence that the original producer died. An adapter must separately justify {bpref "grant-reuse-and-replacement"}[continuous ownership of the allocations] and {bpref "settlement-covers-pending-starts"}[release of each hold].

:::theorem "evaluation-attempt-freshness" (parent := "evaluation-journal-semantics") (uses := "journal-invocation-namespace") (lean := "Hydra.Evaluation.Recovery.attempt_injective")
Within one journal, give allocators pairwise disjoint invocation ranges. For each invocation retain a single finite sequence of grants with strictly increasing attempt numbers at adjacent positions. The invocation and attempt number together identify a unique position across all these sequences.
:::

:::theorem "evaluation-replacement-omissions" (parent := "scheduling") (uses := "evaluation-replacement-grant, evaluation-attempt-freshness") (lean := "Hydra.Evaluation.Recovery.replacement_capacity, Hydra.Evaluation.Recovery.assignment_does_not_freshen_attempt")
Each producer needs one slot. A one-slot pool refuses the replacement without changing the original grant. With two slots the successor receives assignment one, both slots stay held and retrying the first grant still returns assignment zero.

In a second example the work descriptor carries the journal attempt number. Three grants acquire distinct assignments and allocations but use attempt numbers 0, 1 and 0. Each attempt number differs from the preceding one, yet the third producer reuses the first journal key.
:::

:::theorem "evaluation-replacement-reports" (parent := "evaluation-journal-semantics") (uses := "evaluation-replacement-grant, evaluation-attempt-freshness, attempt-scoped-report-replay, canonical-shard-report-citation") (lean := "Hydra.Evaluation.Recovery.other_attempts_preserve, Hydra.Evaluation.Recovery.superseded_reports")
Appending events only for other attempts leaves the original attempt's replayed inbox unchanged.

Consider a report policy within one authority history. Each producer is identified by its request generation and assignment. Admission checks new reports against the current pending assignment. Once the successor holds the dispatch, the preceding producer fails that check. Its exact retry of an accepted report still retrieves the recorded citation. A report from that producer at a previously unseen address is unauthorized. Both operations leave the report authority unchanged.
:::

# Realization and dynamic outputs
%%%
tag := "design-realization"
%%%

A caller can request named outputs directly or cite a discovery. The {ref "realization-interface"}[realization interface] must preserve the evidence required by the acceptance policy in either case.

:::group "realization"
Named output bundles
:::

:::definition "realization-witness" (parent := "realization") (uses := "evidence-demand, dynamic-output-lookup") (lean := "Hydra.Realization.admissibleResults")
The caller's acceptance policy assigns a set of allowed interpretations to the accepted evidence. For a resolved root derivation, a chain of generated outputs, and a set of requested names, each answer comes from one allowed interpretation. The chain resolves to one terminal derivation, and that interpretation supplies all requested outputs from its bundle. An explicit chain request still resolves the chain when the requested name set is empty.
:::

:::definition "realization-acceptance-policy" (parent := "realization") (uses := "realization-witness") (lean := "Hydra.Realization.Acceptance.Evidence, Hydra.Realization.Acceptance.Policy, Hydra.Realization.Acceptance.Accepts, Hydra.Realization.Acceptance.allowed, Hydra.Realization.Acceptance.Supplies")
Fix the resolved input identity, root derivation and policy for one query. Each observation binds an input and root to an interpretation and its provenance. The caller decides what identifies the input, what evidence establishes a valid realization, which origins to trust and how fresh an observation must be. Provenance can record the authority that resolved a store address.

Check the input, root and all three criteria on one observation before admitting its interpretation. An observation may combine several supporting records. Use the same root when resolving the chain of generated derivations.
:::

:::theorem "accepted-realization-substitution" (parent := "realization") (uses := "realization-acceptance-policy") (lean := "Hydra.Realization.Acceptance.answer_iff, Hydra.Realization.Acceptance.results_insert, Hydra.Realization.Acceptance.substitute")
An answer is admissible exactly when one accepted observation resolves the chain and supplies every requested artifact. After adding such an observation, the answers are the union of the previous answers and this one. A fresh attempt and an import can therefore replace one another in that set if each qualifies and both supply the same selected artifacts. Their provenance and unrequested outputs may differ.
:::

This equality concerns only the selected answers under a fixed policy. A caller asking for provenance can distinguish the two. Publication also requires usability at the destination.

:::theorem "same-address-insufficient" (parent := "realization") (uses := "accepted-realization-substitution") (lean := "Hydra.Realization.Acceptance.same_address_insufficient")
Take the string `out` as the reported artifact and a Boolean as the caller's trust judgment about its resolution. Two observations for the requested input report that same address. One is trusted but stale. The other is fresh but untrusted. A third is trusted and fresh for a different input. Together they supply no acceptable answer. Adding a trusted, fresh observation for the requested input justifies the answer at that address.
:::

The adapter must still establish what the address resolved to and how the caller's checks apply.

:::theorem "restrict-realization-witness" (parent := "realization") (uses := "realization-witness") (lean := "Hydra.Realization.restrict_admissibleResults, Hydra.Realization.mem_restrict_admissibleResults_iff")
With the same policy, evidence, and chain, restricting each answer to fewer names preserves admissibility. A smaller answer arises as the restriction of a larger answer exactly when one allowed interpretation supplies that smaller answer and defines the outputs at all the larger selection's names.
:::

## Citing a discovered job

:::definition "cited-realization-results" (parent := "realization") (uses := "job-membership, evidence-demand") (lean := "Hydra.Realization.citedResults")
A cited job request uses the demand of the positively reported job and retains the original input observation and job name with each result.
:::

:::theorem "realization-citation-from-membership" (parent := "realization") (uses := "membership-history") (lean := "Hydra.Realization.Citation.fromHistory_eq_some_iff, Hydra.Realization.Citation.fromHistory_record_preserved")
At a named invocation and job name, a positive historical report and the caller's selection policy justify a citation for a realization request. The citation retains the original job and input attribution. Recording later compatible observations preserves it under the same selection rule. The authority to activate or dispatch work can still change.
:::

:::theorem "received-report-cited-demand" (parent := "realization") (uses := "cited-realization-results, discovery-observation") (lean := "Hydra.Evaluation.Journal.cited_results_of_received")
Receiving a positive report exposes precisely the attributed result set of that job's realization demand. The result uses the caller's supplied realization interpretation and evidence. It applies while the evaluator is still open.
:::

:::theorem "cited-and-direct-realization" (parent := "realization") (uses := "cited-realization-results") (lean := "Hydra.Realization.image_citedResults_of_present, Hydra.Realization.citedResults_eq_empty_of_no_member")
For a positively reported job, projecting out the citation gives exactly the answers of the same resolved demand under the same evidence. If the report supplies no positive membership for that name, the cited request has no answers. Relating real CI and direct routes to that same demand requires evidence of their resolution, selection, and acceptance policy.
:::

## Combining named outputs

:::theorem "independent-output-queries" (parent := "realization") (lean := "Hydra.Realization.independent_projections_exact_iff")
Project the admissible pairs of named outputs to each output separately, and combine the projections by Cartesian product.
This gives the original set of pairs exactly when every recombination across two admissible pairs is admissible.
:::

:::theorem "mixed-output-counterexample" (parent := "realization") (lean := "Hydra.Realization.independent_projections_can_add_outcomes")
Two admissible pairs can agree within each pair and disagree across pairs.
The product of their projections contains a mixed pair supplied by neither witness.
:::

## Following a generated derivation

:::definition "dynamic-output-lookup" (parent := "realization") (lean := "Hydra.Realization.Interpretation, Hydra.Realization.Interpretation.output, Hydra.Realization.Interpretation.resolveChain, Hydra.Realization.Interpretation.resolveOutput")
Fix an interpretation that supplies one named output bundle per realized derivation and an interpretation of generated derivation objects.
Each step selects the named output from that bundle and follows it as a derivation. A final lookup reads the requested output from the last derivation.
A joint request asks for outputs from the same bundle.
:::

:::theorem "compose-output-lookups" (parent := "realization") (uses := "dynamic-output-lookup") (lean := "Hydra.Realization.Interpretation.resolveChain_append, Hydra.Realization.Interpretation.resolveOutput_append")
Resolve a chain of output names by composing the corresponding lookups in one coherent context.
Resolving a concatenated chain agrees with resolving the first chain and using the resulting derivation for the second.
This is Kleisli composition for `Option`, obtained from `List.foldlM_append` and `Option.bind_assoc`. The selected derivation determines where the next lookup takes place.
:::

:::theorem "output-lookup-stability" (parent := "realization") (uses := "dynamic-output-lookup") (lean := "Hydra.Realization.Interpretation.Extends, Hydra.Realization.Interpretation.extends_iff, Hydra.Realization.Interpretation.resolveChain_stable, Hydra.Realization.Interpretation.resolveOutput_stable")
An extension of the interpretation preserves every known named output binding. With the same interpretation of generated derivation objects, an already successful chain or output lookup yields the same result.
:::

# Availability and publication
%%%
tag := "design-publication"
%%%

## References and availability

:::group "reference-closures"
References and availability
:::

:::definition "reference-closure" (parent := "reference-closures") (lean := "Hydra.Availability.referenceClosure, Hydra.Availability.usable")
Fix an interpretation with known object identities and a complete reference relation.
The reference closure is the relational image of the roots under reflexive transitive reachability.
For a given store observation, usability means that the accessible objects include that closure.
:::

:::theorem "usable-root-adjunction" (parent := "reference-closures") (uses := "reference-closure") (lean := "Hydra.Availability.usableRoots, Hydra.Availability.usable_iff_subset_usableRoots")
The right adjoint of the reference image sends a set of accessible objects to the largest set of roots whose reference closure it contains. A query is usable exactly when its roots belong to that set.
The adjunction is Mathlib's `SetRel.image_subset_iff` applied to the reflexive transitive closure of the reference relation.
:::

:::theorem "reference-closure-union" (parent := "reference-closures") (uses := "reference-closure") (lean := "Hydra.Availability.referenceClosure_union, Hydra.Availability.usable_union")
In one object interpretation, the transitive reference closure of a union of roots is the union of their closures.
Querying usability for the combined roots is equivalent to querying both sets of roots in the same store observation.
:::

:::theorem "reference-closure-certificate" (parent := "reference-closures") (uses := "reference-closure") (lean := "Hydra.Availability.usable_iff_exists_closed_subset, Hydra.Availability.finite_usable_iff_exists_finite_closed_subset")
Roots are usable exactly when they belong to a set contained in the artifacts accepted together in one store observation and closed under immediate references.
Usability and finiteness of the reference closure hold together exactly when such a certificate can be finite. A backend certificate depends on evidence that its immediate reference information is complete.
:::

:::theorem "root-presence-insufficient" (parent := "reference-closures") (uses := "reference-closure") (lean := "Hydra.Availability.root_presence_is_insufficient")
There is a store observation containing every requested root where usability fails.
A single root with one unavailable reference witnesses the difference.
:::

:::definition "addressed-reference-closure" (parent := "reference-closures") (uses := "reference-closure") (lean := "Hydra.AddressedClosure.usable")
For artifacts that declare their references by address, one view supplies address resolution and accepted artifact identities. The roots have exact identities. They are usable when all addresses needed along their transitive references resolve to accepted artifacts in that view.
:::

:::theorem "addressed-closure-certificate" (parent := "reference-closures") (uses := "addressed-reference-closure, reference-closure-certificate") (lean := "Hydra.AddressedClosure.usable_iff_exists_closed_subset, Hydra.AddressedClosure.not_usable_of_unresolved_root_reference")
The roots are usable exactly when a set of accepted artifacts contains the roots and contains a resolution for every declared reference address of every artifact in that set. An unresolved address declared by a requested root prevents usability.
:::

:::theorem "unresolved-reference-counterexample" (parent := "reference-closures") (uses := "addressed-closure-certificate") (lean := "Hydra.AddressedClosure.resolved_root_is_insufficient")
A root's own address can resolve to an accepted artifact with an unresolved reference. Keeping only successful resolutions gives a relation under which the root appears usable. The addressed closure rejects the same evidence because it accounts for the unresolved reference.
:::

## Publication and retention

:::group "availability"
Publication and retention
:::

:::definition "publication-observation" (parent := "availability") (uses := "dynamic-output-lookup, reference-closure") (lean := "Hydra.Publication.published, Hydra.Publication.retained")
A publication observation answers whether every requested output name selects a usable root in one realization and one observation of the destination. The destination observation supplies artifacts the caller can accept together under its validity and trust criteria.
Retention in this model fixes the reference relation and requires publication at every observation in the promised interval.
:::

:::theorem "publication-establishes-usability" (parent := "availability") (uses := "publication-observation, usable-root-adjunction") (lean := "Hydra.Publication.published_iff, Hydra.Publication.published_union")
Publication is equivalent to a successful lookup for every requested name and containment of the joint roots' reference closure in the destination's accepted artifacts.
For a fixed realization interpretation and destination observation, publication for the union of two sets of output names is equivalent to publication for both sets.
:::

:::theorem "generated-output-publication" (parent := "availability") (uses := "dynamic-output-lookup, publication-establishes-usability") (lean := "Hydra.Publication.resolved_publication_iff, Hydra.Publication.resolved_publication_empty_iff")
Fix one realization interpretation, one chain of output names, and one destination observation. For a nonempty set of requested output names, resolving the chain and establishing publication for the resulting derivation is equivalent to a successful chain lookup of every requested output and containment of their joint reference closure in the destination's accepted artifacts.
For an empty set of output names, the output obligations hold vacuously. An explicit request to resolve the chain still requires the chain to select a derivation.
:::

:::theorem "admissible-answer-publication" (parent := "availability") (uses := "realization-witness, publication-establishes-usability") (lean := "Hydra.Realization.admissibleResults_usable_iff")
A named answer is admissible and its roots are usable in one destination observation exactly when an allowed interpretation both supplies that answer and establishes its publication there. The witness supplies the same resolved chain and joint outputs on both sides.
:::

:::theorem "publication-without-retention" (parent := "availability") (uses := "publication-observation") (lean := "Hydra.Publication.publication_does_not_imply_retention")
An output can be usable at one destination observation and unavailable at another even with the same realization and reference relation. The first observation alone leaves retention over both observations unestablished.
:::

:::definition "resolved-store-observation" (parent := "availability") (uses := "publication-observation") (lean := "Hydra.StoreObservation, Hydra.StoreObservation.published, Hydra.StoreObservation.retained, Hydra.StoreObservation.retainsExactClosure")
A store observation supplies the complete immediate reference relation resolved to exact artifact identities and the identities available together under the destination's acceptance policy. The relation includes references to known but unavailable identities. The {bpref "addressed-closure-certificate"}[addressed closure criterion] accounts for declared references when they must be resolved. Multiple services can provide the observation when their combined interface makes the accepted closure usable together to the caller.
Publication uses the relation and availability of one view. Retention makes the same selected outputs usable at each promised view. An exact-closure promise additionally gives one reachable set of exact identities and their joint availability at every promised view.
:::

:::theorem "store-retention-versus-closure" (parent := "availability") (uses := "resolved-store-observation, publication-establishes-usability") (lean := "Hydra.StoreObservation.published_iff, Hydra.StoreObservation.published_fixed_iff, Hydra.StoreObservation.retained_fixed_iff, Hydra.StoreObservation.retained_of_exactClosure, Hydra.StoreObservation.retained_publication_does_not_imply_stable_closure")
Publication in a view requires every requested output to resolve and its joint reference closure to be usable in that view. Fixing the reference relation recovers the earlier publication and retention predicates. With all requested roots resolved, retention of one exact closure implies publication at every promised view.
An immutable root can remain usable while a stable reference address resolves to different exact artifacts in successive views. Those views can satisfy retention even though no single set of exact identities is their reference closure throughout.
:::

:::definition "artifact-publication" (parent := "availability") (uses := "resolved-store-observation, realization-witness, addressed-closure-certificate") (lean := "Hydra.JobPublication.directResults, Hydra.JobPublication.mem_directResults_iff")
For a given destination view, a one-time publication observation supplies one allowed realization of the requested selection whose complete addressed closure is usable in that view. An allowed interpretation supplies all selected names together, including the outputs of a generated derivation.
:::

:::theorem "publication-acknowledgment-refinement" (parent := "availability") (uses := "artifact-publication") (tags := "open-obligation")
*Open obligation.* Interpret a successful publication command as its selected answer under the one-time publication observation. Establish how the command binds the view to the requested destination and work, what it guarantees about the time of that view, and what a recovered receipt exposes when the live destination has changed. Separate store reads need enough coherence to justify one accepted view of the entire closure. The {bpref "nix-publication-recovery"}[Nix recovery check] illustrates what a matching later observation can establish for the original selection.
:::

## Retention through use

A {ref "receipt-handoff"}[registry acknowledgment] identifies one subject and reference. To rely on a selection through collection or failover, check that one permitted route supplies all selected roots together at each promised observation. Compare the {ref "artifact-store-interface"}[store interface] with the {ref "managed-publication-checks"}[managed publication checks].

:::definition "publication-retention-contract" (parent := "retention-and-reclamation") (uses := "artifact-publication, store-retention-versus-closure, publication-without-retention") (lean := "Hydra.RetentionRelease.Promise, Hydra.RetentionRelease.Promise.allows, Hydra.RetentionRelease.Promise.kept")
Each promised use names its selected outputs, the observations owed to its caller, the permitted routes at each observation and any exact closure to preserve. One permitted route must supply the entire usable selection at each observation. Routes can change and a route can combine services that jointly supply a coherent view. The contract checks only the supplied observations. An empty set requires no evidence. The caller must include every observation through the end of actual use. A replacement or a lost response alone does not justify ending a promise.
:::

:::theorem "retained-routes" (parent := "retention-and-reclamation") (uses := "publication-retention-contract, store-retention-release") (lean := "Hydra.RetentionRelease.kept_iff_retained, Hydra.RetentionRelease.kept_iff_exact, Hydra.RetentionRelease.selections, Hydra.RetentionRelease.remaining, Hydra.RetentionRelease.kept_after_iff, Hydra.RetentionRelease.separate_routes")
At one fixed destination the contract recovers retention of defined outputs or the stronger exact closure policy. When collection changes only availability, all promises survive exactly when every owed use has a permitted assignment meeting its closure policy and each route's assigned outputs are jointly usable before collection with no loss in their joint closure. Extra protection confers no permission. Account for a shared loss at every affected route. Two routes can each serve one output while neither serves both.
:::

:::theorem "fenced-retention" (parent := "retention-and-reclamation") (uses := "retained-routes") (lean := "Hydra.RetentionRelease.kept_after_retirement")
Cover each promised use with an acceptable route and backing reference. Suppose a reference has no remaining uses at retirement and every reliance on it during the affected observations would have been represented at that cut. Then all promises survive if each other backing, and the retired backing outside those observations, supplies its assigned outputs before collection and loses nothing in their joint closure. Count guarded completions that can still commit and independent holds. Other references may gain new consumers.
:::

:::theorem "completion-without-publication" (parent := "availability") (uses := "resolved-store-observation") (lean := "Hydra.Completion.Evidenced.completion_survives_unusable_destinations, Hydra.AddressedClosure.usable_iff_resolved_usable_and_total")
A completed realization can cite its original publication even when a reference is unavailable in another destination or is collected later. For a given view, addressed usability requires resolved usability and total resolution on the reachable reference closure. A fresh publication still needs evidence for its own destination and observation.
:::

:::group "retention-and-reclamation"
Retention and reclamation
:::

:::theorem "store-retention-release" (parent := "retention-and-reclamation") (uses := "resolved-store-observation, shared-work-reasons") (lean := "Hydra.RetentionRelease.protects_image, Hydra.RetentionRelease.loses_protection_iff, Hydra.RetentionRelease.usable_after_collection_iff, Hydra.RetentionRelease.disjoint_at_effect_of_subset, Hydra.RetentionRelease.stale_collection_can_break_dependency")
Each live retention reason protects its roots and their transitive dependencies at the destination. An artifact loses its last protection when every live reason that reaches it is withdrawn. With fixed reference bindings, removing artifacts from an observation keeps the live roots usable exactly when they were usable and the removal misses their joint closure.
A read of the previous reasons suffices for the disjointness check if only a subset can remain live at the effect and their bindings stay fixed. A new hold on a different root can make a previously unprotected artifact necessary again through a dependency that the direct root set omits.
:::

:::theorem "retention-release-authority-refinement" (parent := "retention-and-reclamation") (uses := "store-retention-release, completion-without-publication, fenced-retention, managed-release-acknowledgment") (tags := "open-obligation")
*Open obligation.* Relate retirement, holder admission and physical release to all active reasons when collection takes effect. Establish who may end each promise and how the service verifies the end of use. Show that readiness means all holds on the reference have drained and new ones are excluded. Distinct histories can name the same physical reference. Justify stable bindings and registered protection at every affected route during concurrent collection. Account for guarded completions that can still commit, retention promises still in force, and independent holders. A coherent check at the effect or a fence against conflicting new reasons must cover the affected closure.
:::

# Request decisions and assignment authority
%%%
tag := "design-completion"
%%%

:::group "requests-and-reports"
Request decisions and assignment authority
:::

:::definition "request-resolution" (parent := "requests-and-reports") (uses := "evidence-demand") (lean := "Hydra.RequestResolution.Request, Hydra.RequestResolution.Attempt, Hydra.RequestResolution.WorkerObservation, Hydra.RequestResolution.Policy, Hydra.RequestResolution.Request.admits")
An accepted request binds a generation, its owning principal, and the intended answer. Each worker report retains the originating generation, claimant, assignment, and provenance. The policy admits positive evidence only for the exact generation, and checks any required input observation and execution start separately. A negative decision needs evidence of a terminal failure or a definitive refusal, which can occur before execution. An unconfirmed observation supplies no decision.
:::

:::theorem "request-freshness-distinction" (parent := "requests-and-reports") (uses := "request-resolution") (lean := "Hydra.RequestResolution.Request.fresh_input_does_not_imply_fresh_execution")
One positive observation can meet the requested input cutoff and fail the same cutoff for execution. The first policy can reuse an earlier admissible execution, while the second needs a start at or after the cutoff.
:::

:::theorem "request-evidence-guard" (parent := "requests-and-reports") (uses := "request-resolution, evidenced-terminal-history") (lean := "Hydra.RequestResolution.Request.propose_eq_some_iff, Hydra.RequestResolution.Request.resolve_unconfirmed, Hydra.RequestResolution.Request.resolve_wrong_generation, Hydra.RequestResolution.Request.resolve_committed, Hydra.RequestResolution.Request.misclassified_cut_changes_pending")
The proposal must be admitted by the request policy. Committing it checks the claimant and assignment at the completion authority and retains the accepted decision, including its success reference. A wrong generation or an unconfirmed observation leaves the history unchanged. If a caller misclassifies a cut as an admitted failure, the same current grant can turn a pending read into a permanent failure. An exact assignment guard cannot replace evidence of a worker outcome.
:::

:::theorem "request-policy-refinement" (parent := "requests-and-reports") (uses := "request-evidence-guard") (tags := "open-obligation")
*Open obligation.* Show that each deployment interprets the original accepted request and the exact producer observations under its configured policy. Each success needs the required provenance and result evidence. A Nix error, resource limit, or transport cut justifies terminal failure only when the adapter establishes a definitive outcome covered by that policy. An unknown observation must keep the request recoverable.
:::

## Decisions under replacement

:::definition "sequential-completion-history" (parent := "requests-and-reports") (lean := "Hydra.Completion.Key, Hydra.Completion.Outcome, Hydra.Completion.Observation, Hydra.Completion.History, Hydra.Completion.History.read, Hydra.Completion.History.reserve, Hydra.Completion.History.resolve")
A completion history assigns each request generation unknown, pending, or a terminal decision. Reserve makes an unknown generation pending, and read observes that generation's state. Resolve attempts to record a terminal decision for a pending generation, returning a receipt and the new history.
The {bpref "request-resolution"}[request policy] supplies admissible proposals. The history specifies how those proposals affect the recorded outcome. Its checked terminal decisions represent success, failure, or cancellation.
:::

:::theorem "completion-preserves-decisions" (parent := "requests-and-reports") (uses := "sequential-completion-history") (lean := "Hydra.Completion.History.resolve_commits, Hydra.Completion.History.resolve_unknown, Hydra.Completion.History.resolve_replay, Hydra.Completion.History.resolve_conflict, Hydra.Completion.History.read_reserve_of_ne, Hydra.Completion.History.read_resolve_of_ne, Hydra.Completion.History.decisions_subset_reserve, Hydra.Completion.History.decisions_subset_resolve")
Resolving a pending generation returns a commit receipt and makes the decision visible to subsequent reads in the model. Resolving an unknown generation returns an unknown receipt. Replaying the recorded decision returns an already-committed receipt. Proposing a different decision returns a conflict. Those last three receipts leave the history unchanged.
Reserving or resolving a generation leaves all other generations' observations intact. Both operations preserve the set of decisions already recorded in the sense of set inclusion.
:::

:::definition "guarded-completion-history" (parent := "requests-and-reports") (uses := "sequential-completion-history") (lean := "Hydra.Completion.Authorized.State, Hydra.Completion.Authorized.State.history, Hydra.Completion.Authorized.State.reserve, Hydra.Completion.Authorized.State.assign, Hydra.Completion.Authorized.State.resolve")
A reserved generation starts pending without an assignment. If the supplied expectation matches the current assignment of a pending generation, granting an assignment supplies fresh authority scoped to that generation. A worker proposes a terminal decision with the assignment it received. A committed decision keeps that assignment with the outcome so an identical retry can observe the recorded terminal decision.
:::

:::theorem "guarded-completion-preserves-decisions" (parent := "requests-and-reports") (uses := "guarded-completion-history, completion-preserves-decisions") (lean := "Hydra.Completion.Authorized.State.history_empty, Hydra.Completion.Authorized.State.history_reserve, Hydra.Completion.Authorized.State.history_assign, Hydra.Completion.Authorized.State.resolve_history, Hydra.Completion.Authorized.State.resolve_commits_iff, Hydra.Completion.Authorized.State.resolve_stale, Hydra.Completion.Authorized.State.resolve_recorded, Hydra.Completion.Authorized.State.decisions_subset_steps")
Project the assignment-aware state to the caller's completion history. Empty state and reservation agree with the corresponding history operations. Granting or replacing an assignment preserves the projected history. A worker resolution with a non-stale receipt agrees with the history's resolution and receipt. A stale proposal leaves the state unchanged.
The first commit requires the pending generation's current assignment. After commitment, replay with the recorded assignment and outcome returns an already-committed receipt. A proposal with that assignment and a different outcome returns a conflict.
Every finite sequence of reservations, assignments, and worker resolutions preserves the terminal decisions already recorded.
:::

:::theorem "stale-attempt-after-replacement" (parent := "requests-and-reports") (uses := "guarded-completion-preserves-decisions") (lean := "Hydra.Completion.Authorized.State.stale_after_replacement, Hydra.Completion.Authorized.State.stale_through_steps, Hydra.Completion.Authorized.State.unguarded_history_after_takeover")
Replacing the current assignment of a pending generation makes its old assignment stale. The old proposal remains stale after any later finite sequence of reservations, assignments, and resolutions, including a commit with the same outcome under newer authority.
Projecting away authority before checking the old proposal would still let it commit in the unguarded history immediately after replacement, when the generation is pending.
:::

## Recovering a grant receipt

An exact retry can recover a successful grant after a replacement has taken over. Check {bpref "current-dispatch-recovery"}[current authority] before dispatching work. The {ref "completion-interfaces"}[completion interfaces] separate replay from the current decision.

:::definition "grant-receipt" (parent := "requests-and-reports") (uses := "guarded-completion-history") (lean := "Hydra.Completion.GrantRecovery.Request, Hydra.Completion.GrantRecovery.Receipt, Hydra.Completion.GrantRecovery.State.grant")
A grant request names a generation and operation identity and carries an expected assignment, a dispatch descriptor, and the claimant identity established by the calling protocol. The first use records the request and the outcome of its comparison, including a refusal. A successful comparison makes the new assignment current and records the descriptor in that same transition.
The grant receipt refers to the historical comparison. A completion receipt refers to a terminal decision for that generation.
:::

:::theorem "grant-receipt-replay" (parent := "requests-and-reports") (uses := "grant-receipt, stale-attempt-after-replacement") (lean := "Hydra.Completion.GrantRecovery.State.fresh_grant_refines, Hydra.Completion.GrantRecovery.State.replay, Hydra.Completion.GrantRecovery.State.conflict, Hydra.Completion.GrantRecovery.State.claimant_mismatch, Hydra.Completion.GrantRecovery.State.records_survive_steps, Hydra.Completion.GrantRecovery.State.authority_steps, Hydra.Completion.GrantRecovery.State.replay_superseded")
A fresh operation agrees with guarded assignment on its result and authority. Every later finite sequence of reservations, grants, and resolutions preserves the request and receipt in the abstract history. Repeating the same generation, operation identity, and request returns the original receipt and preserves state. Changing the request at that generation and identity returns a conflict for the original claimant, or a claimant mismatch for another claimant. A new comparison uses a new operation identity.
Every finite grant history projects to a finite guarded authority history. Once a recorded assignment has been superseded, later histories continue to return its original receipt on exact grant replay. A terminal proposal from the original claimant under that assignment is stale.
:::

:::theorem "read-only-grant-receipt" (parent := "requests-and-reports") (uses := "grant-receipt-replay") (lean := "Hydra.Completion.GrantRecovery.State.lookupGrantReceipt, Hydra.Completion.GrantRecovery.State.lookupGrantReceipt_agrees_with_replay, Hydra.Completion.GrantRecovery.State.lookupGrantReceipt_survives_steps, Hydra.Completion.GrantRecovery.State.lookupGrantReceipt_new_grant")
A receipt lookup observes the result of an already recorded comparison without performing a new comparison. When the operation was recorded, the observed result agrees with grant replay and persists in later legal histories. When the operation is unrecorded, a subsequent grant may still create its receipt. Withdrawal needs a policy or guard that prevents new comparisons where required.
:::

## Recovering decisions and current assignments

:::theorem "completion-promotion-observations" (parent := "requests-and-reports") (uses := "completion-preserves-decisions, read-only-grant-receipt") (lean := "Hydra.Completion.Journal.Failover.acknowledged_observations_survive, Hydra.Completion.Journal.Failover.acknowledged_grant_survives")
Fix a logical journal prefix that covers acknowledged commands and the terminal decisions exposed by authoritative reads. It can include earlier commands whose replies were lost. When protection covers that prefix, promotion carries the protected history, and one serving snapshot extends the promoted history, reconstructed command replies extend those for the prefix and preserve its terminal decisions. An acknowledged grant result remains observable by receipt lookup and exact retry. The retry leaves the served state unchanged.

The proof concerns replay of one coherent history for the covered operations. A serving deployment must justify protection, consistent authority changes, fencing of replaced writers, and read routing.
:::

:::theorem "completion-promotion-gap" (parent := "requests-and-reports") (uses := "completion-promotion-observations") (lean := "Hydra.Completion.Journal.Failover.acknowledgement_beyond_protection_can_be_lost, Hydra.Completion.Journal.Failover.stale_read_can_hide_acknowledgement, Hydra.Completion.Journal.Failover.protected_prefix_permits_conflicting_writers")
A reserved request belongs to a protected prefix. The old writer acknowledges a successful grant beyond that prefix. The promoted writer keeps the prefix and grants the request to a competing operation. Lookup of the acknowledged operation now returns no receipt, and exact retry performs a new comparison and records a refusal.
Even when the promoted writer carries the acknowledged grant, routing lookup to an earlier serving snapshot can hide its receipt.
Two writers can both extend the same protected reservation and grant and independently commit different terminal decisions. Protection and a single authoritative succession require separate evidence.
:::

:::theorem "evidenced-terminal-history" (parent := "requests-and-reports") (uses := "guarded-completion-preserves-decisions, grant-receipt") (lean := "Hydra.Completion.Evidenced.Decision, Hydra.Completion.Evidenced.Observation, Hydra.Completion.Evidenced.State, Hydra.Completion.Evidenced.State.read, Hydra.Completion.Evidenced.State.resolve, Hydra.Completion.Evidenced.State.read_status, Hydra.Completion.Evidenced.State.resolve_forget, Hydra.Completion.Evidenced.State.resolve_committed, Hydra.Completion.Evidenced.State.resolve_replay, Hydra.Completion.Evidenced.State.resolve_conflicting_evidence, Hydra.Completion.Evidenced.State.status_erasure_receipt_counterexample")
A guarded terminal success binds an evidence reference with its outcome. Reading the generation after a commit exposes that exact decision. Erasing evidence from reads and projecting the state after a resolution agree with the corresponding guarded status operations.
When the guarded status operation recognizes a replay, an exact evidenced retry returns an already-committed receipt and preserves state. Under the same authorization, proposing a different success reference returns a conflict and preserves the recorded reference. A changed reference and a changed status can both produce an evidenced conflict, even though their status-only receipts differ.
The caller must justify the evidence it accepts. The reference identifies a historical observation. Storage must preserve access to its record under the promised recovery contract. Current availability, retention, and mutable publication authority require evidence for those promises.
:::

:::theorem "current-dispatch-recovery" (parent := "requests-and-reports") (uses := "grant-receipt, dispatch-obligation") (lean := "Hydra.Completion.GrantRecovery.State.pendingDispatch, Hydra.Completion.GrantRecovery.State.fresh_grant_dispatch, Hydra.Completion.GrantRecovery.State.pending_dispatch_of_steps, Hydra.Completion.GrantRecovery.State.pending_dispatch_candidate_iff")
A successful comparison at a fresh operation identity makes its dispatch available in the same transition. After any finite history from empty, the dispatch observation for a current pending assignment recovers its operation identity, claimant, assignment, and original descriptor.
If the journal's recorded occurrences agree with the identities of successful grants, a current dispatch is a delivery candidate exactly when that occurrence lacks an accepted acknowledgment. Eligibility concerns the state queried. The delivery contract governs effects at the destination.
:::

:::theorem "current-dispatch-keys" (parent := "requests-and-reports") (uses := "current-dispatch-recovery, grant-receipt-replay") (lean := "Hydra.Completion.DispatchDiscovery.eligibleKeys, Hydra.Completion.DispatchDiscovery.Observes, Hydra.Completion.DispatchDiscovery.mem_eligibleKeys_iff, Hydra.Completion.DispatchDiscovery.mem_eligibleKeys_iff_authority, Hydra.Completion.DispatchDiscovery.observes_iff, Hydra.Completion.DispatchDiscovery.observes_replay_iff")
An enumeration for a declared scope at one state lists exactly the generations with a recoverable current dispatch, each once. Enumeration membership agrees with the per-generation dispatch query. In a history reached from empty, those generations are exactly the pending generations with assignments in that scope.
Replaying a recorded grant preserves the enumeration observation, including replay of a superseded grant. Enumeration describes the state observed. An attempt to dispatch still needs its current authority checks.
:::

# Standing policies and delivery
%%%
tag := "design-standing"
%%%

## CI judgments and standing obligations

:::group "standing-policies"
CI judgments and standing obligations
:::

:::theorem "scoped-jobset-judgments" (parent := "standing-policies") (uses := "finite-evidence-supports, reuse-accepted-evidence") (lean := "Hydra.JobsetObservation.mem_premises_iff, Hydra.JobsetObservation.reportsAt_union, Hydra.JobsetObservation.judgments_union, Hydra.JobsetObservation.judgments_mono, Hydra.JobsetObservation.pending_batches_can_complete, Hydra.JobsetObservation.removing_scope_changes_judgment")
Each premise used for a judgment has a citation in the requested scope. For a fixed policy, combining two batches of observations gives the same supported verdicts as applying the residual demand after the first batch to the second. Adding observations preserves support for each verdict. It can also reveal a conflict.

Two pending batches can together justify success. Keeping only their statuses loses that evidence. Conversely, pooling citations across invocations can justify success with an output from the wrong invocation.
:::

:::theorem "finite-jobset-verdict" (parent := "standing-policies") (uses := "scoped-jobset-judgments") (lean := "Hydra.JobsetObservation.allRequired_succeeded_iff, Hydra.JobsetObservation.allRequired_failed_iff, Hydra.JobsetObservation.allRequired_success_union, Hydra.JobsetObservation.allRequired_pending_of_open, Hydra.JobsetObservation.allRequired_conflict_iff")
For a fixed finite selection, success has support exactly when discovery is accounted for and every required selection is satisfied. Under the same evidence, success for a union is equivalent to success for both sets. A definite discovery failure or an impossible required selection supports failure. Without accounting or a definite failure the aggregate stays pending. Support for both verdicts yields an inconsistent observation.

The policy takes its premises as given. A release that promises simultaneous usability needs evidence that the selections hold together in one destination observation.
:::

:::definition "ci-judgments-and-releases" (parent := "standing-policies") (uses := "job-membership, artifact-publication, finite-jobset-verdict") (lean := "Hydra.Release.View, Hydra.Release.View.premises, Hydra.Release.View.blocked, Hydra.Release.View.eligible, Hydra.Release.View.display, Hydra.Release.current, Hydra.Release.published")
Fix a source invocation, a policy and one destination observation. The policy supplies an independent inventory of required jobs, a test for fatal diagnostics and the realization requests and admissible evidence for each job. A proposed finite manifest accounts for the inventory when the names match exactly. A diagnostic at a required job or a covered absence of that job blocks release. A missing report outside coverage leaves the job unknown.

An eligible release chooses one accepted answer per required member and has no blocking failure. Each job can use its own realization witness. Constraints across jobs must be fixed in the shared context before making these choices. A current query retains all eligible selections at the greatest eligible rank under a supplied preorder. Ties can return multiple contexts. Incomparable ranks can leave no greatest one.
:::

:::theorem "aggregate-judgments" (parent := "standing-policies") (uses := "ci-judgments-and-releases, finite-jobset-verdict, absence-requires-coverage") (lean := "Hydra.Release.View.display_succeeded_iff, Hydra.Release.View.pending_of_open, Hydra.Release.current_nonempty_iff, Hydra.Release.usable_iUnion, Hydra.Release.mem_published_iff, Hydra.Release.fatal_diagnostic, Hydra.Release.omitted_member, Hydra.Release.separate_destinations")
The aggregate displays success exactly when an eligible selection exists. For the publication policy this means that the manifest equals the inventory, no fatal diagnostic occurs and every required job has a positive report in the recorded invocation and an admissible realization supplying the chosen answer. The union of all selected roots must be usable in the same destination observation. Checking each member’s roots in that same observation is equivalent. Completeness refers to the supplied inventory. Other jobs can be present, and the policy requires no seal once every member qualifies and no fatal diagnostic is recorded.

Suppose the first of two jobs passes. Treating that one job as the entire requirement yields success. Checking the shortened manifest against both requirements leaves it pending without a definite failure. A fatal subtree diagnostic rules out release even after individual successes. For the full manifest, the verdict becomes failure if the second answer is still missing. If discovery accounting and all answers also have support, the display reports inconsistency. Two artifacts can each be usable in a separate observation and never usable together, even with no references.
:::

:::theorem "merge-release-evidence" (parent := "standing-policies") (uses := "aggregate-judgments") (lean := "Hydra.Release.View.merge, Hydra.Release.View.premises_merge, Hydra.Release.View.SupportedBy, Hydra.Release.View.merge_supportedBy_iff, Hydra.Release.View.eligible_merge_iff, Hydra.Release.View.SupportedBy.eligible_iff, Hydra.Release.incompatible_cuts")
The merged premises are the union of the two batches’ projected premises. One reference context supports every claim and actual answer in the merge exactly when it supports both batches. An eligible selection from the first batch survives the merge exactly when the second supplies no blocking failure. Transferring that selection into a supporting reference also requires checking for blocking failures there. The merge operation itself does not check the context. Pooling two pending observations that each support a different member can manufacture success.
:::

:::theorem "release-policy-correspondence" (parent := "standing-policies") (uses := "merge-release-evidence") (tags := "open-obligation")
*Open obligation.* Establish the inventory independently of recorded constituent edges. Justify the accepted history, coverage, diagnostic policy, realization receipts, rank and common destination view from the running service. Verify that merging uses one compatible context and that any additional constraints on combinations of witnesses hold for the selected release.
:::

## Reconciliation and shared work

:::definition "standing-evaluation-evidence" (parent := "standing-policies") (uses := "evidence-demand, discovery-observation") (lean := "Hydra.StandingDemand.discharged, Hydra.StandingDemand.outstanding")
For one jobset, a standing evaluation policy specifies which pairs of source observation and effective inputs may discharge each accepted request. The obligation is discharged if a qualifying evaluation result has such a pair. A cited result keeps its original source. The outstanding requests are the accepted requests without a qualifying result.
:::

:::theorem "standing-policy-reconciliation" (parent := "standing-policies") (uses := "standing-evaluation-evidence") (lean := "Hydra.StandingDemand.outstanding_union, Hydra.StandingDemand.one_observation_distinguishes_standing_policies")
Reconciling two batches of evaluation evidence together leaves exactly the requests outstanding in both separate reconciliations. One result at the later of two revisions can discharge both rechecks when its source meets both cutoffs. If each request additionally requires its own revision, the first request remains outstanding.
:::

:::theorem "replacement-standing-demand" (parent := "standing-policies") (uses := "standing-policy-reconciliation") (lean := "Hydra.Evaluation.Recovery.same_inputs_same_standing")
Suppose a request policy tests only the source occurrence and effective inputs of qualifying evaluation results. Once a result is known, adding another qualifying result with the same occurrence and inputs leaves the outstanding requests unchanged. The reports can differ. The policy still needs a criterion for admitting a result as evidence.
:::

:::theorem "shared-work-reasons" (parent := "standing-policies") (uses := "standing-policy-reconciliation") (lean := "Hydra.StandingPolicy.reasons_withdraw, Hydra.StandingPolicy.outstandingWork_removed_iff, Hydra.StandingPolicy.mem_outstandingWork_union_iff, Hydra.StandingPolicy.work_projection_loses_withdrawal, Hydra.StandingPolicy.work_projection_loses_reconciliation")
Withdrawal removes the selected request generations from the reasons work is owed. Previously owed work disappears exactly when all its outstanding reasons were withdrawn. Reconciling two evidence batches on shared work requires a reason surviving both. A projection to work identities alone loses enough information to get either operation wrong.
:::

:::theorem "authorized-demand-withdrawal" (parent := "standing-policies") (uses := "request-resolution, shared-work-reasons") (lean := "Hydra.RequestResolution.Request.authorizesWithdrawal, Hydra.RequestResolution.Request.withdrawal_without_authority, Hydra.RequestResolution.Request.withdrawal_reasons, Hydra.RequestResolution.Request.withdrawal_preserves_other_reason")
An owner withdrawing its exact generation removes only that generation's reason for the work, including before an assignment exists. An unauthorized withdrawal changes nothing. Another active generation can still justify the same work.
:::

:::theorem "jobset-trigger-coalescing" (parent := "standing-policies") (uses := "standing-policy-reconciliation") (lean := "Hydra.JobsetRun.discharge_implication_iff, Hydra.JobsetRun.outstanding_at_fixed_source, Hydra.JobsetRun.earlier_run_leaves_recheck_outstanding")
An invocation can discharge several accepted rechecks. Reusing every discharge of the first request for the second is valid exactly when each possible qualifying result of the first also qualifies for the second. For a fixed input observation, a batch supplies discharge only once it contains qualifying evidence and the request permits that source occurrence and revision.

An earlier run can discharge the first recheck while leaving a second accepted recheck outstanding when the second cutoff follows the run's source occurrence. This holds even for the same effective revision. A trigger that returns the currently active process-local run gives the caller an observation of that run. A fresh recheck with a later cutoff requires its own acceptance and qualifying evidence.
:::

## Obligations across retries and cancellation

:::definition "standing-obligations" (parent := "standing-policies") (uses := "replacement-standing-demand, job-membership, request-resolution, dispatch-obligation") (lean := "Hydra.StandingObligation.Citation, Hydra.StandingObligation.select, Hydra.StandingObligation.Policy, Hydra.StandingObligation.owing")
The {bpref "standing-policy-reconciliation"}[evaluation rule] accounts for outstanding rechecks and revision requests. For one-shot delivery, a subscriber generation selects a source occurrence with effective inputs, a name, a reported job, one of its outputs and a destination. The retry key pairs the generation with that citation. Two qualifying evaluation reports with the same fields coalesce even when provenance differs. Include any distinction required by the subscription in the source identity. Each citation protects its associated work while the subscriber is active, delivery remains unacknowledged and the observation falls in the service window, including its opening and excluding expiry.
:::

:::theorem "standing-delivery-recovery" (parent := "standing-policies") (uses := "standing-obligations, authorized-demand-withdrawal") (lean := "Hydra.StandingObligation.select_iff, Hydra.StandingObligation.replacement_iff, Hydra.StandingObligation.reason_iff, Hydra.StandingObligation.pending_record, Hydra.StandingObligation.pending_ack, Hydra.StandingObligation.selected_shared, Hydra.StandingObligation.expired, Hydra.StandingObligation.withdrawn")
One qualifying result must supply both the source pair and the positive job binding. For a previously selected citation, replacement by a single result under fixed terms preserves selection exactly when both still match. Recording the same batch again preserves prior receipts.

When two subscribers select the same occurrence and one acknowledges and withdraws, recovery finds that receipt and the other subscriber’s unacknowledged occurrence. The other subscriber protects shared work at each check inside its service window while active. Recording a delayed batch cannot reactivate a withdrawn generation. Once every supporting window has expired, a pending occurrence can remain in the journal without protecting the execution.
:::

:::theorem "standing-execution-races" (parent := "standing-policies") (uses := "standing-delivery-recovery, worker-settlement-quiescence, guarded-completion-history") (lean := "Hydra.StandingObligation.reconcile, Hydra.StandingObligation.retire_iff, Hydra.StandingObligation.other_retained, Hydra.StandingObligation.arrival_race, Hydra.StandingObligation.start_race, Hydra.StandingObligation.decision_race")
Suppose the policy rechecks all reasons at the moment of cancellation. After authorized withdrawal it retires a pending worker permission exactly when interruption is independently permitted and all prior reasons belonged to the withdrawn generation. This includes an already empty set. A start before the last withdrawal can leave the worker stopping and charged. Revocation first prevents a start. Checking for an empty set before a new subscriber arrives can retire a permission that the subscriber would have preserved. A later check cannot revive it.

With the same demand withdrawal, a guarded cancellation decision and a qualifying success report can still race. In the checked example the first decision stands and the other conflicts. Withdrawal alone confers neither the grant nor permission to interrupt.
:::

:::theorem "shared-work-cancellation" (parent := "standing-policies") (uses := "standing-execution-races") (tags := "open-obligation")
*Open obligation.* Relate deployed cancellation to owner authentication, immutable generation terms, a complete sharing relation and coordinated rechecks at the effect. Justify accepted reports, stable subscriber-specific retry identities, durable acknowledgements and the coverage of all live reasons during recovery. Preserve original grants on late reports. Establish when interruption and publication removal are permitted. Continuous retention, eventual delivery and freshness of the observed window require separate evidence.
:::

## Dispatch and delivery

:::group "dispatch-and-delivery"
Dispatch and delivery
:::

:::definition "dispatch-obligation" (parent := "dispatch-and-delivery") (lean := "Hydra.Delivery.Journal, Hydra.Delivery.Journal.pending, Hydra.Delivery.Journal.record, Hydra.Delivery.Journal.acknowledge, Hydra.Delivery.Journal.candidates")
A dispatch obligation has a stable identity for its meaning and destination across retries. A committed occurrence remains outstanding until an acknowledgement is accepted for it. Acknowledgement of an unknown identity has no effect. A wake-up offers candidate identities, and a read of the committed observations determines which candidates are outstanding.
:::

:::theorem "recoverable-dispatch" (parent := "dispatch-and-delivery") (uses := "dispatch-obligation") (lean := "Hydra.Delivery.Journal.record_acknowledge_comm, Hydra.Delivery.Journal.candidates_cover_iff, Hydra.Delivery.no_record_from_pending")
Reconcile outstanding dispatches by taking the committed occurrences without accepted acknowledgements. Recording occurrences and accepting acknowledgements commute on disjoint sets of identities.
For one journal observation, reconciling a family of hints finds all outstanding obligations exactly when the hints cover them.
The outstanding set alone cannot preserve replay. A fresh identity and an acknowledged identity can both be absent from it, but recording that identity must add only the fresh one.
:::

:::theorem "independent-notification-orders" (parent := "dispatch-and-delivery") (uses := "recoverable-dispatch") (lean := "Hydra.KeyedUpdate.foldl_eq_of_permutation")
A journal is a family of entries indexed by occurrence identity. When each accepted update reads and changes only its own entry and each identity has at most one distinct command in a batch, every permutation of the batch leaves the same final journal. The law permits repetitions of an identical command. It requires per-identity update semantics, so each entry can live on a different authority.
With a complete pending inventory and independently supplied receipt evidence, a wake-up can change priority while preserving the final journal for the sweep. The choice and timing of sweeps, the receiver's effect order, and recovery of uncertain acknowledgements have their own contracts.
:::

:::theorem "exactly-once-recovery-counterexample" (parent := "dispatch-and-delivery") (uses := "recoverable-dispatch") (lean := "Hydra.Delivery.no_exactly_once_from_recovered_pending")
An interruption before the first send and an interruption after one effect but before acknowledgment can yield the same recovered queue and occurrence identity. If every successful resend adds a fresh effect, a retry policy that sees only that queue and identity cannot ensure exactly one total effect in both cases.
:::

The delivery representation still needs a refinement that preserves these observations across the promised failures. Eventual delivery requires a reconciliation policy and assumptions about the destination. A contract for effects that occur exactly once needs additional evidence, such as an atomic receiver record that makes retries idempotent.

# Measurements and budgets
%%%
tag := "design-measurements"
%%%

:::group "resource-accounting"
Resources and budgets
:::

:::theorem "scoped-cpu-accounting" (parent := "resource-accounting") (lean := "Hydra.EvaluationCost.cpuDelta_split, Hydra.EvaluationCost.cpuTotal_union_add_inter")
CPU increments telescope across a shared reading in one counter epoch. Combining accounting scopes charges a shared physical event once. A replay leaves the set of charged events unchanged.
:::

:::theorem "aligned-memory-samples" (parent := "resource-accounting") (lean := "Hydra.EvaluationCost.observeSampledPeak_eq_some_iff, Hydra.EvaluationCost.observeSampledPeak_eq_none_iff, Hydra.EvaluationCost.sampledPeak_split, Hydra.EvaluationCost.sampledPeak_add_le, Hydra.EvaluationCost.same_individual_peaks_different_overlap")
An observed sample peak attains one supplied reading and bounds all readings in its domain. Adjacent observation windows for the same gauge compose by maximum. Across simultaneously charged scopes, individual peaks can bound the aggregate from above but do not determine the aggregate peak. Alignment and disjoint charge identities require attribution.
:::

Phase measurements belong to the physical execution that produced them. A retry of delivery retains that identity and the observation's position or interval. Another physical run has separate observations even if it serves the same logical work. A persisted history can support reporting and forecasts under its retention policy. Selectors can compare runs with compatible input, worker, and accounting context. Missing readings, truncated runs, and sampled peaks limit what that comparison can claim. Admission can proceed with independent resource evidence when history is unavailable.

:::theorem "precedence-constrained-budget" (parent := "resource-accounting") (lean := "Hydra.Scheduler.BudgetSelection.check_eq_true_iff, Hydra.Scheduler.BudgetSelection.Closed.mem_of_prerequisite_chain, Hydra.Scheduler.BudgetSelection.estimatedWork_union_add_inter, Hydra.Scheduler.BudgetSelection.shared_prerequisite_example")
A separate checker validates that a proposed task set includes its required tasks and their full prerequisite chains under a supplied graph, and fits the estimated work budget. Unknown costs or missing prerequisite rows prevent acceptance. Shared task identities count once in the same declared accounting scope. Current placement feasibility and progress require further evidence.
:::

# Admission and progress
%%%
tag := "design-admission"
%%%

Scheduling covers evaluation of resolved inputs and realization of selected outputs. Either may run on a remote worker. An accepted evaluation report can enable a dependent realization while evaluation remains open. A policy can admit that realization as a continuation or as a separately claimed request. Staging may be part of the admitted work, with input usability established when the worker consumes the inputs.

Evaluation and realization can use independent resource scopes or charge a shared limit. Concrete work tags can select a handler and be erased from the scheduling observation once the claim, eligibility evidence, and allocations are interpreted. Controllers can be short-lived or replicated where the required authority and evidence are recoverable. The {bpref "scoped-reservation"}[checked reservation model] supplies a scoped transition. Launching remote work, attributing and recovering reports and results, and maintaining the required input and output observations across handoffs still need runtime correspondence.

:::group "scheduling"
Admission, plans, and progress
:::

:::definition "realization-intent-registration" (parent := "scheduling") (uses := "job-membership, cited-realization-results, sequential-completion-history") (lean := "Hydra.Realization.Registration.Origin, Hydra.Realization.Registration.Intent, Hydra.Realization.Registration.Binding, Hydra.Realization.Registration.Result, Hydra.Realization.Registration.State, Hydra.Realization.Registration.State.ensure")
A realization intent is identified within its configured scope by the evaluation attempt, the job name with its segment boundaries, and the caller's normalized selection. The attempt identifies the producer run with its original input binding. The canonical report ordinal and attributed report are evidence for that origin. Registration binds the evidence to a completion generation key. The caller establishes that the evidence belongs to the named attempt and supports the selection.
:::

:::theorem "realization-registration-replay" (parent := "scheduling") (uses := "realization-intent-registration") (lean := "Hydra.Realization.Registration.State.Valid, Hydra.Realization.Registration.State.valid_empty, Hydra.Realization.Registration.State.ensure_fresh, Hydra.Realization.Registration.State.ensure_replay, Hydra.Realization.Registration.State.ensure_conflict, Hydra.Realization.Registration.State.ensure_exhausted, Hydra.Realization.Registration.State.binding_preserved, Hydra.Realization.Registration.State.ensure_preserves_valid, Hydra.Realization.Registration.State.last_id_then_exhausted, Hydra.Realization.Registration.distinct_jobs_and_selections")
With a free identifier within the configured and representable bounds, a fresh origin acquires an immutable binding. Starting from an empty registry, subsequent registrations preserve earlier bindings and give distinct keys to distinct origins. An exact retry recovers the recorded key. A proposal with a different ordinal or evidence for the same origin conflicts and preserves the binding. Exhaustion refuses a fresh origin and still permits exact replay.
The checked example gives distinct keys to two output selections from one report and to the differently segmented name `["ci.job"]` alongside `["ci", "job"]`. Changing the first report's ordinal changes its replay classification and preserves its original key.
:::

Registration records historical intent. A recovering planner can discover a binding before its completion generation has been reserved or assigned. If selected work needs such a reservation, the refinement must account for interruption between the two operations. Current demand and eligibility govern selection. A withdrawal can end a reason to dispatch while the registered evidence remains in history. Resource allocation and worker authority concern the selected work and its current scope. Its output claims come from a {bpref "realization-witness"}[realization witness] and any required destination observations.

## Capacity and reservations

:::definition "scoped-capacity" (parent := "scheduling") (lean := "Hydra.Capacity.load, Hydra.Capacity.withinCapacity")
At one observation the policy supplies a finite set of allocations to count, their charges per resource, and the resource limits. One allocation can charge several resources, such as a worker and a budget its pool shares. The capacity condition bounds the sum of those charges for each resource. A reservation policy can count current pending grants. An execution limit must count attempts still running, including those whose assignment has been replaced, when those attempts still consume the resource.
:::

:::theorem "scoped-capacity-composition" (parent := "scheduling") (uses := "scoped-capacity") (lean := "Hydra.Capacity.load_union, Hydra.Capacity.load_union_add_load_inter, Hydra.Capacity.withinCapacity_union_iff_of_disjoint_support, Hydra.Capacity.withinCapacity_union_iff_of_disjoint_support_over_baseline")
Resource loads are finite sums in an additive commutative monoid. For two disjoint sets of allocation identities, the load of their union is the sum of their loads. With overlap, adding the two loads counts the common identities in both sums. The exact equation adds the intersection load to the union load.
If two batches add fresh and mutually distinct allocation identities and their added loads have disjoint resource support, separately checking each batch against the same held baseline is equivalent to checking their union with that baseline counted once.
:::

:::theorem "capacity-projection-counterexamples" (parent := "scheduling") (uses := "scoped-capacity-composition") (lean := "Hydra.Capacity.shared_last_slot_counterexample, Hydra.Capacity.same_peak_different_fit, Hydra.Capacity.disjoint_machines_share_quota")
Two one-unit allocations can fit individually and overload one shared slot together. The same per-work peak can describe a staggered load that fits and a simultaneous load that exceeds a time-slot bound. Two placements on different machines can each fit their machine and their quota separately while exceeding a shared quota together.
:::

:::theorem "named-capacity-headroom" (parent := "scheduling") (uses := "scoped-capacity") (lean := "Hydra.Capacity.withinCapacity_insert_iff_headroom")
With a fresh allocation identity, checking each demand against the signed difference between its limit and current load is equivalent to checking capacity after adding the allocation. A backend with bounded integers can use this comparison without calculating a prospective sum.
:::

:::theorem "conservative-phase-envelope" (parent := "scheduling") (uses := "scoped-capacity, aligned-memory-samples, capacity-projection-counterexamples") (lean := "Hydra.PhaseEnvelope.envelope, Hydra.PhaseEnvelope.withinCapacity_of_envelope, Hydra.PhaseEnvelope.envelope_iff_independent_phases, Hydra.PhaseEnvelope.correlated_phases_can_fit")
At one physical cut, bound each allocation's charge for each resource by the maximum bound among its possible phases. The resulting capacity check transfers to the actual load when its phase is covered and its charge obeys the corresponding bound. If each counted allocation has a phase and all choices can occur independently, each resource's envelope equals the largest sum of phase bounds over those choices. A joint phase constraint can admit more overlap. In the checked example one allocation can burst at three units while the other uses one unit. Every allowed pair fits capacity four, even though both allocations can burst individually and the sum of their marginal bounds is six.

An adapter that claims capacity over an interval must establish coverage at each cut, including start delays, stalls, and memory held by frozen work. Measured running-time profiles can guide candidate placements. Establishing an envelope for future executions needs separate evidence about which phases can overlap and what resource limits they obey.
:::

:::theorem "finite-scoped-capacity-check" (parent := "scheduling") (uses := "scoped-capacity") (lean := "Hydra.Capacity.checkWithinCapacity, Hydra.Capacity.checkWithinCapacity_eq_true_iff")
For a finite resource type and decidable comparison of charges with limits, the Boolean test accepts a supplied allocation observation exactly when each resource's load is within its limit.
:::

:::definition "scoped-reservation" (parent := "scheduling") (uses := "scoped-capacity, finite-scoped-capacity-check") (lean := "Hydra.Reservation.State, Hydra.Reservation.Proposal, Hydra.Reservation.State.admissible, Hydra.Reservation.State.reserve")
A reservation observes held allocation identities and a current policy context. A proposal supplies a claim and the identities it asks to reserve. The transition checks that the proposed identities are distinct and absent from the held set, that supplied authorization and eligibility policies permit the proposal in the current state, and that the combined allocations fit the current limits.
:::

:::theorem "reservation-capacity-preservation" (parent := "scheduling") (uses := "scoped-reservation") (lean := "Hydra.Reservation.State.reserve_succeeds_iff, Hydra.Reservation.State.reserve_state_of_success, Hydra.Reservation.State.reserve_unchanged_of_rejection, Hydra.Reservation.State.reserve_preserves_capacity, Hydra.Reservation.State.reserve_cannot_both_succeed, Hydra.Reservation.shared_last_slot_rechecked")
Success is equivalent to admissibility and adds exactly the proposed allocations, preserving the policy context. Rejection leaves the state unchanged. Starting within capacity, a reservation transition preserves the bound. Two consecutive proposals whose combined load with the held allocations would exceed a limit cannot both succeed under that context. In the one-slot example either proposal fits initially. Whichever reserves first retains its allocation when the other is checked against the new held set.
:::

:::theorem "atomic-reservation-and-grant" (parent := "scheduling") (uses := "reservation-capacity-preservation, current-dispatch-recovery") (lean := "Hydra.ReservedGrant.State.reserveGrant, Hydra.ReservedGrant.State.fresh_grant_installs, Hydra.ReservedGrant.State.reserveGrant_preserves_capacity, Hydra.ReservedGrant.State.retry_after_comparison, Hydra.ReservedGrant.State.split_write_counterexample")
A fresh successful transition installs the accepted allocation and its dispatch together. Exact replay returns the original comparison receipt and leaves the allocations and current dispatch unchanged. A reservation refusal leaves the operation available to retry. A refused assignment comparison records a receipt without charging capacity. Splitting allocation and grant into independent writes exposes intermediate observations after a crash in either order.
:::

:::theorem "reserved-evidence-settlement" (parent := "scheduling") (uses := "atomic-reservation-and-grant, evidenced-terminal-history") (lean := "Hydra.ReservedEvidence.State.resolve_forget, Hydra.ReservedEvidence.State.settle_resolve_commute, Hydra.ReservedEvidence.State.conflicting_evidence_preserves_state")
Forgetting evidence commutes with the guarded completion state transition and preserves the allocation inventory. When the same exact physical settlement is already justified, it commutes with resolution in both state and receipts. A competing reference cannot change either part of the state. A logical result alone does not justify settlement.
:::

## Concurrent grants and lost replies

:::theorem "ambiguous-grant-retry" (parent := "scheduling") (uses := "atomic-reservation-and-grant") (lean := "Hydra.GrantProposal.Call, Hydra.GrantProposal.State.retry_after_unsettled_history, Hydra.GrantProposal.State.retry_recovers_record, Hydra.GrantProposal.refreshing_expected_conflicts")
A caller's unresolved operation retains the same generation, operation identity, expected assignment, claimant, and descriptor. When the authority already recorded the comparison, replay retrieves that receipt without changing the authority state. In the checked counterexample, an earlier call expecting an unassigned generation succeeds, and retrying with the now-current assignment under the same operation identity conflicts. A caller that can lose state needs durable access to the original proposal before invoking the authority.
:::

:::definition "concurrent-grant-history" (parent := "scheduling") (uses := "atomic-reservation-and-grant, ambiguous-grant-retry") (lean := "Hydra.ConcurrentGrants.Invocation, Hydra.ConcurrentGrants.Schedule, Hydra.ConcurrentGrants.Agrees, Hydra.ConcurrentGrants.Admits, Hydra.ConcurrentGrants.grant")
Consider a finite interval containing only grant calls against one authority. Start with the prior reservations and receipts. Fix the policies for charging, authorization and eligibility, and include all interacting resources in the same capacity check. Each invocation has a distinct start position, even on retry. An observed reply must occur at or after its start.

One sequential order must explain every observed reply and the required final observation. Include every answered invocation once and choose which unanswered invocations took effect. A reply strictly before another start fixes their order. Equal endpoints allow overlap. Apply the grant transition even for an included invocation whose reply was lost.
:::

:::theorem "grant-history-capacity" (parent := "scheduling") (uses := "concurrent-grant-history") (lean := "Hydra.ConcurrentGrants.Schedule.occurrences, Hydra.ConcurrentGrants.grants_preserve_capacity")
A valid order includes every answered invocation, introduces no new invocation and repeats no start position. If the initially held allocations fit every limit, applying the grant transition in any finite order preserves those bounds. Applying this result to each prefix bounds the held allocations throughout the chosen order.
:::

:::theorem "last-slot-history" (parent := "scheduling") (uses := "grant-history-capacity") (lean := "Hydra.ConcurrentGrants.LastSlot.first_can_win, Hydra.ConcurrentGrants.LastSlot.second_can_win, Hydra.ConcurrentGrants.LastSlot.separate_successes_not_joint, Hydra.ConcurrentGrants.LastSlot.separate_observations_not_joint")
Two generations compete for one free slot. Either success alone has a witness. When the invocations overlap either caller can win, but no order explains both successes together. If both replies are missing, the history allows an empty pool or a charge for either generation. Combining those separate witnesses into a simultaneous observation of both charges would violate capacity.
:::

:::theorem "unanswered-grant-history" (parent := "scheduling") (uses := "concurrent-grant-history, ambiguous-grant-retry") (lean := "Hydra.ConcurrentGrants.LastSlot.lost_reply_and_retry, Hydra.ConcurrentGrants.LastSlot.later_pending_cannot_explain_refusal, Hydra.ConcurrentGrants.LastSlot.mismatched_retries")
An earlier unanswered grant can explain another generation's refusal. In the one-slot example an exact retry then returns the original assignment with one allocation held and its dispatch pending. A call begun after the refusal was observed cannot explain it. Changing the work on retry yields a conflict. Changing the claimant yields a claimant mismatch. Both preserve the state after the original grant.
:::

## Placement and admission
%%%
tag := "design-placement"
%%%

Two proposals can each fit the last slot in a {ref "placement-snapshots"}[snapshot]. Follow the {ref "reservation-grant-protocol"}[reservation and grant protocol] to see where competing operations must agree.

:::definition "placement-feasibility" (parent := "scheduling") (uses := "scoped-reservation") (lean := "Hydra.Scheduler.Placement.WorkItem, Hydra.Scheduler.Placement.Plan, Hydra.Scheduler.Placement.Feasible, Hydra.Scheduler.Placement.Valid")
A plan selects offered placements, at most one for each work identity. Feasibility replays the selected allocations in order from one initial reservation snapshot. Each choice must be admissible in the simulated state left by its predecessors.
:::

:::theorem "placement-feasibility-composition" (parent := "scheduling") (uses := "placement-feasibility") (lean := "Hydra.Scheduler.Placement.feasible_append_iff, Hydra.Scheduler.Placement.Feasible.withinCapacity")
Feasibility of concatenated choices is relational composition through one intermediate reservation state. From an initially feasible state the replay preserves capacity. Validity also requires offered choices and distinct work identities across the whole plan.
:::

:::theorem "validated-placement-grant" (parent := "scheduling") (uses := "placement-feasibility, atomic-reservation-and-grant") (lean := "Hydra.PlacementAuthority.fresh_grant_of_valid_choice")
A single offered placement valid against the authority's current reservation state supplies the placement premise of a fresh grant for that exact call. The authority also observes the operation as fresh and successfully compares its expected assignment in the same state.
:::

:::theorem "stale-placement-race" (parent := "scheduling") (uses := "validated-placement-grant, ambiguous-grant-retry, capacity-projection-counterexamples") (lean := "Hydra.PlacementAuthority.competing_grant_refused_of_overload, Hydra.PlacementAuthority.independent_last_slot_plans")
After one fresh operation commits, a competing fresh operation whose combined load exceeds the shared limit receives a reservation refusal. The authority preserves the winning dispatch and records no receipt for the refused operation.
Two separately prepared calls for distinct generations are each valid against the same snapshot of an empty unit pool. Either call can win. After losing its reply the winner can recover its receipt by exact replay, and the refused call retains its exact prepared submission for later retry.

An implementation must establish that both calls affect the same capacity scope and that its state transition agrees with this shared authority. The physical accounting conditions are in the {bpref "worker-execution-refinement"}[execution correspondence].
:::

## Permission to launch
%%%
tag := "design-worker-execution"
%%%

A grant may still authorize a delayed start. The {ref "worker-control-protocol"}[worker protocol] must account for that permission before the scheduler can safely reuse capacity.

:::theorem "unit-capacity-for-physical-attempts" (parent := "scheduling") (uses := "reservation-capacity-preservation") (lean := "Hydra.ExecutionAdmission.active_card_le, Hydra.ExecutionAdmission.shared_allocation_counterexample")
A bound on held unit allocations also bounds active physical attempts if every active attempt maps to a held allocation and the map is injective on those attempts. Two physical starts can both refer to a single valid hold while violating the bound. Execution admission must establish the mapping and its injectivity, including for repeated requests referring to the same assignment.
:::

:::theorem "settlement-covers-pending-starts" (parent := "scheduling") (uses := "unit-capacity-for-physical-attempts") (lean := "Hydra.ExecutionAdmission.start_preserves_accounting, Hydra.ExecutionAdmission.erase_preserves_coverage_iff, Hydra.ExecutionAdmission.active_only_exclusivity_counterexample, Hydra.ExecutionAdmission.pending_launch_counterexample")
Moving an exercisable start permission to active execution preserves exclusive accounting on their union. The counterexamples show why checking only active work can admit a launch into an already used allocation or release its allocation too early. From a covered state, removing a held allocation preserves coverage exactly when no active attempt or exercisable start permission refers to it. Queued candidates still need permission. A worker that chooses among multiple candidates can check exclusivity when it grants permission to start.
:::

:::definition "worker-execution-authority" (parent := "scheduling") (uses := "settlement-covers-pending-starts") (lean := "Hydra.WorkerExecution.Phase, Hydra.WorkerExecution.Phase.advance, Hydra.WorkerExecution.Phase.outstanding")
For a fixed reservation and execution identity, begin issues a pending start permission. Start exercises it at the execution boundary. Revocation disables future starts under that identity. Work already active can keep running until a trusted observation establishes quiescence. Settlement then releases the reservation while keeping the execution identity retired.
:::

:::theorem "worker-start-replay" (parent := "scheduling") (uses := "worker-execution-authority") (lean := "Hydra.WorkerExecution.Phase.retry_without_prior_start, Hydra.WorkerExecution.Phase.lost_start_reply_repeat, Hydra.WorkerExecution.Phase.no_second_start, Hydra.WorkerExecution.Phase.delayed_start_after_retirement")
If the first start takes effect and its reply is lost, an exact retry while the execution is active observes the existing execution. If a call is lost before the start takes effect, the retry can still perform the first start while permission remains pending.
Any finite sequence of later events and exact retries allows at most one start under the fixed identity. Once retired, a delayed start stays unavailable through further begin attempts, completion observations, or settlement.
:::

:::theorem "live-grant-history" (parent := "scheduling") (uses := "atomic-reservation-and-grant, ambiguous-grant-retry") (lean := "Hydra.GrantAuthorization.Event, Hydra.GrantAuthorization.step, Hydra.GrantAuthorization.Independent, Hydra.GrantAuthorization.Live, Hydra.GrantAuthorization.live_through_history, Hydra.GrantAuthorization.Live.load_eq, Hydra.GrantAuthorization.Live.fresh_disjoint")
Which later calls preserve a grant's pending dispatch and held allocations? After a fresh successful grant, consider a finite history of exact retries, grants attempted for other request generations and releases disjoint from the granted allocations. Other generations can compete for the same capacity. Throughout this history the original receipt and pending dispatch persist, the reservation context stays fixed and every original allocation remains held.

For each resource, the total load equals the load of the other held allocations plus the load of the original allocation set, both evaluated in the original charge context. Any fresh successful grant from such a state uses allocation identities disjoint from the original set.
:::

:::theorem "grant-authorized-start" (parent := "scheduling") (uses := "live-grant-history, worker-start-replay") (lean := "Hydra.GrantAuthorization.start, Hydra.GrantAuthorization.started_live, Hydra.GrantAuthorization.interference_blocks_start")
For one execution identity, a conservative start rule checks the original fresh grant, a nonempty allocation list and the entire intervening history. A nonempty allocation list need not imply positive demand on any resource. A successful start consumes a pending permission and enters the active phase with the dispatch and holds still in force. Releasing any watched allocation blocks this start even if its identity is reused. The rule also blocks any different call on the same request generation, even a refused replacement.
:::

:::theorem "grant-reuse-and-replacement" (parent := "scheduling") (uses := "grant-authorized-start") (lean := "Hydra.GrantAuthorization.competing_grants")
In a two-slot pool, another generation can acquire and release its own slot. An exact retry of the original grant then leaves the watched start available. If the other generation instead reuses the original allocation after its release, the final snapshot again shows the original receipt, pending dispatch and held allocation. Both dispatches refer to that allocation. The intervening release blocks the original start.

A replacement on the original generation can also leave both allocations held. Replay still returns assignment zero while assignment one is current. The rule refuses to start assignment zero.
:::

:::theorem "grant-replay-without-charge" (parent := "scheduling") (uses := "bounded-prepared-grant-progress, live-grant-history") (lean := "Hydra.GrantAuthorization.replay_without_charge")
In the grant retry model a fresh call acquires a slot and loses its reply. By the time the caller observes the retry result, the hold can have disappeared. The caller recovers the exact assignment and the dispatch remains pending even though no allocation is held. Recovering the receipt alone cannot establish that the worker may start.
:::

## Settlement, pause and resumption

:::theorem "worker-settlement-quiescence" (parent := "scheduling") (uses := "worker-execution-authority, evidenced-terminal-history") (lean := "Hydra.WorkerExecution.Phase.completion_keeps_phase, Hydra.WorkerExecution.Phase.revoke_active_retains_capacity, Hydra.WorkerExecution.Phase.settle_releases_iff, Hydra.WorkerExecution.observed_outstanding_capacity")
Completion evidence leaves the execution phase and any hold unchanged. Revoking active execution disables future starts and keeps its resources charged until quiescence. In this model settlement releases a charged hold exactly from the quiescent phase.
For a unit capacity bound, the union of active attempts and exercisable permissions is bounded when each concrete occurrence maps to an outstanding execution identity, distinct occurrences have distinct identities, and outstanding identities map injectively to counted holds.
:::

:::theorem "worker-replacement-settlement" (parent := "scheduling") (uses := "worker-start-replay, worker-settlement-quiescence") (lean := "Hydra.WorkerRecovery.Observation.adoptable_iff, Hydra.WorkerRecovery.confirm_wrong_attempt, Hydra.WorkerRecovery.confirm_preserves_attempt, Hydra.WorkerRecovery.stale_confirmation_after_install, Hydra.WorkerRecovery.recovery_releases_iff, Hydra.WorkerRecovery.recovery_release_sound, Hydra.WorkerRecovery.consumed_permission_remains_held, Hydra.WorkerRecovery.partial_empty_inventory_counterexample")
A replacement can adopt work using a positive observation of the exact existing execution. Releasing a potentially active hold requires current evidence of quiescence across all work and outstanding start permissions, with the launch boundary closed for that attempt. The confirmation checks the attempt retained by the authority at the effect, so evidence for another attempt leaves the held state untouched even in the same epoch. Stale or incomplete evidence also leaves the hold unchanged.
:::

:::theorem "routed-worker-quiescence" (parent := "scheduling") (uses := "worker-replacement-settlement") (lean := "Hydra.WorkerRecovery.RoutedQuiescence.NoNewOutstanding, Hydra.WorkerRecovery.RoutedQuiescence.quiet_persists, Hydra.WorkerRecovery.RoutedQuiescence.quiet_of_closed_routes, Hydra.WorkerRecovery.RoutedQuiescence.staggered_quiet_without_fences")
Quiescence observations from different execution boundaries can arrive at different times. An observed scope stays quiet once its fence prevents new outstanding occurrences for that attempt. If the fenced scopes cover every occurrence at the settlement effect, the attempt has no remaining work or exercisable start permissions. Exact empty observations of every scope can miss a delayed permission when an earlier scope can gain work after its observation.
:::

:::theorem "paused-hold" (parent := "scheduling") (uses := "managed-worker-recovery-traces") (lean := "Hydra.Usage.Pause.retained, Hydra.Usage.Pause.omitted_pause")
A suspended occurrence in the live inventory keeps its managed hold and the consumed permission cannot start again. This requires complete coverage and faithful retained evidence at the end of the recovery trace. A source reporting only runnable work can supply an empty inventory for a paused occurrence, allowing a recorded quiescence step and settlement.
:::

:::theorem "paused-resumption" (parent := "scheduling") (uses := "paused-hold, paused-accounting") (lean := "Hydra.Usage.Pause.requested, Hydra.Usage.Pause.Responsive, Hydra.Usage.Pause.suspension_bound, Hydra.Usage.Pause.resume_or_abandon, Hydra.Usage.Pause.eligible_bound, Hydra.Usage.Pause.renewal_starves")
For one invocation, every tick of requested suspension must belong to one bounded window. An earlier clear request can shorten the window. Suppose each physical suspension tick has a request within the preceding response lag. Once the window has ended and that lag has passed, the occurrence is either absent from live work or eligible and still held under the same recovery assumptions. Absence alone cannot justify settlement of other outstanding work. With an aligned count of suspended ticks, at most the budget plus lag can be excluded from elapsed time.

Renewing even a one-tick window on every restart can suspend forever with zero lag. Timely independent watchdog execution, exclusive control and physical thaw remain provider obligations. The bound guarantees neither CPU service nor completion.
:::

:::theorem "worker-execution-refinement" (parent := "scheduling") (uses := "grant-reuse-and-replacement, grant-replay-without-charge, worker-settlement-quiescence, worker-replacement-settlement, routed-worker-quiescence, paused-resumption") (tags := "open-obligation")
*Open obligation.* Relate start, revocation, quiescence, and settlement at a worker to one execution identity across retries and endpoint replacement. Bind the worker permission to its exact grant, justify the complete intervening history and fixed charges, and make the check atomic with the start. Match each independently outstanding run or exercisable start to a distinct charge. Size each charge for all delegated work within it. For a {bpref "remote-execution-boundary"}[remote executor], justify {bpref "remote-run-accounting"}[one launch history across aliases] and the {bpref "remote-executor-retirement"}[admission and route fences] at that {bpref "remote-executor-correspondence"}[deployment]. Establish that the evidence authorized to release a hold covers the entire attempt, including any descendant process that can still consume capacity. Relate the {bpref "scoped-worker-recovery-sweep"}[managed recovery inventory] to the exact unsettled holds and pending launch rights across failures.
:::

## Authority and capacity in one history

:::definition "authority-and-capacity" (parent := "scheduling") (uses := "request-resolution, guarded-completion-history, scoped-reservation, worker-settlement-quiescence") (lean := "Hydra.ExecutionAuthority.Attempt, Hydra.ExecutionAuthority.Policy, Hydra.ExecutionAuthority.State, Hydra.ExecutionAuthority.Admissible, Hydra.ExecutionAuthority.MayUse, Hydra.ExecutionAuthority.Guard, Hydra.ExecutionAuthority.State.change, Hydra.ExecutionAuthority.State.install, Hydra.ExecutionAuthority.State.advance, Hydra.ExecutionAuthority.Step, Hydra.ExecutionAuthority.Safe")
A generation fixes a principal and a requested operation. Each assignment identifies one attempt with its own worker and fixed resource charges. A grant compares the expected assignment and reserves capacity for a fresh attempt in one atomic step. It checks current authorization and worker eligibility. Input staging can follow the grant. Issuing and exercising permission both require the current pending assignment, its hold, authorization, eligibility and usable inputs at that cut.

A policy change may withdraw permission or lower a limit if all existing holds still fit. It never discards a hold. A terminal decision uses the assignment guard. Revocation before start makes the worker quiescent. Active work requires a quiescence observation before settlement. The model permits a refused operation to leave the state unchanged. Writer recovery assumes restoration of the complete state.
:::

:::theorem "authority-history-safety" (parent := "scheduling") (uses := "authority-and-capacity, settlement-covers-pending-starts") (lean := "Hydra.ExecutionAuthority.Admissible.iff, Hydra.ExecutionAuthority.safe_history, Hydra.ExecutionAuthority.outstanding_capacity, Hydra.ExecutionAuthority.start_guarded, Hydra.ExecutionAuthority.release_requires_quiescence, Hydra.ExecutionAuthority.replacement_fence, Hydra.ExecutionAuthority.first_lifetime, Hydra.ExecutionAuthority.stale_permission")
Suppose held identities exactly match the worker phases that retain a charge, and the resource bounds hold. Every finite history of these steps preserves both facts. Any finite set of distinct active attempts and outstanding starts therefore fits the current bounds. Every modeled start passes the checks at the moment of use. Only an attempt in the quiescent phase can lose its hold.

A successor grant retains any existing old hold and adds the new one. The old assignment can never pass the use check again in this history, even after policy changes. An admissible first grant for a pending request with usable inputs admits a path through permission, start, confirmed quiescence and settlement back to the original held set. If authorization is withdrawn between permission and start, the local worker phase alone would still allow a start. The combined guard rejects it.
:::

:::theorem "authority-history-correspondence" (parent := "scheduling") (uses := "authority-history-safety, concurrent-grant-history, worker-execution-refinement") (tags := "open-obligation")
*Open obligation.* Exhibit a common history for each shared scope, including grants, policy changes, terminal decisions, worker transitions and writer recovery. Independent scopes may order their operations differently when their resources, authority and eligibility checks are independent. Show that restored assignments, principals, worker identities and charges are authentic and complete, with one distinct modeled attempt per physical attempt. Justify input usability at launch and throughout any later reads, and the observation that all activity has ceased before releasing a silent worker's hold.
:::

## Planning from partial evidence

:::definition "joint-fulfillment" (parent := "scheduling") (uses := "artifact-publication, mixed-output-counterexample") (lean := "Hydra.Joint.Frame, Hydra.Joint.Effect, Hydra.Joint.step, Hydra.Joint.run, Hydra.Joint.Possible")
An ordered plan acts on a changing context paired with an ordered history of returned bundles. Assume the supplied starting history is justified. Each effect checks its prerequisites at use. A single allowed outcome determines the next context and any bundle it appends. Fulfillment is possible if one execution reaches an observation at which the demand accepts that exact history together with the answer. The caller must encode the correlations it needs in the bundles and demand. For example, checking outputs separately can admit a pair no realization produced. To model a shared worker pool, supply the {bpref "authority-and-capacity"}[authority checks] in the effects.
:::

:::theorem "plan-execution-refinement" (parent := "scheduling") (uses := "joint-fulfillment") (lean := "Hydra.Joint.run_append, Hydra.Joint.history_prefix, Hydra.Joint.at_use, Hydra.Joint.Refines, Hydra.Joint.Refines.append, Hydra.Joint.Refines.possible, Hydra.Joint.incompatible_cut")
Executing consecutive fragments is relational composition through one shared context and bundle history. Refinement compares the endpoints of successful runs under a projection of the implementation state and preserves the complete emitted history. Separate refinements under the same projection compose, and an answer witnessed by the implementation remains possible for the specification when the observer uses that projection. Dropping the history can splice a fragment returning one pair to a continuation requiring another. An implementation that always blocks also satisfies this refinement. A possible answer alone gives no guarantee of progress.
:::

:::theorem "monotone-plan-evidence" (parent := "scheduling") (uses := "plan-execution-refinement") (lean := "Hydra.Joint.guarded, Hydra.Joint.guarded_cons, Hydra.Joint.contribute, Hydra.Joint.Ready, Hydra.Joint.accumulation_iff, Hydra.Joint.accumulation_mono")
Suppose each permitted effect only unions a fixed set of facts into the context and emits a fixed optional bundle. Execution succeeds exactly when each test holds on the facts accumulated before that effect and the final frame consists of the fact union and the starting history extended by the ordered emissions. More initial evidence preserves possible answers if the tests and the demand are monotone. Resource consumption, release and unavailable dependencies require separate transition semantics.
:::

:::theorem "joint-last-slot" (parent := "scheduling") (uses := "joint-fulfillment, last-slot-history") (lean := "Hydra.Joint.LastSlot.start, Hydra.Joint.LastSlot.publish, Hydra.Joint.LastSlot.settle, Hydra.Joint.LastSlot.publication, Hydra.Joint.LastSlot.sequential, Hydra.Joint.LastSlot.overlap_rejected, Hydra.Joint.LastSlot.restored_too_late, Hydra.Joint.LastSlot.loss_history, Hydra.Joint.LastSlot.loss_rejected")
Two distinct jobs can use one slot in sequence. The example asks for both receipts in that order and both roots usable together. Release checks the matching receipt and a separate quiescence flag for that job. We assume the flag is truthful. A receipt alone leaves the slot occupied. Restoring the common dependency after the second start cannot justify that start. Losing it after both releases invalidates joint publication even with the roots and receipts present. The example assumes the supplied input observations and checks both closures at the final observation.
:::

:::definition "causal-policy" (parent := "scheduling") (uses := "prefix-service-policy") (lean := "Hydra.CausalAdmission.Job, Hydra.CausalAdmission.Reports, Hydra.CausalAdmission.Work, Hydra.CausalAdmission.Candidate, Hydra.CausalAdmission.Attempt, Hydra.CausalAdmission.Context, Hydra.CausalAdmission.Scope, Hydra.CausalAdmission.Candidate.call, Hydra.CausalAdmission.Tag, Hydra.CausalAdmission.Frame, Hydra.CausalAdmission.Frame.observe, Hydra.CausalAdmission.Strategy, Hydra.CausalAdmission.visit, Hydra.CausalAdmission.propose")
For a finite roster of initial assignments, a strategy sees the observations through this tick. Each position identifies the request generation, operation, worker and selected work. It carries separate readiness and finish flags. A strategy can defer or visit one position. The scheduler proposes only the exact candidate at an enabled visit. The source, roster, authority and resource observations must themselves be available then. Causality alone allows indefinite deferral. For example, strict priority can postpone one class indefinitely as higher-priority jobs arrive.
:::

:::definition "early-job-admission" (parent := "scheduling") (uses := "job-membership, accepted-report-preservation, causal-policy, open-evaluation-service") (lean := "Hydra.CausalAdmission.Work.present, Hydra.CausalAdmission.authorize, Hydra.CausalAdmission.eligible, Hydra.CausalAdmission.Ready, Hydra.CausalAdmission.enabled, Hydra.CausalAdmission.submit, Hydra.CausalAdmission.Admitted, Hydra.CausalAdmission.decideJob")
In this policy the first assignment requires a fresh operation and allocation, an unassigned pending generation, authorization, worker compatibility, usable inputs and room for the charge alongside existing holds. Check the exact input observation and job at the cited invocation and segmented name. As in the {bpref "selected-job-admission"}[single-output selector], the selected output must be listed but its path can remain unknown. The grant carries the same work. A later conflict or failed finish leaves that positive evidence intact. Withdrawal needs a separate policy change. A job decision requires its own result policy and current dispatch. Aggregate success and certified absence remain separate.

In a given frame the generation and assignment determine the charge. All initial offers for one generation share assignment zero. If worker demands differ, bound every eligible alternative by that charge or restrict the frame to the chosen placement and recheck its charge at the authority.
:::

:::theorem "causal-admission-safety" (parent := "scheduling") (uses := "early-job-admission, atomic-reservation-and-grant, grant-authorized-start") (lean := "Hydra.CausalAdmission.causal, Hydra.CausalAdmission.Work.present_iff, Hydra.CausalAdmission.present_after_insert, Hydra.CausalAdmission.conflict_and_failure, Hydra.CausalAdmission.enabled_iff, Hydra.CausalAdmission.admit, Hydra.CausalAdmission.proposed_safe, Hydra.CausalAdmission.decision_safe, Hydra.CausalAdmission.finish_independent, Hydra.CausalAdmission.shared_open_slot")
Identical tagged prefixes give the same proposal. Submitting it atomically against that frame installs the exact grant, dispatch and charge within capacity. With a pending permission and no intervening events, the start check permits execution. The guarded first decision records an approved outcome and leaves the reservation state unchanged. Changing only a finish marker and its coverage leaves readiness unchanged. A strategy can still choose to wait for the seal. In the open two-job example, the evaluator occupies one slot. Each job individually fits the remaining slot. Granting one prevents granting the other. Changing the cited provenance or naming a missing output fails the readiness check.
:::

:::proof "causal-admission-safety"
Restrict the strategy to the observed prefix. Expand the reservation check and apply the fresh grant laws to its single new allocation. The permission check uses the same operation. A conflicting offer preserves the prefix and a finish preserves its reports. Neither grants a verdict on the whole invocation.
:::

:::theorem "early-placement-charge" (parent := "scheduling") (uses := "causal-admission-safety, snapshot-placement-validation") (lean := "Hydra.CausalAdmission.Ready.covers, Hydra.CausalAdmission.worker_charge")
For each resource, suppose the counted load bounds the previous load and the new charge bounds the selected placement's demand. Readiness then implies that the previous load plus this demand fits the current limit.

Two workers each have one slot. The second is busy. Both alternatives for the same job pass admission separately from the same initial state if both charge the first worker. The first placement fits both slot limits. The second undercharges the busy worker, and snapshot validation rejects that selection using its own demand vector. The {bpref "worker-execution-refinement"}[worker correspondence] still needs to justify the charges at execution.
:::

## Conditions for progress
%%%
tag := "design-progress"
%%%

Which pending requests get a turn, and can they reach the authority while a slot is available? Check the assumptions of each retry result against the {bpref "scheduler-progress"}[open scheduler obligation].

:::theorem "rotating-admission" (parent := "scheduling") (uses := "causal-admission-safety, prefix-service-progress") (lean := "Hydra.CausalAdmission.rotating, Hydra.CausalAdmission.seal_independent, Hydra.CausalAdmission.turn, Hydra.CausalAdmission.watch, Hydra.CausalAdmission.recurring, Hydra.CausalAdmission.Serves, Hydra.CausalAdmission.Waiting, Hydra.CausalAdmission.within_rotation, Hydra.CausalAdmission.delayed_service")
Round-robin visits every position within one rotation. Given the same candidates and readiness at this tick, its proposal ignores finish flags. Assume the next authority and reservation state after each proposal is exactly the result of submitting it. A candidate that keeps its position and readiness until its first turn then has a live grant in the next snapshot, even if the evaluator stalls.

A separate guarantee allows delayed contact. Keep the same candidate in one position. Start with an idle caller and a ready candidate. Assume the caller sees the same authority history, prepares eagerly and retains readiness until the first visit. Require the retry and observation opportunities of {bpref "prefix-service-progress"}[prefix service]. The caller eventually learns the recorded assignment. A recovered receipt alone cannot establish a current hold.
:::

:::proof "rotating-admission"
Bound the first turn by modular arithmetic. Apply the grant law at that tick. For delayed contact, project the slot to prefix service and use recurring visits followed by the service and observation windows. An external permission that waits for a seal could still block admission.
:::

:::theorem "grant-retry-window" (parent := "scheduling") (uses := "rotating-admission, ambiguous-grant-retry") (lean := "Hydra.CausalAdmission.Opportunity, Hydra.CausalAdmission.Reconciles, Hydra.CausalAdmission.Window, Hydra.CausalAdmission.Window.outcome, Hydra.CausalAdmission.rotating_recovery, Hydra.CausalAdmission.observed_too_early")
A rival can take the last slot after planning. Start with a pending call and an unused operation. Through a finite sequence of exact retries, let intervening work preserve the watched record and caller state. Require a serviced contact that passes the current reservation checks and assume the generation still awaits its first assignment whenever such a contact finds no receipt yet.

The first such contact installs assignment zero. The caller settles this exact grant by the end of the window if and only if it observes a contact from that point through the end. Observation of a matching receipt includes successful local settlement. The caller can see a full pool, retry after a release and lose the grant reply. The earlier refusal leaves the caller waiting.

With a common authority history and an initially idle, eager caller, the candidate need only occupy its position and be ready at its turn within one rotation. Given the retry window after preparation and an observed final contact, the caller recovers the grant even if the roster changes. The receipt can outlive dispatch authority.
:::

:::theorem "bounded-prepared-grant-progress" (parent := "scheduling") (uses := "atomic-reservation-and-grant") (lean := "Hydra.SchedulerProgress.commit_during_ready_window, Hydra.SchedulerProgress.settles_within, Hydra.SchedulerProgress.replay_after_policy_change, Hydra.SchedulerProgress.alternating_opportunities_can_miss")
An exact prepared grant commits when it stays admissible until a retry reaches the authority. A later matching reply or retained receipt lookup settles the caller within the combined service and observation bounds, even when eligibility changes after commit. Polling and capacity can recur independently without ever coinciding.
:::

:::definition "prefix-service-policy" (parent := "scheduling") (uses := "ambiguous-grant-retry") (lean := "Hydra.PrefixService.Observation, Hydra.PrefixService.Policy, Hydra.PrefixService.Policy.Prompt, Hydra.PrefixService.PreparesBy")
Watch one candidate over an infinite sequence of ticks. The scheduler observes whether the candidate is enabled, whether it receives a visit and whether evaluation has finished. A causal choice agrees on histories identical through the current tick. A prompt policy chooses the candidate on every enabled visit. While the caller is idle, an enabled visit with a positive choice prepares the exact call for the next tick. Otherwise the caller stays idle.
:::

:::theorem "prefix-service-progress" (parent := "scheduling") (uses := "prefix-service-policy, bounded-prepared-grant-progress") (lean := "Hydra.PrefixService.eventually_pending, Hydra.PrefixService.RetryWindow, Hydra.PrefixService.eventually_settled")
Start with an idle caller and an enabled candidate. Assume visits recur and enabledness persists at each idle step without a visit. Under the preparation rule and a prompt policy, some visit finds the candidate enabled and leaves its exact call pending on the next tick.

For each such preparation assume the operation is fresh and the subsequent retries follow the grant protocol. Require readiness while the call is still unrecorded through a contact that reaches the authority, then a later contact with an observed reply. The caller eventually settles on the same granted assignment that the authority records. The argument requires no finish event and imposes no deadline relative to one.
:::

:::theorem "open-evaluation-service" (parent := "scheduling") (uses := "prefix-service-progress") (lean := "Hydra.PrefixService.eager, Hydra.PrefixService.eager_prompt, Hydra.PrefixService.eager_recovers_while_open, Hydra.PrefixService.waitForSeal, Hydra.PrefixService.seal_wait_starves")
An eager policy prepares a call for one allocation, loses a reply and recovers the grant by replay while evaluation stays open. A policy that waits for the seal is equally causal. It can leave the caller idle forever even with an enabled candidate and a visit at every tick.
:::

:::theorem "exact-prepared-proposal-retirement" (parent := "scheduling") (uses := "atomic-reservation-and-grant") (lean := "Hydra.ProposalRetirement.retire_fresh, Hydra.ProposalRetirement.retire_preserves_authority, Hydra.ProposalRetirement.submit_preserves_coherence, Hydra.ProposalRetirement.grant_then_retire, Hydra.ProposalRetirement.retire_then_alternative")
An absent receipt alone leaves an earlier submission free to reach the authority. When exact retirement wins before the original grant, it records that the operation can no longer grant and a separately keyed alternative can contend. If the grant wins, retirement returns the original receipt and preserves the allocation. The authority must persist the retirement record and consult it when admitting delayed submissions.
:::

:::theorem "prepared-placement-policy-change" (parent := "scheduling") (uses := "exact-prepared-proposal-retirement, bounded-prepared-grant-progress") (lean := "Hydra.PreparedPlacement.Caller.unobserved_preserves, Hydra.PreparedPlacement.Caller.observes_preserve_resolution, Hydra.PreparedPlacement.committed_offer_recovers_after_withdrawal, Hydra.PreparedPlacement.withdrawn_offer_unblocks_alternative")
A caller can wait for temporary ineligibility or request permanent withdrawal of one operation. An unavailable history read or a currently absent receipt leaves its preparation unresolved. Once the caller knows a matching comparison or an exact retirement, later observations preserve that settlement.

If the grant commits first, a later retirement and recovery read preserve the original receipt, dispatch, and allocation. If retirement commits first, a caller that lost the retirement response can recover the fence with a read and clear the pending proposal. A distinct operation can acquire its own guarded grant for the same generation. Later eligibility of the old placement cannot revive the retired operation.
:::

:::theorem "scheduler-progress" (parent := "scheduling") (uses := "grant-retry-window, authority-history-correspondence, standing-obligations, plan-execution-refinement, placement-feasibility-composition, stale-placement-race") (tags := "open-obligation")
*Open obligation.* Show which outstanding requests enter the roster. Justify the permissions, worker eligibility, usable inputs and charges at each visit. Identify the actual authority step, account for competing operations between observations and connect grant recovery to worker start. For a queue that retries pending calls, establish that each job promised admission receives a visit, reaches the authority while capacity is available and learns its receipt. Alternating work classes alone gives no such guarantee. Give a common order for concurrent plan fragments that preserves the returned bundles. For each class promised service, prove progress on maximal executions covered by that policy's eligibility, capacity, retry, and fairness assumptions. Then show that the scheduler meets the chosen contract. An execution can reach terminal resolution by expiry while every suitable worker is unavailable. A successful fulfillment guarantee needs assumptions that give the work an opportunity to run.
:::

# Administration and accounting
%%%
tag := "design-accounting"
%%%

:::group "administration"
Administration and accounting
:::

:::theorem "configuration-edit-composition" (parent := "administration") (uses := "authority-and-capacity") (tags := "open-obligation")
*Open obligation.* Administrators apply partial changes to a configuration. Applying composed edits must agree with applying them in sequence.
Edits commute when their writes and their authorization and validation dependencies are independent. A change to one key may affect the validity of an edit to another key.
:::

## Usage windows and refresh

:::theorem "usage-window-identity" (parent := "administration") (lean := "Hydra.UsageWindow.window, Hydra.UsageWindow.replay, Hydra.UsageWindow.retained_iff, Hydra.UsageWindow.timestamp_collision")
Give each attempt, or each disjoint increment of its use, a distinct key. A window keeps the set of observed keys that meet its membership rule. Under a fixed rule, repeating a delivery leaves the set unchanged even when that key has expired.

Suppose we retain only the old window, add incoming observations and apply the new membership rule. This recovers exactly the keys obtained by filtering the entire updated history if and only if the incoming observations include every previously discarded key that now qualifies. This concerns membership even for zero costs.

Two attempts that start together cost 10 and 20 seconds. Repeating the first observation leaves the total at 30. Expiring both keys brings it to zero. If the timestamp retains only the second cost, subtracting that cost leaves 10 seconds charged.
:::

:::theorem "usage-window-balance" (parent := "administration") (uses := "usage-window-identity, scoped-cpu-accounting") (lean := "Hydra.UsageWindow.balance, Hydra.UsageWindow.advance, Hydra.UsageWindow.advance_iff, Hydra.UsageWindow.cpu_advance, Hydra.UsageWindow.advance_window, Hydra.UsageWindow.hidden_entrant")
Compare two finite windows. Arrivals belong only to the new window and departures only to the old one. If every continuing key keeps its cost, the old total plus arriving costs equals the new total plus departing costs.

For natural number costs, start with the exact old total, subtract departures at their old costs and add arrivals at their new costs. The result equals the reconstructed new total exactly when the sum over continuing keys stays the same. Individual changes can cancel. For fixed CPU increments, the update recovers the new CPU total on windows of measured keys. A missing observation supplies no such key.

With fixed costs and the {bpref "usage-window-identity"}[required incoming observations], updating from the old window and its exact total agrees with rebuilding from all deliveries. To see why the incoming observations matter, suppose the sole historical key is 3 and costs 10. The old window kept only keys below 3. Raising the cutoff to 4 without receiving that key again leaves the cached total at zero while reconstruction gives 10.
:::

:::theorem "usage-owner-conservation" (parent := "administration") (lean := "Hydra.UsageWindow.conserve")
Choose finite sets of charge keys and owners. Let costs form a module over the semiring of weights. Charge each owner the sum of its weighted costs. If the owners' weights sum to one for each key, the sum of their charges equals the total cost of those keys. The identity imposes no positivity condition and cannot establish that the right owner was charged.
:::

:::theorem "usage-window-refresh" (parent := "administration") (uses := "usage-window-balance, usage-owner-conservation") (lean := "Hydra.UsageWindow.refresh, Hydra.UsageWindow.refresh_empty, Hydra.UsageWindow.refresh_iff, Hydra.UsageWindow.Snapshot, Hydra.UsageWindow.Snapshot.Covers, Hydra.UsageWindow.replayUpdates, Hydra.UsageWindow.replayUpdates_exact, Hydra.UsageWindow.replayUpdates_restart, Hydra.UsageWindow.replayUpdates_conserve, Hydra.UsageWindow.owner_change")
For one owner, start with the exact old charge. Subtract the old charges of departing keys and any continuing keys chosen for refresh. Add the new charges of arriving and refreshed keys. With natural number charges, the result agrees with reconstruction exactly when the other continuing keys have the same total charge for that owner.

For a finite sequence of windows, start with exact owner totals and flag every continuing key whose charge to any owner changes. The updated totals agree with reconstruction. Rebuilding after any such prefix and processing the same remaining updates preserves the incremental result. If the final shares of the owners being counted sum to one for each final key, their charges sum to recorded use.

Suppose two attempts cost 10 and 20 units. Their costs change to 17 and 13 and they exchange owners. Without revision notices, the old bills still sum to 30. Refreshing both keys corrects the bills to 13 and 17.
:::

:::theorem "usage-history-conservation" (parent := "administration") (uses := "usage-window-balance, usage-owner-conservation") (lean := "Hydra.UsageWindow.Batch, Hydra.UsageWindow.Batch.merge, Hydra.UsageWindow.Cache, Hydra.UsageWindow.rebuild, Hydra.UsageWindow.ingest, Hydra.UsageWindow.ingest_exact, Hydra.UsageWindow.ingest_perm, Hydra.UsageWindow.ingest_replay, Hydra.UsageWindow.ingest_conserve, Hydra.UsageWindow.missing_retry")
Charge an attempt at one instant or give each disjoint increment its own key. Fix the timestamp and owner charges of each key. Each batch supplies keys and an inclusive lower cutoff. Keep the greatest cutoff seen so far. The history at the observation supplies the upper boundary.

Starting from a rebuild, debit expired keys and credit new live keys. After any finite prefix, the retained keys and owner totals agree with filtering the union of all deliveries. Rebuilding there preserves the state for subsequent updates. Serializing the same batches in any order gives the same result. Repeating a batch is harmless even after expiration.

Compare with independently timed physical events at that cut. Each live event must have a distinct delivered key that passes the cutoff, and every delivered key passing the cutoff must come from a live event. If each listed owner's charge for each live event agrees with its weighted physical cost, its bill equals its share of physical use. If those weights sum to one per live event, the bills sum to physical use.

Suppose two attempts start at the cutoff. Observing the first twice and missing the retry yields 10 CPU units when the attempts use 10 and 20. A zero-cost retry would hide the same omission in the grand total.
:::

## Provider totals and charges

:::theorem "usage-provider-partitions" (parent := "administration") (lean := "Hydra.UsageWindow.Partitions, Hydra.UsageWindow.partitions_iff, Hydra.UsageWindow.Partitions.union_iff, Hydra.UsageWindow.Partitions.restrict, Hydra.UsageWindow.offsetting_omissions")
A meter record can summarize several elementary increments. Fix the physical increments represented by each key. The sum across records agrees with the physical total for every natural-valued measure exactly when the records cover those increments once each. Two feeds that each meet this condition combine exactly when every shared increment is covered by a key present in both feeds.

Suppose two providers each charge 11 for one execution and both omit its retry costing 11. The grand total agrees by accident. Measuring only the first execution gives 22 instead of 11.
:::

:::theorem "usage-provider-conservation" (parent := "administration") (uses := "usage-provider-partitions, usage-history-conservation") (lean := "Hydra.UsageWindow.selectedCharge, Hydra.UsageWindow.provider_conserve")
Select a class such as the attempts of one provider operation. Use separate keys when the query distinguishes retries or segments. Use the same key for duplicate deliveries. For each additive resource assume the entire delivered history partitions the physical increments, including expired ones. Every increment must agree with its record on membership in the selected class and window together. A spanning record may need splitting at a measured boundary.

On each selected live record the meter must report the physical sum and the listed owners’ charges must sum to that reading. After incremental replay, their bills sum to the selected physical total at the greatest inclusive cutoff. Apply this separately in each resource’s unit. This does not justify adding peaks or establish the fairness of individual allocations.
:::

:::theorem "usage-profile-cpu" (parent := "administration") (uses := "consecutive-phase-accounting, scoped-cpu-accounting") (lean := "Hydra.Usage.PhaseProfile.RetainedProfile.cpuFor, Hydra.Usage.PhaseProfile.RetainedProfile.cpuFor_eq_some_iff, Hydra.Usage.PhaseProfile.RetainedProfile.retry_mismatch")
For a retained recording produced by a sampler chain, the CPU query requires nonempty attribution fields and matching scope, clock, execution, work kind, worker and work key. It returns the endpoint increase exactly for a nonempty chain of present nondecreasing counters under those checks. A different occurrence for a retry cannot use that recording. The name checks alone cannot authenticate the incarnation or identify the segment.
:::

:::theorem "paused-accounting" (parent := "administration") (uses := "usage-profile-cpu") (lean := "Hydra.Usage.Pause.durations, Hydra.Usage.Pause.accounting")
For a consecutive elapsed recording with an accepted split, the interval lengths sum to paused plus eligible time. Eligibility describes only what this pause mechanism allowed. A task waiting for a lock may be eligible throughout. The attributed CPU charge still requires an unbroken counter chain and equals its endpoint increase.

Supply aligned cumulative pause readings for the same incarnation. An increase larger than the elapsed interval fails the check. A completed-pause meter must withhold readings during an open pause. A pause from 2 to 7 counted at completion adds five units between readings at 5 and 15, though only two overlap.
:::

:::theorem "usage-conservation" (parent := "administration") (uses := "usage-profile-cpu, usage-provider-conservation, usage-window-refresh") (tags := "open-obligation")
*Open obligation.* Verify physical identities, segment boundaries, compatible units, clocks and meter epochs. Establish the partition and fidelity of measured populations across providers, coverage before and after sampling, and each owner’s allocation. Show that concurrent writers and recovery implement a coherent sequence without lost updates and refresh continuing charges when needed.
:::
