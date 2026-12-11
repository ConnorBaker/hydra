import Hydra.Denotation
import Hydra.Denotation.CompletionFailover
import Hydra.Denotation.EvaluationFailover
import Hydra.Denotation.JobsetRun
import Hydra.Denotation.PlacementAuthority
import Hydra.Denotation.RealizationRegistration
import Hydra.Denotation.ReportReordering
import Hydra.Denotation.WorkerExecution
import Hydra.Scheduler.PlacementComposition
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

What has Hydra been asked to establish, what result may it report, and what can the recipient do with that result?
If the recipient combines requests or uses one result in another request, what evidence suffices for the combination?

# Scope

Hydra must let callers use eligible jobs during evaluation, recover promised observations after controller loss, and retain those guarantees when a backend changes. Nix supplies the evaluation and realization relations and the criteria for valid store objects. The following operations determine what Hydra needs from the implementations it orchestrates.

* A caller discovers named jobs for resolved inputs and can ask which input observation and evaluation justify an answer. An accepted report can support admission before the evaluation ends. An evaluator can run locally or remotely if its reports establish the same provenance and coverage.
* A caller requests named outputs or follows a generated derivation. Output claims describe a coherent realization, and publication additionally establishes usability in a designated store. Worker placement, transfers, and the choice of store adapter can vary while preserving those observations.
* Submission, status queries, and retries address a request generation. The completion history provides a stable terminal decision for that generation. Concurrent decisions for the same generation need to agree with one authoritative history for that key. The contract imposes no common order on decisions for distinct generations. Storage, controller placement, and wake-up delivery are separate choices subject to the workflow's visibility and recovery conditions.
* A caller requests future observations or actions through a standing jobset, a release or retention policy, or a subscription. Eligibility, freshness, retention intervals, and delivery guarantees belong to the stated policy. Queue ordering and transport are choices unless a policy promises an observable ordering or delivery behavior.

The design preserves Nix object identity and the provenance of each accepted discovery. The current Rust and Perl implementation supplies cases to test these claims and identify proposed compatibility commitments, such as the evidence available to historical job queries. Existing API compatibility requires a stated correspondence for the operations it covers. Queue performance and resource consumption require their own measurements.

An interpretation must preserve the operations the interface offers.
For a deterministic operation, interpreting the constructed value must agree with applying the operation directly to its meanings.
Two values with equal meanings must be substitutable in those operations.
For an operation with environmental choices, specify the allowed joint outcomes, then show that the outcomes an implementation can report lie in that relation.
A progress claim additionally requires a strategy that works under stated, satisfiable environmental assumptions.

Composition needs the same intermediate observations at both stages. The finite-support law shares a single intermediate result, output lookup shares a realization interpretation, and closure composition shares a store observation. Independently projecting correlated outputs can introduce a pair that no realization supplies. Combining separate availability checks can likewise claim simultaneous usability from observations at different times. The corresponding runtime refinements must establish these shared contexts before applying the laws.

A card marked *Open specification* describes an observation or policy that still needs a Lean definition. An *Open obligation* states a law or correspondence still to prove. The linked claims identify supporting results and their scope.

# Evidence and composition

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
An admissible result for a specification, effective inputs, and evaluation context is admissible in another request with the same three values.
The new answer retains the input observation and the cited discovery result separately, so both identities and both provenance values remain available.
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

# Realization and dynamic outputs

:::group "realization"
Named output bundles
:::

:::definition "realization-witness" (parent := "realization") (uses := "evidence-demand, dynamic-output-lookup") (lean := "Hydra.Realization.admissibleResults")
The caller's acceptance policy assigns a set of allowed interpretations to the accepted evidence. For a resolved root derivation, a chain of generated outputs, and a set of requested names, each answer comes from one allowed interpretation. The chain resolves to one terminal derivation, and that interpretation supplies all requested outputs from its bundle. An explicit chain request still resolves the chain when the requested name set is empty.
:::

:::definition "realization-acceptance-policy" (parent := "realization") (uses := "realization-witness") (tags := "open-specification")
*Open specification.* State which interpretations the caller can accept from resolved inputs and observed realization evidence. An imported witness and a fresh attempt can answer the same demand when both meet its validity, trust, and freshness criteria. For example, an artifact supplied under an untrusted resolution of a store address cannot substitute for an accepted artifact merely because the printed address agrees.
:::

:::theorem "restrict-realization-witness" (parent := "realization") (uses := "realization-witness") (lean := "Hydra.Realization.restrict_admissibleResults, Hydra.Realization.mem_restrict_admissibleResults_iff")
With the same policy, evidence, and chain, restricting each answer to fewer names preserves admissibility. A smaller answer arises as the restriction of a larger answer exactly when one allowed interpretation supplies that smaller answer and defines the outputs at all the larger selection's names.
:::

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

:::theorem "independent-output-queries" (parent := "realization") (lean := "Hydra.Realization.independent_projections_exact_iff")
Project the admissible pairs of named outputs to each output separately, and combine the projections by Cartesian product.
This gives the original set of pairs exactly when every recombination across two admissible pairs is admissible.
:::

:::theorem "mixed-output-counterexample" (parent := "realization") (lean := "Hydra.Realization.independent_projections_can_add_outcomes")
Two admissible pairs can agree within each pair and disagree across pairs.
The product of their projections contains a mixed pair supplied by neither witness.
:::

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

:::definition "artifact-publication" (parent := "availability") (uses := "resolved-store-observation, realization-witness") (tags := "open-specification")
*Open specification.* Define what a publication command acknowledges about a usable realization at its destination. Specify the relevant observation for one-time publication, the interval and stability promise for retention, and the authorized change when a request updates a mutable name. If a required reference disappears between validation and the name update, the command must still justify the availability that its acknowledgment promises.
:::

:::theorem "completion-without-publication" (parent := "availability") (uses := "artifact-publication") (tags := "open-obligation")
*Open obligation.* Exhibit a completed realization for which the requested destination cannot supply its closure.
A successful publication must justify the destination observation, including every reference.
Historical success can remain true after a store collects the artifacts.
:::

# Request decisions and assignment authority

:::group "requests-and-reports"
Request decisions and assignment authority
:::

:::definition "request-resolution" (parent := "requests-and-reports") (uses := "evidence-demand") (tags := "open-specification")
*Open specification.* A request supplies a principal, an intended result, and a policy for which attempt and cancellation evidence justifies a terminal decision. A request for a new terminal decision has its own generation. Recovery addresses the original one. The {bpref "sequential-completion-history"}[completion history] records proposed decisions, so the policy must say when a Nix failure, a resource limit, or an infrastructure error justifies one.

A fresh-execution policy picks a cutoff for when an attempt can start. Two attempts can produce identical artifacts and only the later one meet the cutoff. A policy for a fresh input observation can allow that observation to cite an earlier admissible discovery. Reproducibility compares attempts under the same resolved inputs and relevant environment.
:::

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

:::theorem "shared-work-cancellation" (parent := "requests-and-reports") (uses := "request-resolution") (tags := "open-obligation")
*Open obligation.* Withdrawing a request removes that generation's claim on shared work.
The set of remaining reasons is the original set with that generation removed.
A second generation can still justify the work. Interrupting a physical attempt or revoking a publication requires a separate policy decision.
A terminal result belongs to the generation that was resolved, and a late attempt report needs its own attribution.
:::

# Standing policies and delivery

## CI judgments and standing obligations

:::group "standing-policies"
CI judgments and standing obligations
:::

:::definition "ci-judgments-and-releases" (parent := "standing-policies") (uses := "job-membership, artifact-publication") (tags := "open-specification")
*Open specification.* Define how artifacts support judgments and which constituents a release requires. A release policy specifies eligible results, their provenance and compatibility, and their ordering for a current-result query. One passing report gives the same positive evidence whether discovery has covered all required jobs or a required job is still unknown. An aggregate pass requires evidence of completeness as well as the individual judgments.
:::

:::theorem "aggregate-judgments" (parent := "standing-policies") (uses := "ci-judgments-and-releases") (tags := "open-obligation")
*Open obligation.* For two families of required constituents, merging their observations preserves the aggregate judgment on the union when the observations agree on shared constituents.
A pass requires evidence that every required constituent passed and that the constituent list is complete. A failure can be witnessed by one required constituent. A successful evaluator exit can leave descendants of a subtree error unknown. State how conflicts and incomplete discovery affect release eligibility.
:::

:::definition "standing-evaluation-evidence" (parent := "standing-policies") (uses := "evidence-demand, discovery-observation") (lean := "Hydra.StandingDemand.discharged, Hydra.StandingDemand.outstanding")
For one jobset, a standing evaluation policy specifies which pairs of source observation and effective inputs may discharge each accepted request. The obligation is discharged if a qualifying evaluation result has such a pair. A cited result keeps its original source. The outstanding requests are the accepted requests without a qualifying result.
:::

:::theorem "standing-policy-reconciliation" (parent := "standing-policies") (uses := "standing-evaluation-evidence") (lean := "Hydra.StandingDemand.outstanding_union, Hydra.StandingDemand.one_observation_distinguishes_standing_policies")
Reconciling two batches of evaluation evidence together leaves exactly the requests outstanding in both separate reconciliations. One result at the later of two revisions can discharge both rechecks when its source meets both cutoffs. If each request additionally requires its own revision, the first request remains outstanding.
:::

:::theorem "jobset-trigger-coalescing" (parent := "standing-policies") (uses := "standing-policy-reconciliation") (lean := "Hydra.JobsetRun.discharge_implication_iff, Hydra.JobsetRun.outstanding_at_fixed_source, Hydra.JobsetRun.earlier_run_leaves_recheck_outstanding")
An invocation can discharge several accepted rechecks. Reusing every discharge of the first request for the second is valid exactly when each possible qualifying result of the first also qualifies for the second. For a fixed input observation, a batch supplies discharge only once it contains qualifying evidence and the request permits that source occurrence and revision.

An earlier run can discharge the first recheck while leaving a second accepted recheck outstanding when the second cutoff follows the run's source occurrence. This holds even for the same effective revision. A trigger that returns the currently active process-local run gives the caller an observation of that run. A fresh recheck with a later cutoff requires its own acceptance and qualifying evidence.
:::

:::definition "standing-obligations" (parent := "standing-policies") (uses := "standing-evaluation-evidence, job-membership, request-resolution, artifact-publication") (tags := "open-specification")
*Open specification.* A standing jobset selects realization requests from discovered jobs. Retention and subscriptions specify obligations for an interval or destination. The {bpref "standing-policy-reconciliation"}[checked evaluation rule] computes outstanding rechecks and revision requests from accepted evaluation evidence. Extend the account of recovery to the other obligations. If two subscribers are owed the same occurrence, recovery after only one acknowledges it must still find the obligation for the other.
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

:::theorem "exactly-once-recovery-counterexample" (parent := "dispatch-and-delivery") (uses := "recoverable-dispatch") (lean := "Hydra.Delivery.no_exactly_once_from_recovered_pending")
An interruption before the first send and an interruption after one effect but before acknowledgment can yield the same recovered queue and occurrence identity. If every successful resend adds a fresh effect, a retry policy that sees only that queue and identity cannot ensure exactly one total effect in both cases.
:::

The delivery representation still needs a refinement that preserves these observations across the promised failures. Eventual delivery requires a reconciliation policy and assumptions about the destination. A contract for effects that occur exactly once needs additional evidence, such as an atomic receiver record that makes retries idempotent.

# Admission and progress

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

:::theorem "ambiguous-grant-retry" (parent := "scheduling") (uses := "atomic-reservation-and-grant") (lean := "Hydra.GrantProposal.Call, Hydra.GrantProposal.State.retry_after_unsettled_history, Hydra.GrantProposal.State.retry_recovers_record, Hydra.GrantProposal.refreshing_expected_conflicts")
A caller's unresolved operation retains the same generation, operation identity, expected assignment, claimant, and descriptor. When the authority already recorded the comparison, replay retrieves that receipt without changing the authority state. In the checked counterexample, an earlier call expecting an unassigned generation succeeds, and retrying with the now-current assignment under the same operation identity conflicts. A caller that can lose state needs durable access to the original proposal before invoking the authority.
:::

:::definition "placement-feasibility" (parent := "scheduling") (uses := "scoped-reservation") (lean := "Hydra.Scheduler.Placement.Valid")
A plan selects offered placements, at most one for each work identity. Feasibility replays the selected allocations in order from one initial reservation snapshot. Each choice must be admissible in the simulated state left by its predecessors.
:::

:::theorem "placement-feasibility-composition" (parent := "scheduling") (uses := "placement-feasibility") (lean := "Hydra.Scheduler.Placement.feasible_append_iff, Hydra.Scheduler.Placement.reordered_plans_admit_different_work")
Feasibility of concatenated choices is relational composition through one intermediate reservation state. Validity also requires offered choices and distinct work identities across the whole plan.
The greedy planner's order can change which work it admits. With two one-slot workers, choosing the flexible job first can occupy the only worker eligible for a restricted job. Choosing the restricted job first lets the flexible job use the second worker so both fit.
:::

:::theorem "validated-placement-grant" (parent := "scheduling") (uses := "placement-feasibility, atomic-reservation-and-grant") (lean := "Hydra.PlacementAuthority.fresh_grant_of_validated_choice")
Validation of a single offered placement against the authority's current reservation state establishes the placement premise of a fresh grant for that exact call. The authority must still observe the operation as fresh and successfully compare its expected assignment in the same state.
:::

:::theorem "stale-placement-race" (parent := "scheduling") (uses := "validated-placement-grant, ambiguous-grant-retry, capacity-projection-counterexamples") (lean := "Hydra.PlacementAuthority.competing_grant_refused_of_overload, Hydra.PlacementAuthority.independent_last_slot_plans")
After one fresh operation commits, a competing fresh operation whose combined load exceeds the shared limit receives a reservation refusal. The authority preserves the winning dispatch and records no receipt for the refused operation.
Two separately prepared calls for distinct generations each pass executable validation against the same snapshot of an empty unit pool. Either call can win. After losing its reply the winner can recover its receipt by exact replay, and the refused call retains its exact prepared submission for later retry.

An implementation must establish that both calls affect the same capacity scope and that its state transition agrees with this shared authority. The physical accounting conditions are in the {bpref "worker-execution-refinement"}[execution correspondence].
:::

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

:::theorem "worker-settlement-quiescence" (parent := "scheduling") (uses := "worker-execution-authority, evidenced-terminal-history") (lean := "Hydra.WorkerExecution.Phase.completion_keeps_phase, Hydra.WorkerExecution.Phase.revoke_active_retains_capacity, Hydra.WorkerExecution.Phase.settle_releases_iff, Hydra.WorkerExecution.observed_outstanding_capacity")
Completion evidence leaves the execution phase and any hold unchanged. Revoking active execution disables future starts and keeps its resources charged until quiescence. In this model settlement releases a charged hold exactly from the quiescent phase.
For a unit capacity bound, the union of active attempts and exercisable permissions is bounded when each concrete occurrence maps to an outstanding execution identity, distinct occurrences have distinct identities, and outstanding identities map injectively to counted holds.
:::

:::theorem "worker-execution-refinement" (parent := "scheduling") (uses := "worker-start-replay, worker-settlement-quiescence") (tags := "open-obligation")
*Open obligation.* Relate start, revocation, quiescence, and settlement at a worker to one execution identity across retries and endpoint replacement. Give an observation that accounts for every physical process and exercisable start permission, matches them to holds, and preserves injectivity across distinct attempts. Establish that the evidence authorized to release a hold covers the entire attempt, including any descendant process that can still consume capacity.
:::

:::definition "authority-and-capacity" (parent := "scheduling") (uses := "request-resolution, scoped-capacity") (tags := "open-specification")
*Open specification.* Specify which operations a principal may request, which workers can perform them, which inputs must remain usable, and when an allocation becomes counted or leaves the count. The {bpref "guarded-completion-history"}[assignment model] checks authority for a request's terminal decision. The {bpref "scoped-reservation"}[reservation model] supplies a reference transition for claims against a shared bound. An implementation must establish that the decision and update agree with that transition under contention. It must also interpret its release, policy changes, and retries as operations on these observations. The {bpref "settlement-covers-pending-starts"}[settlement law] constrains when counted allocations can be released. When capacity, authorization, and eligibility are scoped independently, admission order can vary between those scopes.
:::

:::definition "joint-fulfillment" (parent := "scheduling") (uses := "artifact-publication, authority-and-capacity") (tags := "open-specification")
*Open specification.* Define possible fulfillment by a joint admissible execution of the effects needed to satisfy a demand. Combining effects must preserve correlations within outcome bundles and respect when capacity and availability are required. The {bpref "mixed-output-counterexample"}[checked output counterexample] supplies two witnesses whose separate projections admit a spurious combination. Two builds cannot hold the same last slot at the same time. They may use it in sequence and jointly satisfy publication if both closures remain usable at the required observation.
:::

:::theorem "plan-execution-refinement" (parent := "scheduling") (uses := "joint-fulfillment, placement-feasibility-composition, stale-placement-race") (tags := "open-obligation")
*Open obligation.* Interpret executing a plan as a relation on evidence contexts and outcomes. Show that separately refined plan fragments compose by relational composition, with the same intermediate context and witnesses.
An effect must establish its time-varying prerequisites when used. State when scheduling effects can be interpreted as pure monotone evidence accumulation.
:::

:::definition "causal-policy" (parent := "scheduling") (uses := "authority-and-capacity, standing-obligations") (tags := "open-specification")
*Open specification.* Define a scheduling strategy on observations available so far. Two executions with the same observed prefix offer the same information to the strategy, even when their next events differ. Safety ranges over every legal response and includes compatible work, usable inputs, capacity, and admissible terminal decisions. A policy specifies any admission order or service guarantee and its scope. Strict priority can indefinitely postpone a lower class under repeated higher-priority arrivals. A service guarantee for the lower class needs a policy or assumptions that exclude that execution.
:::

:::definition "early-job-admission" (parent := "scheduling") (uses := "job-membership, accepted-report-preservation, causal-policy") (tags := "open-specification")
*Open specification.* When an accepted report establishes job membership and the job meets the policy's authorization, dependency, and capacity conditions, admission must be possible while evaluation remains open. The {bpref "selected-job-admission"}[checked selector] recognizes a single named output from its accepted report independently of finish. A general admission law should allow a ready job to start even if its evaluator emits the report and then stalls. Specify separately how a later conflict or failure affects admitted work and which aggregate results need certified coverage.
:::

:::theorem "scheduler-progress" (parent := "scheduling") (uses := "causal-policy") (tags := "open-obligation")
*Open obligation.* For each class promised service, prove progress on maximal executions covered by that policy's eligibility, capacity, retry, and fairness assumptions. Then show that the scheduler meets the chosen contract. An execution can reach terminal resolution by expiry while every suitable worker is unavailable. A successful fulfillment guarantee needs assumptions that give the work an opportunity to run.
:::

# Administration and accounting

:::group "administration"
Administration and accounting
:::

:::theorem "configuration-edit-composition" (parent := "administration") (uses := "authority-and-capacity") (tags := "open-obligation")
*Open obligation.* Administrators apply partial changes to a configuration. Applying composed edits must agree with applying them in sequence.
Edits commute when their writes and their authorization and validation dependencies are independent. A change to one key may affect the validity of an edit to another key.
:::

:::theorem "usage-conservation" (parent := "administration") (tags := "open-obligation")
*Open obligation.* Fix a measure of physical usage per attempt. If the owners' charge weights sum to one per attempt, adding their charges over an interval gives the total measured use.
Prove that maintaining the accounting window incrementally and reconstructing it from the same attempt history give the same sum. Distinct attempts each contribute even when they share a timestamp.
:::
