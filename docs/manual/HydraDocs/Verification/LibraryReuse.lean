import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Library reuse survey" =>
%%%
tag := "library-reuse-survey"
%%%

This survey compares Hydra’s {ref "semantics"}[observations], {ref "interfaces"}[interfaces] and {ref "protocols"}[exchanges] with declarations in the pinned Lean workspace. It covers the responsibility families identified by Lake and the claims attached to their Lean modules. We used Loogle to locate declarations, read their definitions and proofs, and checked proposed equivalences and counterexamples in Lean. Lean Beam checked local source and proof probes. Each checked equivalence fixes the observations it preserves. Adapter behavior has its own conformance evidence.

# Scope and findings

The historical source census (pre-split baseline; run `lean --run packaging/LeanImports.lean --targets` for current package and service targets) covers 878 package modules in 108 libraries and 13 service roots, across 21 responsibility families. The corresponding compiled census reports the defining libraries of imports and kernel references in types and available bodies. Individual comparisons use scoped proofs and counterexamples. The repository's `docs/manual/library-reuse-evidence.md` records which checks ran at each stage.

:::table +header
* * Responsibility
  * Correspondence to check
* * {ref "reuse-authority"}[Authority, admission and registry]
  * Ordered retained histories, keyed requests and observed replies
* * {ref "reuse-evaluation"}[Evaluation, reports and shards]
  * Partial discovery, exact report domains and finite traces
* * {ref "reuse-placement"}[Placement, workers and progress]
  * Feasible plans, measurement, process evidence and fair execution
* * {ref "reuse-store"}[Stores, delivery and notifications]
  * Graph closure, receiver observations, occurrence and replay
* * {ref "reuse-protocols"}[Protocols and effects]
  * Global and local steps, dependent messages and ordered effects
* * {ref "reuse-representations"}[API and representations]
  * Indexed outcomes, parsing, provider capabilities and framing
:::

The topical sections include comparisons checked in standalone Lean probes. Each comparison fixes the observations it preserves. The source and its attached Blueprint claims show where Hydra uses it.

## Further correspondences

* *Jobset history.* `List.countP_eq_length_filter` and `List.head?_filter` characterize the activity lookup by one matching occurrence and its first value. Two identical matching rows have a unique value and still make the lookup ambiguous. Log lookup additionally requires one occurrence in the original selections.
* *Finite report reads.* The final rows of a successful poll form a prefix of a finite history exactly when its initial rows form a prefix and the fresh reports equal the corresponding window. Batteries `Std.Stream.take` and Lean's `Std.Iter.toList_take_of_finite` extract the window at the initial offset and fresh-row count. An empty open poll can leave the reducer unchanged. Treating it as a same-state iterator skip violates productivity.
* *Placement.* Mathlib's `List.index_of_argmin` gives the earliest tied minimum in the reference enumeration. The runtime can keep an equally good incumbent. Batteries `Array.getElem_scanl` gives each coordinate's initial load plus the sum of its preceding selected charges. A global optimum requires feasible-family coverage, and execution still requires live admission.
* *Projected calls.* `Relation.ReflTransGen.lift'` and `LTS.reflTransGen_unlabelledTr_iff` characterize finite delivery through a reachable authority for histories free to choose cuts and retries. Identical endpoint syntax can accompany different stored state. A completed literal dialogue can leave its application session incomplete.
* *Notification batches.* With a fixed receipt function for each batch, comparing effective optional receipts at initially pending occurrences determines equality of the final journal. An occurrence absent from the batch has no effective receipt. Reply order, authoritative inventory and subscriber effects have separate observations.

## Findings that affect substitution

:::table +header
* * Scope
  * Established comparison
  * Boundary to preserve
* * Standing demand
  * `SetRel.image` preserves unions when one qualifying report suffices.
  * Combining demands can require two reports jointly.
* * Report replay
  * Agreement on rows and markers, with every row below the terminal count, permits reordering and retries.
  * Two checkpoints with the same visible prefix can react differently to the same late report.
* * Placement
  * `List.mapM id` and `List.sections` enumerate the same assignments.
  * Enumeration order can select a different tied plan. Preserve the incumbent policy and recheck capacity at admission.
* * Receiving evidence
  * `Filter.eventually_all_finset` combines eventual evidence for finitely many demands in a common view.
  * Reading one actual joint cut also requires a nontrivial filter. Recurring positive reads can alternate.
* * Sessions
  * `Function.FactorsThrough` characterizes when the admitted reply relation is determined by the retained request key.
  * A reply allowed by the local type still needs evidence of the actual handler call and authority history.
* * Effects
  * A lawful monad homomorphism can commute with the delivery interpreter.
  * Discarding the callback log on error makes failed publication indistinguishable from failed installation. Applicative combination can perform an action a conditional reply skips.
* * Persistence
  * Exact replay laws can survive a restart of one protected history.
  * A copied database can preserve the namespace identity and accept a conflicting grant.
* * Representations
  * `String.all_bool_eq` gives equal Boolean validation on a fixed alphabet.
  * The alternative can break existing Lean proofs by reduction. Compare proof clients as well as executable results.
:::

## Reuse in the checked source

* *Backend substitution.* The {bpref "backend-refinement"}[backend contract is a right adjoint] for a fixed client, starting state and observation map. `GaloisConnection.u_iInf` gives the intersection of public rules. {bpref "finite-backend-substitution"}[Joint observations] still require one common history.
* *Authority and protocol traces.* `Relation.ReflTransGen.trans_induction_on` proves the authority handoff interpretation from identity, one-step interpretation and composition. CSLib `LTS.IsSimulationMap.sim_trace` lifts the authority-call projection. `LTS.mtrInv_of_trInv` preserves the original request and the witness of an answered reservation. The discovery projection shares its endpoint transition lemmas with other literal dialogues.
* *Evidence and usage.* `ReaderT.bind` over `Set` composes dependent {bpref "finite-support-characterization"}[demands] under one fact context. `List.foldl_hom` lifts the usage reconstruction and notification journal recovery laws to ordered histories. Provider charges still require {bpref "usage-provider-conservation"}[complete measurements and history].
* *Inventory and placement.* `List.takeWhile_append_of_pos` gives a registry page at the cut, `Array.any_eq_true'` checks admission by a matching output name, and `Nat.findGreatest_spec` supplies an attainable placement count. An {bpref "aggregate-judgments"}[exact release inventory] also uses `List.subperm_of_subset` and `List.Subperm.perm_of_length_le` to obtain a permutation from equal lengths, distinct observed names and containment in the selected list.
* *Replay and membership.* `List.take_append_of_le_length` fixes an ordinal within a retained prefix, and `Option.bind_eq_some_iff` extracts the original membership witness. `List.toFinset_eq_of_perm` relates the selected release names to the observed inventory after the separate multiplicity checks.
* *Invocation and controller histories.* `List.sublist_filter_iff` bounds the retained starts once every selected invocation passes the filter. `List.foldlRecOn` lifts the sealed controller’s invariant through the event fold.
* *Retention and metadata.* `SetRel.image_subset_iff` accounts for the union of selected roots at each receiving observation. `Set.range_subset_iff` reduces an indexed transfer to the eligibility of each selected root. `Std.TreeMap.equiv_iff_toList_eq` and `Std.TreeMap.Equiv.getElem?_eq` connect equality of ordered metadata entries to exact lookup, including when a key is missing.
* *Allocation.* `Set.sigmaToiUnion_injective` and `Subtype.val_injective` give the injectivity direction for invocation keys from pairwise disjoint allocation ranges. One shared key in two ranges supplies a collision.
* *Partial measurements.* `Array.mapM` over `Option` projects the same ordered cells for {bpref "recording-settled-cpu"}[forecast comparison], preserving repeated indices and measured zero. It fails on a missing cell. The selection step checks shape and shared support and yields strictly increasing indices.
* *Retained CPU projection.* The {bpref "recording-settled-cpu"}[checked diagnostic] reuses ordered arrays, partial lookup and the existing sampling bound. It reconstructs the comparison snapshot from one retained history at the supplied read and acquisition times. A zero from the hard prefix cannot replace a missing forecast cell.
* *Protected grant handoff.* The {bpref "scoped-completion-substitution"}[grant continuation] combines a retained prefix, an ordered replay and finite-set cardinality. An explicit justified release changes the pool even when a replay leaves that pool unchanged. A release outside the protected prefix can disappear on promotion.
* *Store views.* `Set.EqOn` gives {bpref "addressed-reference-closure"}[replacement agreement] on one accepted region and its declared addresses. For a root with two leaf references, different views may each resolve one leaf with neither view supporting the root.

## Checked alternatives

* *Contextual observations.* The contextual view and backend contract are the `SetRel.image` and `SetRel.core` of the same relation between interface and public histories. `SetRel.image_subset_iff` gives the existing adjunction. A backend history may license several public outcomes. Relational `preimage` would accept a history when just one outcome is allowed. `SetRel.core_comp` and `GaloisConnection.compose` let a second observation contract constrain the first. Each actual pair of observations needs a matching intermediate witness. Erasing the retained origin can also make the composed relation admit an impossible pair, excluding a safe input from the resulting contract. A blocked backend can satisfy the contract while producing only the empty trace.
* *Reachable state sets after a finite trace.* For a fixed joint starting set and a visible trace, CSLib `LTS.saturate.toFLTS.mtr` gives exactly the endpoints of `Hydra.BackendSubstitution.Observes`. Apply `LTS.τClosure` to the starting set, including for an empty trace. Recombining separate starting-state projections can fabricate a joint endpoint.
* *Addressed store traces.* CSLib `LTS.MTr` gives an equivalent `Hydra.JobPublication.Transfer` test for fixed observations. For every root preserve the finite address labels and exact optional artifact endpoints. Require the receiver to accept every endpoint. A dangling edge produces an absent endpoint, which fails that acceptance check.
* *Finite demand support.* `Set.Finite.biUnion` combines witnesses for a finite family of results in one Scott-continuous demand’s fact context. The union is one finite set of sufficient facts. An infinite family can require infinite support even when each result has a singleton witness.
* *Footprint composition.* `WithTop Nat` models the footprint sum for a fixed metadata table. An absent row contributes its size, a matching row contributes zero, and conflicting metadata contributes the absorbing value. `List.sum_append` and `List.Perm.sum_eq` then give splitting and reordering of the same rows. Overlapping requests can include a row more than once.
* *Measurement.* Binding the `Option` result of `List.traverse` to `List.max?` agrees with the all-readings-required peak. An empty sequence or a missing reading gives absence. A measured zero is present.
* *Placement and report replay.* `Finset.exists_max_image` gives a maximum within a nonempty finite family of valid plans. The family needs to cover the attainable counts to certify a global maximum. Hall matching can select distinct workers that share an exhausted quota. `Iter.take` followed by `filterMap` and a fold agrees with bounded replay on the same ordered journal. Applying the bound after filtering can inspect later records.
* *Wire adapters.* `PEquiv` describes a codec on domains where both round trips hold. Canonical encoding can identify different raw arrays. Route identity, authority and the accepted representation remain conditions on the adapter.
* *Persistence coverage.* Mathlib’s `upperPolar` gives the largest set of fault sequences consistent with {bpref "persistence-contract"}[linearizability] for fixed provider runs and a fixed model. Combining run sets intersects the permitted coverage. Fault sequences absent from those runs qualify vacuously. Pooling separately promised failover runs can admit a stale read of a previously exposed terminal result.
* *Replay with replies.* `List.mapM` in `StateM` can retain ordered replies together with the final state of an authority journal. Repeating a reservation can leave the same state and yield a different reply list. For a fixed starting notification journal and no new registrations, a fixed receipt lookup for each exact occurrence makes the final state depend only on row membership. Earlier pending rows and recorded versus replayed replies can still differ.

# Authority, requests and registries
%%%
tag := "reuse-authority"
%%%

For a fixed family of observation functions, a key preserves every observation exactly when `Setoid.ker key` lies below the infimum of the observation kernels. The quotient by that infimum gives a canonical observation type. Include the joint observation when rules depend on it. Agreeing caller views can hide different joint prefixes.

The {bpref "authority-history-safety"}[grant authority] already uses a relation over legal steps and finite sets of charges. `Finset.sum_union` and `Finset.sum_union_inter` account for overlap. Two different allocation identities can charge the same resource, so disjoint identities alone cannot justify adding both grants. Concurrent grant observations require a joint order and final observation. CSLib's `AbstractExecution.Linearizability` checks the return value at every event. A strict control showed that representing a lost reply as an absent value there can exclude a legal committed operation. A translation needs a separate account of completed operations whose responses remain unobserved.

{bpref "authority-handoff-history"}[Authority handoff] and completion replay already use `List.IsPrefix`, `List.foldl_append` and `Relation.ReflTransGen`. `List.getElem_scanl` can describe a checkpoint as one prefix fold. It does not encode the keyed answers produced along the way. A protected prefix, an allowed epoch and physical exclusion of the former writer remain distinct premises. Equal offsets from distinct histories can describe different retained decisions.

Request admission uses orders on observations and predicates for authorized evidence. Input time and witnessed execution start have independent meanings. A definitive failure and an unconfirmed observation allow different proposals. Restricting a policy's set of admissible decisions supplies no eventual answer. For shared demand, `SetRel.image`, `SetRel.preimage` and `sdiff_inf_right_comm` express the reasons that remain after withdrawal. Removing one reason can leave the same work owed.

{ref "interfaces"}[Registry] namespaces use `Sigma`, `Fin`, `Function.Embedding.sigmaMap` and disjoint ranges. Scoped provenance and provider encoding bounds have separate checks. Allocators can issue independently within disjoint namespaces. Cursor order requires the relevant issuance and exposure premises. A realization origin fixes the attempt, segmented name and selection. Compare ordinal and evidence inside this binding so a conflicting registration cannot gain a new key. In cursor proofs, `List.mem_of_getLast?` replaces list decomposition used solely for membership. Refinement across pages still needs exposure and progress premises with live insertions.

# Evaluation, reports and shards
%%%
tag := "reuse-evaluation"
%%%

For a completed range trace at a positive limit, Mathlib ceiling division gives the exact number of accepted calls, with a minimum of one for the empty field. Two empty replies can pass local round checks while the reducer refuses the second. Given a successful reconstruction, the same fixed read and invalid handlers from the same initial IO state yield the same result and final state at any adequate fuel.

A Mathlib `lowerClosure` per effective input preserves threshold queries for standing revision demand. Collapsing keys across inputs can change the pending requests. A nonmonotone recheck needs more than the threshold observation.

Evaluation interprets a report against an attributed invocation and effective input. Exact positive membership can be visible while discovery remains open. A report offset is an index into one retained history. Source and offset equality cannot substitute for a protected page observation. SQL and network adapters still have to connect their actual reads to that history.

The range proof relates `Hydra.Evaluator.ReportRanges.Trace` to `Cslib.LTS.MTr` with an edge exactly when the fragment reducer accepts it. The stored fragment order is reversed in this correspondence. `MTr.split` isolates each transition so `Session.checked` can recover the requested authority, attempt and ordinal. The transition invariant `mtrInv_of_trInv` preserves the first accepted header, including whether that read saw a seal. The reader proof and the journal correspondence share this header fact. For the deterministic ingestion reducer, CSLib `FLTS.mtr` and `FLTS.toLTS_mtr` give the same final state as `ReportDelivery.State.run`. `LTS.Deterministic.eq_of_mTr` and `MTr.split` also show that exact replay of a checkpoint prefix reaches the same reducer state. The account of emitted actions remains separate. Treating a rejected fragment as an idle transition would admit more traces.

The exact domain of a complete report inbox at count `n` is `Finset.range n`. This was checked against the actual map-based `Reports.Complete`. At a fixed count, the map’s enumerated keys form a permutation of `List.range n` exactly when there are `n` keys and each key is below `n`. Count equality alone can accept keys outside the range. An equivalent decision for the {bpref "ordered-report-projection"}[complete report domain] checks the map size and uses `Std.HashMap.all` to bound each stored key, based on `Std.HashMap.nodup_keys` and `Finset.eq_of_subset_of_card_le`. The current completeness proposition serves the report model. Any executable journal check still needs the observed producer marker and its history. An open inbox can receive position 1 before position 0. Mathlib's `Stream'.Seq.le_stable` rules out direct representation by a dense sequence of reports. `Std.Stream.take` and `Std.List.stream_take_eq_take_drop` fit bounded replay of an already ordered local stream. A remote read still reports an authority, a position, a terminal marker and possibly unavailability.

The shard opening guard uses `Option.all_eq_true` and `Option.any_eq_true` to preserve the retained opening report and find the matching row. In the checked counterexample, an empty page at a nonzero offset separates two incompatible opening reports and both adjacent comparisons pass. Replaying the original opening evidence detects the conflict.

Shard assembly already uses `Set.graphOn`, `SetRel.image_union` and `Set.InjOn Prod.fst`. `Set.iUnionLift` is a candidate for gluing the function view once overlaps agree. Independent local admissibility can still choose incompatible whole-run interpretations, even on disjoint domains. `Nat.divModEquiv` gives injectivity and the inverse of replacement attempt numbering for fixed shard geometry. Attempt number three decodes to chunk zero in epoch one for two shards, and to chunk two in epoch zero for three shards. Keep invocation, epoch, reserved range and the storage bound as separate conditions.

# Placement, workers and progress
%%%
tag := "reuse-placement"
%%%

`Finset.sum_union_inter` gives the excess of per-request locality totals over a receiver's joint cost when both price the same measured paths. In a checked two-request instance, the additive choice passes the group improvement check, and another feasible allocation costs less once shared paths count once. Certifying a joint optimum requires costs throughout the relevant feasible set.

The {ref "placement-source-map"}[placement model] separates eligible work, feasible selected allocations and authoritative grants. The survey checked equivalence between `Placement.Feasible` and CSLib `LTS.MTr` over the admissible reservation updates. Its append law can use `MTr.append_iff`. Keep exact-offer and distinct-work checks. The model counts an achievable plan under the snapshot; history-changing actions still require admission.

Delivery of maximum-count advice requires `Snapshot.Valid` and an attained maximum cardinality. The checked `IsGreatest` characterization uses `IsGreatest.unique` to identify the count. Two plans can attain that count, and changing the snapshot identifier can invalidate delivery without changing the optimal count. HiGHS checks a proposed plan with the shared validator. A solver stopping reason alone supplies no optimality proof. Among maximum-count plans with measured natural-valued costs, `Nat.find` identifies the minimum when at least one such plan exists. A policy still decides what a missing measurement permits. Separately estimated improvements can reverse when candidates share a group cost.

Two accepted pressure samples can overlap. For a fixed rule, feeding each returned watermark into the next evaluation bounds the number of emitted signals by the watermark increase in microseconds. If each signalling sample starts at or after its incoming watermark, the signal count times the minimum sample duration also bounds that increase from below.

For a positive-duration observation with a known CPU delta, the integer rate agrees with Mathlib ceiling division. `gc_mul_ceilDiv` and `ceilDiv_le_iff_le_mul` give the same relation to the requested rate. Preserve the positive-duration and availability checks. The generic division operation yields zero at zero duration while telemetry yields no observation. Summing locality costs through `Finset.sum_biUnion` requires pairwise disjoint groups. Overlapping closures can charge the same input twice.

Worker protocols already relate local transitions to `Cslib.LTS.MTr`. Exact command and reply labels can be compared with the stored occurrence. They cannot force a physical process to have launched. For fenced outstanding work, `antitone_nat_of_succ_le` gives a checked alternative for lifting the no-new-work step into an inventory invariant across cuts. Quiescence still depends on route coverage and trusted physical observations. Suspension proofs retain service windows separately from measured pauses.

The scheduler's `Follows` is a CSLib `LTS.OmegaExecution` when each transition preserves the watched receipt and caller state from the focused cycle. `OmegaExecution.extract_mTr` yields every finite window of that execution. A checked transition can change capacity context while keeping the receipt and caller state. Requiring equality with the whole cycle state would forbid that interference.

Progress claims require joint opportunities. Two `Filter.Frequently` conditions can alternate forever without intersecting. `Filter.Frequently.and_eventually` applies when one side is eventually true. A valid finite prefix can extend without service forever, and eventual service permits any finite delay. {bpref "bounded-prepared-grant-progress"}[A prepared grant's delay bound] depends on the readiness, service and response windows in its statement. End-to-end {bpref "scheduler-progress"}[scheduler progress] also requires resumed service and compatible capacity.

# Stores, delivery and notifications
%%%
tag := "reuse-store"
%%%

`Cslib.IsMonadHom.mk'` checks the interpretation from `IO` to `ExceptT IO.Error BaseIO` through `EIO.toBaseIO`. With the Batteries lawful instance, `List.mapM_append` factors notification reconciliation into two passes after one inventory read and keeps ordered results. A returned per-item failure still permits a later success. Short-circuiting at that failure changes the batch.

Store evidence concerns a coherent observation of roots and their references. `Relation.ReflTransGen` already describes reachability. CSLib `Relation.preserves_reflTransGen_iff` lifts a predicate preserved by each edge to every reachable object. At a fixed reference relation, a Mathlib `GaloisConnection` between reference closure and usable roots gives preservation of unions of roots by closure and preservation of intersections of available sets by usable roots. The current `sameObservation` relation preserves exact address resolution and direct edge sets. It implies equal closure check outcomes for each requested root list. Two tables can both pass the same closure check when one omits a direct edge. Repeating an edge can preserve `sameObservation` while changing exact metadata. At a fixed graph, reference closure is a `ClosureOperator` and preserves arbitrary unions of roots. For given roots it is the least fixed point of adjoining those roots and the outgoing references of the current set. Usable roots form the greatest fixed point of the requirement to be available with usable successors. Changing references, garbage collection and a simultaneous observation at another store each require additional evidence.

An ordered map gives a convenient exact comparison of immutable metadata. Batteries `AssocList` allows repeated keys and is a different model without a uniqueness proof. Independently accepted roots may never coexist in one receiving observation. Keep one interpretation for generated outputs, closure evidence and any promised retention interval. A recheck of stored identity is a read of current evidence. A saved receipt can survive deletion of the root it once certified.

A notification journal and its explicit pending queue are equivalent for occurrence and acknowledgement *membership*. The inverse unions pending and acknowledged sets. `Set.sdiff_union_of_subset`, `Set.union_sdiff_cancel_right` and set disjointness justify recovery. `List.foldl_hom` transports batches along this equivalence. Exact retries additionally test the destination, payload and first receipt. States with the same pending and acknowledged sets can return different replay answers.

For unordered comparison with multiplicities, `Multiset.coe_eq_coe` transports list permutation. Hints can change the order of processing. A keyed batch has the same final state under permutation if each command touches only its own key and commands at a shared key agree. First receipt selection can depend on order when commands conflict. Publisher identity and subscriber generation remain in the keys. An inbox admission under the protected-history assumptions does not establish the consumer's later effect. Lost acknowledgement can leave the same pending row whether the effect ran or not. Pinned `Std.Async.race` can return before the losing task performs another effect. A late `Std.Broadcast` subscriber can miss an earlier value. These operations can carry local scheduling hints. Retained occurrence identity, exact replay, and fencing require the corresponding interface laws.

# Protocols and reusable effect machinery
%%%
tag := "reuse-protocols"
%%%

For the public jobset gateway, `Cslib.FreeM.liftM_lift_bind` interprets a command program as the same `IO (Result command)` as the existing handler, including error reporting. For ingestion replay, `List.flatMapM` over `StateM` preserves the final reducer state and the actions emitted by each event. An event that emits no action can still change the inbox. For a fixed sender function, the two endpoint programs determine a finite literal dialogue. The receiver program alone can accept either Boolean payload.

CSLib provides choreography syntax, participant sets, synchronous endpoint semantics and multistep traces. Hydra reuses these in evaluator, placement, worker, registration, retention and release exchanges. Hydra’s indexed message types preserve phase, request and binding checks. Equal participant sets can include an invalid self-send, so participant membership cannot certify projection. At a fixed request with the same labels and failure transitions, inclusion of admitted reply relations is equivalent to inclusion of traces starting in the ready phase and to a simulation that preserves each state. To erase part of a request key, the reply relation must factor through that erasure. Unique rendered paths suffice to select the intended handler in a fixed table. Retain every input field the reply predicate depends on.

The installed authority-call proof uses `LTS.IsSimulationMap` to map only visible actions to the caller. A hidden step maps to reflexivity at the caller phase. The generic morphism theorem lifts that one-step proof to finite executions. A reachable uncertain phase can take arbitrarily many hidden steps if the authority permits a corresponding disconnected chain. CSLib `LTS.Bisimilarity` distinguishes the blocked branch in Hydra’s example even though its finite traces agree. `LTS.toFLTS_mem_mtr` recovers the set of possible worker states for a command sequence, including a pending worker that can stay pending or report quiescence with whole-attempt evidence. Finite trace safety and eventual reply are separate results. In the deadlock example, both directions of simulation hold. `LTS.SimulationEquiv.traceEq` therefore gives equal finite traces while the blocked alternative can still deadlock after the request. Prohibiting every silent authority change still allows endless visible retry and cut steps.

Two-step request/reply semantics can use `SetRel.comp` with both exact labels fixed. `Quiver.Path` supplies indexed path composition. Completion paths use positive transitive closure. Induction on the existing `Relation.TransGen` proves that the completed phase has no outgoing path. `Quiver.Reachable` also holds at a completed state by its empty path, where the completion session has no transition. CSLib `LTS.MTr` also carries the ordered labels. `FreeMonoid.lift` describes prefixing a finite literal dialogue as composition of endomorphisms, retaining order and duplication. A generic `FreeM` interpreter indexes the return value and does not supply Hydra's source and destination phases.

The usage reconstruction proof starts from a rebuilt history and keeps timestamps and charges fixed. `List.foldl_map_hom` and `List.Perm.foldl_op_eq` apply to the join of time cutoff and known keys with a supplied seed. `WithOne` supplies an empty batch summary without a least timestamp. The timestamp of a nonempty batch remains part of the summary. `List.zipWith` pairs consecutive retained readings. Traversing the pairs in `Option` with the interval check recovers exactly the accepted points. Matching endpoints can conceal an unavailable intermediate CPU reading. `List.traverse` expresses an all-readings-required constraint. Collecting only successful readings changes that observation. `EIO.toBaseIO` can expose returned error and resulting world together. `ExceptT.run_bind` and the existing state-transition lemmas give a checked decomposition of worker outcomes. Success, typed command errors and outer IO errors each retain the corresponding observed world transitions.

# API and representation boundaries
%%%
tag := "reuse-representations"
%%%

At a fixed request that fits the ingress size limit, the build Submit receipt encoder and decoder form a `Function.IsPartialInv`. `IsPartialInv.comp` composes that statement with the registered-only projection. In the separate Observe codec, answers that differ only in their destination encode to the same bytes. Provider validations also restrict parsed values, including port ranges and canonical HiGHS indices.

For observations that preserve proposal multiplicity and permit reordering, `List.Perm` and `Multiset.coe_eq_coe` give an unordered view. Converting to finite sets forgets multiplicity. Keep order for displayed and ordinal-indexed observations. In evaluator enrollment, `List.Perm` preserves the result of selecting a grant from already obtained reads. Permuting updates preserves a keyed result when the updates agree at every shared key. Two different retained results at one invocation can select different observations when the updates are reversed. Duplicate positive rows cause an error and can disappear under set conversion. `List.Forall₂` and indexed lookup support composing a displayed row with its source and inventory entry. Use the original ordinal, scope and invocation to make that comparison.

Executor directories, fixed routes and provider openings carry address, instance, revision and authority separately. The directory's conditional update compares the revision in the selected history. The optional registry page ceiling can be modeled by `WithTop Nat`, where an absent ceiling adds no restriction under minimum. The gRPC listener checks the capped request width against the provider’s ceiling. Silently composing truncations could change the caller’s page. Mathlib `Function.update` expresses the local keyed update. A transport can support a valid endpoint while the endpoint has the wrong retained history. The registration, worker and admission adapters need their own observation witnesses. `Except.mapError` can transport the remote jobset’s error type through the equivalence between `StartError E` and `Option E`, preserving the observed state. Converting the entire reply with `Except.toOption` would identify call failure and an incompatible binding.

`ByteArray`, `Lean.Json` and the gRPC binding supply reusable implementation machinery. Framing bounds and the permitted wire representation are separate choices. The adapter’s unary-body check distinguishes response bodies that report the same successful gRPC status. The pinned varint reader accepts the overlong representation `[128, 0]` as zero, which Hydra's canonical reader rejects. A strict probe checked that the registry's inner hex decoder and `Hydra.Sql.decodeBlob` agree on `Option ByteArray` for every string. A second probe kept the original error wrapper and established equality at `IO ByteArray`. Allocation behavior can differ.

Batteries and Lean utilities can replace local representation proofs where observations agree. For example, Lean's `Nat.digitChar` agrees with the lowercase nibble encoder on values below sixteen. `Char.isHexDigit` accepts uppercase input that the canonical decoder rejects. Keep the accepted encoding domain explicit when replacing an implementation helper.

# Lean modernization and follow-up roadmap
%%%
tag := "lean-modernization"
%%%

The codebase targets the pinned Lean toolchain (`lean-toolchain`), `lean-beam` (`packaging/lean/beam.nix`), and Nixpkgs default `postgresql` across 16 modernization workstreams (`M-01`–`M-16`) plus Follow-Up Waves 4–6 (retiring `HydraFoundationProof/EST.lean` onto `Std.WP`/`vcgen`, adding `HydraFoundationProof.Mutex`, flattening pilot flows to `ExceptT`/`ReaderT`, and migrating to `UpperScottContinuous`), while keeping alternate kernel checkers (`lake check`, `lake comparator`, `lean4lean`, `nanoda`) out of scope by project policy. `docs/manual/library-reuse-evidence.md` tracks the detailed workstream matrix.

## Module boundaries, WP automation and runtime hygiene

* *Module rollout and opaque `Std.Http` wrapping (`M-01`–`M-03b`).* `.lake/packages/lean-grpc` uses `module` via `packaging/patches/lean-grpc-module-system.patch`, and `VersoBlueprint` uses `packaging/patches/verso-blueprint-v437-html.patch` (`Lean.Data.Html`) alongside a centralized `verso.blueprint.project` configuration across `docs/manual/package.nix`, `lakefile.toml`, and `docs/manual/HydraDocs/`. Every library under `packages/` (`api`, `core`, `semantics`, `session`, `laws`, `implementations`, and `-laws`) and all `services/*` entry points use `module` headers with zero `open private` directives across `packages/` and `services/`. For opaque `Std.Http` internals, `HydraWebGatewayLaws.Http.StdHttpBridge` exports non-exposed wrappers (including computable `StdHttpBridge.bodyData`), keeping `Serial.emit`, `Serial.check`, and `Pipeline.buffered` (`HydraWebGatewayLaws.Http.Pipeline`) computable without exposing private `Std.Http` constants across module interfaces.
* *Weakest-precondition proofs and import minimization (`M-04`, `M-05`).* `HydraFoundationProof.WP` builds on `Std.WP`, `vcgen`, and `WorldToken`/`World`, piloted in `HydraQueueLaws.JointRealizationConsumer` and `HydraQueuePostgresLaws.NamedRealizationConsumer`. `checkArchitecture` in `packaging/LeanImports.lean` prohibits `import all Init.*` and `import all Std.*` in `isRuntime = true` packages. `lake shake` minimized `public import` and `public section` surfaces in `packages/control/queue/core`, `packages/control/admission/core`, `packages/storage/notifications/core`, and `packages/control/delivery/core`.
* *Computable runtime boundary and proof extraction (`M-06`, `M-07`).* `Hydra.EvaluationCost.observeSampledPeak` (`HydraMetering.EvaluationCost`) and the full `HydraIngestion` package (`ReportStream`, `ReportDelivery`, `EvaluationJournal` — `0` `noncomputable` definitions) are computable via `[DecidableEq]` on discrete evaluation identifiers, answers, and diagnostics, with `Set`/`Prop` specification projections (`HydraStoreApi.Evaluation`, `HydraAuthority.WorkerRecovery`) documented as spec-only. `Hex.encode_injective` moved from the removed `HydraSemantics.Injective` into `HydraFoundationProof.Hex` (proved with `fun_induction`), and `EvaluationCost` theorems together with `Mathlib.Algebra.Group.Support` moved out of `HydraMetering.EvaluationCost` into `HydraMeteringLaws.EvaluationCost`.
* *Discrete equality and proof automation (`M-08`, `M-09`).* Eleven discrete-value runtime modules upgraded from `deriving BEq` to `deriving DecidableEq, ReflBEq, LawfulBEq` (excluding `Lean.Json`-bearing types), aligning 7 downstream `-laws` and Postgres proofs. `HydraTransportLaws.Grpc.Gzip.joinLength` uses a pure `BitVec` proof (`umod256_getLsbD` / `BitVec.eq_of_getLsbD_eq`) with zero extra axioms beyond `[propext, Classical.choice, Quot.sound]` (replacing the earlier `bv_decide` native reflection boundary). `HydraSessions.AuthorityCall` adds `@[expose, simp, grind =]` on `Connection.phase` and proves infinite-trace soundness via `coinductive_fixpoint` (`FollowsSession`, `infinite_trace_projection`, `FollowsSession.prefix_mTr`). `HydraNixApi.DerivationJson` makes `readInputDerivation` total via structural mutual recursion.
* *Linear-time distinctness, safe indexing, slices and validation (`M-10`, `M-11`).* `HydraFoundation.Distinct` provides `O(n)` `Std.HashSet`-backed helpers (`Array.allDistinct`, `Array.allDistinctBy`, `Array.distinct`, `Array.distinctBy`, `List.allDistinct`, `List.allDistinctBy`, `List.distinct`) proved equivalent to `Nodup` in `HydraFoundationProof.Distinct`, replacing 21 runtime `.eraseDups` sites alongside safe `[i]?`/`getD`/`setIfInBounds` replacements at 11 runtime indexing sites. `HydraTransport.Grpc` uses zero-copy `String.Slice.eqIgnoreAsciiCase`, and `HydraFoundation.Config` supplies error-accumulating applicative `Validate`, JSON object combinators, and `ConfigT`/`ConfigM` (piloted in `EvaluationEnrollment`, `Capacity/Placements`, and `Remote`).
* *JSON-free IO foundation slice (`packages/foundation/core-io`, `G90`).* `hydra-lib-foundation-io` (`HydraFoundationIo.{Async,Concurrency,Fs,Process,Time}`) isolates reusable IO primitives (`lazyOnce`, `Singleflight`, `BoundedCache`, `supervise`, bounded-concurrency traversal, advisory file locks / atomic rename / hard-link publication, deadline-bounded subprocesses, and monotonic deadline loops) into a separate JSON-free library DSO so lower-level runtime packages do not pull in `Lean.Json` or JSON-bearing foundation modules.

## Completed Waves 3–6 changes and follow-up queues

Phase 2 Waves 1–3 landed `HydraSemantics` shared algebras, `BlobChunk`/`PullSession`, `HydraSessions` EPP templates, `UnaryEndpoint`/`Framed`/`PairedUnary*`, `Cslib.FinFun`/`ClosureOperator`, `OrderWire`/`CheckedOrder`, `HydraWeb.Jobsets.Remote`, polymorphic `[Monad m]` + `Cslib.FreeM`/`IsMonadHom` (`Reader`, `Notifications`, `HydraQueue`), persistent SQL FFI drivers, and `HydraFoundationProof.{WP,Mutex}` (`EST.lean` retired; zero `import all Init.System.*` or `Std.Sync.Mutex` outside `packages/foundation/proof/`). Phase 3 Waves 4–5 completed `HydraWebGatewayLaws.Http.AsyncBridge` (isolating `import all Std.Async.Basic` across gateway and system laws), rolled `HydraFoundation.Config` out to `HydraPlanningFiles.PhaseTelemetry`, `HydraElasticityScheduler{,Postgres}`, `HydraDirectoryScheduler`, `HydraDeliveryNix.Store.NamedReceipt.Receiver`, and `HydraWorkerMain`, migrated `ReservationGrant`, `CompletionRecovery`, `Reconciliation`, `JobsetGateway`, `WorkerControl/Exchange.realizes_log`, `DeliveryRpc`, `RegistryRpc`, and `EvaluationRpc/Start`, added `PQsendQuery` multi-`SELECT` drain in `postgres_ffi.c` + `Hydra.Sql.decodeUInt64` deduplication, flattened remaining `ExceptT`/`OptionT` flows, adopted single-pass `Order.validate` in `NamedDelivery`, and completed the workspace-wide `Hydra.WP.*` overflow sweep. As a verified negative boundary, `HydraCompletionApi/ResourceReservation` and `HydraPlacementApi/Snapshot` intentionally keep discrete sorted arrays rather than `Cslib.FinFun`/`Std.HashMap` because `isRuntime = true` packages prohibit `Cslib`, omitted keys (`NULL` / `limit + 1`) differ from `0`, and `HydraPlacementLaws` relies on `[DecidableEq]`.

:::table +header
* * Queue
  * Phase 3 final status (`packages/` and `services/`)
* * Queue A (`HydraFoundationProof.{WP,Mutex}`)
  * *Completed.* Retired `EST.lean`, isolated `import all Init.System.*` and `Std.Sync.Mutex` inside `packages/foundation/proof/`, and swept compute and non-compute `-laws` modules onto `Hydra.WP.*` (preserving intentional `Except`/`Status` helpers)
* * Queue B (boundary placement & `Mathlib` isolation)
  * *Completed.* Moved `apply_validated` to `HydraEvaluationLaws`, split `Subscribers`/`SubscriberController` into `HydraAdmissionSQLite`, replaced `LaunchScope.resolve_expected` with `Hydra.Agent.LaunchScope.resolve_exact` (`HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging`) over `resolveExact`, and kept zero `Mathlib`/`Cslib` imports in runtime `implementations/` and `services/`
* * Queue C (`ExceptT`/`OptionT`/`ReaderT`, `[Monad m]`, `FreeM`)
  * *Completed (within intentional atomic/`unfold` boundaries).* Lifted `ReportRanges.Reader`, `HydraNotifications`, and `HydraQueue` onto `[Monad m]` + `Cslib.FreeM`/`IsMonadHom` and flattened remaining `IO (Except/Option ...)` flows across control, compute, storage, and web packages
* * Queue D (JSON decoders & CLI)
  * *Completed across runtime decoders.* Migrated remaining runtime `getObjVal*` decoders onto `HydraFoundation.Config` and `HydraWorkerMain` onto `rejectUnknownFields` (keeping `Baseline.generate`, `RecordingFile`, and `BuildIngress` `getObjValAs?` where `HydraSystemLaws` signatures expose them; all non-specialized service binaries use `HydraFoundation.Cli`)
* * Queue E (shared algebras, protocols & SQL FFI)
  * *Landed (persistent SQL C-FFI pools live).* Delivered shared algebras, EPP templates, `UnaryEndpoint`, `AsyncBridge`, `Order.validate` in `NamedDelivery/{Issue,Direct}`, `PQsendQuery` multi-`SELECT` + `decodeUInt64` deduplication, `Hydra.WP` sweeps, and live production cutover to statically linked persistent in-process `HydraSqlPostgresFfi` (`libpq`, 1 writer + 3 round-robin readers opened outside the global cache mutex) and `HydraSqlSQLiteFfi` (`libsqlite3`, `Keccak-f[1600]` `sha3`, `clear_temp_objects`, inode tracking) pools with `0600` inline-password `pg_service.conf` permission enforcement
:::

# Verify a candidate

Start in the pinned Lean environment. Search a focused library module and typecheck the declarations before comparing them with a Hydra contract. A similarly named theorem can preserve a different observation.

```
lake exe loogle --module Mathlib.Logic.Relation 'Relation.ReflTransGen, "trans_induction_on"'
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Mathlib.Logic.Relation
#check Relation.ReflTransGen.trans_induction_on
LEAN
```

Use the targets reported by `lean --run packaging/LeanImports.lean --targets` to account for both libraries and services. Check the manual’s attached declarations in the Blueprint manifest against the Lean environment, then follow their types, constructors and laws. The declaration census establishes scope. Reading the interfaces and checking witnesses establishes what each candidate preserves.

Use Lean Beam to inspect the Hydra module at the call site. When checking a replacement, keep the original public statement, verify the new proof under the pinned dependencies and test which premise rules out the relevant counterexample. The package import checks cover implementation isolation separately.

The source survey spans authority, completion, registry, discovery and ingestion, jobset commands, admission, placement, queue, worker, metering, elasticity, planning, directory, store, notifications, and the shared session and adapter layers. Application entry points, SQL, Nix, files, Linux supervision and gRPC contribute deployment observations. Check their refinements in {ref "verification"}[the runnable fixtures] and track provider assumptions in the {ref "completion-plan"}[completion plan].
