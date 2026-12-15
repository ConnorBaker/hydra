import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Library reuse survey" =>
%%%
tag := "library-reuse-survey"
%%%

This survey compares Hydra’s {ref "semantics"}[observations], {ref "interfaces"}[interfaces] and {ref "protocols"}[exchanges] with declarations in the pinned Lean workspace. It covers the responsibility families identified by Lake and the claims attached to their Lean modules. We used Loogle to locate declarations, read their definitions and proofs, and checked proposed equivalences and counterexamples in Lean. Lean Beam checked local source and proof probes. Each checked equivalence fixes the observations it preserves. Adapter behavior has its own conformance evidence.

# Scope and findings

At `9a08c8d9`, the native import inventory identified 821 source modules in 108 package libraries and 13 service roots. The comparisons below cover the public observations, interface types, exchange models and supporting laws. Module enumeration establishes the review scope. The individual proofs and counterexamples establish the matches.

## Reuse in the checked source

* *Backend substitution.* The {bpref "contextual-contract-adjunction"}[backend contract is a right adjoint] for a fixed client, starting state and observation map. `GaloisConnection.u_iInf` gives the intersection of public rules. {bpref "separate-charge-checks"}[Joint observations] still require one common history.
* *Authority and protocol traces.* `Relation.ReflTransGen.trans_induction_on` proves the authority handoff interpretation from identity, one-step interpretation and composition. CSLib `LTS.IsSimulationMap.sim_trace` lifts the authority-call projection. `LTS.mtrInv_of_trInv` preserves the original request and the witness of an answered reservation. The discovery projection shares its endpoint transition lemmas with other literal dialogues.
* *Evidence and usage.* `ReaderT.bind` over `Set` composes dependent {bpref "compose-finite-evidence"}[demands] under one fact context. `List.foldl_hom` lifts the usage reconstruction and notification journal recovery laws to ordered histories. Provider charges still require {bpref "usage-provider-conservation"}[complete measurements and history].
* *Inventory and placement.* `List.takeWhile_append_of_pos` gives a registry page at the cut, `Array.any_eq_true'` checks admission by a matching output name, and `Nat.findGreatest_spec` supplies an attainable placement count. An {bpref "release-manifest-scan"}[exact release inventory] also uses `List.subperm_of_subset` and `List.Subperm.perm_of_length_le` to obtain a permutation from equal lengths, distinct observed names and containment in the selected list.
* *Retention and metadata.* `SetRel.image_subset_iff` accounts for the union of selected roots at each receiving observation. `Std.TreeMap.equiv_iff_toList_eq` and `Std.TreeMap.Equiv.getElem?_eq` connect equality of ordered metadata entries to exact lookup, including when a key is missing.

## Checked alternatives

* *Contextual observations.* The contextual view and backend contract are the `SetRel.image` and `SetRel.core` of the same relation between interface and public histories. `SetRel.image_subset_iff` gives the existing adjunction. A backend history may license several public outcomes. Relational `preimage` would accept a history when just one outcome is allowed.
* *Measurement.* `List.traverse` followed by `List.max?` agrees with the all-readings-required peak. An empty sequence or a missing reading gives absence. A measured zero is present.
* *Placement and report replay.* `Finset.exists_max_image` gives a maximum within a nonempty finite family of valid plans. The family needs to cover the attainable counts to certify a global maximum. Hall matching can select distinct workers that share an exhausted quota. `Iter.take` followed by `filterMap` and a fold agrees with bounded replay on the same ordered journal. Applying the bound after filtering can inspect later records.
* *Wire adapters.* `PEquiv` describes a codec on domains where both round trips hold. Canonical encoding can identify different raw arrays. Route identity, authority and the accepted representation remain conditions on the adapter.

# Authority, requests and registries

The {bpref "authority-history-safety"}[grant authority] already uses a relation over legal steps and finite sets of charges. `Finset.sum_union` and `Finset.sum_union_inter` account for overlap. Two different allocation identities can charge the same resource, so disjoint identities alone cannot justify adding both grants. Concurrent grant observations require a joint order and final observation. CSLib's `AbstractExecution.Linearizability` checks the return value at every event. A strict control showed that representing a lost reply as an absent value there can exclude a legal committed operation. A translation needs a separate account of completed operations whose responses remain unobserved.

{bpref "authority-handoff-history"}[Authority handoff] and completion replay already use `List.IsPrefix`, `List.foldl_append` and `Relation.ReflTransGen`. `List.getElem_scanl` can describe a checkpoint as one prefix fold. It does not encode the keyed answers produced along the way. A protected prefix, an allowed epoch and physical exclusion of the former writer remain distinct premises. Equal offsets from distinct histories can describe different retained decisions.

Request admission uses orders on observations and predicates for authorized evidence. Input time and witnessed execution start have independent meanings. A definitive failure and an unconfirmed observation allow different proposals. Restricting a policy's set of admissible decisions supplies no eventual answer. For shared demand, `SetRel.image`, `SetRel.preimage` and `sdiff_inf_right_comm` express the reasons that remain after withdrawal. Removing one reason can leave the same work owed.

{ref "interfaces"}[Registry] namespaces use `Sigma`, `Fin`, `Function.Embedding.sigmaMap` and disjoint ranges. Scoped provenance and provider encoding bounds have separate checks. Allocators can issue independently within disjoint namespaces. Cursor order requires the relevant issuance and exposure premises. A realization origin fixes the attempt, segmented name and selection. Compare ordinal and evidence inside this binding so a conflicting registration cannot gain a new key. In cursor proofs, `List.mem_of_getLast?` replaces list decomposition used solely for membership. Refinement across pages still needs exposure and progress premises with live insertions.

# Evaluation, reports and shards

Evaluation interprets a report against an attributed invocation and effective input. Exact positive membership can be visible while discovery remains open. A report offset is an index into one retained history. Source and offset equality cannot substitute for a protected page observation. SQL and network adapters still have to connect their actual reads to that history.

The range proof relates `Hydra.Evaluator.ReportRanges.Trace` to `Cslib.LTS.MTr` with an edge exactly when the fragment reducer accepts it. The stored fragment order is reversed in this correspondence. `MTr.split` isolates each transition so `Session.checked` can recover the requested authority, attempt and ordinal. The transition invariant `mtrInv_of_trInv` preserves the first accepted header, including whether that read saw a seal. The reader proof and the journal correspondence share this header fact. For the deterministic ingestion reducer, CSLib `FLTS.mtr` and `FLTS.toLTS_mtr` give the same final state as `ReportDelivery.State.run`. The account of emitted actions remains separate. Treating a rejected fragment as an idle transition would admit more traces.

The exact domain of a complete report inbox at count `n` is `Finset.range n`. This was checked against the actual map-based `Reports.Complete`. Count equality can accept keys outside that range. An open inbox can receive position 1 before position 0. Mathlib's `Stream'.Seq.le_stable` rules out direct representation by a dense sequence of reports. `Std.Stream.take` and `Std.List.stream_take_eq_take_drop` fit bounded replay of an already ordered local stream. A remote read still reports an authority, a position, a terminal marker and possibly unavailability.

The shard opening guard uses `Option.all_eq_true` and `Option.any_eq_true` to preserve the retained opening report and find the matching row. In the checked counterexample, an empty page at a nonzero offset separates two incompatible opening reports and both adjacent comparisons pass. Replaying the original opening evidence detects the conflict.

Shard assembly already uses `Set.graphOn`, `SetRel.image_union` and `Set.InjOn Prod.fst`. `Set.iUnionLift` is a candidate for gluing the function view once overlaps agree. Independent local admissibility can still choose incompatible whole-run interpretations, even on disjoint domains. `Nat.divModEquiv` gives the checked injectivity of replacement attempt numbering for fixed shard geometry. Keep invocation, epoch, reserved range and the storage bound as separate conditions.

# Placement, workers and progress

The {ref "placement-source-map"}[placement model] separates eligible work, feasible selected allocations and authoritative grants. The survey checked equivalence between `Placement.Feasible` and CSLib `LTS.MTr` over the admissible reservation updates. Its append law can use `MTr.append_iff`. Keep exact-offer and distinct-work checks. The model counts an achievable plan under the snapshot; history-changing actions still require admission.

Delivery of maximum-count advice requires `Snapshot.Valid` and an attained maximum cardinality. The checked `IsGreatest` characterization uses `IsGreatest.unique` to identify the count. Two plans can attain that count, and changing the snapshot identifier can invalidate delivery without changing the optimal count. HiGHS checks a proposed plan with the shared validator. A solver stopping reason alone supplies no optimality proof.

Two accepted pressure samples can overlap. For a fixed rule, feeding each returned watermark into the next evaluation bounds the number of emitted signals by the watermark increase in microseconds. If each signalling sample starts at or after its incoming watermark, the signal count times the minimum sample duration also bounds that increase from below.

For a positive-duration observation with a known CPU delta, the integer rate agrees with Mathlib ceiling division. `gc_mul_ceilDiv` and `ceilDiv_le_iff_le_mul` give the same relation to the requested rate. Preserve the positive-duration and availability checks. The generic division operation yields zero at zero duration while telemetry yields no observation. Summing locality costs through `Finset.sum_biUnion` requires pairwise disjoint groups. Overlapping closures can charge the same input twice.

Worker protocols already relate local transitions to `Cslib.LTS.MTr`. Exact command and reply labels can be compared with the stored occurrence. They cannot force a physical process to have launched. For fenced outstanding work, `antitone_nat_of_succ_le` gives a checked alternative for lifting the no-new-work step into an inventory invariant across cuts. Quiescence still depends on route coverage and trusted physical observations. Suspension proofs retain service windows separately from measured pauses.

Progress claims require joint opportunities. Two `Filter.Frequently` conditions can alternate forever without intersecting. `Filter.Frequently.and_eventually` applies when one side is eventually true. {bpref "bounded-prepared-grant-progress"}[A prepared grant's delay bound] needs contact and readiness on the same visits. End-to-end {bpref "scheduler-progress"}[scheduler progress] also requires resumed service and compatible capacity.

# Stores, delivery and notifications

Store evidence concerns a coherent observation of roots and their references. `Relation.ReflTransGen` already describes reachability. CSLib `Relation.preserves_reflTransGen_iff` lifts a predicate preserved by each edge to every reachable object. At a fixed reference relation, a Mathlib `GaloisConnection` between reference closure and usable roots gives preservation of unions of roots by closure and preservation of intersections of available sets by usable roots. The current `sameObservation` relation preserves exact address resolution and direct edge sets. It implies equal closure check outcomes for each requested root list. Two tables can both pass the same closure check when one omits a direct edge. Repeating an edge can preserve `sameObservation` while changing exact metadata. Changing references, garbage collection and a simultaneous observation at another store each require additional evidence.

An ordered map gives a convenient exact comparison of immutable metadata. Batteries `AssocList` allows repeated keys and is a different model without a uniqueness proof. Independently accepted roots may never coexist in one receiving observation. Keep one interpretation for generated outputs, closure evidence and any promised retention interval. A recheck of stored identity is a read of current evidence. A saved receipt can survive deletion of the root it once certified.

A notification journal and its explicit pending queue are equivalent for occurrence and acknowledgement *membership*. The inverse unions pending and acknowledged sets. `Set.sdiff_union_of_subset`, `Set.union_sdiff_cancel_right` and set disjointness justify recovery. `List.foldl_hom` transports batches along this equivalence. Exact retries additionally test the destination, payload and first receipt. States with the same pending and acknowledged sets can return different replay answers.

For unordered comparison with multiplicities, `Multiset.coe_eq_coe` transports list permutation. Hints can change the order of processing. A keyed batch has the same final state under permutation if each command touches only its own key and commands at a shared key agree. First receipt selection can depend on order when commands conflict. Publisher identity and subscriber generation remain in the keys. An inbox admission under the protected-history assumptions does not establish the consumer's later effect. Lost acknowledgement can leave the same pending row whether the effect ran or not.

# Protocols and reusable effect machinery

CSLib provides choreography syntax, participant sets, synchronous endpoint semantics and multistep traces. Hydra reuses these in evaluator, placement, worker, registration, retention and release exchanges. Hydra’s indexed message types preserve phase, request and binding checks. Equal participant sets can include an invalid self-send, so participant membership cannot certify projection. A receiver-side program can forget which different payload an earlier sender chose. The receiver view alone cannot recover the original sender payload.

The installed authority-call proof uses `LTS.IsSimulationMap` to map only visible actions to the caller. A hidden step maps to reflexivity at the caller phase. The generic morphism theorem lifts that one-step proof to finite executions. A reachable uncertain phase can still take arbitrarily many hidden steps. CSLib `LTS.Bisimilarity` distinguishes the blocked branch in Hydra’s example even though its finite traces agree. `LTS.toFLTS_mem_mtr` recovers the set of possible worker states for a command sequence, such as a pending worker that can either stay pending or report quiescence. Finite trace safety and eventual reply are separate results.

Two-step request/reply semantics can use `SetRel.comp` with both exact labels fixed. `Quiver.Path` supplies indexed path composition. CSLib `LTS.MTr` also carries the ordered labels. `FreeMonoid.lift` describes prefixing a finite literal dialogue as composition of endomorphisms, retaining order and duplication. A generic `FreeM` interpreter indexes the return value and does not supply Hydra's source and destination phases.

The usage reconstruction proof starts from a rebuilt history and keeps timestamps and charges fixed. `List.foldl_map_hom` and `List.Perm.foldl_op_eq` apply to the join of time cutoff and known keys with a supplied seed. `WithOne` supplies an empty batch summary without a least timestamp. The timestamp of a nonempty batch remains part of the summary. `List.traverse` expresses an all-readings-required constraint. Collecting only successful readings changes that observation. `EIO.toBaseIO` can expose returned error and resulting world together. `ExceptT.run_bind` and the existing state-transition lemmas give a checked decomposition of worker outcomes. Success, typed command errors and outer IO errors each retain the corresponding observed world transitions.

# API and representation boundaries

For observations that preserve proposal multiplicity and permit reordering, `List.Perm` and `Multiset.coe_eq_coe` give an unordered view. Converting to finite sets forgets multiplicity. Keep order for displayed and ordinal-indexed observations. In evaluator enrollment, `List.Perm` preserves the result of selecting a grant from already obtained reads. Duplicate positive rows cause an error and can disappear under set conversion. `List.Forall₂` and indexed lookup support composing a displayed row with its source and inventory entry. Use the original ordinal, scope and invocation to make that comparison.

Executor directories, fixed routes and provider openings carry address, instance, revision and authority separately. The directory's conditional update compares the revision in the selected history. Mathlib `Function.update` expresses the local keyed update. A transport can support a valid endpoint while the endpoint has the wrong retained history. The registration, worker and admission adapters need their own observation witnesses.

`ByteArray`, `Lean.Json` and the gRPC binding supply reusable implementation machinery. Framing bounds and the permitted wire representation are separate choices. The adapter’s unary-body check distinguishes response bodies that report the same successful gRPC status. The pinned varint reader accepts the overlong representation `[128, 0]` as zero, which Hydra's canonical reader rejects. A strict probe checked that the registry's inner hex decoder and `Hydra.Sql.decodeBlob` agree on `Option ByteArray` for every string. A second probe kept the original error wrapper and established equality at `IO ByteArray`. Allocation behavior can differ.

Batteries and Lean utilities can replace local representation proofs where observations agree. For example, Lean's `Nat.digitChar` agrees with the lowercase nibble encoder on values below sixteen. `Char.isHexDigit` accepts uppercase input that the canonical decoder rejects. Keep the accepted encoding domain explicit when replacing an implementation helper.

# Verify a candidate

Start in the pinned Lean environment. Search a focused library module and typecheck the declarations before comparing them with a Hydra contract. A similarly named theorem can preserve a different observation.

```
lake exe loogle --module Mathlib.Logic.Relation 'Relation.ReflTransGen, "trans_induction_on"'
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Mathlib.Logic.Relation
#check Relation.ReflTransGen.trans_induction_on
LEAN
```

Use Lean Beam to inspect the Hydra module at the call site. When checking a replacement, keep the original public statement, verify the new proof under the pinned dependencies and test which premise rules out the relevant counterexample. The package import checks cover implementation isolation separately.

The source survey spans authority, completion, registry, discovery and ingestion, jobset commands, admission, placement, queue, worker, metering, elasticity, planning, directory, store, notifications, and the shared session and adapter layers. Application entry points, SQL, Nix, files, Linux supervision and gRPC contribute deployment observations. Check their refinements in {ref "verification"}[the runnable fixtures] and track provider assumptions in the {ref "completion-plan"}[completion plan].
