import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Library reuse survey" =>
%%%
tag := "library-reuse-survey"
%%%

This survey compares Hydra’s {ref "semantics"}[observations], {ref "interfaces"}[interfaces] and {ref "protocols"}[exchanges] with declarations in the pinned Lean workspace. It covers the responsibility families identified by Lake and the claims attached to their Lean modules. We used Loogle to locate declarations, read their definitions and proofs, and checked proposed equivalences and counterexamples in Lean. Lean Beam checked local source and proof probes. The installed proof replacements are identified separately from equivalents checked during the survey. Adapter behavior still needs its own conformance evidence.

# Results of the dependency and declaration review

The source inventory at `a9c80975` enumerated 829 Lean modules across 108 libraries in `packages/` and 13 services. The comparisons below group findings by the contract each law supports. The conformance fixtures have their own {ref "verification"}[test record].

* *Policy composition.* The {bpref "contextual-contract-adjunction"}[backend contract is a right adjoint] for a fixed client, starting state and observation map. `GaloisConnection.u_iInf` gives intersection of public rules directly. Independent projections can lose the common witness for {bpref "separate-charge-checks"}[joint observations].
* *Demand and usage.* `ReaderT.bind` supplies the fixed fact context for dependent {bpref "compose-finite-evidence"}[demands]. Applicative composition applies to fixed requests. `List.foldl_hom` lifts a fixed interpretation over ordered updates. Provider charges still need {bpref "usage-provider-conservation"}[measured inputs and complete history].
* *Report replay.* Bounded replay agrees with `Iter.take`, then `filterMap`, then a fold when the iterator enumerates the same raw journal. Applying the bound after filtering can inspect later records. `List.range'_append` describes ordinal progress over concatenated accepted segments, including resumed polling. Both comparisons fix the observed journal.
* *Authority histories.* For a valid grant schedule, the CSLib history projection preserves each operation, optional reply and reply-before-invocation order when calls with the same session label are strictly separated. An unanswered call can overlap a retry. Modeling a commit with a lost reply needs the {bpref "recover-committed-completion"}[retained decision].
* *Planning.* `Finset.exists_max_image` gives an attainable maximum cardinality for a snapshot with a valid plan. Hall matching alone can pick distinct workers that share an exhausted quota. A solver’s status alone cannot certify the chosen plan.
* *Indexed exchanges.* `LTS.IsSimulationMap.sim_trace` lifts an explicit step projection. `LTS.OmegaExecution.flatten_mTr` joins consecutive nonempty runs with matching endpoint states. The {bpref "finite-prefixes-without-stream"}[finite-cut counterexample] uses different witnesses for different cuts. Typed phases still require evidence for exact runtime argument and reply pairing.
* *Wire adapters.* `PEquiv` fits codecs so long as both round trips hold on their accepted domains. Canonical encoding can identify raw records with different array order. Use a validated canonical domain and keep the route and instance evidence at the adapter.

# Proof replacements and related checks

:::table +header
* * Declaration
  * What the proof preserves
* * `Cslib.LTS.IsSimulationMap.sim_trace` and `LTS.mapHom_mTr`
  * Authority-call projection. Explicitly map each concrete step, including erased work and state changes after a cut, then lift that map to finite traces.
* * `Relation.ReflTransGen.lift'`
  * Authority handoff refinement. Interpret each step as zero or more promotion steps, including withdrawal, and lift the interpretation over history.
* * `List.foldl_hom`
  * Usage history replay and delivery-journal recovery. One-step commutation gives commutation over a list of commands with the same initial interpretation.
* * `Std.TreeMap.equiv_iff_toList_eq` and `Std.TreeMap.Equiv.getElem?_eq`
  * Equality of metadata lookup from equality of ordered map entries. This uses the actual `TreeMap` comparison and preserves lookup, including missing keys.
* * `List.traverse` and `List.max?`
  * Peak over all requested observations. An empty set of readings or a missing reading gives an absent result. A measured zero is present.
* * `List.takeWhile_append_of_pos` and `Array.any_eq_true'`
  * An exact registry page at the cut, and admission by a matching job output name. The page limit, cursor and named selection still appear in the statements.
* * `SetRel.image_subset_iff`
  * A single receiving observation contains the closure of every artifact in the assignment. A selected root can be present while a dependency is missing.
:::

# Authority, requests and registries

The {bpref "authority-history-safety"}[grant authority] already uses a relation over legal steps and finite sets of charges. `Finset.sum_union` and `Finset.sum_union_inter` account for overlap. Two different allocation identities can charge the same resource, so disjoint identities alone cannot justify adding both grants. Concurrent grant observations require a joint order and final observation. CSLib's `AbstractExecution.Linearizability` checks the return value at every event. A strict control showed that representing a lost reply as an absent value there can exclude a legal committed operation. A translation needs a separate account of completed operations whose responses remain unobserved.

{bpref "authority-handoff-history"}[Authority handoff] and completion replay already use `List.IsPrefix`, `List.foldl_append` and `Relation.ReflTransGen`. `List.getElem_scanl` can describe a checkpoint as one prefix fold. It does not encode the keyed answers produced along the way. A protected prefix, an allowed epoch and physical exclusion of the former writer remain distinct premises. Equal offsets from distinct histories can describe different retained decisions.

Request admission uses orders on observations and predicates for authorized evidence. Input time and witnessed execution start have independent meanings. A definitive failure and an unconfirmed observation allow different proposals. Restricting a policy's set of admissible decisions supplies no eventual answer. For shared demand, `SetRel.image`, `SetRel.preimage` and `sdiff_inf_right_comm` express the reasons that remain after withdrawal. Removing one reason can leave the same work owed.

{ref "interfaces"}[Registry] namespaces use `Sigma`, `Fin`, `Function.Embedding.sigmaMap` and disjoint ranges. Scoped provenance, provider encoding bounds and one authoritative allocator are separate checks. A realization origin fixes the attempt, segmented name and selection. Compare ordinal and evidence inside this binding so a conflicting registration cannot gain a new key. In cursor proofs, `List.mem_of_getLast?` replaces list decomposition used solely for membership. Refinement across pages still needs exposure and progress premises with live insertions.

# Evaluation, reports and shards

Evaluation interprets a report against an attributed invocation and effective input. Exact positive membership can be visible while discovery remains open. A report offset is an index into one retained history. Source and offset equality cannot substitute for a protected page observation. SQL and network adapters still have to connect their actual reads to that history.

The range proof relates `Hydra.Evaluator.ReportRanges.Trace` to `Cslib.LTS.MTr` with an edge exactly when the fragment reducer accepts it. The stored fragment order is reversed in this correspondence. `MTr.split` isolates each transition so `Session.checked` can recover the requested authority, attempt and ordinal. The transition invariant `mtrInv_of_trInv` preserves the first accepted header, including whether that read saw a seal. The reader proof and the journal correspondence share this header fact. For the deterministic ingestion reducer, CSLib `FLTS.mtr` and `FLTS.toLTS_mtr` give the same final state as `ReportDelivery.State.run`. The account of emitted actions remains separate. Treating a rejected fragment as an idle transition would admit more traces.

The exact domain of a complete report inbox at count `n` is `Finset.range n`. This was checked against the actual map-based `Reports.Complete`. Count equality can accept keys outside that range. An open inbox can receive position 1 before position 0. Mathlib's `Stream'.Seq.le_stable` rules out direct representation by a dense sequence of reports. Batteries `Std.Stream.take` and `Std.List.stream_take_eq_take_drop` fit bounded replay of an already ordered local stream. A remote read still reports an authority, a position, a terminal marker and possibly unavailability.

Shard assembly already uses `Set.graphOn`, `SetRel.image_union` and `Set.InjOn Prod.fst`. `Set.iUnionLift` is a candidate for gluing the function view once overlaps agree. Independent local admissibility can still choose incompatible whole-run interpretations, even on disjoint domains. `Nat.divModEquiv` gives the checked injectivity of replacement attempt numbering for fixed shard geometry. Keep invocation, epoch, reserved range and the storage bound as separate conditions.

# Placement, workers and progress

The {ref "placement-source-map"}[placement model] separates eligible work, feasible selected allocations and authoritative grants. The survey checked equivalence between `Placement.Feasible` and CSLib `LTS.MTr` over the admissible reservation updates. Its append law can use `MTr.append_iff`. Keep exact-offer and distinct-work checks. The model counts an achievable plan under the snapshot; history-changing actions still require admission.

Delivery of maximum-count advice requires `Snapshot.Valid` and Mathlib `IsGreatest` over the attainable counts. `IsGreatest.unique` gives one greatest count. Two plans can attain that count, and changing the snapshot identifier can invalidate delivery without changing the optimal count. HiGHS checks a proposed plan with the shared validator. A solver stopping reason alone supplies no optimality proof.

For a positive-duration observation with a known CPU delta, the integer rate agrees with Mathlib ceiling division. `gc_mul_ceilDiv` and `ceilDiv_le_iff_le_mul` give the same relation to the requested rate. Preserve the positive-duration and availability checks. The generic division operation yields zero at zero duration while telemetry yields no observation. Summing locality costs through `Finset.sum_biUnion` requires pairwise disjoint groups. Overlapping closures can charge the same input twice.

Worker protocols already relate local transitions to `Cslib.LTS.MTr`. Exact command and reply labels can be compared with the stored occurrence. They cannot force a physical process to have launched. For fenced outstanding work, `antitone_nat_of_succ_le` lifts the no-new-work step into an inventory invariant across cuts. Quiescence still depends on route coverage and trusted physical observations. Suspension proofs retain service windows separately from measured pauses.

Progress claims require joint opportunities. Two `Filter.Frequently` conditions can alternate forever without intersecting. `Filter.Frequently.and_eventually` applies when one side becomes stable. {bpref "bounded-prepared-grant-progress"}[A prepared grant's delay bound] needs contact and readiness on the same visits. End-to-end {bpref "scheduler-progress"}[scheduler progress] also requires resumed service and compatible capacity.

# Stores, delivery and notifications

Store evidence concerns a coherent observation of roots and their references. `Relation.ReflTransGen` already describes reachability. CSLib `Relation.preserves_reflTransGen_iff` lifts a predicate preserved by each edge to every reachable object. At a fixed reference relation, a Mathlib `GaloisConnection` between reference closure and usable roots gives preservation of unions of roots by closure and preservation of intersections of available sets by usable roots. Changing references, garbage collection and a simultaneous observation at another store each require additional evidence.

An ordered map gives a convenient exact comparison of immutable metadata. Batteries `AssocList` allows repeated keys and is a different model without a uniqueness proof. Independently accepted roots may never coexist in one receiving observation. Keep one interpretation for generated outputs, closure evidence and any promised retention interval. A recheck of stored identity is a read of current evidence. A saved receipt can survive deletion of the root it once certified.

A notification journal and its explicit pending queue are equivalent for occurrence and acknowledgement *membership*. The inverse unions pending and acknowledged sets. `Set.sdiff_union_of_subset`, `Set.union_sdiff_cancel_right` and set disjointness justify recovery. `List.foldl_hom` transports batches along this equivalence. Exact retries additionally test the destination, payload and first receipt. States with the same pending and acknowledged sets can return different replay answers.

For unordered comparison with multiplicities, `Multiset.coe_eq_coe` transports list permutation. Hints can change the order of processing. A keyed batch commutes when updates are independent or carry the same evidence, and first receipt selection can depend on order otherwise. Publisher identity and subscriber generation remain in the keys. An inbox admission under the protected-history assumptions does not establish the consumer's later effect. Lost acknowledgement can leave the same pending row whether the effect ran or not.

# Protocols and reusable effect machinery

CSLib provides choreography syntax, participant sets, synchronous endpoint semantics and multistep traces. Hydra reuses these in evaluator, placement, worker, registration, retention and release exchanges. Hydra’s indexed message types preserve phase, request and binding checks. Equal participant sets can include an invalid self-send, so participant membership cannot certify projection. A receiver-side program can forget which different payload an earlier sender chose. A total lens cannot recover arbitrary endpoints from that view.

The installed authority-call proof uses `LTS.IsSimulationMap` to map only visible actions to the caller. A hidden step maps to reflexivity at the caller phase. The generic morphism theorem lifts that one-step proof to finite executions. A reachable uncertain phase can still take arbitrarily many hidden steps. Finite trace safety and eventual reply are separate results.

Two-step request/reply semantics can use `SetRel.comp` with both exact labels fixed. `Quiver.Path` supplies indexed path composition. CSLib `LTS.MTr` also carries the ordered labels. `FreeMonoid.lift` describes prefixing a finite literal dialogue as composition of endomorphisms, retaining order and duplication. A generic `FreeM` interpreter indexes the return value and does not supply Hydra's source and destination phases.

Lean's `List.foldl_hom` now lifts the one-batch usage reconstruction law to a list of batches. Start from a rebuilt history and keep timestamps and charges fixed. `List.foldl_hom` also applies to the checked pending-queue representation of notification recovery. `List.foldl_map_hom` and `List.Perm.foldl_op_eq` apply to the join of time cutoff and known keys with a supplied seed. No least cutoff is assumed. `List.traverse` expresses an all-readings-required constraint. Collecting only successful readings changes that observation. `EIO.toBaseIO` can expose returned error and resulting world together. An ordinary pure `Except` traversal has no IO transition to preserve.

# API and representation boundaries

Jobset selection comparison uses permutations rather than set equality wherever duplicate proposals must remain observable. `Multiset.coe_eq_coe` is the checked unordered view. Converting both sides to finite sets forgets multiplicity. `List.Forall₂` and indexed lookup support composing a displayed row with its source and inventory entry. Use the original ordinal, scope and invocation to make that comparison.

Executor directories, fixed routes and provider openings carry address, instance, revision and authority separately. The directory's conditional update compares the revision in the selected history. Mathlib `Function.update` expresses the local keyed update. A transport can support a valid endpoint while the endpoint has the wrong retained history. The registration, worker and admission adapters need their own observation witnesses.

`ByteArray`, `Lean.Json` and the gRPC binding supply reusable implementation machinery. Framing bounds and the permitted wire representation are separate choices. The pinned varint reader accepts the overlong representation `[128, 0]` as zero, which Hydra's canonical reader rejects. A strict probe checked that the registry's inner hex decoder and `Hydra.Sql.decodeBlob` agree on `Option ByteArray` for every string. A second probe kept the original error wrapper and established equality at `IO ByteArray`. Allocation behavior can differ.

Batteries and Lean utilities can replace local representation proofs where observations agree. For example, Lean's `Nat.digitChar` agrees with the lowercase nibble encoder on values below sixteen. `Char.isHexDigit` accepts uppercase input that the canonical decoder rejects. Keep the accepted encoding domain explicit when replacing an implementation helper.

# Verify a candidate

Start in the pinned Lean environment. Search a focused library module and typecheck the declarations before comparing them with a Hydra contract. A similarly named theorem can preserve a different observation.

```
lake exe loogle --module Mathlib.Logic.Relation 'Relation.ReflTransGen, "lift"'
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Mathlib.Logic.Relation
#check Relation.ReflTransGen.lift'
LEAN
```

Use Lean Beam to inspect the Hydra module at the call site. When checking a replacement, keep the original public statement, verify the new proof under the pinned dependencies and test which premise rules out the relevant counterexample. The package import checks cover implementation isolation separately.

The source survey spans authority, completion, registry, discovery and ingestion, jobset commands, admission, placement, queue, worker, metering, elasticity, planning, directory, store, notifications, and the shared session and adapter layers. Application entry points, SQL, Nix, files, Linux supervision and gRPC contribute deployment observations. Check their refinements in {ref "verification"}[the runnable fixtures] and track provider assumptions in the {ref "completion-plan"}[completion plan].
