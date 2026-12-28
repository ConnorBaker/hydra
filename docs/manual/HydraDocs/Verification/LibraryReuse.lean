import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Library reuse survey" =>
%%%
tag := "library-reuse-survey"
%%%

This survey maps Hydra’s {ref "semantics"}[observations], {ref "interfaces"}[interfaces], and {ref "protocols"}[exchanges] to pinned Lean, Batteries, CSLib, and Mathlib machinery. Run `lean --run packaging/LeanImports.lean --targets` for current package targets; see `docs/manual/library-reuse-evidence.md` for the detailed matrix.

:::table +header
* * Area
  * Primary reused machinery
  * Key boundary to preserve
* * {ref "reuse-authority"}[Authority & registries]
  * `Setoid.ker`, `List.IsPrefix`, `Relation.ReflTransGen`, `Finset.sum_union_inter`, `Sigma`, `Function.Embedding.sigmaMap`
  * Lost replies vs. absent values; copied DB identity vs. exclusive history
* * {ref "reuse-evaluation"}[Evaluation & shards]
  * `lowerClosure`, `Cslib.LTS.MTr`, `FLTS.mtr`, `Finset.range`, `Set.graphOn`, `Nat.divModEquiv`
  * Empty nonprogressing polls; cross-chunk aggregate completeness
* * {ref "reuse-placement"}[Placement & progress]
  * `IsGreatest`, `Nat.findGreatest_spec`, `ceilDiv`, `LTS.OmegaExecution`, `Filter.Frequently.and_eventually`
  * Additive vs. shared-path group costs; fair joint service opportunities
* * {ref "reuse-store"}[Stores & notifications]
  * `ClosureOperator`, `GaloisConnection`, `Std.TreeMap`, `List.foldl_hom`, `Multiset`
  * Coherent single-view observation; receipt vs. downstream consumer effect
* * {ref "reuse-protocols"}[Protocols & effects]
  * `Cslib.Languages.Mech`, `LTS.IsSimulationMap`, `LTS.Bisimilarity`, `FreeM`, `IsMonadHom`
  * Finite trace eq vs. deadlock; handler evidence vs. local session typing
* * {ref "reuse-representations"}[API & representations]
  * `Function.IsPartialInv`, `List.Perm`, `WithTop Nat`, `Except.mapError`, `PEquiv`
  * Canonical varints/hex; framing bounds vs. transport status
:::

# Authority, requests and registries
%%%
tag := "reuse-authority"
%%%

Grant authority uses finite charge sets and legal steps; concurrent observations require a joint order. CSLib `AbstractExecution.Linearizability` rejects lost replies modeled as absent values unless unobserved commits are modeled separately. Authority handoff and registry cursors reuse `List.IsPrefix`, `Relation.ReflTransGen`, `List.takeWhile_append_of_pos`, and disjoint `Sigma` ranges.

# Evaluation, reports and shards
%%%
tag := "reuse-evaluation"
%%%

Range reassembly maps `ReportRanges.Trace` to `Cslib.LTS.MTr` with `mtrInv_of_trInv` preserving the opening header/seal. Complete report inboxes match `Finset.range n` exactly (`Std.HashMap.nodup_keys` + bounded keys). Shard assembly glues partial functions via `Set.graphOn` and decodes replacement attempts with `Nat.divModEquiv`.

# Placement, workers and progress
%%%
tag := "reuse-placement"
%%%

`Placement.Feasible` equals `Cslib.LTS.MTr` over reservation updates. Maximum-count advice uses `IsGreatest.unique`; HiGHS still validates every proposal. Integer CPU rates match Mathlib `ceilDiv` on positive durations (zero duration stays unknown). Scheduler `Follows` instantiates `LTS.OmegaExecution`, and {bpref "scheduler-progress"}[progress bounds] rely on `Filter.Frequently.and_eventually`.

# Stores, delivery and notifications
%%%
tag := "reuse-store"
%%%

Reference closure is a `ClosureOperator` with a `GaloisConnection` to usable roots. `sameObservation` preserves resolution and direct edge sets (duplicate edges can still alter metadata). Notification journals and pending queues agree on membership via `Set.sdiff_union_of_subset` and `List.foldl_hom`, while exact replay also checks destination, payload, and first receipt.

# Protocols and reusable effect machinery
%%%
tag := "reuse-protocols"
%%%

Hydra reuses CSLib choreography, synchronous endpoint semantics, `LTS.IsSimulationMap`, and `FreeM.liftM_lift_bind` across evaluator, placement, worker, registration, retention, and release exchanges. `AuthorityCall` uses the same simulation for finite and infinite traces: `LTS.mapHom` hides internal steps, and `OmegaExecution.extract_mTr` recovers every finite prefix.

# API and representation boundaries
%%%
tag := "reuse-representations"
%%%

Build ingress codecs form `Function.IsPartialInv`. `List.Perm` and `Multiset` capture unordered views while ordered rows preserve ordinals. Private `Std.Http.Body.Full.data` is wrapped once via non-exposed `Hydra.Web.Http.Observation.bodyData` in `HydraWebGatewayLaws.Http.Historical` (`import all Std.Http.Data.Body.Full`), shared across HTTP and system law modules; `HydraFoundation.Config` and `Std.TreeMap` replace bespoke JSON/sorted-array code; `HydraFoundationProof.WP` builds on `Std.WP`/`vcgen`; and `HydraFoundationIo` isolates JSON-free IO primitives.

The pause and subscriber request bodies, attempt archive configuration and managed successor policy derive `Lean.FromJson` via `Hydra.Config.ClosedFromJson`. Their wire contract differs from `SchemaFromJson`: `Validate` reports declared fields first, then unknown keys in map order. Only missing fields take defaults. The handler accepts `Bool`, `String` and nonempty, NUL-free `System.FilePath` fields, not arbitrary `FromJson` instances. Absolute path and archive identity checks remain separate.
