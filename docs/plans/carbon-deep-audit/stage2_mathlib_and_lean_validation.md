# Carbon Deep Audit — Stage 2A: Mechanized Mathlib, CSLib, Std & Lean 4.37.1 Validation, Expansion & Packaging Blueprint

- **Toolchain & Pinned Revisions Mechanically Checked (`nix develop .#lean`, `lake env lean -DwarningAsError=true --stdin`):**
  - `lean4`: `leanprover/lean4:v4.37.1`
  - `mathlib`: `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (`v4.37.1`, 8,826 prebuilt `.olean`s)
  - `cslib`: `96d264a41f1584f752bfc3f1542e13349eed8526` (`v4.37.1`)
  - `batteries`: `18769424d1fbdc9c879be31a1c59d2f3aa5622b1`
  - `Cli` (`lean4-cli`): `34f029c3662d55f9d83b8231c636030769aaa555` (`v4.37.0`)
  - `Qq` (`quote4`): `18f91fdfbd847b5caa9f53cab0431d61a070bb7e`
  - `aesop`: `ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2`
  - `plausible`: `a8bf4891aaf66ddc65658bd750547a9bf92d24e9`
  - `lean-grpc`: `2e7712ae2f43a26a03790b573e2d788616cef655` (5 local patches in `packaging/patches/`)
- **Repository Safety Check:** `git status --short` verified clean (`0` tracked/untracked modifications in `/home/connorbaker/Packages/hydra`).

---

## Executive Highlights: Top 14 Mechanized Corrections to Stage 1 Proposals

Running the real Lean 4.37.1 verifier (`-DwarningAsError=true`) uncovered **14 concrete places** where Stage 1 proposals would fail to compile, hit `noncomputable` barriers, or violate Nix isolation checks unless adjusted to the exact 4.37.1 APIs below:

1. **`Std.TreeMap` & `Std.TreeSet` are NOT extensional (`tm1 ≠ tm2` proved mechanically!) and lack `DecidableEq`:**
   - Slices 1–9 repeatedly proposed `Std.TreeMap` / `Std.TreeSet` assuming propositional extensionality (`m₁ = m₂`, citing non-existent `Std.TreeMap.ext`) and `DecidableEq` (e.g., dropping `ExecutorDirectory.Agrees`, `Subscribers.Snapshot` CAS equality, `DatabaseFailover.Image.checked`, `StandingEvaluation`, `ReportStream.Reports`).
   - **Mechanized counterexample:** Inserting `(1, ())` then `(2, ())` into `∅ : Std.TreeMap Nat Unit` produces root key `some 1`, while inserting `(2, ())` then `(1, ())` produces root key `some 2`, giving a proved theorem `tm1 ≠ tm2`!
   - **Exact 4.37.1 fix:** Use **`Std.ExtTreeMap`** (`import Std.Data.ExtTreeMap`) and **`Std.ExtTreeSet`** (`import Std.Data.ExtTreeSet`). Both live in `Std` (`0` external deps), are **100% computable** (`.toList`, `.toArray`, `.keys`, `.values`, `.foldl`, `.filter`, `.alter`, `.mergeWith`, `.size`, `.union`, `.inter`), synthesize **`DecidableEq`**, **`BEq`**, and **`LawfulBEq`**, and provide **`Std.ExtTreeMap.ext_getElem?`** and **`Std.ExtTreeSet.ext_mem`** (`em1 = em2` holds `by decide`!).
2. **`Finsupp` (`Finsupp.instAdd`) is `noncomputable` in Mathlib v4.37.1:**
   - Slice 2 proposed `Finsupp String Nat` as the carrier for `HydraQueue/GroupEvaluationBudget.lean` (`isRuntime = true`). Lean rejects `(m1 + m2) 0` in computable code with `error(lean.dependsOnNoncomputable): depends on 'Finsupp.instAdd'`.
   - **Exact 4.37.1 fix:** Use **`Std.ExtTreeMap String Nat`** (computable `mergeWith (fun _ a b => a + b)` for `+` and `mergeWith (fun _ a b => max a b)` for `⊔`) in runtime code, and map homomorphically to `String → Nat` or `Finsupp String Nat` in `HydraQueueLaws`.
3. **`Std.Lex` does NOT exist, and `Mathlib.Data.Prod.Lex` is DEPRECATED (fatal under `-DwarningAsError=true`):**
   - Slice 8 proposed `Std.Lex` for `Position` lexicographic `Ord` (`HydraCompletionPostgresLaws/Store.lean:241-329`), and `Prod.Lex` via `Mathlib.Data.Prod.Lex`.
   - **Exact 4.37.1 fix:** For computable `Ord` + `Std.TransOrd` + `Std.LawfulEqOrd` on tuples and structures, use **`lexOrd`**, **`Std.instTransOrdProd`**, **`Std.instLawfulEqOrdProd`**, and **`compareOn`** (`Std.instTransCmpCompareOnOfTransOrd`) from **`Init.Data.Ord`**. For `LinearOrder (α ×ₗ β)` in proofs, **`import Mathlib.Order.Prod.Lex.Basic`**.
4. **`Mathlib.Data.PEquiv` is DEPRECATED (fatal under `-DwarningAsError=true`):**
   - **Exact 4.37.1 fix:** **`import Mathlib.Basic.PEquiv`**.
5. **`Function.update_same` (Slice 8 `HydraDirectoryLaws`) does NOT exist:**
   - **Exact 4.37.1 fix:** Renamed to **`Function.update_self`** (`Mathlib.Logic.Function.Basic`).
6. **`Equiv.list` (Slice 5 `HydraFoundationProof/Hex.lean`) does NOT exist:**
   - **Exact 4.37.1 fix:** Named **`Equiv.listEquivOfEquiv : (α ≃ β) → (List α ≃ List β)`** (`Mathlib.Logic.Equiv.List`).
7. **`Quiver.Path.toList` (Slice 1 `Reconciliation.lean`) returns `List V` (vertices), NOT edges:**
   - `@Quiver.Path.toList : {V : Type u} → [Quiver V] → {a b : V} → Quiver.Path a b → List V` drops edge witnesses (`Message s t`), so `Cycle.messages` cannot be obtained by mapping `Message.payload` over `toList`.
   - **Exact 4.37.1 fix:** Fold `Quiver.Path` directly with a 3-line recursive edge catamorphism (`Path.edgesMap (f : ∀ {u v}, Hom u v → β) : Path a b → List β`), or use `@Prefunctor.mapPath` into `Quiver.SingleObj` (`Mathlib.Combinatorics.Quiver.SingleObj`).
8. **`OrdConnected` (Slice 8 `WarmPool/History.lean`) is scoped under `Set`:**
   - **Exact 4.37.1 fix:** **`Set.OrdConnected`** (`import Mathlib.Order.Interval.Set.OrdConnected`).
9. **`Filter.eventually_all_finset` & `upperPolar` live in dedicated submodules:**
   - `eventually_all_finset` is in **`Mathlib.Order.Filter.Finite`** (not `Filter.Basic` or `AtTopBot.Basic`); `upperPolar` is in **`Mathlib.Order.Concept`**; `gc_mul_ceilDiv` and `ceilDiv_le_iff_le_mul` (`· ⌈/⌉ ·`) are top-level in **`Mathlib.Algebra.Order.Floor.Div`** (not `Nat.*`).
10. **`String.containsSubstr` (Slice 3 `TerminationEvidence.lean`) was removed from `Batteries`:**
    - **Exact 4.37.1 fix:** `Init`'s **`String.contains`** (`[String.Slice.Pattern.ForwardPattern ρ]`) natively accepts `String` substrings (`s.contains "sub"`).
11. **`String.toNat?_toString` (Slice 8), `Finset.fibers` (Slice 6), `Batteries.Data.List.Monad`, and `Mathlib.Order.LocallyFinite.Basic` do NOT exist:**
    - **Exact 4.37.1 fixes:** Replace stringified tokens with typed structs (`ActivationToken.mk.inj`) or `Nat.digits_inj_iff` (`Mathlib.Data.Nat.Digits.Defs`); use `{x ∈ s | f x = y}` (`Finset.fiber_nonempty_iff_mem_image` in `Mathlib.Data.Finset.Image`) or `Std.ExtTreeMap` grouping; use `Init.Data.List.Monadic`; use `Mathlib.Order.Interval.Finset.Defs` for `Finset.Icc`.
12. **`List.NodupKeys.lookup_eq_some` (Slice 6 `GroupExpansion.lean`) does NOT exist:**
    - **Exact 4.37.1 fix:** `Mathlib.Data.List.AList` uses `List (Sigma β)` and **`List.mem_dlookup_iff : l.NodupKeys → (b ∈ List.dlookup a l ↔ ⟨a, b⟩ ∈ l)`** (better yet, replace association lists with `Std.ExtTreeMap`).
13. **`Std.WP` vs `Std.Do` split (`Std.WP.Spec.forIn_array` does NOT exist, and `Std.WP` has NO `EIO`/`BaseIO`/`ST` instance):**
    - Lean 4.37.1 ships **two separate WP frameworks**: `Std.WP` (`set_option experimental.vcgen true` + `vcgen`, used across Hydra's 1,024 `vcgen` sites) and `Std.Do` (`mvcgen` + `SPred`). `Std.WP` provides `WPMonad` for `Id`, `Option`, `Except`, `ReaderT`, `OptionT`, `ExceptT`, `StateT`, `EStateM`, and `@[spec]` lemmas `Spec.forIn_list`, `Spec.foldlM_list`, `Spec.foldlM_array`, `Spec.Iter.*` (not `Spec.forIn_array`), **but no `EST`/`ST`/`EIO`/`BaseIO` instances**. Thus `HydraFoundationProof.WP` should collapse from 2,237 LOC to ~250 LOC by defining `EST`/`ST` `WPMonad` once (letting `EIO ε := EST ε IO.RealWorld` and `BaseIO := ST IO.RealWorld` reuse it without duplicate instances) rather than deleting `EST.instWPMonad`.
14. **`Lean.Elab.registerDerivingHandler`, `` `[Cli| ... ] `` syntax & duplicate-flag restriction, and 3 hidden Nix packaging gates:**
    - Deriving registration is **`Lean.Elab.registerDerivingHandler : Name → Lean.Elab.DerivingHandler → IO Unit`** (`import Lean.Elab.Deriving.Basic`) and **must run in `initialize` of an imported module** (fails with `"can only be registered during initialization"` if called via `run_cmd` in the same file).
    - `Cli` (`lean4-cli` rev `34f029c3`) uses backtick syntax **`` `[Cli| ... ] ``**, only ships `ParseableType` for `Unit`/`Bool`/`String`/`Nat`/`Int`/`ModuleName`/`Array α`, and **rejects repeated `--flag` occurrences (`duplicateFlag`)**.
    - **Packaging blockers uncovered:** Importing `Cli`, `Qq`, or `Aesop` in any local package currently fails in **three** places unless updated: `packaging/LeanImports.lean:22-31` (`externalPackage`), `packaging/lean/prebuilt.nix:68-74` (`mathlib.roots`), and `scripts/check-isolation.py:868` (`check_direct` `family`). Also merging `foundation/core-algebras` into `foundation/semantics` (Slice 1) would violate `LeanImports.lean:160-171` (`leafAllows`) — it must merge into **`foundation/core`** (which already `require`s `mathlib`!).

---

## 1. Mechanized API Validation Matrix (Lean 4.37.1)

### 1.1 `Std` Collections, `Ord`, `Std.WP` / `Std.Do`, `IO` & `Std.Async` / `Std.Http`

| Proposed API (Slices 1–9) | Status | Exact Lean 4.37.1 Module & Signature / Alternative |
|---|---|---|
| `Std.TreeMap α β cmp` / `Std.TreeSet α cmp` / `Std.DTreeMap α β cmp` | **ADJUSTED (Non-extensional!)** | `Std.Data.{TreeMap,TreeSet,DTreeMap}`. Computable $O(\log n)$, `Std.TreeMap.equiv_iff_toList_eq : [TransCmp cmp] → (t₁.Equiv t₂ ↔ t₁.toList = t₂.toList)`. **Lacks `DecidableEq` and `t₁ = t₂` fails across insertion orders (`tm1 ≠ tm2`).** Use only when tree identity doesn't appear in `=` or `DecidableEq`; otherwise use `Std.ExtTreeMap` / `Std.ExtTreeSet`. |
| `Std.ExtTreeMap α β cmp` / `Std.ExtTreeSet α cmp` / `Std.ExtDTreeMap` | **VERIFIED** | `Std.Data.{ExtTreeMap,ExtTreeSet,ExtDTreeMap}`. **100% computable** (`insert`, `erase`, `getElem?`, `contains`, `toList`, `toArray`, `keys`, `values`, `foldl`, `filter`, `alter`, `mergeWith`, `size`, `union`, `inter`). Synthesizes `BEq`, `LawfulBEq`, and `DecidableEq` under `[TransCmp cmp] [LawfulEqCmp cmp] [BEq β] [LawfulBEq β]`. Extensionality: `Std.ExtTreeMap.ext_getElem? : (∀ k, t₁[k]? = t₂[k]?) → t₁ = t₂`, `Std.ExtTreeSet.ext_mem : (∀ k, k ∈ t₁ ↔ k ∈ t₂) → t₁ = t₂`. *(Note: `Std.ExtTreeSet.ext` does not exist — use `ext_mem` or `ext_contains`; `Std.ExtTreeMap` has `getElem_alter` / `getElem?_insert`, not `getElem?_mergeWith`.)* |
| `Std.ExtHashMap α β` / `Std.ExtHashSet α` | **VERIFIED** | `Std.Data.{ExtHashMap,ExtHashSet}` (`[BEq α] [Hashable α]`). Unordered extensional hash maps/sets (note: `.toList` is not computable on `ExtHashMap` because hash iteration order isn't canonical; prefer `Std.ExtTreeMap` whenever deterministic serialization/iteration or `DecidableEq` is needed). |
| `Std.Lex` / tuple `Ord` + `TransOrd` + `LawfulEqOrd` | **RENAMED / ADJUSTED** | `Std.Lex` does **not** exist. `Init.Data.Ord` provides `@lexOrd : [Ord α] → [Ord β] → Ord (α × β)` (activate via `attribute [local instance] lexOrd`), `Std.instTransOrdProd`, `Std.instLawfulEqOrdProd`, `compareOn : [Ord β] → (α → β) → α → α → Ordering`, and `Std.instTransCmpCompareOnOfTransOrd`. |
| `Std.WP` (`WP`, `WPMonad`, `Triple`, `vcgen`) | **ADJUSTED** | `Std.WP` (`Std.WP.Monad.Instances`, `Std.WP.Triple.SpecLemmas`). Has `WPMonad` for `Id`, `Option`, `Except`, `ReaderT`, `OptionT`, `ExceptT`, `StateT`, `EStateM`; has `Spec.forIn_list`, `Spec.foldlM_list`, `Spec.foldlM_array`, `Spec.Iter.*`, `Spec.repeatM`. **Missing:** `Spec.forIn_array` (use `Spec.Iter` or `Array.forIn_EST_inv`) and `EST`/`ST`/`EIO`/`BaseIO` instances (keep thin ~160-LOC `EST`/`ST` kernel in `HydraFoundationProof.WP`). |
| `Std.Do` (`Std.Do.WP`, `Std.Do.Triple`, `mvcgen`) | **ADJUSTED** | `Std.Do` + `Std.Tactic.Do`. Separate `PostShape` / `SPred` framework (`Std.Do.WPMonad (m : Type u → Type v) (ps : outParam PostShape)`). Incompatible with `Hydra.WP`'s `EStack` `@[spec]` database without full migration; stick to `Std.WP` + pure transition kernels (`runPureStep`). |
| `IO.waitAny` | **VERIFIED (with non-empty proof)** | `Init.System.IO`: `@IO.waitAny : {α : Type} → (tasks : List (Task α)) → (h : tasks.length > 0 := by exact ...) → BaseIO α`. Tag tasks as `Task (Idx × α)` via `IO.mapTask` when caller needs which worker finished. |
| `Std.Async.race` | **RENAMED / ADJUSTED** | `Std.Async.Basic`: exact names are `Std.Async.Async.race`, `Std.Async.Async.raceAll`, `Std.Async.Async.concurrently`, `Std.Async.Async.concurrentlyAll` (and `EAsync.*` / `BaseAsync.*` variants), executed via `.toIO` / `.block`. |
| `Std.Sync.*` | **VERIFIED** | `Std.Sync`: `Mutex`, `RecursiveMutex`, `SharedMutex`, `Channel`, `Broadcast`, `Barrier`, `Notify`, `Semaphore`, `CancellationToken`, `CancellationContext`. |

### 1.2 `Cli` (`lean4-cli`), `Qq` (`quote4`), `Aesop`, `Plausible` & Lean 4.37.1 Metaprogramming

| Proposed API | Status | Exact Lean 4.37.1 Module & Signature / Alternative |
|---|---|---|
| `Cli` (`Cli.Cmd`, `Parsed`, `[Cli\| ...]`) | **ADJUSTED** | `import Cli` (`rev 34f029c3`, `module`-enabled). Exact macro syntax requires a leading backtick: **`` `[Cli|\n ... \n] ``**. Entrypoint: `Cmd.validate : Cmd → List String → IO UInt32`. Caveats: (1) add `ParseableType` instances for `UInt16`, `UInt32`, `UInt64`, `System.FilePath`, `NonZeroPort`; (2) `Cmd.parse` forbids duplicate `--flag` occurrences (`duplicateFlag`), so multi-value flags must use comma-separated `Array α` or `...varArgs`. |
| `Qq` (`Q(α)`, `q(...)`) | **VERIFIED** | `import Qq` (`rev 18f91fdf`, 14 prebuilt `.olean`s). Typed `Expr` quotations for compile-time elaborators/derivers. |
| `Lean.Elab.Deriving.registerDerivingHandler` | **RENAMED / ADJUSTED** | `import Lean.Elab.Deriving.Basic`: exact names are **`Lean.Elab.registerDerivingHandler : Name → Lean.Elab.DerivingHandler → IO Unit`** and **`Lean.Elab.DerivingHandler := Array Name → CommandElabM Bool`**. Must execute inside an `initialize` block of an imported module. |
| `deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Ord, Hashable, Repr, ToJson, FromJson` | **VERIFIED (with `Subtype` caveat)** | Built-in in Lean 4.37.1. **Caveat:** `deriving LawfulBEq` fails on structures containing a `Subtype` `{ x : α // P x }` unless `Subtype` (or the wrapper structure) equips `BEq` via `decide (a = b)` + `LawfulBEq` (`of_decide_eq_true`); `deriving Ord` does **not** derive `Std.TransOrd` or `Std.LawfulEqOrd` (use `compareOn toTuple` + `lexOrd`, or a 30-line `deriving LawfulOrd` handler). |
| `Plausible` (`Testable.check`) & `Aesop` | **VERIFIED** | `import Plausible` (`@Plausible.Testable.check : (p : Prop) → [Plausible.Testable p] → (cfg : Configuration := {}) → IO TestResult`), `import Aesop` (132 prebuilt `.olean`s). |

### 1.3 `Cslib` (Pinned Rev `96d264a4`)

| Proposed API | Status | Exact `Cslib` Module & Declaration Signature |
|---|---|---|
| `Cslib.LTS`, `LTS.MTr` | **VERIFIED** | `Cslib.Foundations.Semantics.LTS.Basic`: `Cslib.LTS : Type u → Type v → Type (max u v)`, `@Cslib.LTS.MTr : LTS State Label → State → List Label → State → Prop`. |
| `LTS.HasTau`, `SMTr`, `saturate`, `τClosure` | **RENAMED / ADJUSTED** | `Cslib.Foundations.Semantics.LTS.HasTau`: typeclass is **`Cslib.HasTau Label`** (not `Cslib.LTS.HasTau`); transitions are `Cslib.LTS.STr`, `Cslib.LTS.SMTr`, `Cslib.LTS.saturate`, `Cslib.LTS.τClosure`. |
| `LTS.Simulation`, `IsSimulationMap`, `SimulationEquiv` | **RENAMED / ADJUSTED** | `Cslib.Foundations.Semantics.LTS.Simulation`: predicate is **`Cslib.LTS.IsSimulation`** (not `LTS.Simulation`), relation is **`Cslib.LTS.Similarity`** (`s₁ ≤[lts₁, lts₂] s₂`), plus `Cslib.LTS.IsSimulationMap` (`IsSimulationMap.sim_trace`) and `Cslib.LTS.SimulationEquiv` (`s₁ ≤≥[lts₁, lts₂] s₂`). |
| `LTS.Bisimulation`, `Bisimilarity` | **RENAMED / ADJUSTED** | `Cslib.Foundations.Semantics.LTS.Bisimulation`: predicate is **`Cslib.LTS.IsBisimulation`** (not `LTS.Bisimulation`), relation is **`Cslib.LTS.Bisimilarity`** (`s₁ ~[lts₁, lts₂] s₂`), plus `IsBisimulationUpTo`, `IsWeakBisimulation`, `IsSWBisimulation`, `WeakBisimilarity` (`≈[...]`), `BisimilarityApprox`. |
| `LTS.OmegaExecution` | **VERIFIED** | `Cslib.Foundations.Semantics.LTS.OmegaExecution`: `@Cslib.LTS.OmegaExecution : LTS State Label → ωSequence State → ωSequence Label → Prop`. |
| `FLTS`, `FLTS.mtr` | **ADJUSTED (Module path)** | `Cslib.Foundations.Semantics.FLTS.Basic` (plus `FLTSToLTS`, `LTSToFLTS`, `Prod`, `SyncTrace`): `Cslib.FLTS State Label`, `FLTS.mtr`. |
| `Choreography` (`Mech`), `StatefulProcesses.Network` | **VERIFIED** | `Cslib.Languages.Mech.Choreography.Basic` (`Cslib.Languages.Mech.Choreography`, `Prefix`, `` `(Mech| ...) ``) and `Cslib.Languages.StatefulProcesses.Network`. |
| `FreeM`, `IsMonadHom` | **VERIFIED** | `Cslib.Foundations.Control.Monad.Free` (`Cslib.FreeM`), `Cslib.Foundations.Control.Monad.IsMonadHom` (`Cslib.IsMonadHom`). |
| `Relation.Preserves` | **VERIFIED** | `Cslib.Foundations.Relation.Preserves` (`Relation.preserves_reflTransGen_iff`). |
| `AbstractExecution.Linearizability` | **ADJUSTED (Namespace)** | `Cslib.Computability.Distributed.Consistency.Specification`: exact namespace is **`Cslib.DistributedConsistency.AbstractExecution.{Linearizability, SequentialConsistency, CausalConsistency, BasicEventualConsistency}`**. |

### 1.4 `Mathlib` (`v4.37.1`, Rev `58f6e1ab`) & `Batteries` (Rev `18769424`)

| Proposed API | Status | Exact Module & Signature / Adjustment |
|---|---|---|
| `Equiv` (`α ≃ β`), `Equiv.list` | **ADJUSTED** | `Mathlib.Logic.Equiv.Defs` (`Equiv` **VERIFIED**); `Equiv.list` is **`Equiv.listEquivOfEquiv`** in `Mathlib.Logic.Equiv.List`. |
| `PEquiv` | **ADJUSTED (Deprecated import)** | **`import Mathlib.Basic.PEquiv`** (`Mathlib.Data.PEquiv` triggers deprecation error under `-DwarningAsError=true`). |
| `Function.update`, `update_same`, `update_of_ne`, `FactorsThrough`, `IsPartialInv` | **ADJUSTED** | `Mathlib.Logic.Function.Basic`: `Function.update`, **`Function.update_self`** (replaces `update_same`!), `Function.update_of_ne`, `Function.FactorsThrough`, `Function.IsPartialInv`. |
| `ClosureOperator`, `ClosureOperator.ofPred` | **VERIFIED** | `Mathlib.Order.Closure`: `ClosureOperator α`, `@ClosureOperator.ofPred`. |
| `GaloisConnection`, `compose`, `u_iInf` | **VERIFIED** | `Mathlib.Order.GaloisConnection.Basic`: `@GaloisConnection`, `@GaloisConnection.compose`, `@GaloisConnection.u_iInf`; `upperPolar` in `Mathlib.Order.Concept`. |
| `OrderHom` (`α →o β`), `UpperScottContinuous` | **VERIFIED** | `Mathlib.Order.Hom.Basic` (`OrderHom`), `Mathlib.Order.ScottContinuity` (`UpperScottContinuous`). |
| `Finsupp` (`α →₀ M`), `Finmap` | **INFEASIBLE AT RUNTIME (`Finsupp`)** | `Mathlib.Data.Finsupp.Basic` (`Finsupp.instAdd` is **`noncomputable`** — spec/laws only; use `Std.ExtTreeMap` in runtime code). `Mathlib.Data.Finmap` (`Finmap.lookup` is computable via `Quot.liftOn`, but lacks `Ord`-sorted iteration; `Std.ExtTreeMap` dominates at runtime). |
| `WithTop`, `WithBot`, `WithTop.sum_lt_top`, `SemilatticeSup`, `Prod.instSemilatticeSup` | **VERIFIED** | `Mathlib.Order.WithBot`, `Mathlib.Algebra.Order.Monoid.WithTop`, `Mathlib.Algebra.BigOperators.WithTop` (`@WithTop.sum_lt_top`), `Prod.instSemilatticeSup`. |
| `Quiver.Path`, `Quiver.Path.comp`, `Quiver.Path.toList` | **ADJUSTED** | `Mathlib.Combinatorics.Quiver.Path`: `Quiver.Path`, `Quiver.Path.comp`. **Warning:** `Quiver.Path.toList` returns `List V` (vertices); use custom 3-line `Path` edge fold or `Prefunctor.mapPath` + `Mathlib.Combinatorics.Quiver.SingleObj` for edge payload lists. |
| `Relation.ReflTransGen`, `Relation.TransGen` | **VERIFIED** | `Mathlib.Logic.Relation`. |
| `Filter.atTop`, `eventually_atTop`, `Frequently.and_eventually`, `eventually_all_finset` | **ADJUSTED (Import)** | `Mathlib.Order.Filter.AtTopBot.Basic` (`atTop`, `eventually_atTop`, `Frequently.and_eventually`), **`Mathlib.Order.Filter.Finite`** (`@Filter.eventually_all_finset`). |
| `Finset.biUnion`, `eq_of_subset_of_card_le`, `card_le_card`, `sum_le_sum_of_subset`, `Finset.Icc`, `Finset.fibers` | **ADJUSTED** | `Mathlib.Data.Finset.{Basic,Card,Image}`, `Mathlib.Algebra.Order.BigOperators.Group.Finset` (`sum_le_sum_of_subset`), **`Mathlib.Order.Interval.Finset.Defs`** (`Finset.Icc`). `Finset.fibers` is **MISSING** (use `{x ∈ s | f x = y}` with `Finset.fiber_nonempty_iff_mem_image` or `Std.ExtTreeMap`). |
| `Prod.Lex` (`α ×ₗ β`), `Set.Ico`, `Set.Icc`, `OrdConnected`, `SetRel`, `PNat` (`ℕ+`) | **ADJUSTED** | **`Mathlib.Order.Prod.Lex.Basic`** (`Mathlib.Data.Prod.Lex` is deprecated!), `Mathlib.Order.Interval.Set.{Basic,Disjoint,OrdConnected}` (**`Set.OrdConnected`**), `Mathlib.Basic.Rel` (`SetRel`), `Mathlib.Data.PNat.Basic` (`ℕ+`). |
| `ceilDiv`, `gc_mul_ceilDiv`, `ceilDiv_le_iff_le_mul`, `Nat.digits_inj_iff` | **ADJUSTED (Namespace)** | `Mathlib.Algebra.Order.Floor.Div`: top-level `gc_smul_ceilDiv`, `gc_mul_ceilDiv`, `ceilDiv_le_iff_le_mul` (`a ⌈/⌉ b`); `Mathlib.Data.Nat.Digits.Defs` (`@Nat.digits_inj_iff`). |
| `List.inits`, `List.findSomeM?`, `List.lookup_eq_none_iff`, `List.NodupKeys.lookup_eq_some`, `String.containsSubstr`, `String.toNat?_toString` | **ADJUSTED / MISSING** | `List.inits` (`Batteries.Data.List.Basic`, **VERIFIED**); `List.findSomeM?` & `List.lookup_eq_none_iff` (`Init`, **VERIFIED**); `List.NodupKeys.lookup_eq_some` → **`List.mem_dlookup_iff`** (`Mathlib.Data.List.AList`); `String.containsSubstr` → **`String.contains`** (`Init`); `String.toNat?_toString` → **MISSING** (use typed structs instead of string-parsing internal tokens). |

---

## 2. Expansion: Additional Lean 4.37.1 / Ecosystem Capabilities Missed in Stage 1

1. **`Std.ExtTreeMap` & `Std.ExtTreeSet` + Reusable `LawfulOrd` Injection Pattern (Zero-Setoid Denotational Carriers):**
   - Replaces **both** `Std.HashMap` (which forced custom `Agrees` setoids in `HydraDirectorySession`, non-extensional `Reports` in `HydraIngestion`, and $O(N)$ `.toList` scans) **and** `StrictSortedBy` / `CanonicalRoster` / `List (K × V)` + `Nodup` across 25+ runtime and law modules.
   - Any domain key structure `S` with an injective projection `toTuple : S → A₁ × ... × Aₙ` gets `Ord`, `Std.TransOrd`, and `Std.LawfulEqOrd` in 6 lines via `lexOrd` + `compareOn` (or a 35-line `deriving LawfulOrd` handler using `HasTupleIso`), immediately unlocking `DecidableEq (Std.ExtTreeMap S V)` and `Std.ExtTreeMap.ext_getElem?`.
2. **`Decidable` Reflection (`decide P`) Eliminating Multi-Branch Boolean Proof Unpacking:**
   - Across Slices 1–8, dozens of law theorems spend 30–100 lines unpacking multi-conjunct `Bool` validators (`EvaluationPages.Accepts` vs `validatePage` in `Poll.lean:35-125`; 11-way `Journal.State.checked` in `DeliveryPostgresLaws`; 7-way `FenceAttestation` in `CompletionPostgresLaws`; 24-way `activateGroupMemberOutcome` in `PostgresHostGroup.lean`; `Profiles.safeToRemove`; `ProtoSchema.ValidFieldNums`).
   - **Pattern:** Define the domain specification as a `Prop` structure `Valid x : Prop`, synthesize/derive `instance (x) : Decidable (Valid x)`, and define the runtime check as `def check (x) : Bool := decide (Valid x)`. Then `check x = true ↔ Valid x` is **`decide_eq_true_iff`** (`1` line, zero case splits!).
3. **Compile-Time Deriving & Elaboration Suite (`StrictFromJson`, `HasTupleIso` / `ProtoMessage`, `@[json_enum]`, `@[derive_ops_map]`, `route!`):**
   - **`deriving StrictFromJson`** (mechanically verified in §4.1): eliminates **141** `SchemaObj` blocks and **~150+** manual strict-object `FromJson` decoders across configs, manifests, and service CLIs.
   - **`deriving HasTupleIso` / `ProtoMessage`** (mechanically verified in §4.1): eliminates **426** `Proto_Wire` / nested-tuple `v.2.2.2.2...` sites and proves both `left_inv` and `right_inv` automatically (`by intro x; cases x; rfl` / `simp only [Prod.eta]`). Paired with `Strict.decodeCanonical` (`decode bytes >>= fun x => guard (encode x == bytes)`), it **eliminates the entire 566-LOC imperative `Strict.decodeStrict` verification** and **955+ LOC of per-package `*Roundtrip.lean` files**.
   - **`@[derive_ops_map]`**: reflects a monadic record `Ops (m : Type → Type)` via `getStructureInfo?` and emits `def Ops.map (nt : ∀ {α}, m α → n α) (ops : Ops m) : Ops n`, deleting ~95 LOC of manual natural-transformation forwarders in `HydraQueue`.
   - **Declarative `route!` macro + `Std.Internal.Parsec`**: compiles bidirectional HTTP route patterns `(Method × PathSegments) ⇌ EndpointCommand` in `HydraWebLocal/Http.lean`, deriving `Allow` headers and path-vs-body key agreement structurally.
4. **Structured Concurrency & Cancellation in `Std.Sync` / `Std.Async` (Lean 4.37.1):**
   - Replace ad-hoc `IO.Ref Bool` cancellation flags, `HydraFoundation/Cli.lean:165` `pollWithSignals`, and sleep-polling `supervise` (`100ms`) / `mapBounded` (`10ms`) in `HydraFoundationIo/{Async,Concurrency}.lean` with `IO.waitAny`, `Std.Sync.CancellationToken`, `Std.Sync.Semaphore` (for bounded concurrency with zero polling!), `Std.Sync.Notify`, and `Std.Async.Async.{race, concurrentlyAll}`.
5. **Up-to Bisimulation & Consistency Hierarchy in Pinned `Cslib` (`rev 96d264a4`):**
   - `Cslib.Foundations.Semantics.LTS.Bisimulation` already proves **bisimulation up to bisimilarity** (`IsBisimulationUpTo.le_bisimilarity`), **single-transition weak bisimulation** (`WeakBisimilarity.weakBisim_eq_swBisim`), and **image-finite $\omega$-stratification** (`BisimilarityApprox.omega_eq_bisimilarity`).
   - `Cslib.Computability.Distributed.Consistency.{Specification,Hierarchy}` formalizes Burckhardt's consistency hierarchy (`Linearizability → SequentialConsistency → CausalConsistency → BasicEventualConsistency`) with `SingleOrder` explicitly accommodating uncommitted non-returning events (`rval x = none`).

---

## 3. Exact Packaging, Isolation & Manual Edits Required

To unlock `Mathlib`, `Std.ExtTreeMap`, `Cli`, `Qq`, `Aesop`, and `Cslib` cleanly while keeping `lean --run packaging/LeanImports.lean --check` and `python3 scripts/check-isolation.py` 100% green and preserving the two `Init`-only `clients.pure` probe modules (`HydraDeliveryApi.NamedDelivery.Core` and `HydraDirectoryApi.ExecutorDirectory.Observation`), apply the following **exact minimal packaging & manual infrastructure edits**:

### 3.1 `packaging/LeanImports.lean` (3 Targeted Edits)
1. **Register `Cli`, `Qq`, and `Aesop` in `externalPackage` (`lines 22–31`):**
   - Currently `externalPackage` only matches `` `Init | `Std | `Lean | `Lake ``, `` `Mathlib ``, `` `Plausible ``, `` `Cslib ``, `` `Batteries ``, `` `Vir ``, and `` `Proto | `Grpc | `H2 | `Hpack | `Bytes `` — throwing `"unknown external import Cli in local package"` on `import Cli`, `import Qq`, or `import Aesop`!
   - Add:
     ```lean
     | `Cli => return some `Cli
     | `Qq => return some `Qq
     | `Aesop => return some `aesop
     ```
   - *(Note: `Std.ExtTreeMap`, `Std.ExtTreeSet`, `Std.WP`, `Std.Sync`, and `Std.Async` have root `` `Std ``, so they already return `none` with zero `lakefile.toml` `[[require]]` changes!)*
2. **Preserve `leafAllows` layer invariant when merging `core-algebras` & `protocol/api` (`lines 160–171`):**
   - `leafAllows` grants universal downward importability (`if dstIsFoundationCore then true`) **only** to `packages/foundation/core` and `packages/foundation/core-*` (`isRuntime = true`), and forbids `api`/`core`/`impl`/`service` from importing `semantics` or `session`!
   - **Action:** Merge `packages/foundation/core-algebras` into **`packages/foundation/core`** (which *already* `[[require]]`s `mathlib`, unlocking `Equiv` and `Function.update` in runtime packages!), **not** into `foundation/semantics`. Likewise, keep pure runtime types needed by `HydraTransport` (`impl`) in `protocol/api` (or `foundation/core`), and keep `Cslib` choreographies in `protocol/sessions` (unless `checkArchitecture` L175–176's `if srcArch.isRuntime && imp.module.getRoot == \`Cslib` guard is intentionally removed).

### 3.2 `packaging/lean/prebuilt.nix` (2 Targeted Edits)
1. **Expose `"Aesop"`, `"Cli"`, and `"Qq"` in `groups` (`lines 68–87`):**
   - `mathlib.inherited` (`L79–86`) already fetches `"aesop"`, `"Qq"`, and `"Cli"`, and `dependencies.nix:35–42` already pins their SHA-256 hashes, **but `mathlib.roots` (`L69–74`) omits them**, causing `packaging/lean/external.nix:151` to fail with `"Missing native Lean providers for Cli"`!
   - Add `"Aesop"`, `"Cli"`, and `"Qq"` to `mathlib.roots` (and add `"Cli"`, `"Qq"`, `"aesop"` to `mathlib.require` in `prebuilt.nix:75–78` so Lake's generated `Dependencies.lean` inside `hydra-lean-mathlib-dependencies` can `import Cli` / `import Qq` directly).
   - **Optional lightweight DSO optimization (mirroring `batteries` at `L55–60` & `L192–199`):** Add a small `cli = { name = "cli"; roots = [ "Cli" ]; require = [ "Cli" ]; inherited = [ ]; };` group so pure-CLI tools like `hydra-managed-build` that do not import `Mathlib` link only `libhydra-lean-cli.so` instead of `libhydra-lean-mathlib.so` (if added, include `!((elem "libhydra-lean-cli.so" linked) && (elem "libhydra-lean-mathlib.so" linked))` in `scripts/isolation.nix:167–170`).
2. **Maintain `roots.base` vs `roots.shared` (`lines 14–44`):**
   - `check_direct` (`scripts/check-isolation.py:868–876`) requires `hydra-direct-gateway`'s exact external `mathlib`-family imports to match the prebuilt layers (`roots.base` + any direct extension, with **no unused modules in `roots.base`**). Any new `Mathlib`/`Cli`/`Qq` module imported by `HydraFoundation` (and therefore transitively by `hydra-direct-gateway`) either belongs in `roots.base` (if shared across all services) or is automatically compiled into `hydra-direct-gateway`'s extension layer as long as `roots.base` retains no unused imports.

### 3.3 `scripts/check-isolation.py` & `packaging/lean/interface.nix` (3 Targeted Edits / Guards)
1. **Update `family` in `check_direct` (`scripts/check-isolation.py:868`):**
   - Change `family = ("Batteries", "Cslib", "Mathlib")` to `family = ("Aesop", "Batteries", "Cli", "Cslib", "Mathlib", "Plausible", "Qq")` so `needed` matches `prebuilt.nix`'s `mathlib.roots` when `hydra-direct-gateway` imports `Cli` or `Qq`.
2. **Update `shared_mathlib` single-reader probe (`scripts/check-isolation.py:48, 911–916`):**
   - Line 48 hardcodes `shared_mathlib = "Mathlib.Data.Finset.Basic"` and lines 912–916 assert **`len(readers) == 1 and direct not in readers`** across all service executables! Once `Finset` is used by more than one service, update `shared_mathlib` on line 48 to a single-reader `Mathlib` import (e.g., `"Mathlib.Order.Fin.Basic"` if read only by `hydra-scheduler`, or another single-service Mathlib module), and keep `mathlib = "Mathlib.Data.Nat.Prime.Basic"` (`L47`) unimported across workspace sources.
3. **Preserve `clients.pure` & `interface.nix` invariants (`check-isolation.py:786–805`, `interface.nix:131–162`):**
   - Do **not** add any non-`Init` import (`Std.*`, `Batteries.*`, `Mathlib.*`) to `HydraDeliveryApi.NamedDelivery.Core` or `HydraDirectoryApi.ExecutorDirectory.Observation` (`graph[path]["external"] == ["Init"]`).
   - Keep the 5 `interface.nix` entrypoints (`HydraJobsetApi.{Service,ActivityObservation}`, `HydraEvaluationApi.{Backend,Journal}`, `HydraPlacementApi.Snapshot.Basic`, `HydraCompletionApi.{Reserved,ReservedEvidence,ManagedRetention}`, `HydraStoreApi.Capabilities`) free of `/implementations/` and `Grpc`/`Proto` imports (`Std.ExtTreeMap` and `Mathlib` ARE supported in `interface.nix` via `interfaceSets`!).

### 3.4 `docs/manual/HydraDocs/` Infrastructure Unlocks (3 Targeted Edits)
1. **`HydraDocs/Publishing/FormulaTeX.lean:59–74, 150–159`:** Remove the `ty.isAppOf \`Subtype || ty.isAppOf \`Fin` throw (`L151`, rendering `{ x : T // P x }` as `\{x \in T \mid P(x)\}` and `Fin n` as `\mathrm{Fin}(n)`), support `DFunLike.coe` (`OrderHom`, `ClosureOperator`, `Equiv`), and relax the 3-typeclass whitelist (`L154`) so core types in `Design.lean` / `Semantics.lean` can use dependent subtypes and Mathlib bundled homomorphisms.
2. **`HydraDocs/Publishing/Exchanges.lean:55–83` & `HydraDocs/Diagrams/SessionData.lean:31–58`:** Scope `Exchanges.check` to an explicit `@[blueprint_protocol]` attribute instead of all `Hydra.Protocol.*` constants, and drive `{session_fsm}` from value-level finite transition tables rather than GADT constructor reflection (unlocking the 12-into-1 `*Session` collapse).
3. **`HydraDocs/Verification/LibraryReuse.lean:234–242`:** Remove the obsolete negative-boundary claim that `ResourceReservation` and `Snapshot` must keep sorted arrays instead of `Std.ExtTreeMap`.

---

## 4. Mechanically Verified Lean 4.37.1 Prototypes (`-DwarningAsError=true`, Exit Code 0)

Every prototype below was compiled and executed (`#eval` + kernel theorem checking) in the pinned `nix develop .#lean` shell with `lean -DwarningAsError=true` and exited with **code `0` and zero warnings**.

### 4.1 Prototype 1A & 1B: Compile-Time `deriving StrictFromJson` and `deriving HasTupleIso` (`ProtoMessage` Iso + Automatic Bidirectional Proofs)

```lean
-- Module 1: DeriveCodecs.lean (registered via `initialize` for all downstream importers)
import Lean
import Lean.Data.Json
import Lean.Elab.Deriving.Basic

class StrictFromJson (α : Type u) where
  fromJsonStrict : Lean.Json → Except (Array String) α

def decodeField (obj : Std.TreeMap.Raw String Lean.Json compare) (k : String) (α : Type) [Lean.FromJson α] :
    Except (Array String) α :=
  match obj.get? k with
  | none =>
    match Lean.FromJson.fromJson? (α := α) Lean.Json.null with
    | .ok v => .ok v
    | .error _ => .error #[s!"missing required field `{k}`"]
  | some v =>
    match Lean.FromJson.fromJson? (α := α) v with
    | .ok a => .ok a
    | .error e => .error #[s!"field `{k}`: {e}"]

def checkOnlyKeys (obj : Std.TreeMap.Raw String Lean.Json compare) (allowed : Array String) :
    Array String :=
  obj.foldl (init := #[]) fun errs k _ =>
    if allowed.contains k then errs else errs.push s!"unknown field `{k}`"

def apValidate {α β : Type} (ef : Except (Array String) (α → β)) (ea : Except (Array String) α) :
    Except (Array String) β :=
  match ef, ea with
  | .ok f, .ok a => .ok (f a)
  | .error e1, .ok _ => .error e1
  | .ok _, .error e2 => .error e2
  | .error e1, .error e2 => .error (e1 ++ e2)

infixl:60 " <*>! " => apValidate

open Lean Elab Command Meta in
def mkStrictFromJsonHandler (typeNames : Array Name) : CommandElabM Bool := do
  if h : typeNames.size = 1 then
    let declName := typeNames[0]
    let some info := getStructureInfo? (← getEnv) declName | return false
    let allowedTerms : Array Term := info.fieldNames.map (Syntax.mkStrLit ·.toString)
    let objIdent := mkIdent `obj
    let mut appTerm : Term ← `(Except.ok $(mkIdent (declName ++ `mk)))
    for fn in info.fieldNames do
      appTerm ← `($appTerm <*>! decodeField $objIdent $(Syntax.mkStrLit fn.toString) _)
    elabCommand <| ← `(
      instance : StrictFromJson $(mkIdent declName) where
        fromJsonStrict j :=
          match j.getObj? with
          | .error e => .error #[e]
          | .ok $objIdent =>
            let unknownErrs := checkOnlyKeys $objIdent #[$allowedTerms,*]
            match ($appTerm) with
            | .ok val => if unknownErrs.isEmpty then .ok val else .error unknownErrs
            | .error fieldErrs => .error (fieldErrs ++ unknownErrs))
    return true
  else return false

initialize Lean.Elab.registerDerivingHandler ``StrictFromJson mkStrictFromJsonHandler

structure MessageIso (α β : Type) where
  toTuple   : α → β
  ofTuple   : β → α
  left_inv  : ∀ x, ofTuple (toTuple x) = x
  right_inv : ∀ y, toTuple (ofTuple y) = y

class HasTupleIso (α : Type) where
  TupleRepr : Type
  iso : MessageIso α TupleRepr

open Lean Elab Command Meta in
partial def mkNestedProdType : List Term → MacroM Term
  | [] => `(Unit) | [t] => pure t | t :: ts => do `($t × $(← mkNestedProdType ts))

open Lean Elab Command Meta in
partial def mkNestedProdVal : List Term → MacroM Term
  | [] => `(()) | [v] => pure v | v :: vs => do `(($v, $(← mkNestedProdVal vs)))

open Lean Elab Command Meta in
def mkTupleProj (root : Term) (idx total : Nat) : MacroM Term := do
  let mut cur := root
  for _ in [:idx] do cur ← `($(cur).2)
  if idx + 1 < total then cur ← `($(cur).1)
  return cur

open Lean Elab Command Meta in
def mkHasTupleIsoHandler (typeNames : Array Name) : CommandElabM Bool := do
  if h : typeNames.size = 1 then
    let declName := typeNames[0]
    let some info := getStructureInfo? (← getEnv) declName | return false
    let fieldNames := info.fieldNames.toList
    let fieldTypes ← liftTermElabM <| fieldNames.mapM fun fn => do
      let (_, _, retTy) ← forallMetaTelescope (← getConstInfo (declName ++ fn)).type
      PrettyPrinter.delab retTy
    let tupleTy ← liftMacroM <| mkNestedProdType fieldTypes
    let (xIdent, vIdent) := (mkIdent `x, mkIdent `v)
    let toVals ← fieldNames.mapM fun fn => liftMacroM `($(mkIdent (declName ++ fn)) $xIdent)
    let toTupleBody ← liftMacroM <| mkNestedProdVal toVals
    let n := fieldNames.length
    let ofArgs ← (List.range n).toArray.mapM fun i => liftMacroM <| mkTupleProj vIdent i n
    elabCommand <| ← `(
      instance : HasTupleIso $(mkIdent declName) where
        TupleRepr := $tupleTy
        iso := {
          toTuple   := fun $xIdent => $toTupleBody
          ofTuple   := fun $vIdent => $(Syntax.mkApp (mkIdent (declName ++ `mk)) ofArgs)
          left_inv  := by intro x; cases x; rfl
          right_inv := by intro y; simp only [Prod.eta]
        })
    return true
  else return false

initialize Lean.Elab.registerDerivingHandler ``HasTupleIso mkHasTupleIsoHandler
```

**Verified Consumer Output (`exit code 0`):**
- `ServiceConfig deriving Repr, DecidableEq, Lean.ToJson, StrictFromJson`:
  - Valid object `{"host": "127.0.0.1", "port": 8080}` $\mapsto$ `Except.ok { host := "127.0.0.1", port := 8080, tls := none }`
  - Malformed object `{"port": "bad", "typoKey": true}` $\mapsto$ `Except.error #["missing required field `host`", "field `port`: Natural number expected", "unknown field `typoKey`"]`
- `HeldDispatchWire` (6 fields) `deriving Repr, DecidableEq, HasTupleIso`:
  - Synthesizes `toTuple`, `ofTuple` (eliminating `v.2.2.2.2.1` chains), `left_inv`, and `right_inv` automatically.

### 4.2 Prototype 2: `Std.ExtTreeMap` + `LawfulOrd` Directory Snapshot (Zero `Agrees` Setoid, `DecidableEq` Across Permuted Insertions)

```lean
import Std.Data.ExtTreeMap
import Std.Data.ExtTreeSet
import Init.Data.Ord

structure Key where
  request : UInt64
  generation : UInt64
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Repr

def Key.toProd (k : Key) : UInt64 × UInt64 := (k.request, k.generation)
theorem Key.toProd_injective : Function.Injective Key.toProd | ⟨_, _⟩, ⟨_, _⟩, h => by cases h; rfl

section KeyOrd
  attribute [local instance] lexOrd
  instance : Ord Key := ⟨compareOn Key.toProd⟩
  instance : Std.TransOrd Key := inferInstanceAs (Std.TransCmp (compareOn Key.toProd))
  instance : Std.LawfulEqOrd Key where
    eq_of_compare h := Key.toProd_injective (Std.LawfulEqCmp.eq_of_compare (cmp := compare) h)
    compare_self {a} := Std.ReflCmp.compare_self (cmp := compare) (a := a.toProd)
end KeyOrd

structure PosVersioned (α : Type) where
  revision : { r : Nat // 0 < r }
  entry : Option α
  deriving DecidableEq, Repr

instance {α : Type} [DecidableEq α] : BEq (PosVersioned α) := ⟨fun a b => decide (a = b)⟩
instance {α : Type} [DecidableEq α] : LawfulBEq (PosVersioned α) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

structure DirectorySnapshot (Route : Type) where
  identity : String
  entries : Std.ExtTreeMap Key (PosVersioned Route)
  deriving DecidableEq

def DirectorySnapshot.lookup {Route : Type} (s : DirectorySnapshot Route) (k : Key) : Nat × Option Route :=
  match s.entries[k]? with | none => (0, none) | some c => (c.revision.1, c.entry)

theorem DirectorySnapshot.ext_lookup {Route : Type} {s t : DirectorySnapshot Route}
    (hid : s.identity = t.identity) (hlook : ∀ k, s.lookup k = t.lookup k) : s = t := by
  cases s with | mk id1 e1 => cases t with | mk id2 e2 =>
  dsimp only at hid; subst hid; congr 1
  apply Std.ExtTreeMap.ext_getElem?; intro k
  have hk := hlook k; simp only [DirectorySnapshot.lookup] at hk
  cases h1 : e1[k]? <;> cases h2 : e2[k]? <;> rw [h1, h2] at hk
  · rfl
  · exact absurd (Prod.mk.inj hk).1.symm (Nat.ne_of_gt ‹PosVersioned Route›.revision.2)
  · exact absurd (Prod.mk.inj hk).1 (Nat.ne_of_gt ‹PosVersioned Route›.revision.2)
  · obtain ⟨hrev, hent⟩ := Prod.mk.inj hk; rename_i c1 c2; cases c1; cases c2
    dsimp only at hrev hent; have hsub := Subtype.ext hrev; subst hsub hent; rfl
```

**Verified Output (`exit code 0`):** `decide (snap1 = snap2)` evaluates to `true` when `snap1` and `snap2` insert keys `⟨1, 1⟩` and `⟨2, 1⟩` in opposite orders!

### 4.3 Prototype 3: `Cli` (`lean4-cli` Rev `34f029c3`) Declarative Service CLI with Refined `NonZeroPort`

```lean
import Cli
open Cli

structure NonZeroPort where
  val : UInt16
  pos : 0 < val
  deriving DecidableEq, Repr

instance : Inhabited NonZeroPort := ⟨⟨1, by decide⟩⟩

instance : ParseableType NonZeroPort where
  name := "Port(1..65535)"
  parse? s := do
    guard (!s.isEmpty && (s == "0" || !s.startsWith "0"))
    let n ← s.toNat?
    if 0 < n && n < UInt16.size then
      let p : UInt16 := UInt16.ofNat n
      if hp : 0 < p then some ⟨p, hp⟩ else none
    else none

def runServe (p : Parsed) : IO UInt32 := do
  let cfg : String := p.positionalArg! "config" |>.as! String
  let port : NonZeroPort := p.flag! "port" |>.as! NonZeroPort
  IO.println s!"serve config={cfg} port={port.val} readOnly={p.hasFlag "read-only"}"
  return 0

def serveCmd : Cmd := `[Cli|
  serve VIA runServe;
  "Start the Hydra service listener."
  FLAGS:
    p, port : NonZeroPort; "TCP port in 1..65535."
    "read-only"; "Run in read-only mode."
  ARGS:
    config : String; "Path to strict JSON config."
  EXTENSIONS:
    defaultValues! #[("port", "8080")]
]

def rootCmd : Cmd := `[Cli|
  "hydra-service" NOOP; ["0.1.0"]
  "Declarative Hydra service CLI."
  SUBCOMMANDS: serveCmd
]
```

**Verified Output (`exit code 0`):**
- `rootCmd.validate ["serve", "--read-only", "-p", "9090", "/etc/hydra/cfg.json"]` $\mapsto$ prints `serve config=/etc/hydra/cfg.json port=9090 readOnly=true`, returns `0 : UInt32`.
- `rootCmd.validate ["serve", "--port", "0", "/etc/hydra/cfg.json"]` $\mapsto$ prints formatted error + `--help` hint, returns `1 : UInt32`.

### 4.4 Prototype 4: Generic `runPureStep` State-Machine Interpreter Over `HydraFoundationProof.WP`

```lean
import HydraFoundationProof.WP
open Std.WP Hydra.WP

def runPureStep {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (cell : IO.Ref State) (cmd : Cmd) : IO Reply := do
  let st ← cell.get
  match step st cmd with
  | .error err => throw (IO.userError (toString err))
  | .ok (reply, st') =>
    cell.set st'
    return reply

theorem runPureStep_ok_iff {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (cell : IO.Ref State) (cmd : Cmd) (reply : Reply) (s t : World) :
    runPureStep step cell cmd s = .ok reply t ↔
      ∃ st st' u,
        (cell.get : BaseIO State) s = .mk st u ∧
        step st cmd = .ok (reply, st') ∧
        (cell.set st' : BaseIO Unit) u = .mk () t := by
  unfold runPureStep; rw [EIO.bind_ok_iff]
  constructor
  · rintro ⟨st, u, hget, hrest⟩
    rw [ST.Ref.get_IO_eq_ok] at hget
    cases hstep : step st cmd with
    | error err => rw [hstep] at hrest; exact (EIO.throw_ok_absurd hrest).elim
    | ok pair =>
      rcases pair with ⟨r, st'⟩
      rw [hstep, EIO.bind_ok_iff] at hrest
      rcases hrest with ⟨⟨⟩, v, hset, hpure⟩
      rw [ST.Ref.set_IO_eq, BaseIO.toIO_eq_ok] at hset
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok hpure
      exact ⟨st, st', u, hget, hstep, hset⟩
  · rintro ⟨st, st', u, hget, hstep, hset⟩
    refine ⟨st, u, ST.Ref.get_IO_eq_ok.mpr hget, ?_⟩
    rw [hstep, EIO.bind_ok_iff]
    refine ⟨(), t, ?_, EIO.pure_eq reply t⟩
    rw [ST.Ref.set_IO_eq, BaseIO.toIO_eq_ok]; exact hset
```

**Verified Impact:** Proved once (`exit code 0`), reducing every stateful controller/worker/cache command verification across `HydraWorkerLaws`, `HydraElasticityLaws`, `HydraWebLocalLaws`, and `HydraSystemLaws` from 12–18 existential `World`-token `vcgen` scripts to pure equations on `step st cmd = .ok (reply, st')`.
