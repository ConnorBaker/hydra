# Hydra Lean `v4.38.0-rc1` / `v4.38.0-rc2` & `mathlib4@v4.38.0-rc1` Migration Guide

**Scope & Baseline:**
- Hydra currently targets the toolchain pinned in `lean-toolchain` (`v4.37.1`) and `lean-beam` (`packaging/lean/beam.nix`), evaluating a future upgrade to **`leanprover/lean4@v4.38.0-rc1`** (`4b0b4e96`, 2026-12-17) / **`v4.38.0-rc2`** (`f0762daa`, 2026-12-19, adding `#17275`, `#17288`, `#17299` over `rc1`) and **`mathlib4@v4.38.0-rc1`**.
- `lakefile.toml` and `packaging/lean/workspace.nix` set `warningAsError = true` globally across all `packages/` and `services/`. **Any deprecation warning is a build failure.**

---

## Executive Summary & Risk Matrix

| Area | Risk | Impact | Primary Affected Files / Packages |
|---|---|---|---|
| **Upstream stack readiness** (`verso-blueprint`, `loogle`, `lean-grpc`, `verso-slides`) | **HIGH (Blocker)** | `mathlib4`, `cslib`, `verso`, `batteries`, `subverso`, & `lean-vir` `main` now support `4.38`; `verso-blueprint` HEAD still pins `v4.37.0-rc2` & old `lean_vir` | `lake-manifest.json`, `packaging/lean/dependencies.nix`, `packaging/patches/` |
| **`Std.WP` unbundling & `vcgen` changes** (`#16621`, `#16640`, `#16587`) | **HIGH (Build Failure)** | `HydraFoundationProof/WP.lean` fails to elaborate (`WPMonad` / `WPConjunctive` fields removed/deprecated); `vcgen` conjunction-splitting may break `JointRealizationConsumer.lean` | `packages/foundation/proof/HydraFoundationProof/WP.lean`, `packages/control/queue/laws/HydraQueueLaws/JointRealizationConsumer.lean` |
| **`native_decide` opt-in requirement** (`#16693`) | **HIGH (Build Failure)** | Hard error without `trustEvalAsAxioms = true` in `VersoBlueprint` core lib and `lean-grpc/Proofs/*` | `.lake/packages/VersoBlueprint/src/VersoBlueprint/Lib/HtmlId.lean:14`, `.lake/packages/lean-grpc/Proofs/*.lean` |
| **`Lean.collectAxioms` under `module`** (`#17137`, `#15556`) | **HIGH (Runtime/Elab Failure)** | Default `onUnresolved := .error` throws on imported theorem/non-exposed bodies | `docs/manual/HydraDocs/Publishing/Formula.lean:18`, `.lake/packages/VersoBlueprint/src/VersoBlueprint/{SorryAnalysis,Validation/Lean}.lean` |
| **`Lean.Literal.byteArrayVal`** (`#16917`) | **HIGH (Build Failure)** | Non-exhaustive pattern match on `Lean.Literal` in `VersoBlueprint` | `.lake/packages/VersoBlueprint/src/VersoBlueprint/{Docstring/Canonical.lean:111-112, Validation/Semantic.lean:44-45}` |
| **`Lean.IR.Expr.{fap,pap}` new `mod : Name` field** (`#16966`) | **Fixed on `lean-vir` `main`** | Old tag `v4.37.0-rc1` had 5 arity mismatches, all now fixed upstream on `leanprover/lean-vir` `main` (and `fix/interpreter-ownership-438`) | `lean_vir/{tools/ExportSurfaceGraph.lean, Vir/Infoview/Package.lean, Vir/Compiler/IRDependencies.lean, Vir/GeneratePackage/{Emit,Inputs}.lean}` |
| **`Mathlib` `ScottContinuous` -> `UpperScottContinuous`** (`mathlib4#45802`) | **Already Fixed in `v4.37.1`** | Deprecated alias already landed in `mathlib4@v4.37.1`; `FiniteSupport.lean` & `HydraV2.lean` already migrated to `UpperScottContinuous` | `HydraSemantics/FiniteSupport.lean`, `docs/history/HydraV2.lean` |
| **`Mathlib` `public import` -> private `import` pruning** (`mathlib4#46228`) | **MEDIUM** | Potential missing transitive symbols in Hydra proof files importing 9 pruned Mathlib modules | `Mathlib.{Data.List.Chain, Data.Set.Operations, Data.Set.Prod, Data.Fintype.Basic, Data.Nat.Pairing, Algebra.Order.Ring.Int, Algebra.Order.BigOperators.Group.Finset, Algebra.BigOperators.Group.List.Basic, Topology.Constructions}` |
| **Graceful `libuv` shutdown & `IO.Process.exit`** (`#16701`, `#17208`) | **LOW–MEDIUM** | Changes exit timing (`gracePeriodMs := 2000`), `IO.Error.isCanceled` on shutdown, opportunity to replace `IO.Process.forceExit 0` | `packages/gateways/web/implementations/local/HydraWebLocal/Command.lean:64`, `HydraTransport/Grpc.lean:58-78`, `lean-tests/` crash tests, `AsyncTlsLoopback.lean:136` |
| **`do` elaborator `mut` shadowing & nested `(← ...)`** (`#17214`, `#17206`) | **LOW (Clean)** | Full codebase & `lean-grpc` audit found **0** breaking sites | Audited all candidate sites + full repo |

---

## 1. Breaking Changes Audit (`Lean v4.38.0-rc1` / `v4.38.0-rc2`)

### 1.1 `#17137` & `#15556`: `Lean.collectAxioms` under `module` & Removed `.olean` Axiom Cache
In `v4.38.0-rc1` (`src/Lean/Util/CollectAxioms.lean`), `#15556` removes axiom data from `.olean` files, and `#17137` changes `collectAxioms` to:
```lean
public def collectAxioms [Monad m] [MonadEnv m] [MonadLog m] [MonadOptions m] [MonadLiftT IO m]
    (constName : Name) (onUnresolved : CollectAxioms.OnUnresolved := .error) : m (Array Name)
```
where `CollectAxioms.OnUnresolved` has constructors `| error | interactive | ignore`. Under the `module` system, imported theorems and non-exposed definitions appear as `.axiomInfo _` without loaded bodies, so default `onUnresolved := .error` **throws an error**.

- **`docs/manual/HydraDocs/Publishing/Formula.lean:18`** (**HIGH — breaks**):
  ```lean
  for axiomName in ← collectAxioms proof do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
      throwError "{proof} depends on {axiomName}"
  ```
  - **Fix guidance:** `#17137` notes that `.interactive` *"must not influence elaboration: Lake does not rebuild a module when the proofs of its imports change, so anything derived from the result would not be invalidated."* Inside Nix manual builds (`docs/manual/package.nix`), `lake exe vbp build` runs against prebuilt `.lake/packages`. If `Formula.lean` only needs to guard against local/exposed axioms (relying on `VersoBlueprint`'s `SorryAnalysis` for imported proof verification), pass `(onUnresolved := .ignore)`. Otherwise evaluate `.interactive` with Nix invalidation caveats or delegate to `VersoBlueprint`'s `SorryInspection`.
- **`.lake/packages/VersoBlueprint/src/VersoBlueprint/SorryAnalysis.lean:141`** (**HIGH — breaks**):
  `collectAxioms name` is called inside the `| .axiomInfo _` branch (`inspectDeclaration`), where imported theorems under `module` appear as `.axiomInfo _`. Must pass `(onUnresolved := .ignore)` (`SorryAnalysis` separately inspects `ConstantInfo.originalKind` and imported modules).
- **`.lake/packages/VersoBlueprint/src/VersoBlueprint/Validation/Lean.lean:190, 254`** (**HIGH — breaks**):
  Both `checkDeclaration` and `checkExpected` call `collectAxioms`; pass `onUnresolved := .interactive` (or `.ignore` where `lake collect-axioms` is unavailable).
- **Note on `#eval` (`#15556`):** `#eval` no longer detects `sorry` in proofs of imported declarations. Does not affect Hydra runtime/builds.

### 1.2 `#17214` & `#17206`: `do` Elaborator `mut` Shadowing & Nested `(← ...)` / `finally` Checks
- `#17214` rejects shadowing a `mut` variable in `let rec x`, `fun x => do← …` forwarder binders, `if h :`, `while h :`, `match h :`, `for h :`, and `(eq := h)` of `let`/`have`.
- `#17206` propagates `mut` reassignments, `return`, `break`, and `continue` inside nested `(← ...)` in `if`/`match`/`for`/`try`, and forbids `mut` reassignment inside nested actions `(← ...)` within `finally`.
- **Audit result:** Scanned all Hydra sources and `.lake/packages/lean-grpc/` — **0** offending patterns (`JobsetRunRegistry/Grpc.lean:168-175`, `lean-grpc/Grpc/Grpclb.lean:92-95`, `lean-grpc/H2/Connection.lean:332-360`, and all 36 `finally` blocks with nested `(← ...)` are clean).

### 1.3 `#16640`, `#16621`, `#16587`, `#16600`: `Std.WP` & `vcgen`
Inspection of `src/Std/WP/{Basic,Conjunctive,Monad/Basic,Monad/Conjunctive,Triple/Basic}.lean` in `leanprover/lean4@v4.38.0-rc1`:

1. **`packages/foundation/proof/HydraFoundationProof/WP.lean`** (**HIGH — WILL NOT COMPILE**):
   - **Lines 79–90, 113–123, 141–150 (`WPMonad`):** Under `#16621`, `WPMonad` is deprecated (`use [MonadicWP m Pred EPosts] [MonadicWP.IsLaxDistrib m]`) and abbreviates `MonadicWP` (which only has `toWP`). `pure_le_wp_pure` and `bind_le_wp_bind` moved into `MonadicWP.IsLaxDistrib` (`pure_le`, `bind_le`) / `MonadicWP.IsDistrib` (`trans_pure`, `trans_bind`).
   - **Lines 92–95, 125–128, 152–156 (`WPConjunctive`):** Deprecated alias for `WP.IsConjunctive` (`PredTrans.IsConjunctive`), whose field is `meet_apply_le`, not `wp_meet_wp_le`.
   - **Lines 430–434, 455–461 (`Spec.monadLift_refl`, `Spec.discard`) & lines 366–374, 464–521 (`Spec.tryFinally`, `Spec.list_mapM`, `Spec.array_mapM`, `Spec.read_MonadReader_ReaderT`), plus `packages/foundation/proof/HydraFoundationProof/Mutex.lean:211–249, 374–382` (`AtomicT` WP instances & `Spec.monadLift_AtomicT`):** Update `[Assertion ...] [WPMonad ...]` and `WPMonad.map_le_wp_map` to `[PartialOrder ...] [MonadicWP ...] [MonadicWP.IsLaxDistrib ...]` and `MonadicWP.wp_le_wp_map`.
   - **Migration hygiene:** Keeping Wave 6 `Std.WP` proofs routed through `HydraFoundationProof.WP` instances and `Spec.*` helpers localizes `#16621` changes primarily to `WP.lean` and `Mutex.lean`.
2. **`#16640` (`wp_monotone*` -> `wp_mono*`):** **0** direct references in Hydra.
3. **`#16587` (`vcgen` hypothesis simplification):**
   `#16587` splits conjunction hypotheses `a ∧ b` into separate hypotheses and substitutes equalities `x = t` eagerly.
   - `packages/control/queue/laws/HydraQueueLaws/JointRealizationConsumer.lean` (lines `83, 123, 133, 165` use `‹_›` placeholders, already hardened against atomic `‹accepts ... = true›` splitting) and `HydraQueuePostgresLaws/NamedRealizationConsumer/Execution.lean` use `vcgen`; `0` `‹[^›]*∧[^›]*›` conjunct backtick patterns remain across `packages/`, `services/`, `docs/`, and `lean-tests/` (`BuildDecisions.lean` was also cleaned in Wave 6). Re-verify once `WP.lean` and `Mutex.lean` are migrated.

### 1.4 `#16701` & `#17208`: Graceful `libuv` Shutdown, `IO.Process.exit`, and `IO.Error.isCanceled`
In `v4.38.0`, returning from `main` or calling `IO.Process.exit` (which gains `gracePeriodMs : UInt32 := 2000`) waits up to 2s for pending TCP/UDP writes and TCP shutdowns, then cancels remaining pending libuv operations with an error satisfying `IO.Error.isCanceled` before finalizing `task_manager`:
- **`HydraWebLocal/Command.lean:64`:** Can evaluate replacing `IO.Process.forceExit 0` once tested against `RemoteService.withAdmission`'s `2000ms` cancel loop (`packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/Remote/Gateway.lean:376-386`).
- **`HydraTransport/Grpc.lean:58-78` & `lean-grpc/H2/Server.lean:272-288`:** Guard `!cause.isCanceled` in accept loops so graceful shutdown does not log spurious `conn error:` messages. (`HydraWorkerMain.lean` background `reconciliation` cleanup has already been aligned to `IO.cancel` + `discard (IO.wait ...)`.)
- **`docs/manual/HydraDocs/Publishing/OpenObligations.lean:24`:** Migrate `Verso.Output.Html` → `Lean.Data.Html` when bumping to `v4.38`/`Verso` (not yet in `v4.37.1`).
- **`AsyncTlsLoopback.lean:136`:** Pass `(gracePeriodMs := 0)` if instantaneous test exit is desired.

### 1.5 Other `v4.38.0` Breaking Changes Audit
- **`#16693` (`native_decide` opt-in `trustEvalAsAxioms`):** **0** occurrences in Hydra proper (`bv_decide` opted out). **Breaks** `.lake/packages/VersoBlueprint/src/VersoBlueprint/Lib/HtmlId.lean:14` (`hexDigits_size`) and `.lake/packages/lean-grpc/Proofs/*` (~48 proofs, excluded from Hydra's `prebuilt.nix` production closure).
- **`#16917` (`Literal.byteArrayVal`):** Breaks exhaustive `match` on `Lean.Literal` in `VersoBlueprint/Docstring/Canonical.lean:111-112` and `Validation/Semantic.lean:44-45`.
- **`#16966` (`Lean.IR.Expr.{fap,pap}` new `mod : Name` field):** Broke older `lean_vir` revisions (`v4.37.0-rc1`) at 5 sites; **now fixed upstream on `leanprover/lean-vir` `main`** (wildcard patterns in `ExportSurfaceGraph.lean`, `Vir/Infoview/Package.lean`, `Vir/Compiler/IRDependencies.lean`, `Vir/GeneratePackage/Emit.lean`, arity dispatch in `Vir/GeneratePackage/Inputs.lean`, plus `#347` for Lean 4.38 `object.cpp` / libuv headers). `packaging/lean/{build,interface}.nix` already copy `*.ir*`.
- **Clean surfaces (0 hits):** `#17114`, `#16933`, `#16606`, `#16720`, `#17130`/`#17131`/`#17101`, `#16577`, `#17106`/`#17176`/`#16595`/`#16637`.

---

## 2. `mathlib4` Diff Impact (`v4.37.1` → `v4.38.0-rc1`)

1. **`ScottContinuous` → `UpperScottContinuous` (`mathlib4#45802`):** Already landed in `mathlib4@v4.37.1`; `HydraSemantics/FiniteSupport.lean` and `docs/history/HydraV2.lean` have already been updated.
2. **`public import` → private `import` pruning (`mathlib4#46228`, `c47f9ad9`):**
   Nine imported Mathlib modules pruned transitive `public import`s: `Mathlib.Data.List.Chain`, `Mathlib.Data.Set.Operations`, `Mathlib.Data.Set.Prod`, `Mathlib.Data.Fintype.Basic`, `Mathlib.Data.Nat.Pairing`, `Mathlib.Algebra.Order.Ring.Int`, `Mathlib.Algebra.Order.BigOperators.Group.Finset`, `Mathlib.Algebra.BigOperators.Group.List.Basic`, and `Mathlib.Topology.Constructions`. Any proof relying transitively on dropped modules will need direct `import`s + `packaging/LeanImports.lean --update-imports`.
3. **Clean checks (0 hits):** `Nat.strong_induction_on` (`#41540` — `ShardAuthority/Refinement.lean:386` already uses `| ind n ih =>`), `#46375`, `#46673`, `#46544`, `#46828`, `#46547`, `#45861`.

---

## 3. Feature & Performance Opportunities in `v4.38.0`

1. **`#16917` Native `b"..."` Byte-Array Literals (`Literal.byteArrayVal`):** $O(1)$ kernel `size`/`getAsNat!`, linear equality reduction, `simp`/`cases`/`grind` support; also lets `lean-grpc/Proofs/*` replace `native_decide` with `decide`. Useful across `lean-grpc/{H2/Preface.lean:12, Grpc/Compression.lean:61, Proofs/*}` and 20+ Hydra `lean-tests/` byte fixtures + `PlausibleProperties.lean:89-90`.
2. **`#16763`, `#17030`, `#16765` `ByteArray` LE Primitives, `replicate`, & `shrink`:** Replace manual byte-shift helpers in `lean-grpc/{Bytes/BE.lean, Grpc/Compression.lean, Proto/Wire.lean}` with `ugetUInt{16,32,64}LE` / `usetUInt*LE`; replace `ByteArray.mk (Array.replicate ...)` across 25+ tests with `ByteArray.replicate`; use `ByteArray.shrink` in buffer pooling.
3. **`#16759` `Std.HashSet.markLinear` + `LEAN_ABORT_ON_NONLINEAR`:** Assert zero-copy linear hash-set ownership in tests for `HydraFoundation/Distinct.lean`, `JobsetRunRegistry/Grpc.lean:287-294`, and `HydraPlacementApi/Snapshot/Basic.lean:84,123`.
4. **`#17019` Faster Derived `Hashable`:** Automatically accelerates `ExecutorDirectory.lean:35`, `PhaseProfile.lean:43,49`, `Delegation.lean:51`, `PhaseTelemetry/Metric.lean:18`.
5. **Solver & Elaborator Speedups (`#16985`, `#16989`, `#16603`):** Linear-time `grind` order solver on bounded integers, faster numeral E-matching, and linear `do` elaboration.
6. **Lake & Nix Hygiene (`#17195`, `#17094`, `#16961`, `#15556`, `#16740`):** `.olean` axiom removal reduces incremental Nix rebuilds; `#17094` removes absolute paths in linter warnings; `#16961` sorts module globs deterministically; `#16740` adds `lake --sandbox`.

---

## 4. Upstream Dependency Readiness Matrix

| Dependency | `v4.38.0-rc1` Status | `v4.38.0-rc2` Status |
|---|---|---|
| `leanprover/lean4` | Tagged `v4.38.0-rc1` | Tagged `v4.38.0-rc2` (note open upstream `v4.38.0` issues `#17307` `lia`/`Nat.ble_eq`, `#17306` pattern-ref `.olean` invalidation, `#17305` `realizeConst`) |
| `lean-beam` (`packaging/lean/beam.nix`) | **READY** — `main` targets `v4.38.0-rc1` (also bundled in `lean4` tarball via `#16915`) | Ready (note open PR `#254` snapshot identity; open issue `#459` eval memory limit) |
| `mathlib4` (`lake-manifest.json`) | **READY** — tagged `v4.38.0-rc1` | **READY** — tagged `v4.38.0-rc2` (`#47570`) |
| `batteries`, `aesop`, `quote4`, `plausible`, `import-graph`, `LeanSearchClient`, `repl`, `cslib`, `verso`, `verso-slides`, `subverso`, `illuminate`, `lean4-cli`, `ProofWidgets4` | **READY** — tagged `v4.38.0-rc1` | **READY** — all tagged `v4.38.0-rc2` (`subverso` `verso-v4.38.0-rc2`; `ProofWidgets4` `main` targets `v4.38.0-rc2`) |
| `lean_vir` (`lake-manifest.json`) | **READY ON `main`** — `leanprover/lean-vir` `main` fixed all 5 `#16966` sites + `#347` libuv/WASI (`v4.37.0-rc1` pin is still broken) | Same (`fix/interpreter-ownership-438` branch active) |
| `verso-blueprint` (`lake-manifest.json`) | **BLOCKED** — `HEAD` still pins `v4.37.0-rc2` & old `lean_vir`, and lacks `#16693` (`HtmlId.lean:15-16`), `#17137` (`SorryAnalysis.lean:293`, `Validation/Lean.lean:194,272`), `#16917` (`Canonical.lean:111-112`, `Semantic.lean:44-46`) patches; note upstream `HEAD` also retired `vbp check` (`#654`) | Same |
| `loogle` (`lake-manifest.json`) | **TEST REQUIRED** — `master` still targets `v4.30.0-rc1` (`bump-mathlib` branch unmerged, recent work only in `server.py`) | Same |
| `lean-grpc` (`lake-manifest.json`) | **CORE READY / PROOFS BLOCKED** — `main` on `v4.32.1`, `0` open PRs; `Proofs/*` blocked on `#16693`; `AsyncTlsLoopback.lean:136` timing | Same |

## 5. Migration Checklist (`v4.37.1` → `v4.38.0-rc2`)

1. Track upstream `verso-blueprint` `v4.38.0-rc2` adoption (and `#654` removal of `vbp check` vs `vbp build`), or patch `VersoBlueprint` (`#16693`, `#17137`, `#16917`) and bump `lean_vir` to `leanprover/lean-vir` `main` (which already includes `#16966` and `#347` fixes). Watch open `lean4` `4.38` issues (`#17307`, `#17306`, `#17305`) before final cutover.
2. Update `lean-toolchain`, `packaging/lean/toolchain.nix`, `lakefile.toml`, `lake-manifest.json` (`mathlib`, `cslib`, `verso`, `batteries`, `repl`, etc. to `v4.38.0-rc2`), and `packaging/lean/dependencies.nix` hashes (`packaging/lean/beam.nix` can also transition to bundled toolchain binaries once `#16915` is used directly).
3. Update `packages/foundation/proof/HydraFoundationProof/WP.lean` (`MonadicWP` + `MonadicWP.IsLaxDistrib` / `WP.IsConjunctive` / `PartialOrder`), adjust any `‹_ ∧ _›` matches in `JointRealizationConsumer.lean` / `-laws` affected by `#16587`, update `docs/manual/HydraDocs/Publishing/Formula.lean:18` `collectAxioms`, and add direct Mathlib imports pruned by `mathlib4#46228`.
4. Run full verification (`LeanImports.lean --update-imports && --check`, `vbp build`/`check`, `check-blueprint-graph.cjs`, `check-isolation.py`, `loogle`, and Nix VM checks) before adopting optional `#16917`/`#16763`/`#16765`/`#16759`/`#16701` cleanups.
