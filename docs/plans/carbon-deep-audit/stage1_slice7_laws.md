# Stage 1 Deep Denotational & Lean 4.37.1 Derivation Audit — Slice 7 (Laws: Compute Evaluation, Metering, Placement, Planning, Worker)

**Scope:** 85 Lean law files across 15 law package directories under `packages/compute/{evaluation,metering,placement,planning,worker}/` (23,726 LOC manifest target).
**Guiding Frame:** Conal Elliott's Denotational Design (`reasoning-and-design-guidance.md`) + Pinned Upstream Reuse (`Mathlib`, `Batteries`, `Cslib`, `Std` (`TreeMap`/`TreeSet`/`Do`/`WP`), `Qq`, `Aesop`, `Plausible`, Lean 4 `deriving`/macros/elaborators) + Ground-Truth Public Exposure Audit (`laws_exposure_index.txt`).

---

## 1. `packages/compute/evaluation/implementations/grpc-laws` (5 files, 1,397 LOC)

**Files read in full:**
- `HydraEvaluationRpcLaws/LargeRecordTransport.lean` (73 LOC)
- `HydraEvaluationRpcLaws/Page/Observation.lean` (324 LOC)
- `HydraEvaluationRpcLaws/ReportRanges/Fallback.lean` (339 LOC)
- `HydraEvaluationRpcLaws/ReportRanges/Origin.lean` (134 LOC)
- `HydraEvaluationRpcLaws/ReportRanges/Serving.lean` (527 LOC)

### 1.1 Incorrectly Exposed / Dead Public Proof Surface
- **`LargeRecordTransport.lean:28` (`Pull.assembled_protected`, `NO_EXT_PKG,NO_OTHER_FILE | ext=0`):** Conjunctive paste-up wrapper combining `Calls.assembled` (`Origin.lean:119`) with `Pull.Protected.record` and `Pull.Protected.marker` (`Origin.lean:77-84`). Because `Origin.lean:73-84` marked `at_cut`, `Pull.Protected.record`, and `Pull.Protected.marker` `private`, `LargeRecordTransport.lean:48-68` literally copy-pastes those 21 lines of proof verbatim.
- **`Page/Observation.lean:156, 203` (`RequestCodec`, `ReplyCodec`, both `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`):** Exposed as ad-hoc external hypotheses threaded into `recorded` (`L166`), `paired` (`L241`), and `Selected` (`L290`) instead of proving the `PageWire` codec round-trip once via derived `MessageIso`.
- **`ReportRanges/Fallback.lean:40, 111, 271` (`Exhausted` [`NO_BP`], `UsesClient` [`NO_BP,NO_EXT_PKG | ext=0`], `Ranged` [`NO_BP`]):** `UsesClient` (`L111-118`) exposes an operational closure equality (`read = fun offset => (do ...).run ⟨endpoint, deadline, authority⟩`) in the public specification surface.
- **`ReportRanges/Serving.lean` (`PairedSlice` [`L87`], `DecodedBlob` [`L104`], `decodeBlobPayload_ok` [`L108`], `PairedBlob` [`L131`], `BlobMatch` [`L145`], `BlobRefusal` [`L162`], `OpenSource.openRead` [`L262`], `TerminalRange.frag` [`L299`], plus 4x `associated` [`L224, L257, L322, L366`]):**
  - `BlobRefusal` (`L162`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`) and `TerminalRange.Refusal` (`L312`) and `TerminalRange.Interrupted` (`L328`) are completely dead operational predicates with zero callers anywhere in the repository or Blueprint.
  - `PairedSlice`, `DecodedBlob`, `PairedBlob`, `BlobMatch`, `openRead`, `frag` have zero Blueprint and zero cross-package callers.

### 1.2 Conal Rule 9 Violations ("Prove meaning, not properties")
- **Manual `ReaderT`/`ExceptT`/`EIO`/`Lean.Loop` operational unrolling (~900 LOC):**
  - `Page/Observation.lean:41-131` (`extracted`, `readPageAtAuthority_ok`, `callRead_of_first`, `decodePageReplyM_run`, `ordinary`), `Fallback.lean:52-109, 141-245` (`loop`, `readM_lift_bind`, `recovered`, `selected_ok`, `client_callback_eq`, `readRanges_eq_pullM`), and `Serving.lean:47-189, 265-290, 415-516` manually unpack `ReaderT.run`, `ExceptT.run`, `EIO.bind_ok`, `Lean.Loop.forIn_eq_of_monadTail`, and `World` tokens (`s t u v w a b`).
  - **Root cause 1:** `BlobQuery` / `BlobPayload` is an unindexed 4-arm sum with runtime tag matching (`if wire.kind == query.wireKind`, `let .report chunk := payload | throw ...`) rather than an indexed GADT `BlobQuery : Header → Seal → Type` paired with a derived protobuf `MessageIso`.
  - **Root cause 2:** The halving page-limit fallback (`Fallback.lean:40-109`) is verified over raw `IO` world tokens instead of factoring out a pure/monadic `retryHalving` combinator (`MonadExcept`) and proving its one-line homomorphism to `readRanges`.

### 1.3 Monomorphized / Parallel Proof Clones
- **4-way `BlobQuery` clone in `Serving.lean` (`L193-526`):** `Chunk`, `OpenSource`, `TerminalRange`, and `RecordRange` each clone `Decoded`, `Paired`, `Slices`/`Fits`, `fits`/`checked`, and `associated`. Indexing `BlobQuery` collapses all four namespaces into `Qualified.associated_blob`.
- **Repeated `_root_.Grpc.Server.methods.back?` proof (`Observation.lean:150-175`, `Serving.lean:74-84`):** Cloned across `HydraEvaluationRpcLaws`, `HydraPlacementRpcLaws`, and `HydraWorkerRpcLaws` (see Packages 8 & 12) instead of a single route-registration lookup lemma in `HydraTransportLaws`.
- **Duplicated journal-cut indexing (`LargeRecordTransport.lean:48-68` vs `Origin.lean:73-84`):** Exact 21-line proof clone.

### 1.4 Mathlib / CSLib / Batteries / Std Replacements
- **`Std.Do` (`WPMonad` + `@[spec]` for `ReadM = ReaderT ReadEnv (ExceptT ReadError IO)`):** Eliminates `readM_lift_bind`, `then_ok`, `bind_ok`, `run_const_mk`, `pullM_congr`, `bind_congr_fst`, `retry_congr`, `callBlobM_run_eq`, and `try_callBlobM_ok`.
- **Derived `MessageIso` / `LawfulCodec` on protobuf messages:** Eliminates `RequestCodec`, `ReplyCodec`, `extracted`, and `decodeBlobPayload_ok`.

### 1.5 Quantified LOC Collapse (`evaluation/implementations/grpc-laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `LargeRecordTransport.lean` | 73 | 20 | -53 | Reuse `Origin.Pull.Protected.{record,marker}` + `Calls.assembled` |
| `Page/Observation.lean` | 324 | 95 | -229 | `Std.Do` `@[spec]` on `ReadM` + derived `PageWire` `MessageIso` (drops `RequestCodec`/`ReplyCodec`) |
| `ReportRanges/Fallback.lean` | 339 | 90 | -249 | Pure/polymorphic `retryHalving` lemma + `Std.Do` `ReadM` specs (drops `UsesClient` operational plumbing) |
| `ReportRanges/Origin.lean` | 134 | 80 | -54 | Partitioned list/slice homomorphism over `RecordField` |
| `ReportRanges/Serving.lean` | 527 | 145 | -382 | Indexed `BlobQuery` family collapses 4 cloned namespaces + delete dead `BlobRefusal`/`Interrupted` |
| **Package Total** | **1,397** | **430** | **-967** | **-69.2%** |

---

## 2. `packages/compute/evaluation/implementations/linux-laws` (2 files, 937 LOC)

**Files read in full:**
- `HydraEvaluationLinuxLaws/Runtime/ManagedIets/Replay.lean` (576 LOC)
- `HydraEvaluationLinuxLaws/Runtime/ManagedIets/Telemetry/Report.lean` (361 LOC)

### 2.1 Incorrectly Exposed / Dead Public Proof Surface
- **Self-referential executable `IO` functions defined inside `-laws`!**
  - `Telemetry/Report.lean` defines executable `IO` and checker functions inside the law package: `Segment.verify` (`L41`), `Segment.reopen : IO ...` (`L55`), `Segment.cpuWithin` (`L97`), `Segment.auditCpu` (`L181`), `Segment.reopenCpu : IO (Option Nat)` (`L191`), `Telemetry.history` (`L209`), and `ExitClaim.reportSample : IO ...` (`L245`), and then spends the rest of the file (`Segment.reopened` `L70`, `ExitClaim.sampled` `L293`, `Segment.reopenCpu_audited` `L322` [`NO_EXT_PKG,NO_OTHER_FILE`]) proving `vcgen` triples *about those law-defined functions*! Zero production runtime functions are verified by `reopened`, `sampled`, or `reopenCpu_audited`.
  - `Replay.lean` similarly defines `ExitClaim.forwarded : IO.FS.Handle → IO.FS.Stream → IO Nat` (`L128`), `ArchiveObserved` (`L210`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`), `Permits` (`L326`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`), `Stopped` (`L344`, `NO_BP`), `Acknowledged` (`L363`, `NO_BP`), `Authority.seal_acknowledged` (`L477`, `NO_EXT_PKG,NO_OTHER_FILE`), `Authority.ReplyAt` (`L508`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`), and `Authority.two_owners` (`L548`, `NO_EXT_PKG,NO_OTHER_FILE`).
- **Operational SQLite/BaseIO internals leaked into public theorem types:**
  - `Authority.ReplyAt` (`Replay.lean:508-515`) hardcodes SQLite SQL transaction strings (`"created" | "replayed" | "conflict"`), `SQLiteJournal.beginSql`, and `(IO.mkRef (none : Observer) y).state` in a public declaration.
  - `Authority.admission`, `Authority.seal_acknowledged`, `Authority.sealed`, and `Authority.two_owners` (`Replay.lean:461-565`) all leak `(IO.mkRef (none : Option (Task (Except IO.Error Unit))) y).state` into their public theorem statements.

### 2.2 Conal Rule 9 Violations ("Prove meaning, not properties")
- **Rule 3 & Rule 9 violation (self-referential `IO` scaffolding in `Telemetry/Report.lean`):** Instead of stating the denotation of a telemetry segment as a pure interval refinement and checking production `HydraEvaluationLinux.ManagedIets.Telemetry` functions against it, `Report.lean` writes 7 new `Option`/`IO` procedures in the law file and runs `vcgen` on them.
- **Unfactored `SQLiteJournal` + `BaseIO` operational proof in `Replay.lean:273-575`:** `Detached.execute` is verified directly against `SQLiteJournal.openProtected`, `SQLiteJournal.withAdmission`, `ST.Ref.get`, and `BaseIO.bind_eq` (~300 LOC) rather than parameterizing detached execution over `Journal.StoreM` and composing with a single `SQLiteJournal` homomorphism.
- **JSON codec hypothesis punting (`Replay.lean:180, 198`):** `attributed` and `completed` take `(codec : ∀ n z, c.Issued n z s t → c.Recorded n z (c.payload n z))` as an unproved hypothesis because `CommandExit` lacks a derived lawful JSON codec (and encodes `source : ByteArray` as `Array Nat` via `source.data.map UInt8.toNat` at `L78, 290, 319`).

### 2.3 Monomorphized / Parallel Proof Clones
- `Authority.sealed` (`Replay.lean:495-502`) is a trivial projection dropping the third conjunct of `Authority.seal_acknowledged` (`L477-491`), while `Authority.admission` (`L461-470`) and `Authority.seal_acknowledged` both unpack private `owner` (`L432-455`).

### 2.4 Mathlib / CSLib / Batteries / Std Replacements
- **`Mathlib.Order.Interval.Set.Basic` (`Set.Icc`):** Replaces custom `CpuBrackets`, `CpuBand`, `CpuBand.Contains`, `CpuBand.Before`, `CpuBand.Bounds`, and `CpuBand.intervals` (`Telemetry/Report.lean:85-162`) with standard interval containment `t ∈ Set.Icc b.before b.after` and monotone interval differences.

### 2.5 Quantified LOC Collapse (`evaluation/implementations/linux-laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `Runtime/ManagedIets/Replay.lean` | 576 | 210 | -366 | Factor over abstract `Journal.StoreM` + derived `CommandExit` JSON round-trip + hide `IO.mkRef` internals |
| `Runtime/ManagedIets/Telemetry/Report.lean` | 361 | 95 | -266 | Remove self-referential law-only `IO` wrappers (`reopen`/`reopenCpu`/`reportSample`); use `Set.Icc` for `CpuBand.intervals` |
| **Package Total** | **937** | **305** | **-632** | **-67.4%** |

---

## 3. `packages/compute/evaluation/implementations/nix-cache-laws` (3 files, 184 LOC)

**Files read in full:**
- `HydraEvaluationNixCacheLaws/InputStaging.lean` (14 LOC)
- `HydraEvaluationNixCacheLaws/ManagedIets/JoinReceipt.lean` (122 LOC)
- `HydraEvaluationNixCacheLaws/Profiles.lean` (48 LOC)

### 3.1 Incorrectly Exposed / Dead Public Proof Surface & Empty Stubs
- **`InputStaging.lean` (14 LOC):** **100% empty stub module** — 7 imports, `namespace Hydra.Evaluator.InputStaging`, 0 declarations!
- **`ManagedIets/JoinReceipt.lean:17-34`:** Contains **three completely empty namespace shells** (`ManagedIets.JoinReceipt`, `DerivationPublication.Repair`, `IetsJournal`), followed at `L36-122` by `IetsInventoryProfile.Manifest.check_discovery` (`NO_EXT_PKG,NO_OTHER_FILE | ext=0`), which has nothing to do with `JoinReceipt`! (Misnamed file + dead empty shells.)
- **`Profiles.lean:25-45` (4 theorems, ALL `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`):** `listener_safeToRemove_iff`, `listener_undrained_not_safe`, `listener_pending_not_safe`, `listener_active_not_safe` have zero external and zero Blueprint references.

### 3.2 Conal Rule 9 Violations ("Prove meaning, not properties")
- **`Profiles.lean:25-45`:** `ListenerObservation.safeToRemove` is a 3-conjunct boolean (`draining && pendingStarts == 0 && activeAttempts.isEmpty`). Writing 4 separate theorems for `iff` and each of the 3 `false` branches is textbook surface property-picking (`simp` tautologies on a boolean `&&`). If `safeToRemove` is defined as `decide (Drained o)` where `Drained` is the `Prop` specification, `safeToRemove = true ↔ Drained o` is `decide_eq_true_eq` for free!

### 3.3 Quantified LOC Collapse (`evaluation/implementations/nix-cache-laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `InputStaging.lean` | 14 | 0 | -14 | Delete empty stub module |
| `ManagedIets/JoinReceipt.lean` | 122 | 75 | -47 | Delete 3 empty namespace shells; move `Manifest.check_discovery` to `Manifest.lean` |
| `Profiles.lean` | 48 | 0 | -48 | Delete 4 dead boolean tautologies (`decide (Drained o)` in API) |
| **Package Total** | **184** | **75** | **-109** | **-59.2%** |

---

## 4. `packages/compute/evaluation/laws` (21 files, 6,340 LOC)

**Files read in full:**
- `HydraEvaluationLaws/BatchAppend.lean` (241 LOC)
- `HydraEvaluationLaws/Execution/CausalAdmission.lean` (879 LOC)
- `HydraEvaluationLaws/Execution/DistributedEvaluation.lean` (396 LOC)
- `HydraEvaluationLaws/Execution/JobPublication/Reads.lean` (220 LOC)
- `HydraEvaluationLaws/Execution/JobPublication.lean` (374 LOC)
- `HydraEvaluationLaws/Execution/PublishedRelease.lean` (175 LOC)
- `HydraEvaluationLaws/Execution/ShardAuthority.lean` (500 LOC)
- `HydraEvaluationLaws/Execution/ShardReportIdentity.lean` (580 LOC)
- `HydraEvaluationLaws/Execution/SharedAdmission.lean` (178 LOC)
- `HydraEvaluationLaws/IetsDiscovery.lean` (102 LOC)
- `HydraEvaluationLaws/IetsStats.lean` (89 LOC)
- `HydraEvaluationLaws/MembershipHistory.lean` (169 LOC)
- `HydraEvaluationLaws/PhaseTelemetry.lean` (108 LOC)
- `HydraEvaluationLaws/Prelaunch.lean` (104 LOC)
- `HydraEvaluationLaws/Protocol/EvaluationPrelaunch.lean` (134 LOC)
- `HydraEvaluationLaws/Protocol/EvaluationStartEdit.lean` (125 LOC)
- `HydraEvaluationLaws/RealizationHandoff.lean` (41 LOC)
- `HydraEvaluationLaws/Remote/Poll.lean` (831 LOC)
- `HydraEvaluationLaws/ReportRanges/Reader.lean` (850 LOC)
- `HydraEvaluationLaws/ReportReordering.lean` (163 LOC)
- `HydraEvaluationLaws/ShardPlanner.lean` (81 LOC)

### 4.1 Incorrectly Exposed / Dead Public Proof Surface & Misplaced Runtime Code
- **Zero-theorem runtime/model modules sitting inside `HydraEvaluationLaws`:**
  - `ShardPlanner.lean` (81 LOC): **0 theorems!** Pure executable placement adapter (`Context`, `Offer`, `Inventory`, `Plan`, `Inventory.plan`, `Inventory.validate`, and dead `Plan.find?` [`L77`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`]). Belongs in `HydraEvaluation` (or deleted if unused).
  - `RealizationHandoff.lean` (41 LOC): **0 theorems!** Pure data/helper definition (`Citation`, `Citation.fromHistory` [`NO_BP | ext=1`]).
  - `IetsStats.lean` (89 LOC): `L19-70` defines executable JSON stats parsing (`Counters` [`NO_BP,NO_EXT_PKG,NO_OTHER_FILE`], `Observation`, `unsignedField?`, `counters?`, `observations`) inside `-laws`, with only one 16-line theorem `canonicalizeReportJson_ignores_stats` (`L73`, `NO_EXT_PKG,NO_OTHER_FILE`).
- **Four abandoned / empty namespace & section shells left in law files:**
  - `Protocol/EvaluationStartEdit.lean:15-22`: `namespace Hydra.Protocol.EvaluationStart` declares `variable`s and immediately closes empty (the file is still named after the deleted `EvaluationStartEdit` section!).
  - `Execution/SharedAdmission.lean:155-177`: `section Withdrawals` (`L155-161`) is 100% empty; `section SubscriberReplay` (`L163-175`) defines unused `public inductive Change` with 0 theorems.
  - `Execution/ShardReportIdentity.lean:568-580`: `namespace Hydra.AuthorityPromotion` / `section Evaluation` declares `variable`s and closes empty.
  - `ReportRanges/Reader.lean:840-850`: `namespace Hydra.Evaluator.IetsJournal` opens `set_option experimental.vcgen true` and closes empty.
- **Unreferenced / over-exposed public scaffolding (`laws_exposure_index.txt`):**
  - `BatchAppend.lean`: `AttemptState` (`L17`), `appendOne` (`L25`), `stateStore` (`L39`), `appendSeq` (`L48`), `appendSeq_eq_storeM` (`L61`) are ALL `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`. (`appendBatch` at `L103` is used in SQLite/Postgres journal laws; `AttemptState`/`appendBatch` belongs in `HydraEvaluationApi.Journal` as the canonical reference semantics of `Journal.StoreM`).
  - `ReportRanges/Reader.lean:341-400`: `ReadOp`, `ReadOp.interp`, `loopFree`, `pullFree`, `ReturnsFold` are ALL `@[expose] public` despite being `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0` internal `Cslib.FreeM` proof scaffolding; `BlobCalls` (`L465`), `BlobContinuing` (`L489`), `pull_mapError` (`L428`), `pull_trace` (`L455`), `pullBlobM_trace` (`L529`), `pullBlobM_error_step` (`L557`), `readChunk` (`L652`) are all `NO_BP,NO_EXT_PKG`.
  - `CausalAdmission.lean:699-725`: Publicly exposes toy `Example` values (`candidate`, `row`, `producer`, `authority`). Also `EvaluationPrelaunch.cut_race` (`L61`) and `Prelaunch.protected_stop_blocks_launch` (`L91`) and `ShardReportIdentity.other_attempts_preserve` (`L524`) are `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`.

### 4.2 Conal Rule 9 Violations ("Prove meaning, not properties")
- **`Remote/Poll.lean:35-125` (`ordinals`, `valid`, `fresh`):** Spends ~90 lines manually stepping through `forIn rows start f` and `iterate 5 (split at ok ...)` on `validatePage` to reconstruct `EvaluationPages.Accepts`. `EvaluationPages.Accepts` is already a finite decidable predicate! Defining `validatePage` via `Decidable (EvaluationPages.Accepts before limit page)` collapses `ordinals` + `valid` to a 1-line `decide_eq_true_eq` equivalence.
- **`BatchAppend.lean:61-96 & 132-239`:** Spends 36 lines proving `StoreM.appendBatchSequential.go` equals `appendSeq` (because `appendBatchSequential` used a manual index loop instead of `Array.foldlM`) and 108 lines of 6-deep nested `by_cases` (`hlt`, `heq`, `hconf`, `hle`, `hsealed`, `hgt`) proving `appendBatch_eq_appendSeq`. Specifying journal state by its slice-extension meaning (`st.reports.drop start` vs `reports`) collapses the batch theorem to ~35 lines.
- **`ShardAuthority.lean` (500 LOC) & `ShardReportIdentity.lean` (580 LOC):** Both build `noncomputable` state machines over raw function types (`Id → Option ...`, `Parent × Name → Option ...`) using `classical` `Function.update`, and then prove property-by-property preservation lemmas (`perform_replay`, `perform_remembers`, `perform_preserves_record`, `pending_updated`, `pending_delegated`, `account_replacement`, `account_abandoned`, `account_delegated`, `admit_extends`, `admit_preserves_valid`). Modeling maps with `Std.TreeMap` (or `Finmap`) makes the reference specification directly executable AND turns `accounted` conservation (`L195-270`, 75 LOC) into an immediate `biUnion` partition identity.
- **`Remote/Poll.lean:785-810` (`indexed`, `Receipt.witnesses`):** Synthesizes a dummy `Std.HashMap Nat ...` by reverse list induction solely because `ReportStream.Reports` embeds `Std.HashMap` inside a specification carrier instead of an extensional `Std.TreeMap`.

### 4.3 Monomorphized / Parallel Proof Clones
- **`ReportRanges/Reader.lean`: `pullM` / `Calls` (`L314-462`) vs `pullBlobM` / `BlobCalls` (`L465-572`):** `pullM` is literally `pullBlobM` specialized to `Ext = Unit`. Maintaining both costs ~140 LOC of duplicated inductive traces and fuel-induction theorems.
- **`Remote/Poll.lean`: `Poll.Calls` (`L367-445`) vs `PageHistory.Reads` (`L644-708`):** Two 4-constructor inductive polling traces (`start | step | between | retry`) where `Reads` merely adds `CoveredPage` on `.step` and `Reads.replay` / `Reads.positions` project `Reads` back to `Calls`. A single parameterized `Calls (pageInv : Page → Prop)` eliminates `Reads`.
- **Two unused `attempt_injective` theorems:** `ShardAuthority.Replacement.attempt_injective` (`ShardAuthority.lean:495`, `NO_BP,NO_EXT_PKG`) and `Evaluation.Recovery.attempt_injective` (`ShardReportIdentity.lean:406`, `NO_BP,NO_EXT_PKG`).
- **Scheduler contention recovery overlap:** `CausalAdmission.lean:733-878` (`Focus`, `Opportunity`, `Reconciles`, `Window.outcome`) parallels `HydraPlacementLaws/Admission/Dispatch.lean` (`Reconciles`, `FirstSince`, `live_binding`) over `SchedulerProgress.cycle`.

### 4.4 Mathlib / CSLib / Batteries / Std Replacements
- **`Std.TreeMap` / `Mathlib.Data.Finmap`:** Replaces `classical` `Function.update` maps in `ShardAuthority`, `ShardReportIdentity`, `MembershipHistory`, and `Std.HashMap` in `ReportStream.Reports` (eliminating `Poll.indexed` and making models executable).
- **`Mathlib.Data.List.Range` / `Array.extract`:** Replaces custom `BlobRange.RangeSequence` byte-interval indexing (`Reader.lean:580-644`).

### 4.5 Quantified LOC Collapse (`evaluation/laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `BatchAppend.lean` | 241 | 80 | -161 | `Array.foldlM` eliminates `appendSeq_eq_storeM`; slice-prefix algebra simplifies `appendBatch_eq_appendSeq` |
| `Execution/CausalAdmission.lean` | 879 | 480 | -399 | Factor shared `SchedulerProgress` window recovery with `HydraPlacementLaws`; drop public `Example` |
| `Execution/DistributedEvaluation.lean` | 396 | 290 | -106 | Reuse `Set.PairwiseDisjoint` / `Set.EqOn` lattice lemmas directly |
| `Execution/JobPublication/Reads.lean` | 220 | 160 | -60 | Simplify `Stream'.Seq.take` via `List.take_length` |
| `Execution/JobPublication.lean` | 374 | 260 | -114 | `Std.Do` specs + factor `Relation.ReflTransGen` closure transport into `HydraStoreLaws` |
| `Execution/PublishedRelease.lean` | 175 | 135 | -40 | Keep core denotational release theorems; inline `scan_names_iff` via `List.Subperm` |
| `Execution/ShardAuthority.lean` | 500 | 260 | -240 | Executable `Std.TreeMap` frontier + `Finset.biUnion` conservation; drop dead `attempt_injective` |
| `Execution/ShardReportIdentity.lean` | 580 | 320 | -260 | Executable `Std.TreeMap` canonical/receipts + delete empty `AuthorityPromotion` stub & dead `attempt_injective` |
| `Execution/SharedAdmission.lean` | 178 | 120 | -58 | Delete empty `Withdrawals` & unused `SubscriberReplay.Change` |
| `IetsDiscovery.lean` | 102 | 80 | -22 | Concise discovery refinement (minor proof golf) |
| `IetsStats.lean` | 89 | 25 | -64 | Move runtime `observations` parser out of `-laws`; keep `canonicalizeReportJson_ignores_stats` |
| `MembershipHistory.lean` | 169 | 115 | -54 | `Std.TreeMap` monotone map extension (`Extends`) |
| `PhaseTelemetry.lean` | 108 | 80 | -28 | Derive `Point` field equality; reuse `PhaseAccounting.Chain` |
| `Prelaunch.lean` | 104 | 75 | -29 | Monotone `Option` lattice (`FlatOrder`) for `Winner` |
| `Protocol/EvaluationPrelaunch.lean` | 134 | 90 | -44 | Drop dead `cut_race` (`NO_BP,NO_EXT_PKG`); keep `AuthorityCall` specializations |
| `Protocol/EvaluationStartEdit.lean` | 125 | 95 | -30 | Delete empty `EvaluationStart` shell; rename to match `EvaluationSweeps` |
| `RealizationHandoff.lean` | 41 | 0 | -41 | 0 theorems — move `Citation` struct to API package |
| `Remote/Poll.lean` | 831 | 330 | -501 | Derive `validatePage` from `Decidable (Accepts ...)`; unify `Poll.Calls` & `Reads`; drop `HashMap` synthesis |
| `ReportRanges/Reader.lean` | 850 | 310 | -540 | Unify `pullM` into `pullBlobM (Ext := Unit)`; privatize `FreeM` scaffolding; delete empty `IetsJournal` shell |
| `ReportReordering.lean` | 163 | 110 | -53 | Order-independent `TreeMap` inbox monoid homomorphism |
| `ShardPlanner.lean` | 81 | 0 | -81 | 0 theorems — move runtime planner to `HydraEvaluation` |
| **Package Total** | **6,340** | **3,415** | **-2,925** | **-46.1%** |

---

## 5. `packages/compute/metering/implementations/darwin-laws` (1 file, 143 LOC)

**Files read in full:**
- `HydraMeteringDarwinLaws/ProcessTelemetry.lean` (143 LOC)

### 5.1 Incorrectly Exposed / Dead Public Proof Surface
- **`ProcessTelemetry.lean:112-141` (`process_telemetry_refinement`, `NO_EXT_PKG,NO_OTHER_FILE | ext=0`):** Pure 30-line conjunctive paste-up bundle whose type literally duplicates the entire statements of `source_metadata` (`L50`), `source_read_iff` (`L65`), `checkedReading_iff` (`L20`), and `source_read_exited` (`L99`), and whose proof is `⟨source_metadata ..., source_read_iff, checkedReading_iff, source_read_exited ...⟩`. All 4 public theorems in this file have `ext=0` externally (Blueprint-only).

### 5.2 Conal Rule 9 Violations
- Conjunctive theorem bundling (`process_telemetry_refinement`) adds 30 LOC of statement duplication with zero new mathematical content.
- `checkedReading_iff` (`L20-46`) manually splits nested `if`/`match` branches because `checkedReading` / `reading` mixes `if` and `Option` `do`-guards instead of uniform `Option` `guard`s.

### 5.3 Quantified LOC Collapse (`metering/implementations/darwin-laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `ProcessTelemetry.lean` | 143 | 85 | -58 | Delete redundant 30-LOC conjunctive wrapper `process_telemetry_refinement`; uniform `Option` `guard` simp |
| **Package Total** | **143** | **85** | **-58** | **-40.6%** |

---

## 6. `packages/compute/metering/implementations/linux-laws` (1 file, 52 LOC)

**Files read in full:**
- `HydraMeteringLinuxLaws/SystemdTelemetry.lean` (52 LOC)

### 6.1 Assessment
- Clean, focused adapter verification file: one private helper `initial` (`L11`) and one public theorem `pinned` (`L28`, used by both Blueprint and `HydraEvaluationLinuxLaws`).
- Minor simplification: registering `@[spec]` WP rules for `OptionT IO` (`OptionT.bind`, `guard`) eliminates the manual 15-line `OptionT.bind_some_iff` / `OptionT.guard_some` unpacking in `pinned` (`L37-50`).

### 6.2 Quantified LOC Collapse (`metering/implementations/linux-laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `SystemdTelemetry.lean` | 52 | 35 | -17 | `Std.Do` `@[spec]` rules for `OptionT IO` |
| **Package Total** | **52** | **35** | **-17** | **-32.7%** |

---

## 7. `packages/compute/metering/laws` (6 files, 1,781 LOC)

**Files read in full:**
- `HydraMeteringLaws/EvaluationCost.lean` (156 LOC)
- `HydraMeteringLaws/PhaseAccounting.lean` (167 LOC)
- `HydraMeteringLaws/PhaseAlignment.lean` (118 LOC)
- `HydraMeteringLaws/PhaseCharges.lean` (393 LOC)
- `HydraMeteringLaws/UsageEndpoints.lean` (521 LOC)
- `HydraMeteringLaws/UsageWindow.lean` (426 LOC)

### 7.1 Incorrectly Exposed / Dead Public Proof Surface & Abandoned Scaffolding
- **Decorative dead wrappers imported solely to look upstream-connected (`PhaseCharges.lean`):**
  - `Allocation.finShare` (`L117`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`), `CpuWindow.chargeTop` (`L380`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`), and `CpuWindow.totalTop` (`L388`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`) have **zero theorems and zero callers anywhere**! `Cslib.Foundations.Data.FinFun.*` and `Mathlib.Algebra.BigOperators.WithTop` were imported in `PhaseCharges.lean:6-8` solely for these three unused definitions, while `CpuWindow.total` (`L328`) right above `totalTop` still uses manual `if ... then some (∑ ... .getD 0) else none`!
- **Abandoned 45-LOC `Snapshot` / `replayUpdates` block (`UsageWindow.lean:109-153`):**
  - `Snapshot`, `Snapshot.charge`, `Snapshot.totals`, `Snapshot.Covers`, `private def replayUpdates` (completely unused private def!), and empty `section RefreshChain` (`L150-153`) are superseded by `Batch`/`Cache` (`L155-298`) and `CpuHistory` (`UsageEndpoints.lean`).
- **Four empty sections/namespaces:**
  - `PhaseAccounting.lean:14-17`: empty `section set_option experimental.vcgen true end` (plus unused `public import HydraFoundationProof.WP`).
  - `UsageWindow.lean:150-153`: empty `section RefreshChain`.
  - `UsageEndpoints.lean:13-18`: empty `section Attribution`.
  - `UsageEndpoints.lean:517-521`: empty `namespace Hydra.Usage.PhaseProfile`.
- **Dead definitions / unattached theorems:**
  - `EvaluationCost.lean:115` (`PhaseProjection.samples`): `noncomputable def` with 0 theorems and 0 callers.
  - `EvaluationCost.lean:96` (`sampledPeak_add_le`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`).
  - `PhaseAlignment.lean:104` (`sweepSeries_eq_map`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`): genuine equivalence proof for `HydraMetering.PhaseAlignment.sweepSeries`, but completely unattached in Blueprint!
  - Large law-only executable engines (`CpuHistory.{recover,commit,run,audit,auditStatement}`, `Replay.run`, `Settlement.combine` in `UsageEndpoints.lean`, and `Allocation.resume`, `CpuWindow.{charge,total}` in `PhaseCharges.lean`) live in `-laws` instead of `HydraMetering`.

### 7.2 Conal Rule 9 Violations ("Prove meaning, not properties")
- **`CpuWindow.total` vs `CpuWindow.totalTop` (`PhaseCharges.lean:328-392`):** The exact right denotational carrier for additive partial charges is `WithTop Nat` (where `none ↦ ⊤` and `+` propagates missing readings automatically!). Instead of defining `CpuWindow.total` *via* `WithTop Nat` (making `total_iff` a 2-line consequence of `WithTop.sum_lt_top`), the author wrote manual `isSome` + `.getD 0` branching and then pasted dead `chargeTop`/`totalTop` at the end of the file.
- **`UsageEndpoints.CpuHistory.commit` (`UsageEndpoints.lean:87-130`):** Incremental delta maintenance (`refresh` over `(live a ∩ live b).filter ...`) is proved equivalent to `recover (a.merge d)` (`commit_exact`, `L104`), which immediately reduces `restart`, `exact_of_run`, and `replay` (`L119-167`) to `SemilatticeSup` idempotence/associativity on `CpuCut` — good denotational reduction, except it repeats the `UsageWindow.ingest_rebuild` / `ingest_exact` / `ingest_replay` pattern (`UsageWindow.lean:222-263`) instead of instantiating one shared `SemilatticeSup` cache-homomorphism combinator!

### 7.3 Mathlib / CSLib / Batteries / Std Replacements
- **`Prod.instSemilatticeSup` (`Mathlib.Order.Lattice`):** Eliminates manual 15-line `SemilatticeSup` instances on `Batch Time Key` (`UsageWindow.lean:166-175`, isomorphic to `Time × Finset Key`) and `CpuCut Key` (`UsageEndpoints.lean:43-51`, isomorphic to `Nat × Batch Nat Key`).
- **`Finset.sup` over delivery sets:** Replaces `List.foldl (· ⊔ ·)` + custom `le_foldl_sup` / `foldl_sup_idem` (`UsageWindow.lean:177-190`).
- **`WithTop Nat` (`Mathlib.Algebra.BigOperators.WithTop`):** Actually *use* it as the carrier for `PhaseAccounting.cpuTotal`, `CpuWindow.total`, and `CpuHistory.meter` to eliminate `.isSome` / `.getD 0` partiality plumbing!

### 7.4 Quantified LOC Collapse (`metering/laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `EvaluationCost.lean` | 156 | 115 | -41 | Drop dead `PhaseProjection.samples` & `sampledPeak_add_le`; `WithTop` / `Option` delta simp |
| `PhaseAccounting.lean` | 167 | 115 | -52 | Delete empty `WP` section; express `charges` / `cpuTotal` in `WithTop Nat` / `Option` monoid |
| `PhaseAlignment.lean` | 118 | 95 | -23 | Keep `sweepSeries_eq_map` (and attach in Blueprint!); minor interval arithmetic golf |
| `PhaseCharges.lean` | 393 | 240 | -153 | Delete dead `finShare`; unify `CpuWindow.total` with `WithTop Nat` (`totalTop`) |
| `UsageEndpoints.lean` | 521 | 340 | -181 | Derive `SemilatticeSup CpuCut` via `Prod`; reuse `UsageWindow` semilattice cache homomorphism; drop empty shells |
| `UsageWindow.lean` | 426 | 265 | -161 | Delete abandoned 45-LOC `Snapshot`/`replayUpdates` block; derive `SemilatticeSup Batch` via `Prod` |
| **Package Total** | **1,781** | **1,170** | **-611** | **-34.3%** |

---

## 8. `packages/compute/placement/implementations/grpc-laws` (5 files, 2,611 LOC)

**Files read in full:**
- `HydraPlacementRpcLaws/Grpc/Routes.lean` (409 LOC)
- `HydraPlacementRpcLaws/Grpc/Upload/Core.lean` (504 LOC)
- `HydraPlacementRpcLaws/Grpc/Upload/History.lean` (843 LOC)
- `HydraPlacementRpcLaws/Grpc/Upload.lean` (664 LOC)
- `HydraPlacementRpcLaws/Grpc.lean` (191 LOC)

### 8.1 Incorrectly Exposed / Dead Public Proof Surface & Orphaned Scaffolding
- **Six (6!) empty `vcgen` sections and ~200 LOC of orphaned error-classification inductives left behind after theorem deletions:**
  - `Grpc/Routes.lean:264-271`: Two consecutive empty `section set_option experimental.vcgen true end` blocks; `Unary.Refusal` (`L230-258`, 29 LOC) has **0 theorems** using it!
  - `Grpc/Upload/Core.lean:314-322, 352-355, 434-437`: Three empty/dead `vcgen` sections (`private abbrev Checked` at `L319` is unused), leaving `AppendStopped` (`L358`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`), `PackingRefusal` (`L377`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`), `ExchangeStopped` (`L411`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`), `Interruption` (`L440`), and `Client.Refusal` (`L454`) (~105 LOC) with **0 client inversion theorems** (`PackingRefusal.cons` at `L398` is a dead private theorem!).
  - `Grpc/Upload/History.lean:369-413`: Empty `vcgen` section at `L410-413`, leaving `Read.Interrupted` (`L369`), `Read.Stopped` (`L378`, `NO_BP`), and `Read.CallError` (`L400`, `NO_BP`) (45 LOC) completely orphaned with **0 theorems**!
  - `Grpc/Upload.lean:160-179`: `private theorem width` (`L167`, unused!) and `public inductive Reservations` (`L171`, `NO_BP`, 0 theorems!) left orphaned under `### Generation allocation uniqueness and Release semantics`.
- **Redundant Blueprint re-packaging wrappers & unreferenced scaffolding:**
  - `Grpc/Upload/History.lean:758-841` (`namespace Refinement`): `input_prefix_survives`, `finished_plan_immutable`, `read_delivers_retained`, `read_after_edit_history` (all `NO_EXT_PKG,NO_OTHER_FILE | ext=0`, 84 LOC) are thin conjunctive wrappers around `Edit.history_aligned`, `Lifetime.finished_stable`, and `Delivery.delivered`.
  - `Grpc/Upload.lean`: `FinishReceipt` (`L353`), `RegisteredReads` (`L427`), `RegisteredCorrespondence` (`L490`) are `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`.
- **Six unproved protobuf codec hypotheses threaded publicly instead of proved via `MessageIso`:**
  - `Unary.Faithful` (`Grpc.lean:169`), `Delivery.Codec` (`History.lean:445`), `RegisteredReads.cons.{requestCodec, replyCodec}` (`Upload.lean:444-447`), and `RegisteredCorrespondence.{inputCodec, outputCodec}` (`Upload.lean:497, 528`).

### 8.2 Conal Rule 9 Violations ("Prove meaning, not properties")
- **2,011 LOC of bespoke stateful RPC-table proofs for chunking an array (`Upload/*`):**
  - Chunking a large request/response (`Snapshot` / `Snapshot.Plan`) over unary calls is purely a **transport-level chunked-stream combinator** (isomorphic to `HydraEvaluationRpcLaws/ReportRanges/*`), not a scheduler domain concept.
  - Worse, `UploadAck` / `UploadPosition` / `UploadInputPage` encode `Nat` cursors and totals as **decimal `String`s** (`toString offset`, `toString extent`) instead of protobuf `uint64`, forcing `Nat.repr_injective`, `position_ok`, and decimal-length wire overhead lemmas (`Core.lean:94, 283-312`, `History.lean:33`, `Upload.lean:77`).
- **Repeated local `@[local spec]` monad-transformer plumbing:** `spec_run_ExceptT_EIO` (`Routes.lean:169`), `spec_run_ReaderT` / `spec_call_UploadM` / `spec_ofExcept_UploadM` (`History.lean:282-313`), and `call_Except` (`History.lean:633`) re-prove generic `Std.Do` WP rules that belong once in `HydraFoundationProof.WP`.
- **Re-proved protobuf wire size lemmas (`Core.lean:283-297`):** `varint_size` and `field_size` belong in `HydraTransportLaws.Proto.Size`.

### 8.3 Quantified LOC Collapse (`placement/implementations/grpc-laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `Grpc.lean` | 191 | 110 | -81 | Discharge `Unary.Faithful` via derived `ProtoSchema`/`MessageIso`; `Std.Do` specs |
| `Grpc/Routes.lean` | 409 | 230 | -179 | Delete orphaned `Unary.Refusal` & 2 empty `vcgen` sections; shared `HydraTransportLaws` route & `ExceptT` specs |
| `Grpc/Upload/Core.lean` | 504 | 190 | -314 | Delete 3 empty `vcgen` sections & ~105 LOC orphaned `AppendStopped`/`ExchangeStopped`/`Interruption`; move wire size lemmas to `Proto.Size` |
| `Grpc/Upload/History.lean` | 843 | 360 | -483 | Delete orphaned `Interrupted`/`Stopped`/`CallError` + empty `vcgen` section; inline 84-LOC `Refinement` wrappers; shared `Std.Do` specs & `TreeMap` table |
| `Grpc/Upload.lean` | 664 | 310 | -354 | Delete orphaned `width`/`Reservations`; discharge `inputCodec`/`outputCodec`/`requestCodec`/`replyCodec` via `MessageIso`; `uint64` offsets |
| **Package Total** | **2,611** | **1,200** | **-1,411** | **-54.0%** |

*(Note: Replacing the 5-RPC `SnapshotUpload` state table with native HTTP/2 gRPC streaming or a shared generic `HydraTransport` chunked-blob/array adapter collapses `Upload/*` by an additional ~700 LOC.)*

---

## 9. `packages/compute/placement/laws` (8 files, 1,657 LOC)

**Files read in full:**
- `HydraPlacementLaws/Admission/Dispatch.lean` (424 LOC)
- `HydraPlacementLaws/Admission.lean` (201 LOC)
- `HydraPlacementLaws/BudgetSelection.lean` (21 LOC)
- `HydraPlacementLaws/Execution/PlacementAuthority.lean` (114 LOC)
- `HydraPlacementLaws/Planning/Binding.lean` (178 LOC)
- `HydraPlacementLaws/Protocol/Placement.lean` (86 LOC)
- `HydraPlacementLaws/Protocol/PlacementUpload.lean` (362 LOC)
- `HydraPlacementLaws/Visits.lean` (271 LOC)

### 9.1 Incorrectly Exposed / Dead Public Proof Surface & Orphaned Code
- **Empty namespace shell (`Protocol/Placement.lean:11-16`):** `namespace Hydra.Protocol.Placement.Service` declares `variable {s : Snapshot} {p : Snapshot.Plan}` and immediately closes empty.
- **Half-deleted counterexample at bottom of `Visits.lean:245-269`:** Defines `public def unitOffer` (`NO_BP,NO_EXT_PKG,NO_OTHER_FILE`), `public def row`, `public def batch`, **unused** `private def alternating` (`L254`), **unused** `public def Checked` (`L258`), and **unused** `private theorem spare` (`L265`) with zero public theorem consuming them!
- **Dead concrete example theorem (`Admission.lean:39-70`):** `worker_charge` (`NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`, 32 LOC) has zero callers and zero Blueprint references.
- **Dead / trivial wrappers:** `Protocol/Placement.lean:79` (`unchanged_of_mismatch`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`); `BudgetSelection.lean` (21 LOC, single 1-line `decide_eq_true_iff` wrapper `check_eq_true_iff` that belongs as `@[simp]` in `HydraPlacement.BudgetSelection`).

### 9.2 Conal Rule 9 Violations & Cross-Package Duplication
- **Three parallel retry-window wrappers across `HydraEvaluationLaws` and `HydraPlacementLaws` (`~450 LOC`):**
  - `Admission.lean` and `Admission/Dispatch.lean` reopen `namespace Hydra.CausalAdmission` and `import all HydraEvaluationLaws.Execution.CausalAdmission` to reach private `wait_until` / `commit` / `recover`.
  - `CausalAdmission.Window` (`CausalAdmission.lean:838`), `CausalAdmission.Retry` (`Admission.lean:122`), and `CausalAdmission.RecurringRetry` (`Admission/Dispatch.lean:342`) all prove the same first-opportunity grant + first-observation settlement trajectory under `SchedulerProgress.cycle`. A single `Filter.atTop` / `FirstSince` theorem parameterized by an opportunity predicate unifies all three.
- **Duplicated pure logic inside `Planning/Binding.lean:23-38`:** Re-defines `private def bindSelection` and `private def recover` inside `-laws` and uses `vcgen` (`L130-154`) to equate `Planning.candidates` to `invoke` + `recover`, instead of factoring `recover` as a pure function in `HydraPlanning.Planning`.

### 9.3 Mathlib / CSLib / Batteries / Std Replacements
- **`List.le_max_of_mem` / `Finset.le_sup`:** Replaces manual list induction in `Visits.below_peak` (`Visits.lean:85-95`).

### 9.4 Quantified LOC Collapse (`placement/laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `Admission/Dispatch.lean` | 424 | 250 | -174 | Unify `Window` / `Retry` / `RecurringRetry` temporal settlement lemma |
| `Admission.lean` | 201 | 115 | -86 | Delete dead 32-LOC `worker_charge`; unify `Retry.first_grant`/`outcome` with `Window` |
| `BudgetSelection.lean` | 21 | 0 | -21 | Move 1-line `@[simp]` `decide_eq_true_iff` lemma to `HydraPlacement.BudgetSelection` |
| `Execution/PlacementAuthority.lean` | 114 | 85 | -29 | Reuse `WithReceipts` key-noninterference lemma instead of private `records_other` |
| `Planning/Binding.lean` | 178 | 95 | -83 | Factor pure `recover` into `HydraPlanning.Planning` to eliminate duplicate def + `vcgen` glue |
| `Protocol/Placement.lean` | 86 | 60 | -26 | Delete empty `Placement.Service` shell & dead `unchanged_of_mismatch` |
| `Protocol/PlacementUpload.lean` | 362 | 260 | -102 | Bidirectional invariant `Agrees` (`forward`/`backward`) via `LTS` simulation lemma |
| `Visits.lean` | 271 | 195 | -76 | Delete orphaned 25-LOC `alternating`/`Checked`/`spare` block; use `Finset.le_sup` for `below_peak` |
| **Package Total** | **1,657** | **1,060** | **-597** | **-36.0%** |

---

## 10. `packages/compute/planning/implementations/systemd-laws` (1 file, 44 LOC)

**Files read in full:**
- `HydraPlanningSystemdLaws/SystemdBaseline.lean` (44 LOC)

### 10.1 Incorrectly Exposed / Dead Proof Surface
- **Unused `private theorem endpoints` (`SystemdBaseline.lean:29-39`)!** At the bottom of this 44-line leaf file sits `private theorem endpoints` (verifying `SystemdBaseline.collect` via `vcgen`), which has **zero callers in the file and cannot be referenced externally because it is `private`**! All heavy imports (`HydraFoundationProof.WP`, `HydraMeteringLinuxLaws.SystemdTelemetry`, `Std.Time`) exist solely for this dead private theorem (either its public wrapper was deleted, or `endpoints` was accidentally marked `private` instead of `public` and left detached from Blueprint).

### 10.2 Quantified LOC Collapse (`planning/implementations/systemd-laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `SystemdBaseline.lean` | 44 | 25 | -19 | Delete dead `private theorem endpoints` (or expose & attach if required by Blueprint) |
| **Package Total** | **44** | **25** | **-19** | **-43.2%** |

---

## 11. `packages/compute/planning/laws` (2 files, 699 LOC)

**Files read in full:**
- `HydraPlanningLaws/Forecast/Locality/Coverage.lean` (385 LOC)
- `HydraPlanningLaws/Forecast/PhaseCollection.lean` (314 LOC)

### 11.1 Incorrectly Exposed / Dead Public Proof Surface & Misplaced Modules
- **148-LOC zero-theorem `section Minimum` in `Forecast/Locality/Coverage.lean:237-385`!**
  - Defines `Observation`, `Observation.covers`, `Minimum`, `Refusal`, `choices`, `assignments`, `plans`, `Eligible`, `feasible`, **`private def minimum` (`L315`, unused outside `#guard`!)**, and 50 lines of `namespace Example` `#guard` tests (`L330-379`), with **ZERO theorems**!
- **Misplaced metering module (`Forecast/PhaseCollection.lean`, 314 LOC):**
  - Lives in `HydraPlanningLaws`, yet opens `namespace Hydra.Usage.PhaseAccounting`, imports **zero** `HydraPlanning` modules, and proves sampler collection laws (`Polls`, `Collected` [`L128`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`], `collected`, `Recorded`, `recorded`, `Recorded.cpu`) for `HydraMetering.PhaseSampler` / `PhaseRecording`! Belongs in `HydraMeteringLaws`.

### 11.2 Conal Rule 9 Violations & Upstream Replacements
- **`Coverage.total_sum` (`Coverage.lean:61-78`):** Re-proves `List.foldlM (fun acc x => do return acc + (← f x)) 0 = (List.mapM f).map List.sum`, a standard `Option` monad `foldlM`/`mapM` homomorphism.
- **`PhaseCollection.lean:69-165`:** Re-defines `private def poll` and `private def scan` in the law file to mirror `PhaseSampler.collectM`'s imperative `forIn [:limit]` range loop and bridges them with `Std.Legacy.Range.forIn_eq_forIn_range'` + `convert hloop using 3`. Expressing `collectM` recursively or over `List.range` in `HydraMetering` eliminates `poll`, `scan`, and the `Std.Legacy.Range` bridge (~75 LOC).

### 11.3 Quantified LOC Collapse (`planning/laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `Forecast/Locality/Coverage.lean` | 385 | 190 | -195 | Remove zero-theorem 148-LOC `section Minimum` + `#guard` script from `-laws`; `foldlM`/`mapM` lemma |
| `Forecast/PhaseCollection.lean` | 314 | 185 | -129 | Move to `HydraMeteringLaws`; eliminate duplicate `poll`/`scan` + `Std.Legacy.Range` glue |
| **Package Total** | **699** | **375** | **-324** | **-46.4%** |

---

## 12. `packages/compute/worker/implementations/grpc-laws` (7 files, 2,330 LOC)

**Files read in full:**
- `HydraWorkerRpcLaws/Grpc/FootprintRoundtrip.lean` (274 LOC)
- `HydraWorkerRpcLaws/Grpc/Roundtrip.lean` (322 LOC)
- `HydraWorkerRpcLaws/Grpc/Routes.lean` (586 LOC)
- `HydraWorkerRpcLaws/NamedAuthority/Resolve.lean` (252 LOC)
- `HydraWorkerRpcLaws/NamedAuthority/Roundtrip.lean` (359 LOC)
- `HydraWorkerRpcLaws/WorkerDispatch/Grpc/NamedControl.lean` (217 LOC)
- `HydraWorkerRpcLaws/WorkerDispatch/Grpc.lean` (320 LOC)

### 12.1 Incorrectly Exposed / Dead Public Proof Surface & Empty Shells
- **Four empty namespace/section shells + 30 LOC of dead private theorems:**
  - `Grpc/Routes.lean:40-46`: empty `namespace Hydra.Agent.Grpc.Footprint` and empty `namespace Hydra.Agent.Grpc.Joint`.
  - `Grpc/Routes.lean:430-432`: empty `section set_option experimental.vcgen true end`.
  - `NamedAuthority/Resolve.lean:47-51`: empty `namespace Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc`.
  - `NamedAuthority/Resolve.lean:53-81`: `namespace Hydra.Agent.NamedAuthority.Managed` contains **only two `private` theorems (`decodeRequest_exact`, `decodeReply_exact`) that have ZERO callers in the file**!
- **Entire 274-LOC file + 9 more round-trip theorems completely dead (`NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`):**
  - `Grpc/FootprintRoundtrip.lean` (274 LOC): **ALL 4 public theorems** (`footprint_decodeRequest_encodeRequest`, `groupRequest_decode_encode`, `decodeRepeatedBytes_encode`, `group_decodeRequest_encodeRequest`) have **0 Blueprint and 0 cross-file callers** (because `Routes.lean:40` `Footprint` is an empty shell!).
  - `Grpc/Roundtrip.lean`: `toString_nat_isEmpty` (`L62`), `toNat?_option_elim` (`L69`), `encodeHandle_isEmpty` (`L82`), `decodeEvidence_encodeEvidence` (`L144`), `joint_decode_encode` (`L270`), `activities_decodeRequest_encodeRequest` (`L307`) are ALL `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`! (`Activities.Exchange` in `Routes.lean:527` punts `Faithful` on the reply codec and never uses `activities_decodeRequest_encodeRequest`!)
  - `NamedAuthority/Roundtrip.lean`: `validCheck_encodeRequest_verify` (`L79`), `managedAdmission_decodeRequest_encodeRequest` (`L195`), and `managed_decodeRequest_encodeRequest` (`L261`) are ALL `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`.

### 12.2 Conal Rule 9 Violations & Metaprogramming / `ProtoSchema` Derivation
- **955 LOC of manual protobuf round-trip files (`FootprintRoundtrip` + `Grpc/Roundtrip` + `NamedAuthority/Roundtrip`):**
  1. **Decimal-stringified `UInt64`/`Nat` IDs in worker `.proto` schemas:** Encoding `UInt64`/`Nat` fields (`request`, `generation`, `operation`, `claimant`, `assignment`) as protobuf `string` (`toString` / `Strict.canonicalNat`) instead of `uint64` accounts for ~250 LOC of `toString_uint64_isEmpty`, `canonicalNat_toString`, and `shouldEmit_text` obligations.
  2. **Manual `Strict.checkPrefixRequired` index proofs (`Grpc/Roundtrip.lean:109-135, 152-170, 211-232`):** ~75 LOC of `match idx with | 0 => ... | 5 => ... | _ + 6 => omega` should be a single reflective `decide` lemma on `ProtoSchema` in `HydraTransportLaws`.
  3. **Repeated-field wire proof in worker package (`FootprintRoundtrip.lean:54-149`, 96 LOC):** `decodeRepeatedBytes_encode` belongs in `HydraTransportLaws.Proto.WireRoundtrip` (or `ProtoSchema` `.repeated`).
  4. **Composable `PartialIso` for validated domain types:** Wrapping `MessageIso` with a `PartialIso Wire Domain` combinator derives `valid`, `encode`, `decode`, and `decode_encode` in ~5 lines per message instead of 40–100 lines of `unfold`/`split`/`simp` per command constructor.
- **Last-byte hack instead of `MessageIso` injectivity (`NamedAuthority/Resolve.lean:88-115`):** `resolveTag` / `last_tag` / `resolve_injective` proves `encodeReply` injectivity by inspecting `ByteArray.data.back?` (28 LOC) instead of 2-line `AuthorityReply.iso.decode_encode`!

### 12.3 Quantified LOC Collapse (`worker/implementations/grpc-laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `Grpc/FootprintRoundtrip.lean` | 274 | 45 | -229 | Move `decodeRepeatedBytes_encode` to `HydraTransportLaws`; `uint64` proto fields + `PartialIso` |
| `Grpc/Roundtrip.lean` | 322 | 65 | -257 | Reflective `ProtoSchema.checkPrefixRequired` + `uint64` proto fields + `PartialIso` |
| `Grpc/Routes.lean` | 586 | 320 | -266 | Delete 3 empty shells; discharge `Activities.Faithful` via `PartialIso`; shared `OptionT` `@[spec]` |
| `NamedAuthority/Resolve.lean` | 252 | 135 | -117 | Delete empty `ManagedAdmission` shell & 30-LOC dead private `Managed` theorems; replace `last_tag` with `MessageIso` |
| `NamedAuthority/Roundtrip.lean` | 359 | 75 | -284 | `PartialIso` over `AuthorityRequest`/`ManagedAdmissionRequest`/`ManagedRequest` + `uint64` fields |
| `WorkerDispatch/Grpc/NamedControl.lean` | 217 | 145 | -72 | Reuse `Transport.Grpc.Routes` lookup + `ordinary_step` across all commands |
| `WorkerDispatch/Grpc.lean` | 320 | 190 | -130 | Discharge `Refusal.RoundTrip` directly via `PartialIso`; `Std.Do` `BaseIO`/`EIO` bridge specs |
| **Package Total** | **2,330** | **975** | **-1,355** | **-58.2%** |

---

## 13. `packages/compute/worker/implementations/nix-execution-laws` (7 files, 1,496 LOC)

**Files read in full:**
- `HydraNixExecutionLaws/Authority/Protocol/NamedAuthority/Staging.lean` (284 LOC)
- `HydraNixExecutionLaws/InputRetention.lean` (29 LOC)
- `HydraNixExecutionLaws/NativeResult.lean` (49 LOC)
- `HydraNixExecutionLaws/NixExecutionBoundary/JointFence.lean` (168 LOC)
- `HydraNixExecutionLaws/NixExecutionBoundary/Positive.lean` (145 LOC)
- `HydraNixExecutionLaws/NixExecutionBoundary/Service.lean` (750 LOC)
- `HydraNixExecutionLaws/RealizationTelemetry.lean` (71 LOC)

### 13.1 Incorrectly Exposed / Dead Public Proof Surface & Orphaned Code
- **Copy-pasted systemd & Nix CLI flag arrays defined as `public def` inside `-laws` (`NixExecutionBoundary/Service.lean:250-298`):**
  - `buildService` (`L250`), `buildProgram` (`L261`), `buildArguments` (`L263`), `managedBuild` (`L271`) — ALL FOUR `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0` — plus `localBuild` (`L288`, `NO_BP`) literally re-type ~45 lines of `--property=ExitType=cgroup`, `--property=UnsetEnvironment=PGPASSWORD ... AWS_ROLE_ARN`, and `nix --store local --option ...` CLI strings inside the law file, and `buildCommand_child` (`L307`) simply proves `by cases mode <;> simpa [localBuild, buildOptions]`!
- **Half-deleted file (`NixExecutionBoundary/Positive.lean`, 145 LOC):**
  - `L31-41`: empty `namespace Hydra.Agent.NixExecutionBoundary.Result` with 7 unused `open` lines.
  - `L91-94`: unused `variable` declaration right before `end`.
  - `L140-143`: empty `section variable ... end` at EOF.
  - `successRecord` (`L89`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`), `Readback` (`L102`), `ClaimHistory` (`L117`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`), `ClaimHistory.Fresh` (`L124`), `ClaimHistory.Fresh.before` (`L133`) are orphaned scaffolding left behind when the `Result` / cold-readback theorems were deleted!
- **Dead declarations in `JointFence.lean` & `Service.lean`:**
  - `JointFence.lean:30` (`NamedDemand.Built`, unused) and `L165-167` (`private def Aliases.first : DispatchHandle`, unused!).
  - `Service.lean`: 15 public helper defs (`DecisionTarget` `L203`, `DecisionFence` `L210`, `buildService` `L250`, `buildProgram` `L261`, `buildArguments` `L263`, `managedBuild` `L271`, `ManagerReply` `L278`, `JoinedWrite` `L342`, `noReader` `L348`, `ClaimRead` `L351`, `BuildEntry` `L381`, `ClaimedJoin` `L425`, `Entered` `L548`, `JoinRecorded` `L552`, `PayloadInput` `L650`, `failureRecord` `L693`) have `ext=0` externally and exist solely to state monolithic operational traces.

### 13.2 Conal Rule 9 Violations ("Prove meaning, not properties")
- **25-existential operational `IO` trace theorem (`Service.lean:658-689`, `Admitted.ordered_entry`, and `L458-522`, `completed_admission_using`):**
  - `completed_admission_using` manually steps through 65 lines of `obtain ⟨..., ok⟩ := EIO.bind_ok ok; split at ok` over raw world tokens, producing `Admitted.ordered_entry` whose conclusion quantifies over **25 existential witnesses** (`payload`, `worker`, `occurrence`, `originalRoute`, `originalBinding`, `dir`, `binding`, `path`, `a`, `b`, `c`, `history`, `scope`, `host`, `claimant`, `port`, `timeoutMs`, `observed`, `config`, `installable`, `buildMode`, `root`, `result`, `u`, `v`)!
  - **Root cause:** `executeWith` in `HydraNixExecution` is a 100-line monolithic `IO` procedure mixing JSON parsing, ledger pin checks, claim observation, exclusive hard-linking, derivation inspection, GC root reservation, `systemd-run` invocation, and transcript writing instead of composing 3 small typed capabilities with modular `@[spec]` contracts.

### 13.3 Quantified LOC Collapse (`worker/implementations/nix-execution-laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `Authority/Protocol/NamedAuthority/Staging.lean` | 284 | 175 | -109 | `Std.Do` `@[spec]` on `NixSelection.run` & `prepareLaunch` |
| `InputRetention.lean` | 29 | 20 | -9 | Concise 2-theorem file (keep as-is / minor simp) |
| `NativeResult.lean` | 49 | 35 | -14 | Merge private `Receipt.selected_output` with public `Receipt.known_output` |
| `NixExecutionBoundary/JointFence.lean` | 168 | 115 | -53 | Delete dead `Built` & `Aliases.first`; shared `OptionT` `@[spec]` |
| `NixExecutionBoundary/Positive.lean` | 145 | 55 | -90 | Delete 2 empty sections + orphaned `successRecord`/`Readback`/`ClaimHistory` |
| `NixExecutionBoundary/Service.lean` | 750 | 280 | -470 | Delete 45-LOC copy-pasted CLI flag defs; modular `@[spec]` composition replacing 65-line `EIO.bind_ok` unrolling |
| `RealizationTelemetry.lean` | 71 | 45 | -26 | Replace manual `bind_guard` with `Std.Do` `OptionT` `@[spec]` |
| **Package Total** | **1,496** | **725** | **-771** | **-51.5%** |

---

## 14. `packages/compute/worker/implementations/server-laws` (1 file, 395 LOC)

**Files read in full:**
- `HydraWorkerServerLaws/Grpc.lean` (395 LOC)

### 14.1 Incorrectly Exposed / Dead Public Proof Surface
- **Orphaned public predicates with 0 theorems (`Grpc.lean:196-232`) + empty namespace (`L369-376`):**
  - `Completion.Aligned` (`L196-212`) has **0 theorems** in `Grpc.lean`!
  - `Completion.PublishedFresh` (`L217-231`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`) has **0 theorems and 0 callers anywhere**!
  - `L369-376`: empty `namespace Hydra.Agent.Grpc ... end Hydra.Agent.Grpc`.
- **Scattered per-command projections:** `InterpretedCommand.bind` (`L311`), `.start` (`L317`), `.observation` (`L323`) are here, while `.revoke` was placed over in `HydraWorkerRpcLaws/Grpc/Routes.lean:59`. One single `interpret_eq` homomorphism theorem over `Command` replaces all four.

### 14.2 Quantified LOC Collapse (`worker/implementations/server-laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `Grpc.lean` | 395 | 220 | -175 | Delete unused `Aligned`, `PublishedFresh`, and empty namespace; single `interpret` command homomorphism |
| **Package Total** | **395** | **220** | **-175** | **-44.3%** |

---

## 15. `packages/compute/worker/laws` (15 files, 3,660 LOC)

**Files read in full:**
- `HydraWorkerLaws/ExecutionAuthority/Caches.lean` (232 LOC)
- `HydraWorkerLaws/ExecutionAuthority/CompletionExchange.lean` (183 LOC)
- `HydraWorkerLaws/ExecutionAuthority/CompletionSession.lean` (376 LOC)
- `HydraWorkerLaws/ExecutionAuthority/Launch.lean` (480 LOC)
- `HydraWorkerLaws/ExecutionAuthority/Observation.lean` (251 LOC)
- `HydraWorkerLaws/ExecutionAuthority/Settlement.lean` (461 LOC)
- `HydraWorkerLaws/GuardedOutcome.lean` (100 LOC)
- `HydraWorkerLaws/Protocol/NamedAuthority.lean` (248 LOC)
- `HydraWorkerLaws/RemoteExecution.lean` (286 LOC)
- `HydraWorkerLaws/RemoteExecutor.lean` (102 LOC)
- `HydraWorkerLaws/SupervisedExecution.lean` (177 LOC)
- `HydraWorkerLaws/TerminationEvidence.lean` (257 LOC)
- `HydraWorkerLaws/WorkerDispatch/Observation.lean` (248 LOC)
- `HydraWorkerLaws/WorkerDispatch/RecoveredReport.lean` (198 LOC)
- `HydraWorkerLaws/WorkerDispatch/Retirement.lean` (61 LOC)

### 15.1 Incorrectly Exposed / Dead Public Proof Surface & Orphaned Code
- **100% redundant Blueprint conjunctive wrapper module (`RemoteExecutor.lean`, 102 LOC):**
  - All 3 theorems (`grant_and_enrollment_before_start`, `drain_covers_settlement`, `reconnection_adopts_live_work`, all `NO_EXT_PKG,NO_OTHER_FILE | ext=0`) simply re-export or pair `RemoteExecution.Launch.before_start`, `RemoteExecution.History.quiet`, `SupervisedExecution.checked_quiet_at_effect`, and `RemoteExecution.adopts_iff`.
- **Conjunctive paste-up & duplicate theorem (`GuardedOutcome.lean`, 100 LOC):**
  - `atomic_resolve_refines` (`L34`, `NO_EXT_PKG,NO_OTHER_FILE`) is a 4-way `∧` pairing `GrantRecovery.postgres_resolve_refines`, `sqlite_resolve_refines`, `decisions_subset_steps`, and `Request.resolve_committed`.
  - `overlapping_replacement_history` (`L72`, `NO_EXT_PKG,NO_OTHER_FILE`) re-proves staleness of a superseded assignment, already proved in `CompletionSession.lean:162` (`Worker.Report.superseded`) and `Authorized.State.stale_through_steps`!
- **Dead private/public declarations and empty sections:**
  - `WorkerDispatch/Retirement.lean:45-58`: `private theorem followed` and `private theorem call_error` are **100% unused** (25% of the file is dead code from a deleted negative proof!).
  - `WorkerDispatch/RecoveredReport.lean:119-125 & 195-198`: empty `section` and empty `namespace CompletionHistory`.
  - `RemoteExecution.lean:128-132`: unused `private def late : History Bool Bool`.
  - `ExecutionAuthority/Caches.lean:227`: unused `public def StaleReply` (`NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`).
  - `ExecutionAuthority/CompletionExchange.lean:177`: unused `public structure Timeline` (`NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`).
  - `ExecutionAuthority/CompletionSession.lean:362`: unused `public def Explains` (0 theorems).
  - `Protocol/NamedAuthority.lean`: `claimOnce` (`L151`), `lost_claim` (`L157`), `UsesRelease` (`L219`), `SettlementWrite` (`L228`) are all `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`.
- **Six identical `rfl` `.withLaunchCheck` preservation theorems (`NO_BP | ext=8`):**
  - `ManagedLaunch.withLaunchCheck` (`Launch.lean:207`), `UsesExecutionAt.withLaunchCheck` (`Observation.lean:233`), `UsesExecution.withLaunchCheck` (`Observation.lean:239`), `ReleasesTo.withLaunchCheck` (`Settlement.lean:289`), `UsesJournal.withLaunchCheck` (`NamedAuthority.lean:37`), `UsesRelease.withLaunchCheck` (`NamedAuthority.lean:223`) — all have proof `:= uses` and vanish when `withLaunchCheck`'s field projections are `@[simp]`.

### 15.2 Conal Rule 9 Violations ("Prove meaning, not properties")
- **16 public predicates leaking raw `Mutex.ref` / `worker.entries.mutex.lock` / `Array.set!` internals (`Launch.lean`, `Observation.lean`, `Settlement.lean`, `Protocol/NamedAuthority.lean`, ~1,424 LOC):**
  - `Attachment`, `Handoff`, `StartRead`, `Rechecked`, `Carries`, `AtSample`, `Posted`, `BindInput`, `ObserveInput`, `CacheRead`, `RetiredRead`, `DeferredRevoke`, `SettlementEffect`, `BindMiss`, `Reconciled`, `SettlementWrite` all bake `((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock s).state = ⟨rows, u⟩` and `findExact rows h = some (i, row)` into public specifications!
  - **Root cause:** `Worker.entries` uses a raw unsorted `Array Entry` with `findIdx?` + `Array.set!` inside monolithic `IO` methods (`bind`, `start`, `observe`, `confirmQuiescence`, `settle`), forcing `stable_find`, `post_exact`, and `CacheImageOf` (`Launch.lean:55-78, 403-479`). Factoring the worker cache as a pure state machine over `Std.TreeMap (Handle ...) Entry` wrapped by one `Mutex.atomically` combinator eliminates all 16 `Mutex.ref` predicates and cuts ~750 LOC!
- **127 LOC of manual `List.splitOn` theorems to prove 16 hardcoded string unit tests (`TerminationEvidence.lean:128-255`):**
  - `parse_empty`, `parse_rejects_bad_prefix`, `parse_rejects_host_nonTermination`, `reject_single_token`, `reject_prefixed`, `reject_host_5` (`L128-209`, all `private`!) exist **solely** to prove `parse_rejects_nonTermination` (`L211-255`), which is a 16-conjunct list of concrete string literals (`""`, `"timeout"`, `"healthcheck:worker-1"`, ...)!
  - Because `TerminationEvidence` **already carries dependent validity proofs** (`hp : validProvider provider = true`, `hi : validInstanceId instanceId = true`, `hpr : validProof proof = true`), universal rejection of non-termination tokens on any `.ok ev` is a 3-line projection of `ev`'s dependent fields, and concrete literal checks reduce in 1 line by `decide`!
- **45-line `Evidenced.State.resolve` case bash (`CompletionSession.lean:288-331`, `accepted`):**
  - Manually splits `s.raw.authority k` and `s.raw.currentRecord k` instead of using the forgetful homomorphism `(s.resolve k who a d).map id Evidenced.State.authority = s.authority.resolve k who a d.status` (`Evidenced.State.resolve_forget`, which is literally used 13 lines earlier at `L280`!).

### 15.3 Quantified LOC Collapse (`worker/laws`)
| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `ExecutionAuthority/Caches.lean` | 232 | 145 | -87 | Delete dead `StaleReply`; pure `TreeMap` cache step |
| `ExecutionAuthority/CompletionExchange.lean` | 183 | 130 | -53 | Delete dead `Timeline`; direct `GrantRecovery` monotonicity composition |
| `ExecutionAuthority/CompletionSession.lean` | 376 | 240 | -136 | Delete unused `Explains`; prove `accepted` via `Evidenced.State.resolve_forget` homomorphism |
| `ExecutionAuthority/Launch.lean` | 480 | 180 | -300 | `Std.TreeMap` cache + pure transition inside `Mutex.atomically` (drops `stable_find`, `post_exact`, `CacheImageOf`) |
| `ExecutionAuthority/Observation.lean` | 251 | 115 | -136 | Pure `TreeMap` cache + `@[simp]` `withLaunchCheck` projections |
| `ExecutionAuthority/Settlement.lean` | 461 | 200 | -261 | Pure `TreeMap` cache + `Std.Do` `OptionT` specs (eliminates `Mutex.ref` critical-section predicates) |
| `GuardedOutcome.lean` | 100 | 30 | -70 | Drop duplicate `overlapping_replacement_history`; slim cross-backend alignment |
| `Protocol/NamedAuthority.lean` | 248 | 140 | -108 | Delete dead `claimOnce`/`lost_claim` toy & dead `UsesRelease`/`SettlementWrite` block |
| `RemoteExecution.lean` | 286 | 215 | -71 | Delete dead `private def late`; concise set-lattice proofs |
| `RemoteExecutor.lean` | 102 | 0 | -102 | Delete 100% redundant Blueprint conjunctive re-export wrapper |
| `SupervisedExecution.lean` | 177 | 130 | -47 | `Std.Do` `OptionT` `@[spec]` on `Executor.managed.quiesce` |
| `TerminationEvidence.lean` | 257 | 95 | -162 | Replace 127-LOC concrete-literal `splitOn` scaffolding with universal dependent-field theorem + `decide` |
| `WorkerDispatch/Observation.lean` | 248 | 150 | -98 | `Std.Do` `ExceptT` `@[spec]` eliminates manual `Succeeds`/`continue_ok` plumbing |
| `WorkerDispatch/RecoveredReport.lean` | 198 | 145 | -53 | Delete 2 empty shells; reuse `GrantRecovery` monotonicity |
| `WorkerDispatch/Retirement.lean` | 61 | 35 | -26 | Delete unused `private theorem followed` & `private theorem call_error` |
| **Package Total** | **3,660** | **1,950** | **-1,710** | **-46.7%** |

---

## Aggregate Quantified LOC Table — Slice 7 (All 15 Law Packages)

| # | Law Package Directory | Files | Current LOC | Target Derived LOC | Δ LOC | % Reduction | Primary Collapse Mechanism |
|---:|---|---:|---:|---:|---:|---:|---|
| 1 | `compute/evaluation/implementations/grpc-laws` | 5 | 1,397 | 430 | -967 | -69.2% | Indexed `BlobQuery` GADT collapses 4 cloned range namespaces + `Std.Do` `ReadM` specs + derived `MessageIso` |
| 2 | `compute/evaluation/implementations/linux-laws` | 2 | 937 | 305 | -632 | -67.4% | Delete self-referential law-defined `IO` wrappers (`Telemetry/Report.lean`); factor `Detached` over `Journal.StoreM` |
| 3 | `compute/evaluation/implementations/nix-cache-laws` | 3 | 184 | 75 | -109 | -59.2% | Delete empty `InputStaging.lean`, 3 empty shells in `JoinReceipt.lean`, and 4 dead boolean tautologies in `Profiles.lean` |
| 4 | `compute/evaluation/laws` | 21 | 6,340 | 3,415 | -2,925 | -46.1% | Unify `pullM`/`pullBlobM` & `Poll.Calls`/`Reads`; derive `validatePage` via `Decidable`; `Std.TreeMap` executable models; move 0-theorem files out |
| 5 | `compute/metering/implementations/darwin-laws` | 1 | 143 | 85 | -58 | -40.6% | Delete 30-LOC conjunctive paste-up `process_telemetry_refinement` |
| 6 | `compute/metering/implementations/linux-laws` | 1 | 52 | 35 | -17 | -32.7% | `Std.Do` `OptionT` `@[spec]` rules |
| 7 | `compute/metering/laws` | 6 | 1,781 | 1,170 | -611 | -34.3% | Delete abandoned `Snapshot`/`replayUpdates` & dead `finShare`; use `WithTop Nat` + `Prod.instSemilatticeSup` |
| 8 | `compute/placement/implementations/grpc-laws` | 5 | 2,611 | 1,200 | -1,411 | -54.0% | Delete 6 empty `vcgen` sections & ~200 LOC orphaned error inductives; discharge 6 codec hypotheses via `MessageIso` |
| 9 | `compute/placement/laws` | 8 | 1,657 | 1,060 | -597 | -36.0% | Unify `Window` / `Retry` / `RecurringRetry` temporal settlement; delete orphaned `Visits` & `worker_charge` fixtures |
| 10 | `compute/planning/implementations/systemd-laws` | 1 | 44 | 25 | -19 | -43.2% | Remove dead `private theorem endpoints` |
| 11 | `compute/planning/laws` | 2 | 699 | 375 | -324 | -46.4% | Remove 148-LOC zero-theorem `section Minimum`; relocate `PhaseCollection` & drop duplicate `poll`/`scan` |
| 12 | `compute/worker/implementations/grpc-laws` | 7 | 2,330 | 975 | -1,355 | -58.2% | `uint64` proto IDs + reflective `ProtoSchema.checkPrefixRequired` + `PartialIso` collapses 955 LOC of roundtrip files |
| 13 | `compute/worker/implementations/nix-execution-laws` | 7 | 1,496 | 725 | -771 | -51.5% | Delete 45-LOC copy-pasted CLI flags & half-deleted `Positive.lean` scaffolding; modular `@[spec]` replaces 25-existential `vcgen` |
| 14 | `compute/worker/implementations/server-laws` | 1 | 395 | 220 | -175 | -44.3% | Delete unused `Aligned` & `PublishedFresh`; single `interpret` command homomorphism |
| 15 | `compute/worker/laws` | 15 | 3,660 | 1,950 | -1,710 | -46.7% | Pure `Std.TreeMap` worker cache eliminates 16 `Mutex.ref`/`Array.set!` predicates; delete `RemoteExecutor.lean` wrapper & 127-LOC `splitOn` unit-test proof |
| **TOTAL** | **15 Law Packages** | **85** | **23,726** | **12,045** | **-11,681** | **-49.2%** | |

---

## Top 10 Highest-LOC Proof-Surface / Exposure Collapses in Slice 7

1. **Worker `ExecutionAuthority` `Std.TreeMap` Cache + Single `Mutex.atomically` Homomorphism (`-784 LOC` across `HydraWorkerLaws/ExecutionAuthority/{Launch,Observation,Settlement,Caches}.lean`):**
   - Replaces raw unsorted `Array Entry` + `findIdx?` + `Array.set!` inside monolithic `IO` methods with a pure state machine over `Std.TreeMap Handle Entry`, eliminating `stable_find`, `post_exact`, `CacheImageOf`, and **16 public predicates** that leak `((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock s).state` into callers.
2. **Worker Protobuf `PartialIso` + Native `uint64` Schema + Reflective `checkPrefixRequired` (`-770 LOC` across `HydraWorkerRpcLaws/{Grpc/FootprintRoundtrip,Grpc/Roundtrip,NamedAuthority/Roundtrip}.lean`):**
   - Collapses 955 LOC of manual request round-trip proofs (of which **274-LOC `FootprintRoundtrip.lean` and 9 additional public theorems have `ext=0` and zero Blueprint references!**) to ~185 LOC by storing numeric IDs as protobuf `uint64` instead of decimal `String`, moving `decodeRepeatedBytes_encode` and reflective `checkPrefixRequired` to `HydraTransportLaws`, and composing `MessageIso` with `PartialIso`.
3. **Evaluation gRPC Indexed `BlobQuery` GADT + `Std.Do` `ReadM` Specs (`-914 LOC` across `HydraEvaluationRpcLaws/{Page/Observation,ReportRanges/Fallback,ReportRanges/Serving}.lean`):**
   - Indexing `BlobQuery : Header → Seal → Type` collapses the 4 cloned namespaces (`Chunk`, `OpenSource`, `TerminalRange`, `RecordRange`) in `Serving.lean`, deletes dead `BlobRefusal`/`Interrupted`/`UsesClient`/`RequestCodec`/`ReplyCodec`, and replaces ~900 LOC of manual `ReaderT`/`ExceptT`/`EIO.bind_ok` unrolling with `Std.Do` `@[spec]` rules and derived `MessageIso`.
4. **Placement gRPC `SnapshotUpload` Orphan Cleanup + Derived `MessageIso` + `Std.Do` Specs (`-1,411 LOC` across `HydraPlacementRpcLaws/Grpc/{Routes,Upload,Upload/Core,Upload/History}.lean`):**
   - Deletes **6 empty `vcgen` sections** and **~200 LOC of orphaned error-classification inductives** (`Unary.Refusal`, `AppendStopped`, `PackingRefusal`, `ExchangeStopped`, `Interruption`, `Read.Interrupted`, `Read.Stopped`, `Read.CallError`, `Reservations`), discharges 6 unproved codec hypotheses (`Unary.Faithful`, `Delivery.Codec`, `inputCodec`, `outputCodec`, `requestCodec`, `replyCodec`) via `MessageIso`, and replaces decimal-stringified offsets (`toString offset`) with `uint64`.
5. **Evaluation Range & Polling Trace Unification + Derived `Decidable` Page Validator (`-1,041 LOC` across `HydraEvaluationLaws/{ReportRanges/Reader,Remote/Poll}.lean`):**
   - Unifies `pullM` (`Calls`) into `pullBlobM` (`BlobCalls` with `Ext = Unit`), unifies `Poll.Calls` and `PageHistory.Reads` into one parameterized trace inductive, privatizes `NO_BP,NO_EXT_PKG` `Cslib.FreeM` helpers (`ReadOp`, `loopFree`, `pullFree`, `ReturnsFold`), and derives `validatePage` directly from `Decidable (EvaluationPages.Accepts ...)` (turning 90 lines of `forIn` / `iterate 5 split` proof into 1 line).
6. **Modular `NixExecutionBoundary` Capability Specs + Removal of Copy-Pasted CLI Arrays & Orphaned Scaffolding (`-560 LOC` across `HydraNixExecutionLaws/NixExecutionBoundary/{Service,Positive}.lean`):**
   - Deletes 45 LOC of copy-pasted systemd/Nix CLI flag string arrays (`buildService`, `buildArguments`, `localBuild`) and 90 LOC of orphaned scaffolding in `Positive.lean` (`successRecord`, `Readback`, `ClaimHistory`, 2 empty sections), and decomposes the 65-line `EIO.bind_ok` chain (`completed_admission_using`) and 25-existential `Admitted.ordered_entry` into modular capability `@[spec]` lemmas.
7. **Unified `SchedulerProgress` Temporal Retry-Window Theorem (`-573 LOC` across `HydraEvaluationLaws/Execution/CausalAdmission.lean` and `HydraPlacementLaws/{Admission,Admission/Dispatch}.lean`):**
   - Unifies the three parallel retry/contention wrappers (`CausalAdmission.Window`, `CausalAdmission.Retry`, `CausalAdmission.RecurringRetry`) across `HydraEvaluationLaws` and `HydraPlacementLaws` into a single `Filter.atTop` / `FirstSince` settlement theorem, and deletes dead `worker_charge` and public `Example` fixtures.
8. **Executable `Std.TreeMap` Reference Ledgers for `ShardAuthority` & `ShardReportIdentity` (`-500 LOC` across `HydraEvaluationLaws/Execution/{ShardAuthority,ShardReportIdentity}.lean`):**
   - Replaces `noncomputable` `classical` `Function.update` function-space ledgers with executable `Std.TreeMap` maps, collapsing 75 lines of manual `ext` scope-conservation set proofs into `Finset.biUnion` partition algebra and deleting two dead `attempt_injective` theorems and an empty `AuthorityPromotion` shell.
9. **Removal of Self-Referential Law-Defined `IO` Procedures & Zero-Theorem Modules (`-606 LOC` across `HydraEvaluationLinuxLaws/Runtime/ManagedIets/Telemetry/Report.lean`, `HydraPlanningLaws/Forecast/Locality/Coverage.lean`, `HydraEvaluationLaws/{ShardPlanner,RealizationHandoff,IetsStats}.lean`, `HydraEvaluationNixCacheLaws/{InputStaging,Profiles}.lean`):**
   - Removes law-file-only `IO` wrappers proved only against themselves (`Segment.reopen`, `Segment.reopenCpu`, `ExitClaim.reportSample` in `Telemetry/Report.lean`), removes the 148-LOC zero-theorem `section Minimum` in `Coverage.lean`, relocates zero-theorem runtime modules (`ShardPlanner.lean`, `RealizationHandoff.lean`) out of `-laws`, and deletes empty `InputStaging.lean` and dead `Profiles.lean`.
10. **Metering `WithTop Nat` Partial-Charge Carrier + `Prod.instSemilatticeSup` + Dead Scaffolding Removal (`-495 LOC` across `HydraMeteringLaws/{PhaseCharges,UsageEndpoints,UsageWindow}.lean`):**
    - Deletes the abandoned 45-LOC `Snapshot`/`replayUpdates` block in `UsageWindow.lean`, deletes unused `finShare`, derives `SemilatticeSup` for `Batch` and `CpuCut` via `Prod.instSemilatticeSup`, and uses `WithTop Nat` (`totalTop`) as the actual carrier of `CpuWindow.total` and `PhaseAccounting.cpuTotal`.

---

## Verified Full-Read Manifest Checklist (`85 / 85` Files, `23,726 / 23,726` LOC)

Every single file listed in `manifest_slice7_laws.txt` was read in full from line 1 to EOF (including byte-offset and line-range continuations for all files exceeding 800 lines or 46,080 bytes: `Serving.lean`, `CausalAdmission.lean`, `Poll.lean`, `Reader.lean`, `Upload/History.lean`, and `NixExecutionBoundary/Service.lean`). Exact sum of line counts matches the manifest target with **zero discrepancy (`23,726 / 23,726` LOC)**:

- [x] 1. `packages/compute/evaluation/implementations/grpc-laws/HydraEvaluationRpcLaws/LargeRecordTransport.lean` (1–73, 73 LOC)
- [x] 2. `packages/compute/evaluation/implementations/grpc-laws/HydraEvaluationRpcLaws/Page/Observation.lean` (1–324, 324 LOC)
- [x] 3. `packages/compute/evaluation/implementations/grpc-laws/HydraEvaluationRpcLaws/ReportRanges/Fallback.lean` (1–339, 339 LOC)
- [x] 4. `packages/compute/evaluation/implementations/grpc-laws/HydraEvaluationRpcLaws/ReportRanges/Origin.lean` (1–134, 134 LOC)
- [x] 5. `packages/compute/evaluation/implementations/grpc-laws/HydraEvaluationRpcLaws/ReportRanges/Serving.lean` (1–527, full 59,069 bytes in 2 reads, 527 LOC)
- [x] 6. `packages/compute/evaluation/implementations/linux-laws/HydraEvaluationLinuxLaws/Runtime/ManagedIets/Replay.lean` (1–576, 576 LOC)
- [x] 7. `packages/compute/evaluation/implementations/linux-laws/HydraEvaluationLinuxLaws/Runtime/ManagedIets/Telemetry/Report.lean` (1–361, 361 LOC)
- [x] 8. `packages/compute/evaluation/implementations/nix-cache-laws/HydraEvaluationNixCacheLaws/InputStaging.lean` (1–14, 14 LOC)
- [x] 9. `packages/compute/evaluation/implementations/nix-cache-laws/HydraEvaluationNixCacheLaws/ManagedIets/JoinReceipt.lean` (1–122, 122 LOC)
- [x] 10. `packages/compute/evaluation/implementations/nix-cache-laws/HydraEvaluationNixCacheLaws/Profiles.lean` (1–48, 48 LOC)
- [x] 11. `packages/compute/evaluation/laws/HydraEvaluationLaws/BatchAppend.lean` (1–241, 241 LOC)
- [x] 12. `packages/compute/evaluation/laws/HydraEvaluationLaws/Execution/CausalAdmission.lean` (1–800 + 801–879, 879 LOC)
- [x] 13. `packages/compute/evaluation/laws/HydraEvaluationLaws/Execution/DistributedEvaluation.lean` (1–396, 396 LOC)
- [x] 14. `packages/compute/evaluation/laws/HydraEvaluationLaws/Execution/JobPublication/Reads.lean` (1–220, 220 LOC)
- [x] 15. `packages/compute/evaluation/laws/HydraEvaluationLaws/Execution/JobPublication.lean` (1–374, 374 LOC)
- [x] 16. `packages/compute/evaluation/laws/HydraEvaluationLaws/Execution/PublishedRelease.lean` (1–175, 175 LOC)
- [x] 17. `packages/compute/evaluation/laws/HydraEvaluationLaws/Execution/ShardAuthority.lean` (1–500, 500 LOC)
- [x] 18. `packages/compute/evaluation/laws/HydraEvaluationLaws/Execution/ShardReportIdentity.lean` (1–580, 580 LOC)
- [x] 19. `packages/compute/evaluation/laws/HydraEvaluationLaws/Execution/SharedAdmission.lean` (1–178, 178 LOC)
- [x] 20. `packages/compute/evaluation/laws/HydraEvaluationLaws/IetsDiscovery.lean` (1–102, 102 LOC)
- [x] 21. `packages/compute/evaluation/laws/HydraEvaluationLaws/IetsStats.lean` (1–89, 89 LOC)
- [x] 22. `packages/compute/evaluation/laws/HydraEvaluationLaws/MembershipHistory.lean` (1–169, 169 LOC)
- [x] 23. `packages/compute/evaluation/laws/HydraEvaluationLaws/PhaseTelemetry.lean` (1–108, 108 LOC)
- [x] 24. `packages/compute/evaluation/laws/HydraEvaluationLaws/Prelaunch.lean` (1–104, 104 LOC)
- [x] 25. `packages/compute/evaluation/laws/HydraEvaluationLaws/Protocol/EvaluationPrelaunch.lean` (1–134, 134 LOC)
- [x] 26. `packages/compute/evaluation/laws/HydraEvaluationLaws/Protocol/EvaluationStartEdit.lean` (1–125, 125 LOC)
- [x] 27. `packages/compute/evaluation/laws/HydraEvaluationLaws/RealizationHandoff.lean` (1–41, 41 LOC)
- [x] 28. `packages/compute/evaluation/laws/HydraEvaluationLaws/Remote/Poll.lean` (1–800 [2 byte chunks] + 801–831, 831 LOC)
- [x] 29. `packages/compute/evaluation/laws/HydraEvaluationLaws/ReportRanges/Reader.lean` (1–800 [2 byte chunks] + 801–850, 850 LOC)
- [x] 30. `packages/compute/evaluation/laws/HydraEvaluationLaws/ReportReordering.lean` (1–163, 163 LOC)
- [x] 31. `packages/compute/evaluation/laws/HydraEvaluationLaws/ShardPlanner.lean` (1–81, 81 LOC)
- [x] 32. `packages/compute/metering/implementations/darwin-laws/HydraMeteringDarwinLaws/ProcessTelemetry.lean` (1–143, 143 LOC)
- [x] 33. `packages/compute/metering/implementations/linux-laws/HydraMeteringLinuxLaws/SystemdTelemetry.lean` (1–52, 52 LOC)
- [x] 34. `packages/compute/metering/laws/HydraMeteringLaws/EvaluationCost.lean` (1–156, 156 LOC)
- [x] 35. `packages/compute/metering/laws/HydraMeteringLaws/PhaseAccounting.lean` (1–167, 167 LOC)
- [x] 36. `packages/compute/metering/laws/HydraMeteringLaws/PhaseAlignment.lean` (1–118, 118 LOC)
- [x] 37. `packages/compute/metering/laws/HydraMeteringLaws/PhaseCharges.lean` (1–393, 393 LOC)
- [x] 38. `packages/compute/metering/laws/HydraMeteringLaws/UsageEndpoints.lean` (1–521, 521 LOC)
- [x] 39. `packages/compute/metering/laws/HydraMeteringLaws/UsageWindow.lean` (1–426, 426 LOC)
- [x] 40. `packages/compute/placement/implementations/grpc-laws/HydraPlacementRpcLaws/Grpc/Routes.lean` (1–409, 409 LOC)
- [x] 41. `packages/compute/placement/implementations/grpc-laws/HydraPlacementRpcLaws/Grpc/Upload/Core.lean` (1–504, 504 LOC)
- [x] 42. `packages/compute/placement/implementations/grpc-laws/HydraPlacementRpcLaws/Grpc/Upload/History.lean` (1–800 + 801–843, 843 LOC)
- [x] 43. `packages/compute/placement/implementations/grpc-laws/HydraPlacementRpcLaws/Grpc/Upload.lean` (1–664, 664 LOC)
- [x] 44. `packages/compute/placement/implementations/grpc-laws/HydraPlacementRpcLaws/Grpc.lean` (1–191, 191 LOC)
- [x] 45. `packages/compute/placement/laws/HydraPlacementLaws/Admission/Dispatch.lean` (1–424, 424 LOC)
- [x] 46. `packages/compute/placement/laws/HydraPlacementLaws/Admission.lean` (1–201, 201 LOC)
- [x] 47. `packages/compute/placement/laws/HydraPlacementLaws/BudgetSelection.lean` (1–21, 21 LOC)
- [x] 48. `packages/compute/placement/laws/HydraPlacementLaws/Execution/PlacementAuthority.lean` (1–114, 114 LOC)
- [x] 49. `packages/compute/placement/laws/HydraPlacementLaws/Planning/Binding.lean` (1–178, 178 LOC)
- [x] 50. `packages/compute/placement/laws/HydraPlacementLaws/Protocol/Placement.lean` (1–86, 86 LOC)
- [x] 51. `packages/compute/placement/laws/HydraPlacementLaws/Protocol/PlacementUpload.lean` (1–362, 362 LOC)
- [x] 52. `packages/compute/placement/laws/HydraPlacementLaws/Visits.lean` (1–271, 271 LOC)
- [x] 53. `packages/compute/planning/implementations/systemd-laws/HydraPlanningSystemdLaws/SystemdBaseline.lean` (1–44, 44 LOC)
- [x] 54. `packages/compute/planning/laws/HydraPlanningLaws/Forecast/Locality/Coverage.lean` (1–385, 385 LOC)
- [x] 55. `packages/compute/planning/laws/HydraPlanningLaws/Forecast/PhaseCollection.lean` (1–314, 314 LOC)
- [x] 56. `packages/compute/worker/implementations/grpc-laws/HydraWorkerRpcLaws/Grpc/FootprintRoundtrip.lean` (1–274, 274 LOC)
- [x] 57. `packages/compute/worker/implementations/grpc-laws/HydraWorkerRpcLaws/Grpc/Roundtrip.lean` (1–322, 322 LOC)
- [x] 58. `packages/compute/worker/implementations/grpc-laws/HydraWorkerRpcLaws/Grpc/Routes.lean` (1–586, 586 LOC)
- [x] 59. `packages/compute/worker/implementations/grpc-laws/HydraWorkerRpcLaws/NamedAuthority/Resolve.lean` (1–252, 252 LOC)
- [x] 60. `packages/compute/worker/implementations/grpc-laws/HydraWorkerRpcLaws/NamedAuthority/Roundtrip.lean` (1–359, 359 LOC)
- [x] 61. `packages/compute/worker/implementations/grpc-laws/HydraWorkerRpcLaws/WorkerDispatch/Grpc/NamedControl.lean` (1–217, 217 LOC)
- [x] 62. `packages/compute/worker/implementations/grpc-laws/HydraWorkerRpcLaws/WorkerDispatch/Grpc.lean` (1–320, 320 LOC)
- [x] 63. `packages/compute/worker/implementations/nix-execution-laws/HydraNixExecutionLaws/Authority/Protocol/NamedAuthority/Staging.lean` (1–284, 284 LOC)
- [x] 64. `packages/compute/worker/implementations/nix-execution-laws/HydraNixExecutionLaws/InputRetention.lean` (1–29, 29 LOC)
- [x] 65. `packages/compute/worker/implementations/nix-execution-laws/HydraNixExecutionLaws/NativeResult.lean` (1–49, 49 LOC)
- [x] 66. `packages/compute/worker/implementations/nix-execution-laws/HydraNixExecutionLaws/NixExecutionBoundary/JointFence.lean` (1–168, 168 LOC)
- [x] 67. `packages/compute/worker/implementations/nix-execution-laws/HydraNixExecutionLaws/NixExecutionBoundary/Positive.lean` (1–145, 145 LOC)
- [x] 68. `packages/compute/worker/implementations/nix-execution-laws/HydraNixExecutionLaws/NixExecutionBoundary/Service.lean` (1–750, full 59,862 bytes in 2 reads, 750 LOC)
- [x] 69. `packages/compute/worker/implementations/nix-execution-laws/HydraNixExecutionLaws/RealizationTelemetry.lean` (1–71, 71 LOC)
- [x] 70. `packages/compute/worker/implementations/server-laws/HydraWorkerServerLaws/Grpc.lean` (1–395, 395 LOC)
- [x] 71. `packages/compute/worker/laws/HydraWorkerLaws/ExecutionAuthority/Caches.lean` (1–232, 232 LOC)
- [x] 72. `packages/compute/worker/laws/HydraWorkerLaws/ExecutionAuthority/CompletionExchange.lean` (1–183, 183 LOC)
- [x] 73. `packages/compute/worker/laws/HydraWorkerLaws/ExecutionAuthority/CompletionSession.lean` (1–376, 376 LOC)
- [x] 74. `packages/compute/worker/laws/HydraWorkerLaws/ExecutionAuthority/Launch.lean` (1–480, 480 LOC)
- [x] 75. `packages/compute/worker/laws/HydraWorkerLaws/ExecutionAuthority/Observation.lean` (1–251, 251 LOC)
- [x] 76. `packages/compute/worker/laws/HydraWorkerLaws/ExecutionAuthority/Settlement.lean` (1–461, 461 LOC)
- [x] 77. `packages/compute/worker/laws/HydraWorkerLaws/GuardedOutcome.lean` (1–100, 100 LOC)
- [x] 78. `packages/compute/worker/laws/HydraWorkerLaws/Protocol/NamedAuthority.lean` (1–248, 248 LOC)
- [x] 79. `packages/compute/worker/laws/HydraWorkerLaws/RemoteExecution.lean` (1–286, 286 LOC)
- [x] 80. `packages/compute/worker/laws/HydraWorkerLaws/RemoteExecutor.lean` (1–102, 102 LOC)
- [x] 81. `packages/compute/worker/laws/HydraWorkerLaws/SupervisedExecution.lean` (1–177, 177 LOC)
- [x] 82. `packages/compute/worker/laws/HydraWorkerLaws/TerminationEvidence.lean` (1–257, 257 LOC)
- [x] 83. `packages/compute/worker/laws/HydraWorkerLaws/WorkerDispatch/Observation.lean` (1–248, 248 LOC)
- [x] 84. `packages/compute/worker/laws/HydraWorkerLaws/WorkerDispatch/RecoveredReport.lean` (1–198, 198 LOC)
- [x] 85. `packages/compute/worker/laws/HydraWorkerLaws/WorkerDispatch/Retirement.lean` (1–61, 61 LOC)
