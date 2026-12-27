# Carbon Deep Audit — Stage 2B: Cross-Slice Algebraic & Domain Isomorphism Expansion

- **Scope:** Horizontal cross-slice discovery across all `1,051` Lean files (`216,530` total LOC; `120,895` non-law runtime/service LOC across `722` files in Slices 1–4 + `95,635` law/proof LOC across `329` files).
- **Method:** Side-by-side source verification of all `22` cross-subsystem `structure` clusters, `7` cross-subsystem `inductive` clusters, `38` cross-subsystem function signature clusters, and `90` cross-package 6-line clones against Conal Elliott's denotational design discipline (`reasoning-and-design-guidance.md`) and pinned Lean 4.37.1 libraries (`Mathlib`, `Batteries`, `Cslib`, `Std` (`TreeMap`, `TreeSet`, `DTreeMap`), `Cli`, `Qq`, `deriving`).
- **Strict Anti-Double-Counting Rule:** Every table below separates **(A) Single-Slice Net Δ LOC already claimed in Stage 1 (`stage1_slice1.md`..`stage1_slice4.md`)** from **(B) Strictly Disjoint Cross-Slice-Only Net Δ LOC** — reductions that *only* become possible when unifying declarations across `storage ↔ control ↔ compute ↔ gateways ↔ services` (and deducting the shared module investment once). Zero lines are double-counted.

---

## 1. Executive Summary & Cross-Slice Headline Findings

### 1.1 Headline Conal Rule 2 Finding: The 6-Package SQLite `TEXT`-Sorting Contagion
Side-by-side reading exposed a textbook violation of Conal Rule 2 (*"Do not let the instrument shape the model"*):
1. `HydraCompletionSQLite/ResourceReserved.lean:34,43,365-372` stores `UInt64` columns as `request_id TEXT, generation TEXT, operation TEXT` and orders held-grant cursors by `(length(request_id), request_id, generation, operation)` — sorting `request_id` numerically via length-prefix, **but sorting `generation` and `operation` in ASCII decimal order (`"10" < "2"`)**!
2. `HydraCompletionPostgres/ResourceReserved.lean:354-357, 405-406` (`HeldPage.Position.before` and `HeldPage.columns`) stores `numeric(20,0)` in PostgreSQL, yet **explicitly casts `generation::text COLLATE "C", operation::text COLLATE "C"` in PostgreSQL queries** and defines `Position.before` using `compare (toString x.key.generation) (toString y.key.generation)` solely to mimic SQLite's ASCII `TEXT` quirk!
3. `HydraWorkerRecoverySQLite/Recovery.lean:35-37, 243-260` (`unsettledSQLite`) orders `ORDER BY g.request_id, g.generation, g.assignment` (all three as raw ASCII decimal `TEXT`, without even `length(request_id)`!), which then **infected the gRPC wire protocol specification** in `HydraWorkerRpc/NamedAuthority/Managed/Codec.lean:254-268`:
   ```lean
   -- The named SQLite authority orders each column by its canonical decimal text.
   private def position (p : UInt64 × UInt64 × Nat) := [toString p.1, toString p.2.1, toString p.2.2]
   ```
4. Simultaneously, `HydraEvaluationSQLite/Journal.lean:169-240, 308-323`, `HydraQueueSQLite/NamedEvaluationMaterialization/Journal.lean:105-115, 134, 232`, and `HydraRegistryShardSQLite/ReplayCheckpoint.lean:73-74, 92-109` store `ordinal TEXT` and construct `(length(ordinal), ordinal)` indexes and dual-CTE queries even though every ordinal is bounded by `Int64.maxValue` (`2^63 - 1`).

Fixing the representation once via a shared `UInt64 ≃ Int64` order-preserving bias (`xor 0x8000000000000000` for SQLite `INTEGER` primary keys, or 8-byte big-endian `BLOB`) restores standard numeric `[LinearOrder (Lex (UInt64 × UInt64 × UInt64))]` across SQLite, PostgreSQL, and gRPC simultaneously.

### 1.2 Rollup of the 8 Unified Horizontal Cross-Slice Modules

| # | Unified Target Module | Subsystems Bridged | Disguised Domain Nouns Unified | Stage 1 Local Δ (Reference Only) | **Cross-Slice-Only Additional Net Δ LOC** |
|---:|---|---|---|---:|---:|
| **1** | `HydraSemantics.Cursor` & `HydraSql.CursorStore` | `foundation ↔ storage ↔ control ↔ compute ↔ gateways` | **14** cursor/frontier/watermark/round/page-token implementations → **2** algebras (`BoundedRound Key` + `SealedPrefix α ω`) + 1 `CursorStore` | `-510` | **`-340`** |
| **2** | `HydraSemantics.Authority` (`ResourceVec`, `MonotoneFilePair`, `SubscriberLedger`) | `foundation ↔ storage ↔ control ↔ compute ↔ gateways` | **11** grant/hold/lease/retirement/activation/subscriber/file-handoff machines → **3** algebras (`WithReceipts`+tombstone, `FencedCell`, lattice `ResourceVec`) | `-1,120` | **`-340`** |
| **3** | `HydraFoundation.Identity` & `HydraSql.SingletonPin` | `foundation ↔ substrates ↔ storage ↔ control ↔ compute ↔ gateways ↔ services` | **14** write-once SQL singleton policy tables + `FleetIdentity`, `RegistrationOrigin`/`OriginPair`, `ServiceEndpoint`, 8 decimal parsers, `binaryCacheSelector` | `-315` | **`-595`** |
| **4** | `HydraSemantics.TicketedHandoff` & `HydraFoundationIo.Sweep` | `foundation ↔ storage ↔ control ↔ services` | **8** two-phase stage-ticket-effect-commit loops (`Delivery`, `repairTransferredWinner`, `Promotion`, `ManagedPublication`, `SetupPostgresMain` 3-DB precommit) + **4** batch sweepers | `-240` | **`-260`** |
| **5** | `HydraFoundation.DomainAxes` (`WorkKind`, `Cardinality`) | `storage ↔ control ↔ compute ↔ gateways ↔ services` | `Snapshot.Kind` vs `PhaseProfile.Kind`, cross-slice `Link`/`GroupLink` in `WebGatewayMain`, `PostgresHost` vs `PostgresHostGroup`, `agrees` vs `acceptsResult` | `-1,780` | **`-320`** |
| **6** | `HydraFoundation.Failure` & `AdmissionLoop.SweepCtx` | `substrates ↔ storage ↔ control ↔ gateways ↔ services` | **128** `String.contains` / `[known_refusal]` / English `IO.Error` matchers → typed `HydraError` (`SqlError` FFI SQLSTATE + `Grpc.CallError` + `ContentionKind`) | `-385` | **`-185`** |
| **7** | `HydraCompletionApi.DispatchHandle`, `HexBytes`, & `HydraSystemd` | `foundation ↔ storage ↔ control ↔ compute ↔ gateways` | **10** 6-field `DispatchHandle` shadow structs, **21** `Array Nat` JSON byte encodings, `SystemdUnit` punctuation-stripping, `evaluation` ↔ `worker` ↔ `elasticity` `systemd-run` sandboxes | `-560` | **`-295`** |
| **8** | `HydraTransport.ChallengeEchoRpc` & Wire Helpers | `substrates ↔ control ↔ compute` | **11** 32-byte-nonce challenge-echo unary gRPC services + 3 copy-pasted `serveSingleFrame` guards + duplicated `headerValues`/`fieldBytes`/`singularFields` | `-874` | **`-145`** |
| | **Total Non-Overlapping Horizontal Expansion** | **All 7 Top-Level Layers** | | *(Stage 1: `-40,957`)* | **`-2,480` LOC** |

> **Combined Non-Law Baseline Check:** Stage 1 single-slice reductions (`-40,957 LOC`) + Stage 2B strictly disjoint cross-slice reductions (`-2,480 LOC`) = **`-43,437 LOC` (`-35.9%`)** out of `120,895` non-law LOC (`→ 77,458 LOC`), before counting the downstream proof-surface collapse across the `95,635` LOC of `*Laws` packages.

---

## 2. Full Disposition of Cross-Subsystem Structural & Signature Census Clusters

Every cluster in `cross_slice_type_clusters.txt` (`22` structure + `7` inductive clusters) and `cross_slice_signature_clusters.txt` (`38` signature clusters) was inspected in source side-by-side to separate **real semantic isomorphisms** from **accidental field-shape coincidences** (Conal Rule 4: *"Signatures alone are form without essence"*).

### 2.1 Structure Clusters (`22 / 22` Verified)

| Cluster Shape | Count / Subsystems | Verdict & Exact Side-by-Side Disposition |
|---|---:|---|
| `String × String × String` | `13` / `9` | **Split:** **(1) True Isomorphism (4×):** `ProposalBatch.Scope` (`ProposalBatch.lean:13`), `BuildIngress.Scope` (`BuildIngress.lean:17`), `ReservationIdentity` (`ReservationIdentity.lean:7`), `WarmPool.Postgres.Fleet` (`WarmPool.lean:51`) — all pin `(domain/pool, ledgerHistory, activationScope)` (§5 / Module 3). **(2) Wire Codec Mirror (4×):** `WorkerRpc.Evidence` (`Grpc/Wire.lean:37`, wire mirror of `Control.Evidence`), `Selection`, `UploadRead`, `ManagedOffer` → `deriving ProtoCodec`. **(3) Coincidence (5×):** `PhaseProfile.Execution`, `Allocation.ScopeOwner`, `JobsetCloneRequest`, `SQLiteMode.WorkerScope` (3 DDL identifiers), `Http.Subscriber{Register,Ack}Body`, `GeneratedDrvPath`. |
| `String × String` | `7` / `5` | **Split:** **(1) True Isomorphism (2×):** `ManagedWarm.Fleet { history, scope }` (`ManagedWarm.lean:37`, projection of `ReservationIdentity`) and `SetupPostgresMain.OriginPair { evaluation, realization }` (`HydraManagedWarmSetupPostgresMain.lean:277`, verbatim re-declaration of `DurableQueue.RegistrationOrigin`!). **(2) Coincidence (5×):** `DbIdentity { db, sysId }`, `SubscriberWithdrawBody`, `FootprintReply`, `UploadPosition`, `Resource`. |
| `ByteArray × String` | `10` / `3` | **Split:** **(1) True Wire Isomorphism (4×):** `AuthorityPageRequest`, `AuthorityPageReply`, `AuthorityBlobChunkRequest`, `AuthorityBlobChunkReply` (`HydraEvaluationRpc/Grpc/Generated.lean:86-198`) are 4 copies of one `AuthorityEnvelope { authority : String, payload : ByteArray }`. **(2) Coincidence (6×):** `ReportAt` (eliminated by index-derived ordinals), `Terminal`, `ShardPlanner.Context`, `PlanReply`, `UploadHeader`, `ManagedRow`. |
| `Nat × String` | `6` / `3` | **Split:** **(1) True Isomorphism A (2× + `Directory.Address`):** `NativeWorker.Endpoint { host, port }` (`NativeWorker.lean:46`) ≅ `ExecutorDirectory.Address { host, port }` (`ExecutorDirectory.lean:19`) → `ServiceEndpoint` (§5). **(2) True Isomorphism B (2×):** `EvaluationAdmission.Config { pool, slots }` (`EvaluationAdmission.lean:30`) ≅ `RemoteReservations { pool, slots }` (`Remote/Config.lean:168`) → `ScalarPoolQuota`. **(3) Coincidence (2×):** `Notifications.Subscriber { name, generation }`, `NamedEvaluationConsumer.Destination`. |
| `FilePath × FilePath × String` & `FilePath × FilePath` | `3` / `3` & `2` / `2` | **True Substrate Symptom (5×):** `SQLiteGrantProposalJournal.SQLiteCtx` (`GrantProposalJournal.lean:71`), `BuildIngress.Read.Source` (`Read.lean:93`), `AttemptLogs.Config` (`AttemptLogs.lean:49`), `SQLiteIdentity.SourceCtx` (`Identity.lean:20`), `ExecutionConfig` (`Core.lean:51` is paths, separate). The 4 SQLite structs (plus `ReplayCheckpoint.Store` and `Materialization.SQLite.SQLiteCtx`) all bundle `(sqliteExe, dbFile[, scope])` solely for CLI `sqlite3` spawning; replaced by one `SQLiteFfi` connection handle. |
| `Nat × String × String × String` | `3` / `3` | **Partial (2 of 3):** `NamedDemand.Row { name, path, narHash, narSize }` (`Reference.lean:49`) embeds `PublicationEvidence.Artifact { path, narHash, narSize }` + output `name`. `PhaseProfile.Citation` and `GroupExpansion.CursorRow` are coincidences. |
| `Array Nat × Nat` | `2` / `2` | **Shared Carrier, Distinct Saturation Policy:** `JobsetDispatch.State { running, nextObservation }` (`JobsetDispatch.lean:69`) vs `HydraSql.SlotTracker { active, nextOverflow }` (`SlotTracker.lean:13`). Both are `Mutex`-guarded `Vector Nat n × Nat` occupancy trackers suffering from unindexed `Array` bounds checks; `SlotTracker` multiplexes unbounded callers idle-first, while `JobsetDispatch` enforces `running[i] < slots[i]` on a `Condvar`. Share `OccupancyVector n := Vector Nat n`, keep policies distinct. |
| `Array Route × Journal` | `2` / `2` | **True Isomorphism:** `HydraWeb.BuildNotifications.Config` (`Notifications.lean:64`) is the multi-backend (`sqlite | postgres`) generalization of `HydraNotificationsSQLite.BuildDecisions.Config` (`BuildDecisions.lean:34`). |
| `Assignment × String × UInt64^4` | `2` / `2` *(10× repo-wide)* | **100% Verbatim Cross-Slice Isomorphism:** `NativeResult.Binding` (`HydraNixExecution/NativeResult.lean:29`) and `SharedResult.Binding` (`HydraWeb/Jobsets/Publication.lean:442`) are character-for-character identical 6-field flattenings of `DispatchHandle`, alongside 8 more copies across `worker`, `web`, `delivery`, and `queue` (§9 / Module 7). |
| Remaining 12 `2–3` struct clusters | `25` structs | **Verified Coincidences / Generated Proto Wire Types:** (`ByteArray × String^2`, `Array String × String`, `ByteArray^2`, `Json × String`, `String × UInt64`, `ByteArray^2 × String`, `Nat^2 × String`, `Nat × String^2`, `ByteArray^3 × String`, `ByteArray × String^2 × UInt32`, `Nat × Option String × String^2`, `String^4`). All wire structs collapse via `deriving ProtoCodec`; `ResourceReservedSQLite.Round` (`String × UInt64`) joins Module 1 (`BoundedRound`). |

### 2.2 Inductive Clusters (`7 / 7` Verified)

| Cluster Shape | Count / Subsystems | Verdict & Exact Side-by-Side Disposition |
|---|---:|---|
| `2 ctors (0 \| 0)` | `19` / `12` | **True Cross-Slice Isomorphism (2×):** `Snapshot.Kind` (`HydraPlacementApi/Snapshot/Basic.lean:27`) ≅ `PhaseProfile.Kind` (`HydraMetering/PhaseProfile.lean:14`), eliminating 5 cross-slice pattern-match conversions (§7 / Module 5). Remaining 17 are distinct domain Booleans/tags. |
| `3 ctors (0 \| 0 \| 0)` | `18` / `13` | **True Cross-Slice Sub-cluster (3×):** `Journal.BeginResult` (`created \| replayed \| conflict`, `HydraEvaluationApi/Journal.lean:199`) ≅ `TwoStageLedger.Keyed.WriteResult` (`recorded \| replayed \| conflict`, `TwoStageLedger.lean:52`) ≅ `Detached.Admission` (`Detached.lean:111`) → `WithReceipts.WriteOutcome`. Remaining 15 are distinct 3-state enums. |
| `4 ctors (0 \| 0 \| 0 \| 0)` | `7` / `6` | **True Sub-algebra (1×):** `AttemptLogs.TerminalStatus` (`AttemptLogs.lean:18`) is the terminal sub-sum of `Jobset.Status` (`Core.lean:19`) and `Catalog.WorkStatus` (`Catalog.lean:22`). Remaining 6 are coincidences. |
| `3 ctors (String^3 \| String \| 0)` | `3` / `3` | **True Cross-Slice Isomorphism (2 of 3):** `Reconciler.PredecessorEvidenceSpec` (`Reconciler/Config.lean:111`) ≅ `LostEvidenceSpec` (`HydraSchedulerPostgresMain.lean:79`) — both specify `Hydra.Agent.TerminationEvidence` CLI/config inputs! `DurableEvaluator.EvaluationOutcome` (`DurableEvaluator.lean:21`) is an arity coincidence. |
| `3 ctors (String \| 0 \| 0)`, `4 ctors (Err^3 \| 0)`, `5 ctors (0^5)` | `6` / `6` | **Verified Coincidences:** `NamedDelivery.Action` vs `Reconciler.Visit`; `ReportMaterialization.ReadError` vs `EvaluationWork.Error`; `Authorized.ResolveResult` vs `Sessions.Progress.State`. Do NOT merge. |

### 2.3 High-Signal Cross-Subsystem Signature Clusters (`38 / 38` Verified)

- **100% Verbatim Cross-Slice Function Clones Confirmed in Source:**
  1. **`Expected → Evidence → Bool`:** `HydraQueue/NamedRealizationConsumer.lean:81` (`agrees`) ≡ `HydraWeb/Jobsets/NativeWorker.lean:434` (`acceptsResult`) ≡ `HydraQueueNixLaws/NamedRealizationConsumer/Replay.lean:36` (`matchesOutput`) → move once to `HydraWorker.LaunchDescriptor.Expected.acceptsEvidence`.
  2. **`String → Bool` (`binaryCacheSelector`, 18 lines verbatim):** `HydraStore/DurablePublication.lean:32-49` ≡ `HydraNixExecution/LaunchScope/Preparation.lean:51-68` → move once to `HydraNixApi.StoreUri`.
  3. **`Bool → String → IO Unit` (4×) + `Option FilePath → String → IO FilePath` (3×):** `Host.check` / `Pins.ensure` / `Remote.require` / `Assertions.require`, and `Pins.resolveSQLite` / `Remote.pinnedTool` / `TriggerRegistryMain.tool` → `HydraFoundation.Config`.
  4. **`String → String → Except String Nat` / `UInt64` (8× across 6 subsystems):** `Grpc/Client.lean:60,64`, `CgroupV2.lean:6`, `ReplyPlain.lean:24`, `Proto/Strict.lean:151-161`, `Directory/Command.lean:18-27`, `SchedulerPostgresMain.lean:146,151` → `HydraFoundation.Parse.{canonicalNat, canonicalUInt64}`.
  5. **`Nat → Error → IO Nat` (`remainingMs`) & `clampPollMs` (4×):** `HydraSqlPostgresFfi/Persistent.lean:187-195` duplicates `HydraFoundationIo/Time.lean:10-18`.
  6. **`String → Option Nat → ... ByteArray` (`decodeHexExact`, 4×):** `HydraFoundation/Hex.lean:125` re-wrapped in `HydraSqlApi/Batch.lean:80`, `HydraSqlApi/ReplyPlain.lean:54`, and `HydraQueuePostgres/Cursor.lean:27`.
  7. **`Endpoint → Nat → ByteArray → IO ByteArray` (`fetch`, 4×) + `headerValues` / `fieldBytes` / `encodeEntries` / `singularFields`:** Duplicated across `HydraTransport/Grpc.lean`, `HydraPlacementRpc/Grpc.lean`, `HydraEvaluationRpc/Grpc/Client.lean`, `HydraWorkerRpc/Grpc/{Activities,Footprint,DispatchCodec}.lean`, and `HydraElasticityRpc/Planning/Baseline/Grpc.lean` (§10 / Module 8).
  8. **`Nat → Nat → Prop → Nat → Prop` (`FirstSince`):** `HydraPlacementLaws/Admission/Dispatch.lean:126` duplicates `HydraSemantics/Temporal.lean:18`.

---

## 3. Family 1 — Cursors, Frontiers, Watermarks, Rounds, & Page Tokens (`Module 1`)

### 3.1 Inventory: 14 Distinct Cursor / Frontier Implementations Across 5 Subsystems

| # | Subsystem & File:Lines | Domain Noun & Carrier | Underlying Mathematical Structure |
|---:|---|---|---|
| 1 | `foundation/semantics/HydraSemantics/KeysetScan.lean:15-326` | `KeysetScan.{pending, page, advance, Sweep}` (`[LinearOrder Key]`) | Reference specification of keyset pagination (currently unused by runtime adapters!) |
| 2 | `control/queue/core/HydraQueue/DurableQueue/Cursor.lean:11-49` + `HydraQueuePostgres/Cursor.lean:57-177` + `HydraQueueSQLite/DurableQueue/Cursor.lean:14-73` | `WindowCursorM m` / `PostgresCursor` / `SQLiteCursor` (`revision : Nat`, `marker/anchor : Option String`) | `FencedCell.VersionedCell (Option Token)` persisted in SQL with optimistic CAS (`advance : Token → m Bool`) |
| 3 | `storage/completion/implementations/sqlite/HydraCompletionSQLite/ResourceReserved.lean:387-426` | `Round { after : String, through : UInt64 }` + `grantRound` | **Bounded Round Scan:** fixes upper cut `through ← latest`, pages `(after, through]`, wraps to fresh `latest` on empty suffix |
| 4 | `control/queue/core/HydraQueue/DurableQueue/HeldRound.lean:47-113` + `HydraQueuePostgres/HeldRound.lean:96-124` + `HydraQueueSQLite/DurableQueue/HeldRound.lean:18-31` | `HeldRound.Source` + `Postgres.Cursor.{latest, page, read}` | **Exact same Bounded Round Scan** as #3 (`HeldRound.Postgres.Cursor.read` re-implements `grantRound` in Lean over `HeldPage`!) |
| 5 | `control/queue/core/HydraQueue/DurableQueue/RegistrationPage.lean:18-136` + `HydraQueuePostgres/RegistrationPage.lean` | `PagePosition { nextSource, after, through }` + `registrationBounds` + `RegistrationSourceM.turn` | **$N$-Source Round-Robin Product** of Bounded Round Scans (`Fin n × Vector (BoundedRound UInt64) n`) |
| 6 | `storage/completion/implementations/postgres/HydraCompletionPostgres/ResourceReserved.lean:319-467` & `.../sqlite/.../ResourceReserved.lean:352-385` | `HeldPage.{Window, Position, Cursor}` vs `RecordedGrant.anchor` | Single-snapshot keyset page over `GrantPos` (corrupted by ASCII `TEXT` `Position.before`!) |
| 7 | `compute/worker/api-recovery/HydraWorkerRecovery/Recovery/Core.lean` + `.../recovery-sqlite/.../Recovery.lean:243-262` + `HydraWorkerRpc/NamedAuthority/Managed/Codec.lean:77,256-268` | `ManagedScan { after, limit }` + `Command.scan` + `Codec.advances` | Keyset scan over `(request, generation, assignment)` (corrupted by ASCII `TEXT` `[toString p.1, ...]`!) |
| 8 | `gateways/web/implementations/gateway/HydraWeb/Jobsets/NamedQueue/Catalog.lean:39-105,212-224` + `PostgresCatalog.lean:67-99,179-185` | `CatalogQuery.before` / `CatalogCursor { scope, id }` (`LIMIT limit + 1`) | Keyset scan over `OrderDual UInt64` (descending invocation IDs with `limit + 1` lookahead) |
| 9 | `gateways/web/implementations/gateway/HydraWeb/Jobsets/Notifications.lean:149-186` | `BuildNotifications.scan` (`through ← lastRequest`, `after : Option UInt64`) | Single-pass ephemeral Bounded Round Scan over `(0, through]` |
| 10 | `compute/evaluation/api/HydraEvaluationApi/Journal.lean:22-56` + `core-ingestion/HydraIngestion/Remote.lean:18-99` | `Journal.Page` + `Remote.Cursor { received : Array Report, terminal : Option (Terminal Outcome) }` | **Monotone Sealed Prefix** over contiguous `Nat` ordinals $[0, \text{next})$ + immutable `Option (Nat × Outcome)` seal |
| 11 | `control/queue/core/HydraQueue/NamedEvaluationMaterialization/Checkpoint.lean:28-142` | `Checkpoint.{Position, Range}` (`next : Nat`, `terminal : Option ...`) | Pure **Monotone Sealed Prefix** transition & range-readback validator |
| 12 | `control/queue/implementations/postgres/HydraQueuePostgres/NamedEvaluationMaterialization.lean:45-334` & `.../sqlite/.../Journal.lean:21-415` | `Postgres.Snapshot` (`report_cursor.pending`) vs `SQLite.Position` (`hydra_queue_report_pending`) | Durable **Monotone Sealed Prefix + 1-Slot Pending Ticket** (`SQLite` re-defines `Position`, `checkRange`, `validatePage`!) |
| 13 | `control/registry/implementations/shard-sqlite/HydraRegistryShardSQLite/ReplayCheckpoint.lean:34-222` + `Sealing.lean:64-120` | `ReplayCheckpoint.Progress { next, count }` + `Store.verify` / `replayWithin` | Budget-bounded **Monotone Sealed Prefix** fold over an already-sealed journal (`terminal = some (count, m)`) |
| 14 | `compute/placement/implementations/grpc/HydraPlacementRpc/Grpc.lean:234-281` & `storage/completion/core/HydraCompletionPromotion/Coordinator.lean:26-34` | `Grpc.Window` (`selectWindow` cyclic byte-budget cut) & `Promotion.Position` (`WithLineage String Nat`) | Cyclic slice over `KeysetScan` (`Grpc.Window`) and `FencedCell.WithLineage` watermark (`Promotion.Position`) |

### 3.2 Target Unified Lean 4.37.1 Module Design: `HydraSemantics.Cursor` & `HydraSql.CursorStore`

```lean
module
public import HydraSemantics.KeysetScan
public import HydraSemantics.FencedCell
public import Mathlib.Order.Synonym -- OrderDual, Lex

namespace Hydra.Semantics.Cursor

/-- Numeric keyset coordinates for grants/launches, replacing ASCII decimal TEXT order. -/
public abbrev GrantPos := Lex (UInt64 × UInt64 × UInt64)

/-- Persisted state of one bounded keyset round over `[LinearOrder Key]`:
`none` = ready to capture a fresh high-watermark cut; `some (after, through)` = scanning `(after, through]`. -/
public structure BoundedRound (Key : Type) where
  cut : Option { bounds : Option Key × Key // bounds.1.all (· ≤ bounds.2) } := none
  deriving DecidableEq

/-- Generic monadic bounded-round step unifying `grantRound`, `HeldRound.Postgres.Cursor.read`,
`RegistrationSourceM.turn`, and `BuildNotifications.scan`. -/
public def BoundedRound.stepM {m : Type → Type} [Monad m] {Key Row : Type} [LinearOrder Key]
    (keyOf : Row → Key) (latest : m (Option Key))
    (readPage : (after : Option Key) → (through : Key) → m (Array Row))
    (state : BoundedRound Key) : m (Array Row × Option (BoundedRound Key)) := do
  if let some ⟨(after, through), _⟩ := state.cut then
    if after.all (· < through) then
      let rows ← readPage after through
      if h : 0 < rows.size then
        let last := keyOf (rows[rows.size - 1]'(Nat.sub_lt h Nat.zero_lt_one))
        if hle : last ≤ through then
          return (rows, some ⟨some ⟨(some last, through), by simp [hle]⟩⟩)
  let some high ← latest | return (#[], none)
  let rows ← readPage none high
  let next := rows.back?.map keyOf
  return (rows, next.bind fun last =>
    if hle : last ≤ high then some ⟨some ⟨(some last, high), by simp [hle]⟩⟩ else none)

/-- Round-robin product of `n` bounded-round cursors (`RegistrationPage.PagePosition`). -/
public structure MultiSourceRound (n : Nat) (Key : Type) where
  nextSource : Fin n
  lanes : Vector (BoundedRound Key) n

/-- Monotone sealed-prefix frontier unifying `Remote.Cursor`, `Checkpoint.Position`,
`Materialization.SQLite.Position`, and `ReplayCheckpoint.Progress`. -/
public structure SealedPrefix (Outcome : Type) where
  next : Nat := 0
  seal : Option (Nat × Outcome) := none
  valid : seal.all (fun (count, _) => decide (next ≤ count)) := by decide
  deriving DecidableEq

/-- Contiguous page without redundant per-row ordinals (row `i` has ordinal `start + i`). -/
public structure ContiguousPage (Source Report Outcome : Type) where
  source : Source
  start : Nat
  reports : Array Report
  seal : Option (Nat × Outcome)

/-- Optimistic revision-guarded cursor cell (`WindowCursorM` typed over `Token` instead of raw `String`). -/
public structure CasCursor (m : Type → Type) (Token : Type) where
  cell : FencedCell.VersionedCell (Option Token)
  advance : Token → m Bool

end Hydra.Semantics.Cursor
```

- **How each domain instantiates `HydraSemantics.Cursor`:**
  - `HydraSql.CursorStore`: One ~55-LOC parameterized SQL table adapter (`(scope_id, revision, marker_json)`) implementing `observe : Scope → IO (CasCursor IO Token)` for both PostgreSQL and SQLite (`[ToJson Token] [FromJson Token]`), replacing `HydraQueuePostgres/Cursor.lean` and `HydraQueueSQLite/DurableQueue/Cursor.lean`.
  - `HeldRound` (SQLite & Postgres) + `ResourceReservedSQLite.grantRound`: Instantiate `BoundedRound.stepM` with `Key := GrantPos` (`UInt64` stored via `UInt64 ≃ Int64` in SQLite `INTEGER`).
  - `RegistrationPage`: Instantiates `MultiSourceRound sources.size UInt64`.
  - `NamedCatalog` & `PostgresCatalog`: Instantiate `KeysetScan.page` over `Key := OrderDual UInt64` with `limit + 1` lookahead.
  - `Checkpoint`, `Materialization.{Postgres,SQLite}`, `Remote.Cursor`, and `ReplayCheckpoint`: All use `SealedPrefix Outcome` and `ContiguousPage`, deleting duplicate contiguity/bound checks.

### 3.3 Cross-Slice Files Merged / Simplified & Honest LOC Delta (`Module 1`)
- **Cross-slice files merged/simplified:** `HydraSemantics/KeysetScan.lean` (extended with `Cursor`), `HydraCompletionSQLite/ResourceReserved.lean:387-436`, `HydraCompletionPostgres/ResourceReserved.lean:328-360,405-416`, `HydraQueue/DurableQueue/{Cursor,HeldRound,RegistrationPage}.lean`, `HydraQueuePostgres/{Cursor,HeldRound}.lean`, `HydraQueueSQLite/DurableQueue/{Cursor,HeldRound}.lean`, `HydraWorkerRecoverySQLite/Recovery.lean:243-262`, `HydraWorkerRpc/NamedAuthority/Managed/Codec.lean:254-268`, `HydraRegistryShardSQLite/ReplayCheckpoint.lean:119-145`.
- **Disjoint Cross-Slice-Only Net Δ LOC:** **`-340 LOC`** (`+75 LOC` in `HydraSemantics.Cursor` + `+55 LOC` in `HydraSql.CursorStore`, minus `-470 LOC` of cross-slice `grantRound`/`HeldRound`/`GrantPos`/ASCII-cursor/sealed-prefix re-implementations strictly outside Stage 1's local SQLite-vs-Postgres cursor/checkpoint counts).

---

## 4. Family 2 — Grants, Holds, Leases, Retirements, Activations, & Subscribers (`Module 2`)

### 4.1 Inventory: 11 Authority Nouns Across 5 Subsystems → 3 Mathematical Structures

| Algebra | Domain Instantiations Across Slices | Exact Files & Lines |
|---|---|---|
| **2A. Lattice-Ordered Resource Vector** `ResourceVec := Std.TreeMap NonblankString Nat` (`+` for independent holds, `⊔` for atomic swap pairs, `≤` pointwise) | 1. `ResourceReservation.{CanonicalLimits, CanonicalCharges, Binding}` (`storage/completion`)<br>2. `ResourceReserved{Postgres,SQLite}.turnoverWhen` (`storage/completion`)<br>3. `GroupEvaluationBudget.{Policy, HoldEntry, effectiveDemand}` (`control/queue`)<br>4. `CommonDimensions` (`compute/placement`) | `HydraCompletionApi/ResourceReservation.lean:27-295`<br>`HydraCompletionPostgres/ResourceReserved.lean:77-99,660-745`<br>`HydraQueue/GroupEvaluationBudget.lean:26-250`<br>`HydraPlacement/CommonDimensions.lean:1-178` |
| **2B. Tombstone-Extended `TwoStageLedger` & `MonotoneFilePair`** (`unrecorded ≤ pending b ≤ {acked b r, retired b}`) | 5. `GrantRecovery` + `ProposalRetirement` (`storage/completion` + `storage/authority`)<br>6. `SharedSubscribers` (`control/admission`) **AND** `BuildSubscribers` (`gateways/web` in-memory `ParityStore` + `SubscribersSQLite`!)<br>7. POSIX `.lock`/`.new` write-once + 1-confirmation file pairs: `NamedDelivery.{Issuance, Direct, Command}` (`control/delivery`), `NamedReceipt.Receiver` (`control/delivery`), **AND** `ExecutionBoundary.{decide, runRetaining, retire}` (`compute/worker`!) | `HydraAuthority/ProposalRetirement.lean:20-65`<br>`HydraAdmission/SharedSubscribers.lean:18-95`<br>`HydraWebLocal/Parity.lean:337-420`<br>`HydraWeb/Jobsets/Remote/SubscribersSQLite.lean:15-198`<br>`HydraDeliveryFiles/NamedDelivery/Command.lean:169-203`<br>`HydraWorkerFilesystem/ExecutionBoundary.lean:105-218` |
| **2C. Epoch-Fenced / Versioned Cell** (`FencedCell.Cell` & `VersionedCell`) | 8. `ExecutorDirectory.Snapshot` (`control/directory`)<br>9. `WarmPool.Postgres` scaler epoch + `Intake.Lease.Term` (`control/elasticity`)<br>10. `HostGroupActivation.ActivationState` (`control/elasticity`)<br>11. `AuthorityPromotion` + `Promotion.Coordinator` (`storage/authority` + `storage/completion`) | `HydraDirectoryApi/ExecutorDirectory.lean:60-112`<br>`HydraElasticityPostgres/WarmPool.lean:230-296`<br>`HostGroupActivation.lean:80-167`<br>`HydraCompletionPromotion/Coordinator.lean:26-225` |

### 4.2 Target Unified Lean 4.37.1 Module Design: `HydraSemantics.ResourceVec`, `HydraSemantics.SubscriberLedger`, & `HydraFoundationIo.MonotoneFileCell`

```lean
module
public import Std.Data.TreeMap
public import Mathlib.Algebra.Order.Monoid.Defs
public import HydraFoundationIo.Fs

namespace Hydra.Semantics

public abbrev NonBlankName := { s : String // !s.trimAscii.isEmpty }

/-- Canonical finitely-supported resource demand/capacity vector (`Resource →₀ ℕ`).
Replaces `CanonicalLimits`, `CanonicalCharges`, `Array Charge` in `GroupEvaluationBudget`,
and parallel arrays in `CommonDimensions`. -/
public structure ResourceVec where
  entries : Std.TreeMap NonBlankName Nat := {}
  deriving DecidableEq, Repr

/-- Independent holds combine by pointwise addition `+`. -/
public instance : AddCommMonoid ResourceVec := ...
/-- Atomic takeover/turnover pairs (`beginSwap`, `turnoverWhen`) combine by pointwise join `⊔` (`max`). -/
public instance : SemilatticeSup ResourceVec := ...
/-- Capacity admissibility `demand ≤ limits` (with domain inclusion `demand.keys ⊆ limits.keys`). -/
public def ResourceVec.FitsIn (demand limits : ResourceVec) : Bool :=
  demand.entries.all fun k v => match limits.entries[k]? with
    | some cap => v ≤ cap
    | none => false

/-- Unified subscriber demand + delivery-receipt entry shared by `HydraAdmission.SharedSubscribers`,
`HydraWebLocal.Parity`, and `HydraWeb.Remote.SubscribersSQLite`. -/
public structure SubscriberRecord (Owner Occurrence Receipt : Type) where
  owner : Owner
  occurrence : Occurrence
  active : Bool := true
  receipt : Option Receipt := none
  deriving DecidableEq, Repr

end Hydra.Semantics

namespace Hydra.Fs.MonotoneFileCell

/-- Write-once immutable `Binding` paired with an optional monotone `Outcome`
(`none → some r`, or pre-launch `.prevented` tombstone), backed by atomic POSIX
hard-link / `.new` rename in `HydraFoundationIo.Fs`. Unifies `ExecutionBoundary`
(`compute/worker`) and `NamedDelivery` (`control/delivery`). -/
public inductive CellState (Binding Outcome : Type) where
  | empty
  | bound (binding : Binding) (outcome : Option Outcome)
  deriving DecidableEq

public def claimOrReplay [ToJson Binding] [FromJson Binding] [DecidableEq Binding]
    (dir : System.FilePath) (stem : String) (binding : Binding) : IO Bool := ...

public def settleOnce [ToJson Outcome] [FromJson Outcome] [DecidableEq Outcome]
    (dir : System.FilePath) (stem : String) (outcome : Outcome) : IO Bool := ...

end Hydra.Fs.MonotoneFileCell
```

### 4.3 Cross-Slice Files Merged / Simplified & Honest LOC Delta (`Module 2`)
- **Cross-slice impact:**
  - `GroupEvaluationBudget.lean` (`control/queue`) directly uses `ResourceVec` (`+`, `⊔`, `FitsIn`) from `HydraCompletionApi`/`HydraSemantics` instead of defining `chargeFor`, `Policy.canonicalLimits`, `Policy.equiv`, and `grantDemand` conversion glue in `HydraQueuePostgres/GroupEvaluationBudget.lean` (`-115 LOC` cross-slice glue).
  - `HydraAdmission/SharedSubscribers.lean` + `HydraAdmissionSQLite/Subscribers.lean` (`control/admission`) and `HydraWebLocal/Parity.lean` + `SubscribersSQLite.lean` (`gateways/web`) share `SubscriberRecord` transition rules (`register`, `withdrawWithCancelBarrier`, `acknowledge`) (`-95 LOC` cross-slice).
  - `HydraWorkerFilesystem/ExecutionBoundary.lean` (`compute/worker`) and `HydraDeliveryFiles/NamedDelivery/{Files,Issuance,Direct/Command,Command}.lean` (`control/delivery`) share `Hydra.Fs.MonotoneFileCell` (`-85 LOC` cross-slice), and `WithReceipts.WriteOutcome` unifies `BeginResult` / `WriteResult` / `Detached.Admission` (`-45 LOC`).
- **Disjoint Cross-Slice-Only Net Δ LOC:** **`-340 LOC`**.

---

## 5. Family 3 — Scopes, Lineages, Pins, Mode-Bindings, Identities, & Singleton SQL Tables (`Module 3`)

### 5.1 Inventory: 14 Re-Implementations of One Write-Once SQL Singleton Policy Table Across 5 Subsystems

Every single table below implements the **exact same write-once singleton policy & lineage pin** (`singleton PRIMARY KEY CHECK (singleton)`, immutable `binding : ByteArray`, durable `identity : HexDigest (16|32)` minted on fresh install when target tables are empty, verified on every reopen/query):

1. `storage/completion`: `{table}.pool` (`HydraCompletionPostgres/ResourceReserved.lean:126-138`)
2. `storage/completion`: `hydra_resource_reserved_scope` + `_lineage` (`HydraCompletionSQLite/ResourceReserved.lean:30-33,64-78`)
3. `compute/worker`: `hydra_native_worker_scope` / `hydra_native_worker_evidenced_scope` / `hydra_resource_worker_scope` (`HydraWorkerRecoverySQLite/ReservationScope.lean:11-57`)
4. `control/queue`: `hydra_queue_registration_identity` + `hydra_queue_ledger_pin` + `hydra_queue_registration_binding` (`HydraQueueSQLite/DurableQueue/Identity.lean:17-88`)
5. `control/queue`: `hydra_queue_report_policy` (`HydraQueueSQLite/NamedEvaluationMaterialization/Journal.lean:103,419-427`)
6. `control/queue`: `{table}.report_policy` (`HydraQueuePostgres/NamedEvaluationMaterialization.lean:46-63`)
7. `control/queue`: `hydra_joint_source` (`HydraQueueSQLite/JointRealizationConsumer.lean:79-83`)
8. `control/directory`: `hydra_executor_directory.pin` (`HydraDirectoryPostgres/ExecutorDirectory.lean`)
9. `control/elasticity`: `hydra_resource_reserved.warm_fleet` (`HydraElasticityPostgres/WarmPool.lean:133-154`)
10. `gateways/web`: `hydra_web_completion_mode` (`HydraWeb/Jobsets/SQLiteMode.lean:58-80`)
11. `gateways/web`: `hydra_web_gateway.completion_mode` + `worker_scope` (`HydraWeb/Jobsets/PostgresMode.lean:99-163`)
12. `gateways/web`: `hydra_web_evaluator_pool` + `hydra_web_gateway.evaluation_mode` (`HydraWeb/Jobsets/EvaluationAdmission.lean:77-94,152-174`)
13. `storage/notifications`: `hydra_web_notifications` (`HydraNotificationsSQLite/BuildDecisions.lean:68-79`)
14. `gateways/jobset`: `attempt_history` (`HydraJobsetSQLite/AttemptLogs.lean:72-86`).

### 5.2 Duplicate Cross-Slice Identity, Fleet, Endpoint, & Parser Wrappers
- **Hex Identities:** `LedgerId := HexDigest 16` (32 lowercase hex chars) and `ScopeId := HexDigest 32` (64 lowercase hex chars) in `HydraFoundation.Hex` replace:
  - `ReservationScope.valid` (`compute/worker`, which had a case-sensitivity looseness bug checking `(Hex.decode value).isSome` instead of `isLowerHex 64`!),
  - `Postgres.requireHexIdentity` (`storage/completion`), `PostgresMode.parseIdentity` (`gateways/web`),
  - `Retention.Handle.validIdentity` & `NamedReceipt` hex check (`storage/store`),
  - Manual random-hex loops in `JournalAuthority.lean:114-120` (`compute/evaluation`) and `NamedDelivery.lean:243-246` (`control/delivery`),
  - 4 pass-through `decodeHexExact` wrappers across `HydraFoundation`, `HydraSqlApi/{Batch,ReplyPlain}`, and `HydraQueuePostgres/Cursor`.
- **`FleetIdentity` & `RegistrationOrigin`:**
  - `HydraQueue/DurableQueue/RegistrationBinding.lean` defines `RegistrationOrigin { evaluation, realization }`, which `services/managed-warm-setup-postgres/HydraManagedWarmSetupPostgresMain.lean:277` re-declares privately as `OriginPair`, while `PostgresHost.AdmissionSource`, `GroupFleet.ReconcileConfig`, `GroupFleet.Config`, and `SetupPostgresMain.ExistingManaged` flatten `evaluationOrigin : String` + `realizationOrigin : String`!
  - `WarmPool.Postgres.Config` (`history`, `wireHistory`, `pool`, `limits`, `scope`, `claimants`) is re-flattened into `PostgresHost.WarmConfig` (`PostgresHost.lean:39-51`), `PostgresHostGroup.GroupHostConfig` (`PostgresHostGroup.lean:85-98`), `ManagedAdmissionPostgresMain.Config`, `ManagedWarmWorkerPostgresMain.Config`, and `ManagedWarmIssuerPostgresMain` (flagged by the `[3x across 2 subpkgs]` exact 6-line clones in `cross_slice_code_clones.txt:15-24, 59-68`!).
- **`ServiceEndpoint` (`{ host : ValidHost, port : NonZeroPort }`):**
  - Unifies `ExecutorDirectory.Address` + `Postgres.ServiceAddress` (`control/directory`), `NativeWorker.Endpoint` (`gateways/web`), `NamedRealizationConsumer.Route` + `NamedEvaluationConsumer.Route` + `Reconciler.Route` (`control/queue`), `RemotePlanner` (`compute/placement`), and `Grpc.Endpoint` (`substrates/protocol`).
- **Cross-Slice Verbatim Validator & Parser Clones:**
  - `binaryCacheSelector` (18-line verbatim clone: `HydraStore/DurablePublication.lean:32-49` vs `HydraNixExecution/LaunchScope/Preparation.lean:51-68`) → `HydraNixApi.StoreUri`.
  - 5× `/nix/store` path validators (`HydraNixApi/Nix/Path.lean:25`, `HydraStoreApi/PublicationEvidence.lean:168`, `HydraEvaluation/InputStaging/Artifact.lean:21`, `HydraEvaluationShards/ParallelEvaluation.lean:178`, `HydraWorkerServer/Runtime/Server.lean:60`) → `HydraNixApi.Nix.StorePath`.
  - 8× canonical decimal `Nat`/`UInt64` parsers + 3× `resolveToolPath` + 4× `ensure`/`require` → `HydraFoundation.Config`.

### 5.3 Target Unified Lean 4.37.1 Module Design: `HydraFoundation.Identity` & `HydraSql.SingletonPin`

```lean
module
public import HydraFoundation.Hex
public import HydraFoundation.Distinct
public import HydraSemantics.ResourceVec

namespace Hydra.Identity

public abbrev LedgerId := Hydra.Hex.HexDigest 16   -- 128-bit UUID hex (32 lowercase hex digits)
public abbrev ScopeId  := Hydra.Hex.HexDigest 32   -- 256-bit scope/origin hex (64 lowercase hex digits)
public abbrev NonZeroPort := { p : UInt16 // p ≠ 0 }

public structure ServiceEndpoint where
  host : ValidHost
  port : NonZeroPort
  deriving DecidableEq, Ord, Hashable, StrictJson

/-- Distinct evaluation and realization registration origin tokens. -/
public structure RegistrationOrigin where
  evaluation : ScopeId
  realization : ScopeId
  distinct : evaluation ≠ realization := by decide
  deriving DecidableEq, StrictJson

/-- Pinned reservation history + worker activation scope (`ReservationIdentity`, `ProposalBatch.Scope`, `ManagedWarm.Fleet`). -/
public structure PinnedScope where
  domain : NonBlankName
  history : ScopeId
  scope : ScopeId
  deriving DecidableEq, Ord, Hashable, StrictJson

/-- Validated PostgreSQL warm-fleet identity embedded across elasticity, queue, and services. -/
public structure FleetIdentity where
  pool : NonBlankName
  history : LedgerId
  wireHistory : ScopeId
  scope : ScopeId
  limits : Hydra.Semantics.ResourceVec
  claimants : CanonicalRoster
  deriving DecidableEq, StrictJson

end Hydra.Identity

namespace Hydra.Sql.SingletonPin

/-- Write-once singleton policy & optional minted 32-byte identity table specification,
eliminating 14 bespoke SQLite/PostgreSQL singleton pinning blocks. -/
public structure Spec (Policy : Type) where
  table : String
  encodePolicy : Policy → ByteArray
  /-- Tables that must be empty when installing a non-default policy. -/
  mustBeUnusedWhen : (Policy → Bool) × Array String := (fun _ => false, #[])
  mintIdentity : Bool := false

public def bindOrVerify [MonadSqlTx m] (spec : Spec Policy) (policy : Policy) :
    m (Option Hydra.Identity.ScopeId) := ...

end Hydra.Sql.SingletonPin
```

### 5.4 Cross-Slice Files Merged / Simplified & Honest LOC Delta (`Module 3`)
- **Disjoint Cross-Slice-Only Net Δ LOC:** **`-595 LOC`** (`-210 LOC` across the 11 non-`HydraWeb` singleton pin tables after excluding Slice 4's local `SQLiteMode`/`PostgresMode` count; `-245 LOC` embedding `FleetIdentity`, `RegistrationOrigin`, and `ServiceEndpoint` across `elasticity`, `queue`, `directory`, `worker`, and `services`; `-140 LOC` deleting verbatim `binaryCacheSelector`, `/nix/store` path validators, 8 decimal parsers, and 3 tool resolvers).


---

## 6. Family 4 — Two-Phase Ticketed Handoff, Outbox, Precommit, & Settlement Loops (`Module 4`)

### 6.1 Inventory: 8 Disguised Instances of One Two-Phase Durable Handoff Across 4 Subsystems

Side-by-side reading revealed that **8** seemingly separate state machines across `control/queue`, `storage/completion`, `control/delivery`, `storage/notifications`, `control/admission`, `gateways/web`, and `services/managed-warm-setup-postgres` implement the **exact same 4-step crash-recoverable ticketed handoff**:
1. **Check/Resume:** Read durable `(pendingTicket?, settledReceipt?)`. If `settledReceipt? = some r`, short-circuit idempotently with `r`.
2. **Stage/Fence:** If `pendingTicket? = none`, observe/prepare ticket `t` and atomically persist `pendingTicket := some t` (rejecting conflicting bindings).
3. **External Idempotent Effect:** Drive external effect `effect t : m EffectEvidence` (Notice: on crash recovery, an already-persisted `some t` **bypasses live observation** and resumes directly here!).
4. **Settle/Consume:** Atomically clear `pendingTicket := none` and record `settledReceipt := some (settle t evidence)`.

| # | Subsystem & File:Lines | Domain Nouns (`Ticket` → `External Effect` → `Settled Receipt`) | Key Cross-Slice Defect Found Side-by-Side |
|---:|---|---|---|
| 1 | `control/queue`: `HydraQueue/NamedEvaluationMaterialization/Delivery.lean:10-121` | `Delivery.deliverM` + `Repair.repairM`: `PendingPage` ticket → downstream consumer `deliver` → `Journal.commitPending` (`Checkpoint.Position`) | Reference combinator already exists in `HydraQueue`, **yet #2, #3, #4, #5, and #8 bypass or re-invent it**! |
| 2 | `control/queue`: `HydraQueuePostgres/NamedEvaluationMaterialization/Reconcile.lean:456-539` | `repairTransferredWinner`: SQL `successor_selection` + `successor_delivery` ticket → `deliverToConsumer` → `DELETE successor_delivery` + advance `report_cursor` | **84-line raw-SQL bypass** of `Delivery.Repair.repairM` (which is wired in the *very same file* at `Reconcile.lean:104-121`!). |
| 3 | `control/queue`: `HydraQueue/NamedEvaluationMaterialization/Successor/{Reconciliation.lean:9-49, VisitM.lean:82-125}` | `Reconciliation.runM` + `VisitM.pollM`: 5-branch ticket-precedence router (`completed < delivered < transferred < pendingOriginal < livePoll`) | `Reconciliation.runM` and `VisitM.pollM` duplicate the same 5-state recovery ladder (`pendingOriginal → pollOriginal → pendingSuccessor → deliver`). |
| 4 | `storage/completion`: `HydraCompletionPromotion/Coordinator.lean:325-348` | `Promotion.runM`: `routes.begin` reserves exclusive pending op (or replays `Receipt`) → `fence` + `replay` + `activate` → `routes.install` | Identical `beginOrReplay → idempotent 3-step external cascade → commitReceipt` structure. |
| 5 | `control/delivery` + `gateways/web`: `HydraDelivery/ManagedPublication.lean:51-70`, `HydraDeliveryFiles/NamedDelivery/Command.lean:169-203,286-306`, `HydraWeb/Jobsets/Publication.lean:206-278` | `ManagedPublication.run` & `NamedDelivery.Command.{start, retry}`: durable `CheckedOrder` / `.order` file → `publish` + `retain` → `.receipt` / `complete` | `Command.start` and `Command.retry` duplicate the `effect → complete` tail; `Web.Publication` wraps a third retry layer over the same state pair. |
| 6 | `storage/notifications`: `HydraNotifications/Notifications.lean:160-235` | `Notifications.attemptM`: `TwoStageLedger.Keyed.prepare` (`pending` row) → webhook HTTP `deliver` → `TwoStageLedger.Keyed.complete` (`delivered` receipt) | Directly instantiates `TwoStageLedger.Keyed` + `TicketedHandoff` + bounded sweep. |
| 7 | `control/admission`: `HydraAdmission/{AdmissionLoop,Recoverable}.lean` | `GrantProposalJournal.prepare` (durable proposal batch) → `store.grant` / `retire` → `journal.settle` | Same two-phase durable outbox (`prepare → idempotent remote apply → settle`). |
| 8 | `services`: `services/managed-warm-setup-postgres/HydraManagedWarmSetupPostgresMain.lean:327-445, 594-685` | `precommitIntent` (`hydra_installation_intent.precommitted` across **3 Postgres DBs**) → idempotent DDL/pool install → `recordInstallationReceipt` (`installation_receipts`) + `resumePrecommitted` | Re-implements a 3-database distributed `TwoStageLedger` + `TicketedHandoff` (`precommitted` row + `installation_receipts` row + `DELETE FROM precommitted`) in 310 lines of inline service SQL! |

> **Honest Non-Isomorphism Boundary (Conal Rule 4):** `HydraElasticity/WarmPool.lean:133-155` (`WarmPool.reconcile`) was tested against this cluster and **deliberately excluded**. Unlike the 8 durable ticketed handoffs above, `WarmPool.reconcile` is a **level-triggered hysteresis controller** carrying volatile monotonic-clock scale-down grace state (`idle : Option Idle`, `nowMs - since.observedAtMs < downHoldMs`) over `desiredSlots = min maxSlots (demand + headroom)`. Forcing it into `TicketedHandoff` would fabricate a false abstraction.

### 6.2 Companion Pattern: 4 Bounded Inventory / Outbox Sweepers
Four subsystems also re-implement the same bounded inventory sweep (`listPending (limit := budget) → chunked/sequential stepM → aggregate SweepReport { attempted, succeeded, deferred, conflicts }`):
1. `HydraNotifications/Notifications.lean:216-230` (`sweepWithM`)
2. `HydraDeliveryFiles/NamedDelivery/Command.lean:310-324` (`Command.reconcile`)
3. `HydraQueue/DurableQueue/HeldRound.lean:62-74` (`considerWithLogOf`)
4. `HydraQueuePostgres/Reconciler/Runtime.lean:168-190` (`runVisitRequests`, chunking pending keys across `maxWorkers` via `IO.asTask`).

### 6.3 Target Unified Lean 4.37.1 Module Design: `HydraSemantics.TicketedHandoff` & `HydraFoundationIo.Sweep`

```lean
module
public import HydraSemantics.TwoStageLedger

namespace Hydra.Semantics.TicketedHandoff

public inductive State (Ticket Receipt : Type) where
  | settled (receipt : Receipt)
  | pending (ticket : Ticket)
  | idle
  deriving DecidableEq, Repr

public inductive Outcome (Receipt : Type) where
  | replayed (receipt : Receipt)
  | committed (receipt : Receipt)
  | nothingToDo
  | conflict (detail : String)
  deriving DecidableEq, Repr

/-- Durable store projection for one crash-recoverable ticketed handoff key. -/
public structure Port (m : Type → Type) (Ticket Evidence Receipt : Type) where
  inspect : m (State Ticket Receipt)
  /-- Atomically stage `ticket` iff still `.idle` (returns `false` on concurrent race/conflict). -/
  stage : Ticket → m (Except String Unit)
  /-- Atomically consume `ticket` and persist the derived `Receipt`. -/
  commit : Ticket → Evidence → m (Except String Receipt)

/-- Canonical 4-step crash-recoverable handoff (`resumePending < liveStage → idempotentEffect → commit`).
Unifies `Delivery.deliverM`/`repairM`, `repairTransferredWinner`, `Promotion.runM`,
`ManagedPublication.run`, `NamedDelivery.Command.{start,retry}`, `Notifications.attemptM`,
and `SetupPostgresMain.{precommitIntent, resumePrecommitted}`. -/
public def stepM {m : Type → Type} [Monad m] {Ticket Evidence Receipt : Type}
    (port : Port m Ticket Evidence Receipt)
    (mintTicket : m (Option Ticket))
    (runEffect : Ticket → m Evidence) : m (Outcome Receipt) := do
  match ← port.inspect with
  | .settled r => return .replayed r
  | .pending t =>
    let ev ← runEffect t
    match ← port.commit t ev with
    | .ok r => return .committed r
    | .error e => return .conflict e
  | .idle =>
    let some t ← mintTicket | return .nothingToDo
    match ← port.stage t with
    | .error e => return .conflict e
    | .ok () =>
      let ev ← runEffect t
      match ← port.commit t ev with
      | .ok r => return .committed r
      | .error e => return .conflict e

end Hydra.Semantics.TicketedHandoff

namespace Hydra.Io.Sweep

public structure Report where
  attempted : Nat := 0
  committed : Nat := 0
  replayed  : Nat := 0
  conflicts : Array String := #[]

/-- Bounded chunk-parallel sweep unifying `Notifications.sweepWithM`, `NamedDelivery.reconcile`,
`HeldRound.considerWithLogOf`, and `Reconciler.runVisitRequests`. -/
public def sweepBounded {Key Receipt : Type}
    (maxWorkers : { n : Nat // 0 < n })
    (pending : IO (Array Key))
    (visit : Key → IO (Hydra.Semantics.TicketedHandoff.Outcome Receipt)) : IO Report := ...

end Hydra.Io.Sweep
```

### 6.4 Cross-Slice Files Merged / Simplified & Honest LOC Delta (`Module 4`)
- **Cross-slice files simplified:**
  - `HydraQueuePostgres/NamedEvaluationMaterialization/Reconcile.lean:456-539`: Delete the 84-line raw-SQL `repairTransferredWinner` bypass and instantiate `TicketedHandoff.stepM` over the successor `Port` (`-65 LOC`).
  - `services/managed-warm-setup-postgres/HydraManagedWarmSetupPostgresMain.lean:327-445, 594-685`: Replace the bespoke 3-DB `precommitIntent` / `recordInstallationReceipt` / `resumePrecommitted` loop with `HydraSql.TwoStagePin` + `TicketedHandoff.stepM` (`-135 LOC`, strictly untouched by Stage 1 Slice 4!).
  - `HydraCompletionPromotion/Coordinator.lean:325-348`, `HydraDelivery/ManagedPublication.lean:51-70`, `HydraDeliveryFiles/NamedDelivery/Command.lean:169-203,286-324`, `HydraNotifications/Notifications.lean:160-235`, and `HydraQueuePostgres/Reconciler/Runtime.lean:168-190`: Instantiate `TicketedHandoff.stepM` and `Hydra.Io.Sweep.sweepBounded` (`-135 LOC`, minus `+75 LOC` shared module investment = `-60 LOC`).
- **Disjoint Cross-Slice-Only Net Δ LOC:** **`-260 LOC`**.

---

## 7. Family 5 — `WorkKind` (`Evaluation` vs `Realization`), `Cardinality` (`Singleton` vs `Grouped`), & Topologies (`Module 5`)

### 7.1 Cross-Slice Findings Across the 4 Domain Axes

1. **`Evaluation` vs `Realization` (`WorkKind`):**
   - `HydraPlacementApi/Snapshot/Basic.lean:27` (`inductive Snapshot.Kind | evaluation | realization`), `HydraMetering/PhaseProfile.lean:14` (`inductive PhaseProfile.Kind | evaluation | realization`), `HydraAdmission/ProposalBatch.lean:22` (`Row.evaluation : Bool`), and `HydraQueue/DurableQueue/RequestRange.lean:15` (`isEvaluationRequest : UInt64 → Bool`, splitting `UInt64` at `1 <<< 63`) all represent the **exact same 2-point work axis**.
   - Keeping `Snapshot.Kind` and `PhaseProfile.Kind` distinct forced **4 cross-package conversion shims** (`HydraPlanning/PhaseTelemetry/Advice.lean:21`, `HydraPlanning/Planning/LocalityFile.lean:69`, `HydraPlanning/Planning/Measured.lean:45`, `HydraMetering/RecordingForecast/RetainedCpu.lean:51`) plus boolean tagging in `ProposalBatch` / `DurableQueue.lean:94`.

2. **`Singleton` vs `Grouped` (`Cardinality`) — Uncounted Cross-Slice Cascade:**
   - Stage 1 already accounted for unifying `Link` + `GroupLink` *inside* `HydraQueuePostgres` (Slice 2), `Claim` + `ClaimRoots` *inside* `HydraStore` (Slice 1), and `ManagedWarmIssuerPostgresMain` *inside* `services` (Slice 4).
   - **Two major cross-slice `Singleton` vs `Grouped` forks were NOT yet counted in Stage 1:**
     - **`services/web-gateway/HydraWebGatewayMain.lean:246-298, 393-535`:** Maintains parallel `queue` (`DurableQueue.Postgres.Link`) + `observer` (`DurableQueue.Postgres.Link`) **and** `groupedQueue` (`GroupLink`) plumbing, separate startup validations (`L246-298`), and forked completion/publication paths (`L393-535`) solely because `HydraQueuePostgres` and `HydraDeliveryPostgres` exposed distinct singleton and grouped types (`-165 LOC` cross-slice once `Link (c : Cardinality)` is unified).
     - **`HydraElasticitySchedulerPostgres/WarmPool/PostgresHost.lean` (357 LOC) vs `PostgresHostGroup.lean` (`control/elasticity` ↔ `services`):** `PostgresHost` (`WarmConfig` / `HostConfig` for 1 claimant) is the exact `n = 1` (`Vector Claimant 1`) specialization of `PostgresHostGroup` (`GroupHostConfig` for $N$ claimants, using `HostGroupActivation`), eliminating the parallel single-claimant host wrapper (`-90 LOC` cross-slice).

3. **`Direct` vs `Queue` vs `Web` Realization Evidence Verification:**
   - `HydraQueue/NamedRealizationConsumer.lean:81-89` (`private def agrees (expected : Expected) (evidence : Evidence) : Bool`) and `HydraWeb/Jobsets/NativeWorker.lean:434-442` (`private def acceptsResult (expected : Expected) (evidence : Evidence) : Bool`) are **character-for-character identical** (and re-proved a third time in `HydraQueueNixLaws/NamedRealizationConsumer/Replay.lean:36` as `matchesOutput`). Moving `Expected.acceptsEvidence` once to `HydraWorker.LaunchDescriptor` deletes both copies (`-20 LOC`).
   - *(Anti-double-counting note: `HydraDirect/Scheduler.lean:17` duplicating `Placement.Selection` and `HydraWebGatewayMain.lean:613-655` duplicating `HydraDirect.Portfolio.validPortfolioMembers` were already counted in Stage 1 Slice 4, so `0` additional LOC are claimed here.)*

4. **`Local` vs `Remote` Topologies (Verified Sound Algebraic Boundaries):**
   - `HydraWebLocal/Parity.lean` vs `HydraWeb/Jobsets/Remote/*.lean` and `HydraIngestion/Local.lean` vs `HydraIngestion/Remote.lean` share pure state specifications (`Catalog`, `SealedPrefix`, `SubscriberRecord`) while varying transport/durability effects. Once `SubscriberRecord` (Module 2) and `SealedPrefix` (Module 1) are shared, the remaining `Local` vs `Remote` distinction is genuine effectful adapter separation and should **not** be collapsed further.

### 7.2 Target Unified Lean 4.37.1 Module Design: `HydraFoundation.DomainAxes`

```lean
module

namespace Hydra

/-- Canonical two-phase build work axis shared across `admission`, `queue`, `placement`,
`metering`, `planning`, and `web` (replaces `Snapshot.Kind`, `PhaseProfile.Kind`, and `evaluation : Bool`). -/
public inductive WorkKind where
  | evaluation
  | realization
  deriving DecidableEq, Ord, Hashable, Repr, Inhabited

/-- Canonical `UInt64` request-ID partition (`[0, 2^63)` = evaluation, `[2^63, 2^64)` = realization). -/
public def WorkKind.ofRequestId (id : UInt64) : WorkKind :=
  if id < (1 : UInt64) <<< 63 then .evaluation else .realization

/-- Type-indexed cardinality axis unifying `Singleton` (`Id`) and `Grouped` (`Array`) carriers
across `Store.Claim`, `Queue.Transfer`, `Delivery.Transfer`, `WarmPool.Host`, and `WebGatewayMain`. -/
public inductive Cardinality where
  | single
  | grouped
  deriving DecidableEq, Repr

@[reducible] public def Cardinality.Carrier : Cardinality → Type → Type
  | .single,  α => α
  | .grouped, α => Array α

end Hydra
```

### 7.3 Cross-Slice Files Merged / Simplified & Honest LOC Delta (`Module 5`)
- **Cross-slice files simplified:** `HydraPlacementApi/Snapshot/Basic.lean`, `HydraMetering/PhaseProfile.lean`, `HydraPlanning/PhaseTelemetry/Advice.lean`, `HydraPlanning/Planning/{LocalityFile,Measured}.lean`, `HydraMetering/RecordingForecast/RetainedCpu.lean`, `HydraAdmission/ProposalBatch.lean`, `HydraQueue/NamedRealizationConsumer.lean`, `HydraWeb/Jobsets/NativeWorker.lean`, `HydraElasticitySchedulerPostgres/WarmPool/PostgresHost.lean` (collapsed into `PostgresHostGroup.lean` at `n = 1`), and `services/web-gateway/HydraWebGatewayMain.lean:246-298, 393-535`.
- **Disjoint Cross-Slice-Only Net Δ LOC:** **`-320 LOC`** (`-45 LOC` `WorkKind` shims + `-165 LOC` `WebGatewayMain` singleton/grouped unification + `-90 LOC` `PostgresHost` $n=1$ collapse + `-20 LOC` `Expected.acceptsEvidence`).

---

## 8. Family 6 — Cross-Slice Error Algebra (`128` `String.contains` Sites) & `IO.Ref` Side-Channels (`Module 6`)

### 8.1 The Cross-Package Stringly-Typed Error Web (Verified Side-by-Side)

Across the repository there are **`128` occurrences of `String.contains`**, of which over half classify exceptions across package boundaries by matching English substrings on `IO.Error.toString`:

| Producer Package (`throw (IO.userError ...)`) | Consumer Package (`catch e => e.toString.contains ...`) | Fragile Cross-Package Coupling Verified in Source |
|---|---|---|
| `HydraSqlPostgresFfi` (`libpq`) & `HydraSqlSQLiteFfi` (`sqlite3`) | `HydraSqlApi/Contention.lean:94-156` (`isContentionMessage`) | FFI discards native 5-char `PG_DIAG_SQLSTATE` (`40001`, `40P01`, `55P03`) and `sqlite3_extended_errcode` (`SQLITE_BUSY`, `SQLITE_LOCKED`), forcing **28 lowercase English substring checks**! |
| `HydraCompletionPostgres/ResourceReserved.lean:58-67` (`knownRefusalPrefix := "[known_refusal] "`) | `HydraElasticityPostgres/HostGroupActivation.lean:32-77` (`"[election_missed] "`) & `services/*` | Domain refusals (`insufficient capacity`, `stale epoch`, `election missed`) are serialized as bracketed ASCII prefixes inside `IO.userError` and stripped back out by downstream callers. |
| `HydraQueue/DurableQueue/RegistrationAdmission.lean:77-115` (`optimisticContentionMessage`) | `HydraQueuePostgres/NamedEvaluationMaterialization/Reconcile.lean:51` & `services/scheduler-postgres/HydraSchedulerPostgresMain.lean:24` | Callers check `(msg.splitOn RegistrationAdmission.optimisticContentionMessage).length > 1` on `IO.Error` strings to decide retry vs crash! |
| `HydraDirectoryPostgres` / `HydraElasticitySchedulerPostgres/WarmPool/PostgresHost.lean:128` | `services/scheduler-postgres/HydraSchedulerPostgresMain.lean:28-30` | `isTransientDirectoryContention`: `msg.contains "managed directory comparison failed" \|\| msg.contains "directory revision"`. |
| `HydraTransport/Grpc.lean` + `HydraSqlPostgresFfi` (both throwing `IO.userError`) | `HydraQueuePostgres/NamedEvaluationMaterialization/Successor/Poll.lean:123-133` (`isOriginalUnreachable`) | **Safety Hazard:** `Poll.lean` triggers automatic evaluator failover by checking `!lower.contains "postgresql" && (lower.contains "unavailable" \|\| lower.contains "connection refused" ...)` + mutating `sawUnreachable : IO.Ref Bool`! Any non-Postgres `IO.Error` containing `"unavailable"` masquerades as gRPC unreachability. |
| `HydraQueuePostgres` PL/pgSQL `RAISE EXCEPTION` | `HydraQueuePostgres/Reconciler/Runtime.lean:36-39` (`isCheckpointContention`) & `services/web-gateway/HydraWebGatewayMain.lean:318` | Matches `"report cursor changed concurrently"`, `"delivery ticket changed concurrently"`, and `"fresh unenrolled child"` via substring search. |
| `HydraQueuePostgres/Reconciler/Config.lean:111` (`PredecessorEvidenceSpec`) | `services/scheduler-postgres/HydraSchedulerPostgresMain.lean:79` (`LostEvidenceSpec`) | Duplicate 3-constructor CLI/config inductive for `Hydra.Agent.TerminationEvidence` (`verifiedDead \| operatorAttested \| unverified`). |

### 8.2 Cross-Slice `IO.Ref` / `Std.Mutex` Side-Channel Synthesis
- **Root Cross-Slice Cause:** `HydraAdmission/AdmissionLoop.lean` (`control/admission`) defines a zero-context `step` signature, forcing **four modules across three packages** to smuggle per-sweep state around `AdmissionLoop` via hidden `IO.Ref` side-channels:
  1. `HydraAdmission/RetiringAdmission.lean` (1 `IO.Ref`)
  2. `HydraAdmission/AdmissionReport.lean` (1 `IO.Ref`)
  3. `HydraQueue/DurableQueue/RegistrationAdmission.lean` (1 `IO.Ref` + stringified `optimisticContentionMessage`)
  4. `HydraQueueSQLite/DurableQueue.lean` (8 `IO.Ref`s for `pendingProposal`, `currentRound`, `lastReport`, etc.)
- Similarly, `Successor/Poll.lean` (`sawUnreachable : IO.Ref Bool`) exists solely because `VisitM.pollOriginal` returns `m Page` instead of `m (Except Grpc.CallError Page)`.
- *(Anti-double-counting note: The `-385 LOC` savings from parameterizing `AdmissionLoop` over explicit pure state `σ` / `SweepCtx` was already credited in Stage 1 Slice 2, so `0` LOC are double-counted here; we count ONLY the cross-package typed error & `TerminationEvidenceSpec` unification below.)*

### 8.3 Target Unified Lean 4.37.1 Module Design: `HydraFoundation.Failure`

```lean
module

namespace Hydra.Failure

public inductive SqlStateClass where
  | serializationFailure  -- PG 40001 / SQLite SQLITE_BUSY_SNAPSHOT
  | deadlockDetected      -- PG 40P01
  | lockNotAvailable      -- PG 55P03 / SQLite SQLITE_BUSY / SQLITE_LOCKED
  | uniqueViolation       -- PG 23505 / SQLite SQLITE_CONSTRAINT_UNIQUE
  | checkViolation        -- PG 23514 / SQLite SQLITE_CONSTRAINT_CHECK
  | connectionFailure     -- PG 08xxx / libpq CONNECTION_BAD
  | appDomainRaise (tag : String) -- PL/pgSQL RAISE EXCEPTION USING ERRCODE = 'P0001', HINT = tag
  | other (code : String)
  deriving DecidableEq, Repr

public inductive ContentionKind where
  | sqlContention (cls : SqlStateClass)
  | casRevisionMismatch (component : String)
  | directoryRevisionMismatch
  | electionMissed
  deriving DecidableEq, Repr

public inductive GrpcStatus where
  | unavailable | deadlineExceeded | unauthenticated | invalidArgument | internal (code : UInt32)
  deriving DecidableEq, Repr

/-- Structured cross-layer error replacing 60+ `String.contains` matchers and `[known_refusal]` prefixes. -/
public inductive HydraError (Refusal : Type := Empty) where
  | contention (kind : ContentionKind)
  | refusal (reason : Refusal)
  | sql (cls : SqlStateClass) (message : String)
  | grpc (status : GrpcStatus) (endpoint : String) (message : String)
  | protocolViolation (detail : String)
  | io (err : IO.Error)
  deriving Repr

public abbrev HydraIO (Refusal : Type := Empty) (α : Type) := EIO (HydraError Refusal) α

end Hydra.Failure
```

### 8.4 Cross-Slice Files Merged / Simplified & Honest LOC Delta (`Module 6`)
- **Cross-slice files simplified:** `HydraSqlPostgresFfi` (expose `PQresultErrorField res PG_DIAG_SQLSTATE`), `HydraSqlSQLiteFfi` (expose `sqlite3_extended_errcode`), `HydraSqlApi/Contention.lean` (delete 28-branch `isContentionMessage` substring table), `HydraCompletionPostgres/ResourceReserved.lean:58-67`, `HydraElasticityPostgres/HostGroupActivation.lean:32-77`, `HydraQueue/DurableQueue/RegistrationAdmission.lean:77-115`, `HydraQueuePostgres/NamedEvaluationMaterialization/{Reconcile.lean:51, Successor/Poll.lean:123-145}`, `HydraQueuePostgres/Reconciler/{Config.lean:111, Runtime.lean:36-39}`, `services/scheduler-postgres/HydraSchedulerPostgresMain.lean:22-32, 79-115`, `services/web-gateway/HydraWebGatewayMain.lean:315-325`.
- **Disjoint Cross-Slice-Only Net Δ LOC:** **`-185 LOC`**.

---

## 9. Family 7 — `DispatchHandle`, `HexBytes` (`Array Nat`-in-JSON), & `HydraSystemd` Sandbox (`Module 7`)

### 9.1 Inventory of the 3 Cross-Slice Representation Leaks

1. **10 Flattenings of the 6-Field `DispatchHandle` Across 4 Subsystems:**
   `HydraCompletionApi/DispatchHandle.lean` *already* defines the canonical 6-field capability `{ lineage, pool, request, generation, assignment, token }`. Yet **10 structs across 4 subsystems** flatten those exact 6 fields (or 5 fields + `token`/`boundary`):
   - *7 inside `compute/worker` (counted in Stage 1 Slice 3):* `Grpc/Wire.lean:16`, `NamedAuthority/Managed/Codec.lean:18`, `ExecutionBoundary.lean:38`, `InputRetention/Managed.lean:27`, `NativeResult.lean:29` (`NativeResult.Binding`), `NixExecutionBoundary/Core.lean:64`, `NamedDemand/Reference.lean:58`.
   - ***4 additional Cross-Slice Flattenings (NOT counted in Slice 3):***
     1. `gateways/web`: `HydraWeb/Jobsets/Publication.lean:442-450` (`SharedResult.Binding` — character-for-character clone of `NativeResult.Binding`!)
     2. `gateways/web`: `HydraWeb/Jobsets/Publication.lean:157-164` (`Publication.Origin`)
     3. `control/delivery`: `HydraDelivery/NamedDelivery.lean:31-45, 92-104` (`Order` & `CheckedOrder`, flattening `lineage, pool, request, generation, assignment`)
     4. `control/queue`: `HydraQueuePostgres/Reconciler/Config.lean:51-57` (`RetryInstruction`, flattening `request, generation, assignment, boundary`).

2. **21 `Array Nat` (`bytes.data.map UInt8.toNat`) JSON Byte Encodings Across 6 Subsystems:**
   Encoding a 32-byte `ByteArray` as a JSON array of 32 decimal integers (`[14, 255, ...]`) appears in **21 sites across 6 subsystems**:
   - `foundation`: `HydraFoundation/Config.lean:465` (`decodeByteArrayField`)
   - `storage/store`: `HydraStore/NamedReceipt.lean:72`
   - `control/admission`: `HydraAdmission/EvaluationEnrollment.lean:34`, `HydraAdmission/Descriptor.lean:133`
   - `control/queue`: `HydraQueuePostgres/Reconciler/Config.lean:58,141`, `HydraQueueSQLite/JointRealizationConsumer.lean:94` (cross-slice raw JSON parsing of `target.boundary` as `Array Nat`!)
   - `control/delivery`: `HydraDelivery/{NamedRetention.lean:160, NativePublication.lean:131, Worker.lean:38}`
   - `compute/evaluation`: 8 sites across `HydraEvaluation/{DurableEvaluator,BuildIngress/Types}`, `HydraEvaluationLinux/ManagedIets`, `HydraEvaluationAuthoritySQLite/JournalAuthority`, and `HydraIngestion`
   - `compute/worker`: `HydraWorkerFilesystem/ExecutionBoundary.lean:72,84` **AND** `HydraWorker/SystemdUnit.lean:10-12` — which serializes `Boundary` via `toJson` (producing `"[12,34,...]"`) and then **strips `[`, `]`, `,` punctuation characters** just to manufacture a valid `systemd` unit name!
   - `gateways/web`: `HydraWeb/Jobsets/{Publication.lean:58, Durable.lean:141}`.

3. **5-Package Linux `systemd-run` Transient Sandbox & CgroupV2 Telemetry Split:**
   - `HydraEvaluationLinux/ManagedIets.lean` + `ManagedIets/{Detached,Telemetry}.lean` (`compute/evaluation`),
   - `HydraNixExecution/NixExecutionBoundary/Core.lean` + `RealizationTelemetry.lean` (`compute/worker`),
   - `HydraMeteringLinux/SystemdTelemetry.lean` (`compute/metering`),
   - `HydraPlanningSystemd` (`compute/planning`), and
   - `HydraElasticitySystemd/WarmPool.lean` (`control/elasticity`)
   all construct `systemd-run` / `systemctl` transient unit invocations, scrub environment variables, validate systemd unit names, and read pinned `/sys/fs/cgroup` `cpu.stat` / `memory.peak` / `io.stat` files via duplicated boilerplate.

### 9.2 Target Unified Lean 4.37.1 Module Design: `HydraFoundation.HexBytes`, `DispatchHandle`, & `HydraSystemd`

```lean
module
public import HydraFoundation.Hex
public import Lean.Data.Json

namespace Hydra.Hex

/-- Arbitrary-length lowercase-hex-encoded `ByteArray` in JSON (replaces all 21 `Array Nat` JSON sites). -/
public structure HexBytes where
  bytes : ByteArray
  deriving DecidableEq

public instance : Lean.ToJson HexBytes where
  toJson b := .str (encodeLower b.bytes)

public instance : Lean.FromJson HexBytes where
  fromJson? j := do
    let s ← j.getStr?
    match decodeLower s with
    | some bs => pure ⟨bs⟩
    | none => throw "expected even-length lowercase hex string"

/-- Fixed-width `n`-byte token (`Bytes16` = 128-bit nonce, `Bytes32` = 256-bit dispatch/boundary token). -/
public structure FixedBytes (n : Nat) where
  bytes : ByteArray
  size_eq : bytes.size = n
  deriving DecidableEq

public abbrev Bytes32 := FixedBytes 32

end Hydra.Hex

namespace Hydra.Systemd

/-- Validated systemd transient unit name built directly from `(prefix, Hex.encodeLower token)`
without JSON `[1,2,...]` punctuation stripping! -/
public structure UnitName where
  raw : String
  valid : isValidSystemdUnit raw = true

public structure TransientSpec where
  unit : UnitName
  slice : Option String := none
  properties : Array (String × String) := #[]
  cleanEnv : Array (String × String) := #[]
  argv : { args : Array String // 0 < args.size }

public structure CgroupSample where
  cpuUsageUsec : UInt64
  memoryPeakBytes : UInt64
  ioReadBytes : UInt64
  ioWriteBytes : UInt64

/-- Shared transient unit runner + pinned cgroupfd telemetry sampler across
`evaluation-linux`, `nix-execution`, `metering-linux`, `planning-systemd`, and `elasticity-systemd`. -/
public def runTransientSampled (spec : TransientSpec) : IO (UInt32 × CgroupSample) := ...

end Hydra.Systemd
```

### 9.3 Cross-Slice Files Merged / Simplified & Honest LOC Delta (`Module 7`)
- **Cross-slice files simplified:**
  - Embed `DispatchHandle` directly in `HydraWeb/Jobsets/Publication.lean` (`SharedResult.Binding` deleted — unify directly with `NativeResult.Binding` / `DispatchHandle`!), `HydraDelivery/NamedDelivery.lean` (`Order`/`CheckedOrder`), and `HydraQueuePostgres/Reconciler/Config.lean` (`RetryInstruction`) (`-85 LOC` cross-slice).
  - Replace all non-Slice-3 `Array Nat` JSON byte codecs (`Config.lean`, `NamedReceipt.lean`, `EvaluationEnrollment.lean`, `Descriptor.lean`, `Reconciler/Config.lean`, `JointRealizationConsumer.lean`, `NamedRetention.lean`, `NativePublication.lean`, `Delivery/Worker.lean`, `Web/Publication.lean`, `Web/Durable.lean`, `SystemdUnit.lean`) with `HexBytes` / `Bytes32` (`-55 LOC` additional cross-slice).
  - Extract `HydraSystemd` in `substrates/` and delete duplicated `systemd-run` unit-spawning + cgroupv2 sampling boilerplate across `HydraEvaluationLinux`, `HydraNixExecution`, `HydraMeteringLinux`, `HydraPlanningSystemd`, and `HydraElasticitySystemd` (`-155 LOC` cross-slice).
- **Disjoint Cross-Slice-Only Net Δ LOC:** **`-295 LOC`**.

---

## 10. Family 8 — Challenge-Echo Unary gRPC Combinator & Shared Protobuf Framing (`Module 8`)

### 10.1 Inventory: 11 Challenge-Echo gRPC Services & Verbatim Framing Clones Across 3 Subsystems

1. **11 Challenge-Echo Unary gRPC Services:**
   Every authenticated internal gRPC action in Hydra uses the **exact same 32-byte nonce challenge-echo envelope** (`Request { challenge : Bytes32, payload : Req }` → server verifies `challenge.size == 32`, executes `handler payload : IO Resp`, and replies `Reply { challengeEcho : Bytes32, payload : Resp }`; client mints 32 cryptographic random bytes, calls unary RPC, and verifies `reply.challengeEcho == challenge`):
   - **8 in `compute/worker`** (`HydraWorkerRpc`: `Managed`, `InputRetention`, `Recovery`, `Launch`, `Upload`, `NamedDemand`, `Footprint`, `Activities` — counted locally in Stage 1 Slice 3).
   - **2 in `control/delivery`** (`HydraDeliveryRpc/NamedDelivery/Grpc.lean` and `Archive.lean` — counted locally in Stage 1 Slice 4).
   - **1 in `control/elasticity`** (`HydraElasticityRpc/Planning/Baseline/Grpc.lean` — counted locally in Stage 1 Slice 4).
   - **Cross-Slice Overlap Catch:** Slice 3 (`ChallengeEchoRpc`) and Slice 4 (`CanonicalEchoRpc`) *both* independently budgeted building this combinator in their own slice, **and** neither noticed that `HydraTransport/Grpc.lean:457-468, 517-535` (`substrates/protocol`) *already* provides `callInvokedUnary` and `serveSingleFrame`!

2. **Verbatim Single-Frame Guard & Proto Helper Clones Across 4 Subsystems:**
   - `HydraDeliveryRpc/NamedDelivery/Grpc.lean:94-103`, `HydraDeliveryRpc/NamedDelivery/Archive.lean:68-77`, and `HydraElasticityRpc/Planning/Baseline/Grpc.lean:88-99` copy-paste the exact 10-line `Bytes.BE.readU32 frame 1` single-frame length check inline instead of calling `HydraTransport.Grpc.serveSingleFrame` (`HydraTransport/Grpc.lean:517`).
   - `HydraPlacementRpc/Grpc.lean:45,75,188,229,308`, `HydraEvaluationRpc/Grpc/Client.lean:76,174`, and `HydraWorkerRpc/Grpc/DispatchCodec.lean:39` re-implement `headerValues`, `fieldBytes`, `encodeEntries`/`encodeRepeatedBytes`, and `singularFields`/`checkFields` that already live in `HydraTransport/Grpc.lean` and `HydraProto`.

### 10.2 Target Unified Lean 4.37.1 Module Design: `HydraTransport.ChallengeEchoRpc`

```lean
module
public import HydraTransport.Grpc
public import HydraProto
public import HydraFoundation.Hex

namespace Hydra.Transport.Grpc

public structure ChallengeEchoSpec (Req Resp : Type) [ProtoCodec Req] [ProtoCodec Resp] where
  servicePath : String
  maxRequestBytes : Nat := 1 <<< 20
  maxReplyBytes   : Nat := 1 <<< 20

/-- Generic unary challenge-echo gRPC client (mints 32-byte random challenge, enforces single-frame
canonical wire encoding and `reply.challenge == challenge`). -/
public def callChallengeEcho {Req Resp : Type} [ProtoCodec Req] [ProtoCodec Resp]
    (spec : ChallengeEchoSpec Req Resp) (endpoint : Endpoint) (timeoutMs : Nat)
    (req : Req) : IO Resp := ...

/-- Generic unary challenge-echo gRPC server handler built on `Grpc.serveSingleFrame`. -/
public def serveChallengeEcho {Req Resp : Type} [ProtoCodec Req] [ProtoCodec Resp]
    (spec : ChallengeEchoSpec Req Resp) (handle : Req → IO Resp)
    (rawFrame : ByteArray) : IO ByteArray :=
  serveSingleFrame spec.maxRequestBytes rawFrame fun payload => ...

end Hydra.Transport.Grpc
```

### 10.3 Cross-Slice Files Merged / Simplified & Honest LOC Delta (`Module 8`)
- **Cross-slice files simplified:** Host `ChallengeEchoSpec` once in `HydraTransport/Grpc.lean` (eliminating the duplicate combinator investment across Slice 3 and Slice 4), delete inline `serveSingleFrame` clones in `NamedDelivery/{Grpc,Archive}.lean` and `Baseline/Grpc.lean`, and delete duplicate `headerValues` / `fieldBytes` / `encodeEntries` / `singularFields` helpers in `HydraPlacementRpc/Grpc.lean`, `HydraEvaluationRpc/Grpc/Client.lean`, and `HydraWorkerRpc/Grpc/DispatchCodec.lean`.
- **Disjoint Cross-Slice-Only Net Δ LOC:** **`-145 LOC`**.

---

## 11. Master Cross-Slice File Merge / Deletion Ledger & Non-Overlapping Accounting Proof

### 11.1 Cross-Slice Files Deleted Outright or Collapsed Into Shared Horizontal Modules

| Action | File(s) Across Subsystems | Target Unified Module | Cross-Slice-Only Net Δ LOC |
|---|---|---|---:|
| **New / Extended Shared Modules (Investment)** | `HydraSemantics/{Cursor,ResourceVec,SubscriberLedger,TicketedHandoff}.lean`, `HydraFoundation/{Identity,DomainAxes,Failure,HexBytes}.lean`, `HydraFoundationIo/{MonotoneFileCell,Sweep}.lean`, `HydraSql/{CursorStore,SingletonPin}.lean`, `HydraSystemd`, `HydraTransport.ChallengeEchoRpc` | Shared horizontal basis across `foundation/` & `substrates/` | **`+685`** |
| **Delete / Collapse (`n = 1` specialization)** | `packages/control/elasticity/implementations/scheduler-postgres/HydraElasticitySchedulerPostgres/WarmPool/PostgresHost.lean` (single-claimant wrapper collapsed into `PostgresHostGroup.lean` at `n = 1` + `FleetIdentity`) | Modules 3 & 5 | **`-175`** |
| **Delete / Collapse SQL Cursor Adapters** | `HydraQueuePostgres/Cursor.lean` & `HydraQueueSQLite/DurableQueue/Cursor.lean` → `HydraSql.CursorStore`; `grantRound` / `HeldRound` / `GrantPos` numeric keyset unification across `HydraCompletion{SQLite,Postgres}`, `HydraWorkerRecoverySQLite`, `HydraWorkerRpc/NamedAuthority/Managed/Codec.lean`, `ReplayCheckpoint.lean` | Module 1 | **`-470`** |
| **Collapse Cross-Slice Resource, Subscriber, & File-Cell Glue** | `HydraQueuePostgres/GroupEvaluationBudget.lean` conversion glue, `HydraAdmission/SharedSubscribers.lean` ↔ `HydraWebLocal/Parity.lean` ↔ `SubscribersSQLite.lean`, `ExecutionBoundary.lean` ↔ `NamedDelivery/{Files,Issuance,Command}.lean`, `WriteOutcome` | Module 2 | **`-490`** |
| **Collapse 11 Non-Web SQL Singleton Pin Tables + Identity/Parser Clones** | 11 `SingletonPin` blocks across `completion`, `worker-recovery`, `queue`, `directory`, `elasticity`, `notifications`, `jobset`; `SetupPostgresMain.OriginPair` + `FleetIdentity` + `ServiceEndpoint`; `binaryCacheSelector`, 5× `StorePath`, 8× decimal parsers, 3× tool resolvers | Module 3 | **`-635`** |
| **Delete Raw-SQL Bypass & 3-DB Inline Precommit Loop** | `Reconcile.lean:456-539` (`repairTransferredWinner` 84-LOC raw-SQL bypass), `HydraManagedWarmSetupPostgresMain.lean:327-445,594-685` (3-DB `precommitIntent`/`resumePrecommitted`), `Promotion`, `ManagedPublication`, `NamedDelivery.Command`, `Notifications.sweepWithM`, `Reconciler.runVisitRequests` | Module 4 | **`-335`** |
| **Collapse Cross-Slice `WorkKind` & `WebGatewayMain` `Link`/`GroupLink`** | 5 `Snapshot.Kind` ↔ `PhaseProfile.Kind` shims, `HydraWebGatewayMain.lean:246-298,393-535` parallel singleton/grouped queue & observer plumbing, `agrees` / `acceptsResult` | Module 5 | **`-245`** |
| **Delete Cross-Package English `String.contains` Error Matchers** | `HydraSqlApi/Contention.lean` (28 substring checks → FFI `SQLSTATE`/errcode), `[known_refusal]`/`[election_missed]` string prefixes, `optimisticContentionMessage` splitters, `Poll.lean:123` `!lower.contains "postgresql"`, `PredecessorEvidenceSpec` ↔ `LostEvidenceSpec` | Module 6 | **`-245`** |
| **Collapse Cross-Slice `DispatchHandle`, `HexBytes`, & `HydraSystemd`** | `Web/Publication.lean` (`SharedResult.Binding`, `Origin`), `NamedDelivery.Order`, `Reconciler.RetryInstruction`; 13 non-Slice-3 `Array Nat` JSON byte codecs + `SystemdUnit` punctuation stripper; 5-package `systemd-run` + cgroupv2 telemetry substrate | Module 7 | **`-385`** |
| **Deduplicate Cross-Slice gRPC `ChallengeEchoRpc` & Framing Helpers** | Deduplicate Slice 3 vs Slice 4 echo-RPC investment on `HydraTransport.Grpc`, delete 3 verbatim `serveSingleFrame` clones + `PlacementRpc`/`EvaluationRpc`/`WorkerRpc` `headerValues`/`fieldBytes`/`encodeEntries`/`singularFields` clones | Module 8 | **`-185`** |
| **Total Strictly Disjoint Cross-Slice-Only Net Δ LOC** | **Zero overlap with Stage 1 single-slice accounting (`-40,957 LOC`)** | **8 Unified Modules** | **`-2,480` LOC** |

### 11.2 Arithmetic & Anti-Double-Counting Verification
1. **Per-Module Sum Check:**
   `(-340) + (-340) + (-595) + (-260) + (-320) + (-185) + (-295) + (-145) = -2,480 LOC`.
2. **Ledger Investment vs Gross Removal Check:**
   `(+685) + (-175 - 470 - 490 - 635 - 335 - 245 - 245 - 385 - 185) = +685 - 3,165 = -2,480 LOC`.
3. **Explicit Zero-Overlap Exclusions:**
   - All SQLite ↔ PostgreSQL dialect unifications *within* the same subsystem (`ResourceReserved`, `Journal`, `DurableQueue`, `ExecutorDirectory`, `Web/{SQLiteMode,PostgresMode}`) remain credited 100% to Stage 1 (`0` LOC re-claimed here).
   - All 7 `DispatchHandle` flattenings inside `compute/worker` and 8 `Array Nat` JSON sites inside `compute/evaluation` remain credited 100% to Stage 1 Slice 3 (`0` LOC re-claimed here).
   - All `AdmissionLoop` `IO.Ref` eliminations (`-385 LOC`), `HydraDirect.Scheduler.Selection`, `HydraWebGatewayMain.validPortfolioMembers`, `IssuerPostgresMain` singleton/grouped merge, and per-callsite challenge-echo RPC migration savings remain credited 100% to Stage 1 Slices 2–4 (`0` LOC re-claimed here).
   - **`Init`-Only Probe Boundary Preserved:** `HydraDeliveryApi.NamedDelivery.Core` and `HydraDirectoryApi.ExecutorDirectory.Observation` remain strictly `Init`-only; every unified module above resides in `HydraFoundation*`, `HydraSemantics`, `HydraSql*`, `HydraTransport`, `HydraSystemd`, or higher-level runtime adapters where `Std`, `Batteries`, `Cslib`, `Mathlib`, and Lean 4 `deriving` are already prebuilt and linked.
