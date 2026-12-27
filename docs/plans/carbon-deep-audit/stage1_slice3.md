# Stage 1 Deep Denotational & Lean 4.37.1 Derivation Audit — Slice 3 (Compute)

**Scope:** `packages/compute/{evaluation, metering, placement, planning, worker}` (excluding law packages) — 226 files in `manifest_slice3.txt`.
**Methodology:** Every file read 100% in full (line 1 to EOF, including continuations > 800 lines). Evaluated against Conal Elliott's denotational design rules (`reasoning-and-design-guidance.md`) and pinned Lean 4.37.1 upstream dependencies (`Mathlib`, `Batteries`, `Cslib`, `Std`, `Cli`, `Qq`, `Aesop`, `Plausible`, Lean 4 `deriving`/macros/elaborators).

---
## 1. `packages/compute/evaluation` (78 files, 13,050 LOC)

### Subpackage Breakdown
| Subpackage | Files | Current LOC |
|---|---:|---:|
| `api` (`HydraEvaluationApi/*`) | 13 | 1,385 |
| `core-ingestion` (`HydraIngestion/*`) | 7 | 1,505 |
| `core-journal` (`HydraEvaluation/*`) | 18 | 1,887 |
| `core-shards` (`HydraEvaluationShards/*`) | 3 | 701 |
| `implementations/grpc` (`HydraEvaluationRpc/*`) | 7 | 2,062 |
| `implementations/linux` (`HydraEvaluationLinux/*`) | 4 | 782 |
| `implementations/nix-cache` (`HydraEvaluationNixCache/*`) | 11 | 1,147 |
| `implementations/postgres` (`HydraEvaluationPostgres/*`) | 2 | 635 |
| `implementations/sqlite` (`HydraEvaluationSQLite/*`) | 4 | 756 |
| `session` (`HydraEvaluationSession/*`) | 9 | 2,190 |
| **Total** | **78** | **13,050** |

---

### 1.1 Denotational Gaps (Conal Rules 3, 4, 6, 8, 9)

1. **`Std.HashMap` used as the denotational specification carrier in `ReportStream` (`core-ingestion/HydraIngestion/ReportStream.lean:28-135`, 339 LOC) & `ReportDelivery` (`ReportDelivery.lean:48-466`, 466 LOC):**
   - Contrast `Ingestion.lean:15-84` (which is a clean 84-line Conal homomorphism `ReportTable.interpret : ReportTable → Prefix` with 3 two-line homomorphism theorems `interpret_initial`, `interpret_offer`, `interpret_finish`) against `ReportStream.Reports`:
   - `Reports` embeds `positions : Std.HashMap Nat (Name × Except Diagnostic Job)` directly inside a pure mathematical specification module, then implements `Reports.report` (`ReportStream.lean:53-55`) via `reports.positions.toList.findSome?` ($O(N)$ linear scan over hash buckets!) and `Reports.receive` (`ReportStream.lean:112-135`) via `reports.positions.toList.all` ($O(N)$ per event $\implies O(N^2)$ total stream ingestion!).
   - **Mathematical meaning:** An out-of-order report inbox is a **bounded join-semilattice** (or inflationary monotone map/`OrderHom` over `(positions : Finmap Nat (Name × Answer), firstMarker : WithTop (EndMarker Name Terminal))` subject to functional consistency `positions.lookup p₁ = (n, a₁) → positions.lookup p₂ = (n, a₂) → a₁ = a₂`).
   - Once `State` carries a `PartialOrder` / `SemilatticeSup` where `deliver` is inflationary (`s ≤ s.deliver e`) and idempotent on replays, every failover survival theorem in `EvaluationFailover.lean:48-127` (`acknowledged_report_survives`, `acknowledged_marker_survives`, `acknowledged_seal_survives`) collapses to **one 4-line monotonicity lemma**: `l₁ <+: l₂ → foldl deliver s l₁ ≤ foldl deliver s l₂`.
   - For the executable carrier, maintaining dual `Std.TreeMap` indices (`byOrdinal : TreeMap Nat (Name × Answer)` and `byName : TreeMap Name Answer`) gives $O(\log N)$ lookup/insertion *and* canonical extensional equality (`TreeMap` extensionality eliminates hash-bucket `.toList` reasoning).

2. **Four-way fragmented Blob/Range ontology leaking transport chunking into the Journal API (`api/HydraEvaluationApi/Journal.lean:74-184`, `implementations/grpc/HydraEvaluationRpc/Grpc/Client.lean:274-755`, `Grpc.lean:94-162`, `implementations/postgres/HydraEvaluationPostgres/Protected.lean:226-341`, `implementations/sqlite/HydraEvaluationSQLite/Journal.lean:337-474`):**
   - Mathematically, a committed journal attempt `Attempt` denotes a triple `(source : ByteArray, reports : List ByteArray, outcome : Option ByteArray)` — i.e., a partial map from a 3-constructor content key `StreamKey := .source | .report (ordinal : Nat) | .outcome` to immutable `ByteArray` values (monotone under prefix extension of `reports` and `Option` flat-order on `outcome`).
   - Instead, `Journal.lean` defines **four separate chunk types** (`ReportChunk`, `TerminalChunk`, `RecordChunk`, `OpenSourceChunk`) with four distinct headers (`ReportHeader`, `TerminalHeader`, `RecordBlobHeader` + `RecordSeal`, `OpenSourceHeader`).
   - `Grpc/Client.lean` then implements a **792-line 4-tier fallback waterfall**: halving `requested := requested / 2` on `RESOURCE_EXHAUSTED` (`L735-742`), falling back to `readRangesM` (`wireKind = 1`), falling back to `readRecordM` (`wireKind = 3,4,5`), falling back to `readTerminal` (`wireKind = 2`), falling back to `readOpenSource` (`wireKind = 6`)! And *both* `Postgres/Protected.lean` and `SQLite/Journal.lean` implement 4 separate SQL range queries and parsers for those 4 chunk types.
   - **Homomorphic collapse:** Either (a) use native HTTP/2 gRPC server-streaming for `ReadPage`, or (b) unify all fallback range reads into **one** content-addressed byte-slice query `readSlice : Attempt → StreamKey → (offset limit : Nat) → IO SliceResult` with one SHA-256 snapshot digest. This eliminates 3 of the 4 chunk types, 3 of the 4 SQL range queries per backend, and ~550 LOC of `Grpc/Client.lean` + `Grpc.lean`.

3. **SQL CLI colon-delimited wire strings leaked into the pure Journal API (`api/HydraEvaluationApi/Journal.lean:335-406`):**
   - `Journal.lean` (an `api` module!) embeds `parseAppendReceipt`, `parseSealReceipt`, `parsePageRows`, `parseRangeReply`, and `parseBoundedReply`, parsing ad-hoc colon-delimited strings (`"ahead:12"`, `"count-mismatch:5"`, `"12:!"`, `"sealed:hexSource:hexOutcome"`). That belongs exclusively in a shared SQL text-protocol codec inside `packages/fundamentals/sql`, not in the semantic `HydraEvaluationApi.Journal` interface (Conal Rule 2 & Rule 3).

4. **Stringly-typed JSON-in-String and `[Nat]`-for-`ByteArray` encodings across evaluation boundaries:**
   - `core-shards/HydraEvaluationShards/ShardAuthority/Registry.lean:111-125` monomorphizes the polymorphic `Hydra.Evaluation.ShardAuthority` (`ShardAuthority/Types.lean`) to `String` (`Assignment String`, `Obligation.scope : String`, `Parent.input : String`), forcing `JournalBinding.lean:35-51` (`Identity.worker`) to serialize `Identity` to compressed JSON and re-parse/re-serialize to check canonicality!
   - **Seven separate modules** encode `ByteArray` in JSON as `Array Nat` (`bytes.data.map UInt8.toNat` with manual `all (· < 256)` checks):
     1. `core-journal/HydraEvaluation/IetsJournal/Reader.lean:21,40,56,74` (`JoinedJson.source : Array Nat`)
     2. `core-shards/HydraEvaluationShards/ParallelEvaluation.lean:64-65` (`snapshot`, `context`)
     3. `implementations/linux/HydraEvaluationLinux/ManagedIets/Detached.lean:64,77,91,231` (`Handoff.operation : Array Nat`)
     4. `implementations/linux/HydraEvaluationLinux/ManagedIets/Telemetry.lean:77,96,121` (`Started.source : Option (Array Nat)`)
     5. `implementations/linux/HydraEvaluationLinux/ManagedIets.lean:45,127,185` (`Command.source : Array Nat`)
     6. `implementations/nix-cache/HydraEvaluationNixCache/IetsInventoryLive.lean:87-88` (`context.data.map UInt8.toNat`)
     7. `implementations/nix-cache/HydraEvaluationNixCache/IetsInventoryProfile/Manifest.lean:60` (`producer.binding.data.map UInt8.toNat`)
     8. Plus `implementations/nix-cache/HydraEvaluationNixCache/ManagedIets/JoinReceipt.lean:35` (`claim.source.data.map UInt8.toNat`)! (8 places total!)
     A single hex-backed `Newtype` `HexBytes` with `ToJson`/`FromJson` in `HydraFoundation.Hex` replaces all 8 with compact, type-safe hex strings.

---

### 1.2 Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` Replacements

1. **False "Mathlib-free" constraint & manual `DecidableEq` instances (`api/HydraEvaluationApi/ShardAuthority/Types.lean:4-5, 22-30, 72-85`):**
   - Explicitly states `"Mathlib-free, JSON-free polymorphic carriers"` and writes 25 lines of manual `DecidableEq` decision procedures for `Assignment` and `Receipt` so cross-module `decide` reduces. Under `module`, `@[expose]` on the module section or a `deriving` handler makes derived `DecidableEq` reducible without manual `isTrue`/`isFalse` proofs; furthermore `ReportStream.lean:41-45` and `ReportDelivery.lean:21-25` duplicate a manual `local instance : DecidableEq (Except ε α)` already provided by `Std`/`Batteries`.
2. **Manual `mergeSort` canonicalization & permutation proofs (`core-shards/HydraEvaluationShards/ShardAuthority/Registry.lean:43-108, 169-179` — 76 LOC):**
   - `initialPartition` sorts `Array Obligation` with `List.mergeSort` and manually proves `initialPartition_exact`, `eq_of_obligation_key`, `initialPartition_perm`, and `Snapshot.matchesInitial_iff`.
   - **Replacement:** Represent an obligation partition directly as `Std.TreeMap String String` (keyed by `Obligation.id`, value `Obligation.scope`) or `Finmap`. Key uniqueness (`Nodup`) and permutation invariance hold **by type definition**, collapsing 76 LOC to ~8 LOC.
3. **Manual graph reachability closure (`core-journal/HydraEvaluation/IetsInventoryJournal/Reader.lean:465-527`):**
   - `Sealed.requireClosure` and `requireClosure_listed` manually encode finite directed graph closure over `List JobRequirement` with `names.Nodup ∧ root ∈ names ∧ ∀ row ∈ table, row.members ⊆ names`. Using `Std.TreeMap (List String) (List (List String))` + `Relation.ReflTransGen.head_induction_on` from `Mathlib.Logic.Relation` shrinks both check and proof by ~35 LOC.
4. **Quadratic list prefix walks (`core-journal/HydraEvaluation/IetsInventoryJournal/Reader.lean:201-208, 256-269` & `Partition.lean:38-51`):**
   - Repeatedly computes `stem := stem ++ [child]` in `for` loops ($O(d^2)$). `List.inits` (`Mathlib.Data.List.Infix` / `Batteries.Data.List.Basic`) gives all prefixes in $O(d)$ with built-in prefix lemmas (`mem_inits`).
5. **Duplicate `/nix/store` path validators (`core-journal/HydraEvaluation/InputStaging/Artifact.lean:21-27` and `core-shards/HydraEvaluationShards/ParallelEvaluation.lean:178-193`):**
   - Both files `import HydraNixApi.Nix.Path` yet re-implement `/nix/store/<32-base32>-<name>` splitting, length `> 33`, `'-'` at index 32, `isBase32Char`, and character-set validation inline!
6. **Manual hex encoding (`api/HydraEvaluationApi/JournalAuthority.lean:114-120`):**
   - Re-implements hex digit conversion (`if n < 10 then n + 48 else n + 87`) instead of `Hydra.Hex.randomHex 32` (already used in `ManagedIets.lean:19`).
7. **Wrapper duplication around `HydraSessions.AsyncAuthorityCall` & `HydraSessions.AuthorityCall` (`session/HydraEvaluationSession/Protocol/AsyncEvaluationStart.lean:1-403`, `EvaluationStart.lean:180-359`, `EvaluationPrelaunch.lean:45-144`):**
   - `AsyncEvaluationStart.lean` defines bespoke `Envelope`, `State`, `TransportEvent`, `Step`, `transport`, then writes a 65-line private translation (`toAsync`, `step_toAsync`, `trace_toAsync`, `L173-237`) and 165 lines re-wrapping `AsyncAuthorityCall` theorems! Defining `AsyncEvaluationStart` directly as a specialization of `HydraSessions.AsyncAuthorityCall` collapses 403 LOC $\to$ ~80 LOC (-323 LOC). Similarly, instantiating `HydraSessions.AuthorityCall` directly in `EvaluationStart` and `EvaluationPrelaunch` eliminates ~180 LOC of duplicated `Phase`/`Message`/`caller` LTS definitions.

---

### 1.3 Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)

1. **`deriving ProtoMessage` / `@[proto_message]` elaborator for `ProtoSchema` + `MessageIso` (`implementations/grpc/HydraEvaluationRpc/Grpc/Generated.lean:1-199` & `Grpc/StartWire.lean:1-196` = 395 LOC):**
   - Every structure in `Generated.lean` (10 messages) and `StartWire.lean` (8 messages) manually spells out right-nested tuple projections up to 13 levels deep (`v.2.2.2.2.2.2.2.2.2.2.2.2.1` in `BlobChunkReply.iso`, `Generated.lean:156-163`), plus `.schema`, `.encode`, `.decode`.
   - A single Lean 4 `CommandElab` / `DerivingHandler` using `getStructureInfo` + `Qq` generates `.schema`, `.iso`, `.encode`, `.decode` (and optional strict canonical round-trip check `Strict.decodeCanonical`) at compile time, collapsing 395 LOC in `evaluation` alone to ~65 LOC (-330 LOC) and eliminating an entire class of field-order bugs.
2. **`ToJson` / `FromJson` deriving instead of shadow types & manual `Json.mkObj`:**
   - `implementations/linux/HydraEvaluationLinux/ManagedIets/Detached.lean:111-139`: defines private `inductive Admission | created | replayed | conflict deriving FromJson, ToJson` and two manual `match` conversions instead of `deriving instance FromJson, ToJson for BeginResult` (saves 18 LOC).
   - `implementations/linux/HydraEvaluationLinux/ManagedIets/Telemetry.lean:157-165`: manual `encodeReading`/`decodeReading` for `PhaseSampler.Reading` instead of `deriving ToJson, FromJson` on `Reading` (saves 10 LOC).
   - `implementations/postgres/HydraEvaluationPostgres/Protected.lean:27-37`: manual `ToJson`/`FromJson` for `Config` solely because `UInt64` needs bounds-checked JSON codec — a single global `FromJson UInt64` / `ToJson UInt64` (or `HexBytes`) instance eliminates manual `UInt64` JSON adapters across `Protected.lean`, `Terminal.lean:13-38`, `DerivationPublication/Repair.lean:41-61`, and `Start/Client.lean:365-377`.

---

### 1.4 Dependent Types & Total Domains (Rule 11)

1. **Redundant per-row `ordinal : Nat` in `Page` (`api/HydraEvaluationApi/Journal.lean:22-41`, `Remote.lean:62-92`, `Remote/RecoveryPrefix.lean:22-90`, `Grpc/Client.lean:114-129`, `EvaluationPages.lean:58-76`):**
   - `Page` stores `start : Nat` and `reports : Array (ReportAt Report)` where every `ReportAt` carries `ordinal : Nat`, even though `Page` represents a *contiguous* slice (`reports[i].ordinal = start + i`).
   - Removing `ReportAt` from `Page` (`reports : Array Report`, deriving ordinal `start + i` by index) makes non-contiguous pages **unrepresentable**, deleting `Error.noncontiguous` and the contiguity loops in `Remote.validatePage` (`Remote.lean:87-91`), `PageWire.validateResult` (`Grpc/Client.lean:121-125`), `EvaluationPages.Accepts.contiguous` (`EvaluationPages.lean:67-68`), and `parsePageRows` (`Journal.lean:357-366`).
2. **Non-zero exit code refinement in `TerminalOutcome.commandFailed` (`api/HydraEvaluationApi/ExecutionEvidence.lean:12-19`, `Terminal.lean:28-38`, `nix-cache/HydraEvaluationNixCache/IetsJournal.lean:13-19`):**
   - Refining `commandFailed (exitCode : { c : UInt32 // c ≠ 0 }) (stderr : String)` eliminates runtime `if code == 0` / `unless 0 < code` branches and aligns `TerminalJson` directly with `TerminalOutcome`.
3. **Typed `EvalOptions` instead of stringly `args : Array String` + `supportedArgs` CLI re-parser (`core-shards/HydraEvaluationShards/ParallelEvaluation.lean:33, 195-207, 229` & `nix-cache/HydraEvaluationNixCache/IetsInventoryLive.lean:29-44`):**
   - Both modules accept raw CLI flag arrays `Array String` and re-parse `--flake`, `--force-recurse`, `--eval-store daemon`, `--workers`, `--max-memory-size` at runtime to forbid flag injection! Representing `EvalOptions` as a typed structure and rendering `toArgs : EvalOptions → Array String` makes `incompatibleArguments` unrepresentable (-45 LOC).
4. **Protobuf wire types using `String` + `UInt32` flags instead of `UInt64`, `Bool`, `Option`, and repeated messages (`Grpc/Generated.lean`, `Grpc/StartWire.lean`, `Grpc/Start/Client.lean:350-436`):**
   - `ListenerControlRequest` and `ListenerStatusReply` (`StartWire.lean:133-161`) use `has_epoch : UInt32` + `epoch : String` instead of `Option UInt64`, `draining : UInt32` instead of `Bool`, and `active_attempts_json : String` (JSON inside Protobuf!) instead of repeated `Attempt`. Fixing the schema deletes ~85 LOC of manual flag/JSON-in-proto validation in `Start/Client.lean:365-436`.
5. **Typed profile mode sum instead of untyped `bindingDescriptor : Option Json` + 5 parallel `Std.HashMap`s (`api/HydraEvaluationApi/Profiles/Binding.lean:26-34`, `core-journal/HydraEvaluation/Profiles/LaunchBinding.lean:1-96`, `nix-cache/HydraEvaluationNixCache/Profiles.lean:77-137, 174-224`):**
   - `Profiles.Service` stores 5 separate `Std.HashMap String _` maps (`profiles`, `controlled`, `managed`, `staging`, `mixed`) keyed by profile name and re-queries all 5 in `Service.start` (`L177-182`), while `LaunchBinding.lean` reparses `Option Json` descriptors with manual `stripDeterministicReports` and JSON equality checks (`unless descriptor == expected.setObjVal! ...`).
   - Replacing `bindingDescriptor : Option Json` + 5 maps with a single `Std.TreeMap ProfileKey CompiledProfile` where `CompiledProfile` carries a typed sum `ExecutionMode` (`directIets | nixEvalJobs Path | managed Provider ManagedStart | mixedInventory (Σ g, Command g)`) makes invalid mode combinations unrepresentable and collapses `LaunchBinding.lean` + `Profiles.lean` by ~110 LOC.

---

### 1.5 Parallel / Monomorphized Implementations

1. **PostgreSQL vs SQLite Journal Twins (`implementations/postgres/HydraEvaluationPostgres/{Journal,Protected}.lean` [635 LOC] vs `implementations/sqlite/HydraEvaluationSQLite/{Journal,JournalAuthority}.lean` [661 LOC] = 1,296 LOC):**
   - Near-1:1 duplication of `begin`, `prelaunch`, `append`, `appendBatch`, `seal`, `readPage`, `readBounded`, `reportChunks`, `recordChunks`, `terminalChunks`, `openSourceChunks`, `readBeginSource`, `provision`, and `Protected` opaque handles.
   - **Critical SQLite schema defect (`SQLite/JournalAuthority.lean:14-25`, `SQLite/Journal.lean:169-240, 283-323`):** SQLite stores `invocation`, `number`, `ordinal`, and `next_ordinal` as **`TEXT`** instead of `INTEGER`, forcing brittle lexicographic tuple hacks `(length(ordinal), ordinal) >= (length('{start}'), '{start}')` in every query and a two-CTE `UNION ALL` split (`current_width` + `longer`) in `boundedQuery` (`L308-323`), even though `runPage` (`L269`) already bounds limits to `Int64.maxValue` (`9223372036854775807`)! Switching `ordinal`/`next_ordinal` to `INTEGER` (64-bit signed in SQLite `STRICT`, matching Postgres `BIGINT`) + unifying the 4 range queries into 1 + sharing a dialect-parameterized SQL journal store collapses 1,296 LOC $\to$ ~420 LOC (-876 LOC).
2. **Duplicate polling/cursor consumption loops (`core-ingestion/HydraIngestion/Remote.lean:111-135` vs `core-shards/HydraEvaluationShards/ParallelEvaluation.lean:259-297` vs `core-journal/HydraEvaluation/IetsInventoryJournal/Reader.lean:138-155`):**
   - Three hand-written `repeat` loops polling `Remote.poll reader cursor limit` with cancellation, idle counter, `maxIdlePolls`, and `polling.wait`. Factoring one `Remote.drainCursorM` combinator saves ~55 LOC.
3. **Duplicate `appendBatch?` validation wrappers (`nix-cache/HydraEvaluationNixCache/DerivationPublication.lean:147-246` [`beforeAppend` vs `onAppend`] & `IetsInventoryJournal.lean:18-41`):**
   - Three manual batch-prefix loop wrappers around `Store.appendBatch?` scanning for the first failing index `badIdx` and calling `store.appendBatch attempt start (reports.extract 0 badIdx)`. One generic `StoreM.contramapM` / `StoreM.tapAppend` combinator in `Journal.lean` collapses ~105 LOC to ~25 LOC (-80 LOC).
4. **Duplicate detached execution paths (`linux/HydraEvaluationLinux/ManagedIets/Detached.lean:143-220`, `execute` vs `executeProtected`):**
   - Two parallel 38-line handoff executors differing only in how `openStore` is called (-32 LOC when unified).
5. **Re-export stub module (`core-journal/HydraEvaluation/Capture.lean:1-3`):**
   - 3-line pure re-export of `HydraEvaluationApi.Capture`.

---

### 1.6 Proof-Surface Collapse

1. **Semilattice / monotone inbox model (`core-ingestion`):** Replacing `Std.HashMap`-backed `Reports` in `ReportStream.lean` with a mathematical `Finmap`/`TreeMap` join-semilattice and proving `ReportTable`/`Cursor` homomorphic to it eliminates all `Std.HashMap.mem_toList_iff_getElem?_eq_some` proof plumbing in `ReportStream.lean`, `ReportDelivery.lean`, and `EvaluationFailover.lean` (~450 LOC of proof script $\to$ ~140 LOC), while collapsing downstream `evaluation-laws` proofs to homomorphism transport (Rule 9).
2. **Pure transition kernel for `Journal.StoreM` (`api/HydraEvaluationApi/Journal.lean` + `Prelaunch/Model.lean`):** `Prelaunch/Model.lean` already models `begin` and `prelaunch` purely, but `append`, `appendBatch`, `seal`, and `readPage` lack their pure reference state machine `(source : Source, reports : Array Report, seal : Option (Provenance × Outcome))` in `Journal.lean`. Defining that 35-line pure transition function makes `appendBatchSequential` equivalence, SQL adapter specs, and `vcgen` laws 1-line homomorphism obligations against a single pure transition function.
3. **Choreography boilerplate in `session/` (`EvaluationPages.lean:214-294`, `EvaluationShard.lean:197-248`, `EvaluationStart.lean:266-327`):** Each session module re-declares `Choreography`, `Endpoint`, `project`, `endpoints`, `Configuration`, `Label`, `endpointLts`, and `exchange_trace` (~65 LOC each = ~195 LOC) instead of projecting fields directly from `Hydra.Sessions.Transcript.Spec` / `RequestReplyChoreo`.

---

### 1.7 Quantified LOC Table — `packages/compute/evaluation`

| Subpackage | Current LOC | Target Derived LOC | Net $\Delta$ LOC | Primary Collapse Mechanism |
|---|---:|---:|---:|---|
| `api` | 1,385 | 860 | -525 | Unify 4 `BlobChunk` families $\to$ 1 `StreamKey`; move SQL `:`-parsers out of API; index-derived ordinals in `Page` (drop `ReportAt`); `@[expose]` `DecidableEq` |
| `core-ingestion` | 1,505 | 780 | -725 | Replace `Std.HashMap` linear-scan `Reports` with `TreeMap`/semilattice model; derive `EvaluationFailover` from prefix monotonicity |
| `core-journal` | 1,887 | 1,320 | -567 | `List.inits`/trie in `IetsInventoryJournal`; `HexBytes` JSON codec; typed `CompiledProfile` in `LaunchBinding`; drop `Capture.lean` stub; reuse `Nix.Path` |
| `core-shards` | 701 | 440 | -261 | `Std.TreeMap` replaces `mergeSort` + permutation proofs in `Registry.lean`; polymorphic `Ledger` (no JSON-in-String `Identity.worker`); typed `EvalOptions`; reuse `Remote.drainCursorM` |
| `implementations/grpc` | 2,062 | 790 | -1,272 | `deriving ProtoMessage` (-330); unify 4-tier blob-range waterfall into 1 slice RPC or server stream (-680); unify `Legacy`/`Authority` Start & typed `ListenerStatusReply` (-262) |
| `implementations/linux` | 782 | 560 | -222 | Unify `Detached.execute`/`executeProtected`; `HexBytes` JSON; `deriving` JSON instances on `BeginResult`/`Reading` |
| `implementations/nix-cache` | 1,147 | 830 | -317 | Generic `StoreM` batch-interceptor combinator; unified `CompiledProfile` map in `Profiles.lean`; `HexBytes` JSON; typed `EvalOptions` |
| `implementations/postgres` | 635 | 220 | -415 | Shared SQL journal dialect algebra + 1 unified blob-slice query instead of 4 |
| `implementations/sqlite` | 756 | 275 | -481 | `INTEGER` ordinals (drop `TEXT` `(length(ordinal), ordinal)` + dual-CTE hack) + shared SQL journal dialect algebra + 1 unified blob-slice query |
| `session` | 2,190 | 1,195 | -995 | Specialize `AsyncAuthorityCall` directly in `AsyncEvaluationStart` (-323) & `AuthorityCall` in `Start`/`Prelaunch` (-180); drop redundant `Transcript` type aliases (-195); generic slice reconstruction in `RangeSession` (-297) |
| **Package Total** | **13,050** | **7,270** | **-5,780 (-44.3%)** | |

---
## 2. `packages/compute/metering` (9 files, 1,075 LOC)

### Subpackage Breakdown
| Subpackage | Files | Current LOC |
|---|---:|---:|
| `core` (`HydraMetering/*`) | 6 | 826 |
| `implementations/darwin` (`HydraMeteringDarwin/*`) | 1 | 64 |
| `implementations/linux` (`HydraMeteringLinux/*`) | 2 | 185 |
| **Total** | **9** | **1,075** |

---

### 2.1 Denotational Gaps (Conal Rules 3, 4, 5, 6, 8)

1. **Duplicate interval-grid projection engines in `PhaseAlignment.lean` (`core/HydraMetering/PhaseAlignment.lean:24-213` vs `215-298`, 300 LOC):**
   - `PhaseAlignment.lean` defines **two completely separate two-pointer interval-to-grid sweep engines** in the same file:
     - Engine 1 (`collect`, `peak`, `estimate`, `splitAt`, `scan`, `sweep` returning `Array (Option Nat)`, with full soundness proofs `estimate_eq_some_iff` and `sweep_eq_map`).
     - Engine 2 (`pointIntersects`, `stepMax`, `collectSeries`, `estimateSeries`, `splitSeriesAt`, `scanSeries`, `sweepSeries` returning `Array (Except String Nat)`, adding `assumeFinished : Bool` and zero-duration point support, with **no** correspondence theorem in this module connecting it to Engine 1!).
   - **Mathematical meaning:** A phase recording denotes a piecewise-constant step function on half-open intervals $\bigsqcup_k [t_k, t_{k+1}) \to \text{Except }\varepsilon\text{ }\mathbb{N}$. Projecting onto regular grid slots $[i \cdot w, (i+1)\cdot w)$ is a **single monoid/semilattice aggregation** into `Except ε (WithBot ℕ)` (where `⊥` = no intersecting point, `↑v` = attained max `v`, `.error e` = missing reading on an overlapping interval).
   - Engine 1 (`Option Nat`, requiring `⊥` to map to `none` and `offset ≤ start ∧ stop ≤ finish`) and Engine 2 (`Except String Nat`, mapping `⊥` to `.ok 0` and allowing `assumeFinished`) are both **2-line post-compositions** of one proved two-pointer sweep over `Except ε (WithBot ℕ)`, eliminating ~85 LOC and giving `sweepSeries` the `sweep_eq_map` homomorphism theorem automatically.
2. **Pure reading-stream folding entangled with monadic polling (`core/HydraMetering/PhaseSampler.lean:110-129`, `PhaseAccounting.lean:18-24`, and `evaluation/core-journal/HydraEvaluation/PhaseTelemetry.lean:51-57`):**
   - Because `PhaseSampler.collectM` interleaves `wait` / `readBound` with `interval previous current`, two downstream modules (`PhaseAccounting.Chain` and `HydraEvaluation.PhaseTelemetry.replay`) had to re-specify consecutive `interval` folding over `List Reading`! Factoring out the pure fold `intervalsOf : Reading → List Reading → Array Point × Stop` makes `collectM` a thin monadic stream collector followed by `intervalsOf`, unifying all three modules.
3. **`EvaluationCost.cpuDelta` not reused by `PhaseSampler.interval` (`core/HydraMetering/EvaluationCost.lean:27-31` vs `PhaseSampler.lean:80-88`):**
   - Both implement monotone counter difference (`start ≤ stop ↦ stop - start`), with `EvaluationCost` imported by `PhaseAccounting` solely for doc/conceptual alignment rather than actual definition reuse.

---

### 2.2 Concrete `Mathlib` / `Batteries` / `Std` Replacements

1. **Interval overlap algebra (`core/HydraMetering/PhaseAlignment.lean:18-22, 43-80, 219-221`):**
   - Re-proves half-open interval intersection arithmetic by hand; `Set.Ico` (`Mathlib.Data.Set.Intervals.Basic`, `Set.nonempty_Ico`, `Set.Ico_inter_Ico`) and `Finset.sup` / `WithBot ℕ` (`Mathlib.Order.WithBot`) express `peak` (`L31-33, 76-94`) as `Finset.sup` / `List.foldr max ⊥` with zero manual `List.max?_eq_some_iff` + `List.mem_filterMap` plumbing.
2. **`PNat` (`ℕ+` from `Mathlib.Data.PNat.Basic`) for interval durations and Mach timebase (`PhaseProfile.lean:67`, `PhaseRecording.lean:85-86`, `Darwin/ProcessTelemetry.lean:18-22, 31`):**
   - Eliminates repeated `0 < p.runningUsec`, `0 < width`, and `0 < numer && 0 < denom` guards across `PhaseAlignment`, `PhaseRecording`, and `ProcessTelemetry`.

---

### 2.3 Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)

1. **Redundant hand-written `FromJson` instances alongside `deriving ToJson` (`core/HydraMetering/PhaseProfile.lean:19-23`, `PhaseRecording.lean:19-23, 29-34`):**
   - `Kind`, `Reference`, and `PhaseSampler.Stop` are simple nullary enums using `deriving ToJson`, which serializes constructors as `.str "<ctorName>"` — the exact format Lean 4's built-in `deriving FromJson` already parses! Replacing 3 manual `FromJson` instances with `deriving FromJson` saves ~25 LOC.
2. **Duplicated 7-field structure `MeterSpec` vs `SourceM` (`core/HydraMetering/PhaseSampler.lean:29-77`):**
   - `SourceM` repeats all 7 fields of `MeterSpec` verbatim and copies them in `SourceM.spec`. Having `SourceM (m)` contain `spec : MeterSpec` and `read : m (Option Reading)` (or `extends MeterSpec`) saves ~24 LOC.
3. **`PhaseSampler.Reading` missing `deriving ToJson, FromJson, DecidableEq, Repr` (`PhaseSampler.lean:15-27`):**
   - Forced `HydraEvaluationLinux.ManagedIets.Telemetry` (`Telemetry.lean:157-165`) to hand-write `encodeReading`/`decodeReading`.

---

### 2.4 Dependent Types & Total Domains (Rule 11)

1. **Validated `Recording` invariant (`core/HydraMetering/PhaseRecording.lean:38-47, 80-87, 111-141`):**
   - `Recording` reuses `RetainedProfile` (which has legacy `clock : Option Clock := none`, `scope : Option Scope := none`, and possibly-empty/zero-duration `points`), then checks `profile.clock = some .elapsed`, `profile.scope.isSome`, and `!points.isEmpty && !points.any (·.runningUsec == 0)` dynamically in `Recording.validate`, `Selection.check`, and `Target.accepts`!
   - Giving `Recording` total fields (`scope : Scope`, `points : { ps : Array Point // ps.size > 0 ∧ ∀ p ∈ ps, 0 < p.runningUsec }`, fixed elapsed clock) deletes `Recording.validate` and simplifies `Selection.check_ok_iff` (`L128-141`).
2. **TOCTOU stability bracket combinator (`linux/HydraMeteringLinux/SystemdTelemetry.lean:92-96, 149-162`):**
   - `attach` and `attachPinned` repeat pre/post stability checks (`guard (← check); sample ← act; guard (← check)`) three times inline; extracting `bracketedBy : IO Bool → IO α → OptionT IO α` removes ~18 LOC and clarifies the TOCTOU invariant.

---

### 2.5 Parallel / Monomorphized Implementations

- **Engine 1 (`sweep`) vs Engine 2 (`sweepSeries`) in `PhaseAlignment.lean`** (85 LOC duplicated within one 300-line file, detailed in §2.1.1).

---

### 2.6 Proof-Surface Collapse

- Unifying `sweep` and `sweepSeries` over `Except ε (WithBot ℕ)` collapses `metering-laws` proofs for `sweepSeries` into a 3-line corollary of `sweep_eq_map`, and factoring pure `intervalsOf : Reading → List Reading → Array Point × Stop` out of `PhaseSampler.collectM` turns sampler `vcgen` laws into pure list induction.

---

### 2.7 Quantified LOC Table — `packages/compute/metering`

| Subpackage | Current LOC | Target Derived LOC | Net $\Delta$ LOC | Primary Collapse Mechanism |
|---|---:|---:|---:|---|
| `core` | 826 | 510 | -316 | Unify `sweep` + `sweepSeries` over `Except ε (WithBot ℕ)` (-95); embed `MeterSpec` in `SourceM` & pure `intervalsOf` fold (-65); `deriving FromJson` & total `Recording` fields (-80); reuse `EvaluationCost.cpuDelta` & `WithBot`/`Finset.sup` (-76) |
| `implementations/darwin` | 64 | 54 | -10 | `PNat` `Timebase` + shared `bracketedBy` child-alive check |
| `implementations/linux` | 185 | 146 | -39 | `bracketedBy` TOCTOU combinator in `SystemdTelemetry` (-24); compact `CgroupV2` line parser (-15) |
| **Package Total** | **1,075** | **710** | **-365 (-34.0%)** | |

---
## 3. `packages/compute/placement` (26 files, 3,728 LOC)

### Subpackage Breakdown
| Subpackage | Files | Current LOC |
|---|---:|---:|
| `api` (`HydraPlacementApi/*`) | 1 | 182 |
| `core` (`HydraPlacement/*`) | 7 | 1,117 |
| `implementations/grpc` (`HydraPlacementRpc/*`) | 14 | 1,774 |
| `implementations/highs` (`HydraPlacementHighs/*`) | 1 | 266 |
| `session` (`HydraPlacementSession/*`) | 3 | 389 |
| **Total** | **26** | **3,728** |

*(Note: `BudgetSelection.lean` [50 LOC] and the `@[csimp]` refinement pattern in `Model.lean` $\to$ `Placement.lean` $\to$ `Snapshot.lean` are strong examples of `Mathlib` `WithTop ℕ`/`Finset` and Conal Rule 8 homomorphic refinement; the structural bloat in this package sits in un-indexed `Snapshot` representations and the 12-file `SnapshotUpload` custom paging protocol.)*

---

### 3.1 Denotational Gaps (Conal Rules 2, 3, 4, 6, 7, 8)

1. **12-file custom stateful 5-RPC `SnapshotUpload` session table reinventing HTTP/2 streaming (`core/HydraPlacement/Upload.lean`, `implementations/grpc/HydraPlacementRpc/Grpc/Upload{,/*,Generated}.lean`, `session/HydraPlacementSession/Protocol/PlacementUpload.lean` — 1,273 LOC across 12 files):**
   - To send snapshots larger than the 256 KiB unary default (`Envelope.lean:15`), `placement` invents a stateful 5-method unary RPC protocol (`Begin`, `Append`, `Finish`, `Read`, `Release`) backed by:
     - Server-side `Std.Mutex (Std.HashMap String Entry)` + `Std.Mutex (Option UInt64)` generation counter + 24-byte random hex handle (`Upload/Transaction.lean:19-61`),
     - Lazy idle-timeout table sweeps (`Upload/Lifetime.lean:45-53`),
     - Manual byte-packing loops on both client (`Upload/Client.lean:53-70`) and server (`Upload/Delivery.lean:23-35`),
     - An unused abstraction `PagedUnaryExchange` (`Upload/Read.lean:47-66`, defined with `.step` and **never referenced anywhere** — `Read.loop` at `L72-83` bypasses it!).
   - **Denotational & transport collapse:** Planning is a pure stateless function `Snapshot → Except Status Snapshot.Plan` (or nondeterministic relation `Service.Producer`, `Placement/Service.lean:24`). Using a single gRPC stream (`PlanStream` over HTTP/2 framing already in `Grpc`) or configurable message envelope eliminates session tokens, mutex tables, idle expiry, and 4 of 5 RPCs — collapsing ~1,050 of the 1,273 LOC.
2. **Flat parallel arrays for multi-worker metric intersection (`core/HydraPlacement/CommonDimensions.lean:1-178`):**
   - `CommonDimensions` represents a partial worker $\times$ metric table as flat `Array (String × α × Option Nat)` + `Array (Array (Option Nat))` and filters integer column indices `Array Nat`.
   - **Mathematical meaning:** Given baseline $B : W \to K \rightharpoonup \mathbb{N}$ and offers $M : I \to (W \times (K \rightharpoonup \mathbb{N}))$, the comparable keys are the finite set intersection $\bigcap_{i} (\text{dom}(B(w_i)) \cap \text{dom}(M_i))$ (`Finset.inf` / `Std.TreeSet`). Representing rows as `TreeMap K Nat` makes `row.size == dimensions.size` shape errors unrepresentable and shrinks code + proofs by ~75 LOC.

---

### 3.2 Concrete `Mathlib` / `Batteries` / `Std` / `Cli` Replacements

1. **Duplicate `List.allDistinct` equivalence proof (`core/HydraPlacement/Snapshot.lean:315-355`, 41 LOC):**
   - Re-proves `allDistinctByGo_eq_true_iff` and `allDistinct_eq_true_iff_nodup` privately inside `Snapshot.lean` instead of exporting the theorem once from `HydraFoundation.Distinct` (or using `Std.TreeSet` / `List.Nodup` decidability).
2. **Hand-rolled CLI flag parser (`implementations/grpc/HydraPlacementRpc/Envelope.lean:59-83`, 25 LOC):**
   - `Limits.parseOptions` manually recurses on `"--request-bytes" :: encoded :: rest` and `"--reply-bytes" :: encoded :: rest`; replaceable by `Cli` (`lean4-cli`) flag declarations.
3. **Duplicate protobuf `checkFields` & repeated-field `*Batch` wrappers (`implementations/grpc/HydraPlacementRpc/Grpc.lean:45-76` vs `evaluation/.../Grpc/Client.lean:76-90, 141-155`):**
   - `Grpc.checkFields` (`Grpc.lean:45-60`) duplicates `PageWire.singularFields` (`HydraEvaluationRpc/Grpc/Client.lean:76-90`), and `decodeEntries`/`encodeEntries` + 4 dummy wrapper messages (`ResourceVector`, `AlternativeBatch`, `RequestBatch`, `SelectionBatch` in `Generated.lean:32-145`) exist only because `HydraTransport.Proto.Schema` lacks `.repeated` field support.

---

### 3.3 Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)

1. **`deriving ProtoMessage` on `Generated.lean` (164 LOC) + `UploadGenerated.lean` (124 LOC) = 288 LOC:**
   - 17 boilerplate `ProtoSchema` + `MessageIso` + `encode` + `decode` blocks collapse to structure declarations (~50 LOC, -238 LOC), and adding `.repeated` to `ProtoSchema` deletes the 4 `*Batch`/`ResourceVector` wrapper messages completely.

---

### 3.4 Dependent Types & Total Domains (Rule 11)

1. **Eliminating `held > limit`, dimension mismatches, and sentinel charges by type (`api/HydraPlacementApi/Snapshot/Basic.lean:16-123`, `core/HydraPlacement/Snapshot.lean:206-276`, `implementations/highs/HydraPlacementHighs/Highs.lean:115-120`):**
   - Currently `Resource` stores `(limit : Nat, held : Nat)`, requiring runtime `if resource.limit < resource.held then throw` (`Basic.lean:101`) and **52 lines of `forIn` induction** (`limits_of_resource_check` + `checked_baseline`, `Snapshot.lean:206-250`)! Storing `(held : Nat, headroom : Nat)` with `def Resource.limit (r) := r.held + r.headroom` makes `r.held ≤ r.limit` hold **by `Nat.le_add_right`** with zero runtime checks and zero proof obligations!
   - Indexing `Alternative (d : Nat)` by resource count `charges : Vector Nat d` and `Snapshot` by `d : Nat` eliminates:
     - Runtime `alternative.charges.size != snapshot.resources.size` (`Basic.lean:108`),
     - The `.getD (resource.limit + 1)` out-of-bounds sentinel hack (`Basic.lean:121`, `Snapshot.lean:259`),
     - Duplicate dimension check in `Highs.formatModel` (`Highs.lean:118-119`).
2. **Typed `Port` / `Limits` in `RemotePlanner` (`implementations/grpc/HydraPlacementRpc/RemotePlanner.lean:14-41`):**
   - `RemotePlanner.port : Nat` is validated later by `checkedPort : Except String UInt16` (`0 < port && port < UInt16.size`); typing `port : { p : UInt16 // 0 < p }` validates once in `FromJson`.

---

### 3.5 Parallel / Monomorphized Implementations

1. **Unary `Scheduler/Plan` (`Grpc.lean`) vs 5-RPC `SnapshotUpload` (`Grpc/Upload/*`)** — two complete wire transports for the same `Snapshot → Plan` function (see §3.1.1).
2. **Unused `PagedUnaryExchange` in `Grpc/Upload/Read.lean:47-66`** — dead abstraction (20 LOC) sitting alongside hardcoded `Client.send` and `Read.loop`.

---

### 3.6 Proof-Surface Collapse

- Dependent `Snapshot (d : Nat)` with `Resource.headroom : Nat` and `Alternative.charges : Vector Nat d` + `IndexMap`/`TreeMap` unique IDs collapses `Snapshot.lean` from 499 LOC to ~240 LOC (-259 LOC) by deleting `limits_of_resource_check`, `checked_baseline`, and `allDistinctByGo_eq_true_iff`, while simplifying downstream `placement-laws` proofs that currently case-split on `Snapshot.check`.

---

### 3.7 Quantified LOC Table — `packages/compute/placement`

| Subpackage | Current LOC | Target Derived LOC | Net $\Delta$ LOC | Primary Collapse Mechanism |
|---|---:|---:|---:|---|
| `api` | 182 | 125 | -57 | Dimension-indexed `Snapshot (d)`, `Resource.headroom`, `Vector Nat d` charges |
| `core` | 1,117 | 620 | -497 | Drop `forIn` capacity/distinctness proofs in `Snapshot.lean` (-259); `TreeMap`/`Finset` intersection in `CommonDimensions` (-75); drop `Upload.lean` (-41); compact `Validation`/`Placement` (-122) |
| `implementations/grpc` | 1,774 | 460 | -1,314 | Replace 10-file stateful 5-RPC `Upload/*` + `UploadGenerated` with streaming/envelope `Plan` (-990); `deriving ProtoMessage` + `.repeated` schema + shared `checkFields` (-299); `Cli` flags (-25) |
| `implementations/highs` | 266 | 235 | -31 | Total `Vector Nat d` charges & `Resource.headroom` remove redundant bounds checks |
| `session` | 389 | 204 | -185 | Retire `PlacementUpload.lean` positional page assembly proof (-185) once single-stream gRPC is used |
| **Package Total** | **3,728** | **1,644** | **-2,084 (-55.9%)** | |

---
## 4. `packages/compute/planning` (26 files, 2,587 LOC)

### Subpackage Breakdown
| Subpackage | Files | Current LOC |
|---|---:|---:|
| `core` (`HydraPlanning/*`) | 20 | 2,138 |
| `implementations/files` (`HydraPlanningFiles/*`) | 5 | 362 |
| `implementations/systemd` (`HydraPlanningSystemd/*`) | 1 | 87 |
| **Total** | **26** | **2,587** |

---

### 4.1 Denotational Gaps (Conal Rules 3, 4, 5, 6, 7, 8)

1. **Two parallel grid-projection pipelines (`core/HydraPlanning/PhaseTelemetry/Projection.lean:195-268` [287 LOC] vs `core/HydraPlanning/RecordingForecast.lean:166-231` [233 LOC] = 520 LOC):**
   - `PhaseTelemetry.project` and `RecordingForecast.project` compute the **same mathematical object** — projecting historical phase profiles onto a worker $\times$ metric $\times$ time-slot capacity grid `(resources : Array Snapshot.Resource, offers : Array Charges, observed : Array Observed, issues : Array Issue)` — and this split is the *exact root cause* of the duplicate two-pointer sweep engines (`sweep` vs `sweepSeries`) in `metering/core/HydraMetering/PhaseAlignment.lean`!
   - Both modules independently:
     - Validate non-blank unique `(offer.request, offer.alternative)` keys via `Std.HashSet (String × String)` (`Projection.lean:206-211` vs `RecordingForecast.lean:150-157`),
     - Fold `points` to compute `profileEnd`/`span`, append `Observed` records, and check destination worker presence (`Projection.lean:226-238` vs `RecordingForecast.lean:186-194`),
     - Sweep each `(series, slot)` cell, record per-cell `Issue`s, filter dimensions (all-complete in `Projection` vs `CommonDimensions.keep` in `RecordingForecast`), and construct `PhaseTelemetry.Report`.
   - **Homomorphic collapse:** `PhaseTelemetry.project` is simply `RecordingForecast.project` at `offsetUsec = 0` with `ColumnFilter = .requireCompleteBaseline` and `OutOfSpanPolicy = .zeroWhenAssumeFinished | .missing`. One parameterized grid projector collapses ~240 LOC here *and* retires Engine 2 in `PhaseAlignment.lean`.
2. **Quadratic list-based submodular cost check in `Locality.Grouped` (`core/HydraPlanning/Locality/Grouped.lean:10-56`):**
   - `Reading` represents a partial cost map $c : \text{DrvPath} \rightharpoonup \mathbb{N}$ plus joint union cost $v(\text{dom}(c)) \in \mathbb{N}$ as `scores : List (String × Nat)`, running `decide (r.scores.map Prod.fst).Nodup` and an $O(N^2)$ nested scan `r.scores.all (fun a => s.scores.all ...)` + `!s.scores.contains a` (`L29-38`).
   - **Mathematical meaning:** `scores : Std.TreeMap String Nat` (or `Finmap String ℕ`) enforces distinct keys by type and computes shared-key agreement and set-difference bound $v(A) \le v(B) + \sum_{x \in A \setminus B} c(x)$ in $O(N \log N)$ with clean `TreeMap`/`Finset.sdiff` lemmas.
3. **Stringly-typed JSON-encoded dimension names (`core/HydraPlanning/PhaseTelemetry/Projection.lean:91-92`, `RecordingForecast/Coverage.lean:48`, `RecordingForecast/RetainedCpu.lean:29-33`):**
   - `PhaseTelemetry.name` encodes `(worker, metric, slot)` into `"phase:" ++ (toJson (worker, metric, slot)).compress` and `RetainedCpu.rate?` does linear `findIdx?` string scans over `projection.resources`. Parameterizing `Placement` over `DimId` (or indexing grid coordinates directly before string boundary rendering) eliminates string serialization inside pure projection logic.

---

### 4.2 Concrete `Mathlib` / `Batteries` / `Std` Replacements

1. **Duplicate `WorkKind` enum & 5 identity-match conversions (`PhaseTelemetry/Advice.lean:21-23`, `Planning/LocalityFile.lean:69-71`, `Planning/Measured.lean:45-47`, `RecordingForecast/RetainedCpu.lean:51-53`):**
   - `Hydra.Scheduler.Snapshot.Kind` (`.evaluation | .realization`) and `Hydra.Usage.PhaseProfile.Kind` (`.realization | .evaluation`) are isomorphic 2-constructor types in sibling packages (`placement` and `metering`), forcing 4 separate pattern-match coercions in `planning`. Unifying them into one shared `WorkKind` type deletes every coercion.
2. **Half-open time intervals (`ForecastGuard.lean:24-84`, `HeldLoad.lean:93-128`, `Planning/Baseline.lean:38-64`):**
   - `ForecastGuard.ValidityWindow` (`[originMs, validUntilMs)`) and `HeldLoad.predict` manually re-encode `Set.Ico` interval containment and monotonicity (`held_prefix` at `HeldLoad.lean:119-126` is just `Set.Ico` antitone inclusion in right endpoint!).
3. **Cancelable sleep loop (`core/HydraPlanning/Planning/Baseline/Producer.lean:40-46`):**
   - `Producer.pause` re-implements `Hydra.Time.sleepCancelable` (`HydraFoundationIo.Time`, already used in `HydraEvaluationLinux/ManagedIets/Telemetry.lean:191`).

---

### 4.3 Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)

1. **Untagged JSON union via scattered forbidden-field blacklists (`core/HydraPlanning/RecordingForecast.lean:50-55`, `files/.../PhaseTelemetry.lean:133-135`, `files/.../Baseline/File.lean:33-43`, `files/.../RecordingFile.lean:39-45`):**
   - Four separate JSON decoders manually check `["grid", "originMs", "cutMs", "profiles", "database", "sqlite", "assumeFinished"].any fields.contains` to avoid cross-decoding 3 manifest schemas. Defining one algebraic sum `ForecastManifest` with `deriving FromJson, ToJson` (tagged by `"mode"` or centralized in a single `FromJson` sum decoder) eliminates ~55 LOC of fragile negative-key checks.
2. **Unembedded `Provenance` struct & manual `ToJson Report` (`core/HydraPlanning/PhaseTelemetry/Projection.lean:20-39, 113-163`):**
   - `Projection.lean` defines `Provenance` (6 fields), then repeats all 6 fields verbatim inside *both* `Profile` and `Observed` (`L31-39, 113-122`) plus two boilerplate `.provenance` extractors (`L125-131`), and writes a manual `ToJson Report` (`L155-163`) solely because `Snapshot.Resource` lacked `deriving ToJson`! Adding `deriving ToJson, FromJson` to `Snapshot.Resource` and embedding `provenance : Provenance` saves ~35 LOC.
3. **`Coverage.parse` manual JSON enum (`core/HydraPlanning/RecordingForecast/Coverage.lean:21-26`):**
   - Replaceable by `deriving FromJson, ToJson` on `Coverage`.

---

### 4.4 Dependent Types & Total Domains (Rule 11)

1. **Unused existential field `Comparison.projected` & triple re-validation of `Snapshot.Plan` (`core/HydraPlanning/PhaseAdvice.lean:58-76, 232-235` & `core/HydraPlanning/Planning.lean:119-157`):**
   - `PhaseAdvice.Comparison` stores `private projected : ∃ forecast, projection = project snapshot incumbent forecast` (`L67`), which is **never read anywhere**! Dropping `projected` (and `Advice.compared`'s `prepared` existential, since `Comparison` already carries `valid : snapshot.validate incumbent = .ok ()`) simplifies `PhaseAdvice.lean` by ~45 LOC.
   - `Planning.candidates` validates `incumbent` in `invoke` (`Planning.lean:128`), produces a refined plan guaranteed valid by `Advice.result_refines`, and then validates `offers.snapshot` against `plan` *again* (`L145`)! Returning the subtype `PhaseAdvice.Proposal offers.snapshot incumbent` from `Advice.result` eliminates the third validation pass and its `.invalidPlan` error branch.
2. **Dependent `ForecastGuard` interval (`core/HydraPlanning/ForecastGuard.lean:12-43`):**
   - `ForecastGuard` stores two independent `Option Nat` fields (`originMs`, `validUntilMs`) and checks `validUntilMs.isSome → originMs.isSome ∧ start < deadline` in `validate` (`L38-43`), plus re-checks `!id.trimAscii.isEmpty` on every `accepts` call (`L62`). Representing the time constraint as `Option { w : Nat × Nat // w.1 < w.2 }` (or `gridOrigin : Option Nat | window : { (s, e) // s < e }`) and `Option NonEmptyString` makes `ForecastGuard.validate` total at parse time and simplifies `accepts_expiring_iff`.
3. **`Series.held` length-indexed by `Grid.slots` (`core/HydraPlanning/PhaseTelemetry/Projection.lean:45-62, 195-204`):**
   - Indexing `Series (slots : Nat)` with `held : Vector (Option Nat) slots` (matching `ProfileColumns` in `files/PhaseTelemetry.lean:28-35`, which already uses `Vector Nat count`!) makes `series.held.size == grid.slots` structural by type.

---

### 4.5 Parallel / Monomorphized Implementations

1. **`PhaseTelemetry/Projection.lean` vs `RecordingForecast.lean`** (~240 LOC overlap, detailed in §4.1.1).
2. **Three duplicate lineage + monotone-clock TOCTOU refinement wrappers (`core/HydraPlanning/Planning/Measured.lean:57-118`, `implementations/files/HydraPlanningFiles/Planning/LocalityFile.lean:14-39`, `implementations/files/HydraPlanningFiles/Planning/RecordingFile.lean:17-52`):**
   - All three implement the identical outer `incumbent.selected.isEmpty → .disabled`, `lineage. verify`, `before ← clock`, `planner projected`, `authority.verify`, `after ← clock`, `before ≤ after && valid after` bracket, plus duplicate 6-line JSON `domain`/`ledger`/`pool`/`snapshotId`/`validUntilMs`/`matchesCalls` checks (`core/.../LocalityFile.lean:41-46` vs `files/.../RecordingFile.lean:32-38`). Extracting one `Measured.withScopedComparison` combinator and one `Expected.verifyEnvelope` helper saves ~75 LOC.

---

### 4.6 Proof-Surface Collapse

- Unifying `PhaseTelemetry.project` and `RecordingForecast.project` on top of the single `PhaseAlignment.sweep` (from `metering`) collapses grid-projection correctness proofs in `planning-laws` into one theorem.
- Returning the refined subtype `{ plan // snapshot.validate plan = .ok () }` directly from `Advice.result` and `Locality.prefer` eliminates redundant `snapshot.validate = .ok ()` hypotheses and re-checks across `Planning.lean` and downstream `planning-laws`.

---

### 4.7 Quantified LOC Table — `packages/compute/planning`

| Subpackage | Current LOC | Target Derived LOC | Net $\Delta$ LOC | Primary Collapse Mechanism |
|---|---:|---:|---:|---|
| `core` | 2,138 | 1,410 | -728 | Unify `PhaseTelemetry/Projection` + `RecordingForecast` (-240); shared `WorkKind` + `Provenance` embedding + `deriving` JSON (-110); drop dead `Comparison.projected` existential & return subtype from `Advice.result` (-85); `TreeMap` in `Locality.Grouped` (-20); shared `Measured.withScopedComparison` + `Expected` envelope check (-95); dependent `ForecastGuard` + `Series (slots)` (-178) |
| `implementations/files` | 362 | 235 | -127 | Reuse `Measured.withScopedComparison` & `Expected.verifyEnvelope` in `LocalityFile`/`RecordingFile` (-65); tagged `ForecastManifest` sum replaces negative-field checks (-62) |
| `implementations/systemd` | 87 | 75 | -12 | Reuse shared UUID/hex & TOCTOU bracket helpers |
| **Package Total** | **2,587** | **1,720** | **-867 (-33.5%)** | |

---
## 5. `packages/compute/worker` (87 files, 10,654 LOC)

### Subpackage Breakdown
| Subpackage | Files | Current LOC |
|---|---:|---:|
| `api` (`HydraWorkerApi/*`) | 1 | 36 |
| `api-recovery` (`HydraWorkerRecovery/*`) | 5 | 294 |
| `core` (`HydraWorker/*`) | 16 | 1,726 |
| `implementations/filesystem` (`HydraWorkerFilesystem/*`) | 1 | 249 |
| `implementations/grpc` (`HydraWorkerRpc/*`) | 21 | 2,510 |
| `implementations/nix-execution` (`HydraNixExecution/*`) | 21 | 2,026 |
| `implementations/nix-execution-recovery` (`HydraNixExecutionRecovery/*`) | 3 | 505 |
| `implementations/recovery-postgres` (`HydraWorkerRecoveryPostgres/*`) | 4 | 240 |
| `implementations/recovery-sqlite` (`HydraWorkerRecoverySQLite/*`) | 4 | 906 |
| `implementations/server` (`HydraWorkerServer/*`) | 5 | 533 |
| `session` (`HydraWorkerSession/*`) | 6 | 1,629 |
| **Total** | **87** | **10,654** |

---

### 5.1 Denotational Gaps (Conal Rules 2, 3, 4, 6, 7, 8, 9)

1. **Pure worker execution algebra entangled with `Std.Mutex`, `Task`, and `IO` (`core/HydraWorker/ExecutionAuthority/Core.lean:77-516`):**
   - `ExecutionAuthority.Worker` stores `entries : Std.Mutex (Array (Entry ...))` (`L84`, doing $O(N)$ linear `findIdx?` scans on every `bind`, `start`, `observeLocal`, `revoke`, `confirmQuiescence`, `settle` at `L192-204`) and interleaves pure transition decisions (`bind` phase resolution `L226-248`, `start` eligibility `L265-287`, `revoke` `L342-357`, `confirmQuiescence` `L389-404`, `settle` `L420-439`, `recoverBinding` `L447-476`) directly with `Mutex.atomically`, `IO.asTask`, `IO.hasFinished`, and remote `journal`/`boundary` I/O calls.
   - Because there is no pure state-transition kernel `step : Map (Key × Assignment) EntryState → InputObs → OutputEffect × Map ...`, three sibling modules (`ExecutionAuthority/Observation.lean:1-16` — an **empty 16-line file with zero declarations**!, `ExecutionAuthority/Completion.lean:1-29`, and `NamedAuthority/Completion.lean:1-22`) exist solely to `import all HydraWorker.ExecutionAuthority.Core` and expose private fields to downstream `worker-laws` `vcgen` proofs!
   - **Denotational collapse:** Separate the pure per-entry transition machine (a finite Mealy machine over `Std.TreeMap (Key × Assignment) EntryState` homomorphic to `Hydra.Protocol.WorkerControl.Step`) from a thin ~110-line `IO`/`Mutex` effect interpreter.
2. **Coping with an accidental `[Nat]` JSON byte-array encoding in systemd unit names (`implementations/filesystem/HydraWorkerFilesystem/ExecutionBoundary.lean:72, 81-87` & `implementations/nix-execution/HydraNixExecution/NixExecutionBoundary/SystemdUnit.lean:10-12`):**
   - `ExecutionBoundary.freshNonce` calls `Hydra.Config.randomByteArrayJson 16`, so `boundary.name` is stored as a JSON array string `"[12,241,0,88,...]"` and validated by parsing `Array Nat` (`nonce.size == 16 && nonce.all (· < 256)`).
   - Then `SystemdUnit.managerUnitName` (`SystemdUnit.lean:11`) literally strips JSON punctuation (`identity.boundary.replace "[" "" |>.replace "]" "" |>.replace "," "-"`) to construct a legal systemd unit name! Using `Hydra.Hex.HexDigest 16` (`Hydra.Hex.randomHex 16`, 32 lowercase hex chars) makes `boundary.name` directly a valid identifier, deleting the JSON `Array Nat` parse and string-mangling coping mechanism (Conal Rule 2).
3. **`DispatchHandle` flattened and re-encoded 7 separate times across `worker`:**
   - `Control.DispatchHandle` (`Key × GrantRecovery.Dispatch UInt64 UInt64 String`) is manually unpacked into 6 flat fields `(request, generation, operation, claimant, assignment, descriptor)` in **seven separate places**:
     1. `Grpc/Wire.lean:16-23` (`HeldDispatch`)
     2. `NamedAuthority/Managed/Codec.lean:18-31` & `Managed.lean:16-21` (`Managed.Dispatch` + `pack`/`Dispatch.handle`)
     3. `ExecutionBoundary.lean:38-46` (`Binding.record` manual `Json.mkObj`)
     4. `LaunchScope/InputRetention/Managed.lean:27-33` (`InputRetention.encode` manual `Json.mkObj`)
     5. `NativeResult.lean:27-38` (`NativeResult.Binding` + `Binding.ofHandle`)
     6. `NixExecutionBoundary/Core.lean:64-75, 89-91` (`Handoff` + `Handoff.handle`)
     7. `NixExecutionBoundary/NamedDemand/Reference.lean:58-72` (`Subject` + `subject`)
   - Deriving `ToJson, FromJson` once on `Key`, `GrantRecovery.Dispatch`, and `ExecutionAuthority.Handle` eliminates 6 of the 7 shadow structs/encoders.
4. **ASCII-lexicographic ordering of decimal `UInt64` keys in SQLite & Managed RPC (`implementations/recovery-sqlite/HydraWorkerRecoverySQLite/Recovery.lean:35-49, 243-262` & `implementations/grpc/HydraWorkerRpc/NamedAuthority/Managed/Codec.lean:256-268`):**
   - Because SQLite stores `request_id TEXT, generation TEXT, assignment TEXT` and orders cursors with `ORDER BY g.request_id, g.generation, g.assignment`, `Managed/Codec.lean:258` had to replicate SQLite's non-numeric ASCII ordering (`[toString p.1, toString p.2.1, toString p.2.2]`, under which `"10" < "2"`) in the RPC specification! Using `INTEGER` (or fixed-width 8-byte big-endian `BLOB` / 16-hex-char string for full unsigned `UInt64`) restores standard numeric `Ord` and deletes `position`/`advances` text-sorting hacks.

---

### 5.2 Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` Replacements

1. **Duplicate token validator & manual `List.hasSublist` (`api-recovery/HydraWorkerRecovery/TerminationEvidence.lean:11-21` vs `WorkerInstance.lean:8-10`):**
   - `TerminationEvidence.lean` imports `HydraWorkerRecovery.WorkerInstance` on line 3, then redefines `validToken` (`L11-13`) character-for-character identically to `WorkerInstance.valid` (`WorkerInstance.lean:8-10`), and re-implements `hasSublist` (`L16-21`) instead of `List.IsInfix` (`Mathlib.Data.List.Infix` decidability) or `String.containsSubstr` (`Batteries.Data.String.Basic`).
2. **Re-implementing `Cslib.LTS.MTr` constructors & induction (`session/HydraWorkerSession/Protocol/WorkerControl.lean:72-102, 134-137`):**
   - `Trace` is defined as `(session Confirmed).MTr`, followed by 30 lines manually re-wrapping `.refl`, `.stepL`, `@[induction_eliminator] Trace.recOn`, and `trace_iff_mtr := Iff.rfl`.
3. **Linear scans over `Array Entry` and `List ActivityCache.Entry` (`core/HydraWorker/ExecutionAuthority/Core.lean:84, 192-204` & `nix-execution/HydraNixExecution/ActivityCache.lean:19-22`):**
   - Replace `Array Entry` in `Worker` with `Std.TreeMap (Key × Nat) Entry` ($O(\log N)$ lookup/update).
4. **Manual `/nix/store` derivation path & output validation (`implementations/server/HydraWorkerServer/Runtime/Server.lean:60-71`):**
   - Re-implements derivation path and output name checks already provided by `HydraNixApi.Nix.Path` and `HydraNixApi.DerivationEvidence.request`.
5. **Case-insensitive hex bug/looseness in `ReservationScope.valid` (`core/HydraWorker/ReservationScope/Core.lean:10-12`):**
   - Docstring states `"32 bytes in lowercase hexadecimal"`, code checks `value.utf8ByteSize == 64 && (Hex.decode value).isSome` (while `DirectObservation.ReservedScope` at `DirectObservation.lean:42` checks `Hydra.Hex.isLowerHex 64 scope`). Replacing `ReservationScope` strings with `Hydra.Hex.HexDigest 32` unifies both and deletes runtime re-checks.

---

### 5.3 Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)

1. **Seven `Generated.lean` / `Wire.lean` files (`Activities/Generated.lean` [65], `Footprint/Generated.lean` [67], `Joint/Generated.lean` [55], `Grpc/Wire.lean` [92], `NamedAuthority/Generated.lean` [67], `NamedAuthority/Managed/Generated.lean` [120], `NamedAuthority/ManagedAdmission/Generated.lean` [58] = 524 LOC):**
   - Includes a 19-field tuple isomorphism (`ManagedRequest.iso`) and a 13-field nested projection (`ManagedReply.iso`, `v.2.2.2.2.2.2.2.2.2.2.2.2.1`). `deriving ProtoMessage` collapses 524 LOC $\to$ ~110 LOC (-414 LOC).
2. **Generic `ChallengeEchoRpc` combinator / macro across 8 unary RPC modules (`Activities.lean`, `Footprint.lean`, `Footprint/Group.lean`, `Joint.lean`, `RouteCheck.lean`, `NamedAuthority/Grpc.lean`, `NamedAuthority/Managed{.lean,/Codec.lean}`, `NamedAuthority/ManagedAdmission{.lean,/Codec.lean}` — 1,556 LOC):**
   - All 8 endpoints repeat the identical 32-byte `IO.getRandomBytes 32` challenge-nonce injection, request byte-size cap, canonical re-encode check (`bytes == encodeRequest nonce ...`), `UnaryEndpoint.callBodyBefore` deadline call, echoed-request reply verification (`wire.echo == request` and `bytes == encodeReply request result`), and `registerUnary` `.toBaseIO` server wrapper.
   - Extracting one typed `ChallengeEchoRpc` abstraction in `HydraTransport.Grpc` (with `ProtoSchema` `.repeated` support, retiring `DispatchCodec.encodeRepeatedBytes` and `Footprint/Group` inline fold) collapses ~650 LOC across `worker/implementations/grpc`.

---

### 5.4 Dependent Types & Total Domains (Rule 11)

1. **GADT-indexed `Command : Type → Type` eliminating `Reply` sum types, `accepts` predicates, and `unexpectedReply`/`mismatch` branches (`api/.../WorkerControl.lean:18-35`, `core/.../Control.lean:82-98`, `core/.../WorkerDispatch.lean:36-126`, `core/.../NamedAuthority.lean:27-116`, `grpc/.../NamedAuthority/Managed/Codec.lean:67-105, 270-282`, `Managed.lean:25-77`):**
   - `ManagedAdmission/Codec.lean:47-51` *already demonstrates the exact right pattern* (`def Response (command : Command) : Type := match command.operation with ...`), whereas `WorkerControl.Command`, `NamedAuthority.Command`, `Managed.Command`, and `Joint.Command` use un-indexed `Command` + flat `Reply`/`Result` sums.
   - Indexing `Command : Type → Type` by its return type:
     - Deletes `Control.Reply`, `NamedAuthority.Reply`, `Managed.Result`,
     - Deletes `NamedAuthority.Command.accepts` and `Managed.Command.accepts`,
     - Deletes `WorkerDispatch.Error.unexpectedReply` and **20+ runtime `| throw mismatch` / `| throw (.unexpectedReply ...)` branches** across `WorkerDispatch.lean`, `NamedAuthority.lean`, `NamedAuthority/Worker.lean`, and `NamedAuthority/Managed.lean`, plus their impossible-branch `vcgen` obligations in `worker-laws`!
2. **Replacing 12-`Option` `LedgerOptions` + 9-way flat `LaunchLedger` with factored algebraic sum/product types (`implementations/nix-execution-recovery/HydraNixExecutionRecovery/LedgerBootstrap.lean:45-193` & `Boundary.lean:21-155`):**
   - `LedgerOptions` has 12 independent `Option` fields validated by ~110 LOC of runtime mutual-exclusion `if`/`unless ... throw` checks (`L68-193`), while `LaunchLedger` flattens `Backend × Family` into 9 constructors (`sqlite`, `sqliteEvidence`, `sqliteNamed`, `remoteNamed`, `postgres`, `postgresEvidence`, `postgresEvidenceRouted`, `postgresRouted`, `postgresRoutedAuthority`).
   - Defining `LedgerConfig` as a sum over valid `(Backend, Family)` configurations (just as `WarmSQLite.GateMode` at `WarmSQLite.lean:77-83` already replaced 3 `Option`s!) makes invalid flag combinations unrepresentable and shrinks `LedgerBootstrap.lean` + `Boundary.lean` by ~145 LOC.
3. **Refined `Snapshot` instead of `Snapshot.replyFitsPhase : Bool` (`core/HydraWorker/Control.lean:59-70`, `WorkerDispatch.lean:55-56`, `Grpc.lean:183`):**
   - Making `localReply` dependent on `phase` (or carrying `replyFitsPhase` in `Snapshot`) eliminates repeated runtime `replyFitsPhase` checks on every `observe` call.

---

### 5.5 Parallel / Monomorphized Implementations

1. **`completeEvidenced` vs `completePublished` (`implementations/server/HydraWorkerServer/Grpc.lean:75-88` vs `103-116`):**
   - Near-verbatim 14-line clone: `completeEvidenced` is literally `completePublished` with `publish := fun _ _ _ _ => pure ()` (-24 LOC).
2. **`Admitted.execute` vs `Boundary.executeAdmitted` (`nix-execution/.../Admitted.lean:41-49` vs `nix-execution-recovery/.../Boundary.lean:169-178`):**
   - Duplicate `AdmittedHandoff` JSON parse, canonical re-encode check, `WorkerInstance.parse`, and `admittedRead` setup (-18 LOC).
3. **Legacy monomorphized scope readers alongside `Family` (`recovery-sqlite/.../ReservationScope.lean:18-66` vs `68-129`):**
   - `sqliteSchema`, `evidencedSQLiteSchema`, `namedSQLiteSchema`, `readSQLite`, `openSQLite`, `openEvidencedSQLite`, `openNamedSQLite`, `readNamedSQLite` coexist with `Family` (`.scalar | .evidenced | .named`), which parameterizes the exact same 3 tables (-30 LOC).
4. **Duplicate `Settlement` type & 3 parallel phase LTSs (`session/HydraWorkerSession/Protocol/WorkerControl.lean:30-70, 361-412, 514-538` vs `core/HydraWorker/Control.lean:33-40`):**
   - `Managed.Settlement` (`WorkerControl.lean:361-368`) duplicates `ExecutionAuthority.Settlement` (`Control.lean:33-40`), and `Managed.Stale.Step` (`L514-538`) largely mirrors `Managed.Step` with `.consumed ↦ .pending`.
5. **Empty stub module (`core/HydraWorker/ExecutionAuthority/Observation.lean:1-16`):**
   - Contains zero declarations (`open` statements in an empty namespace).
6. **Cross-package Linux systemd + cgroup execution & telemetry duplication (`worker/implementations/nix-execution` vs `evaluation/implementations/linux`):**
   - Detached JSON handoff + `systemd-run` cgroup isolation flags + `RealizationTelemetry` (`135 LOC`) parallel `ManagedIets` + `ManagedIets/Detached` + `ManagedIets/Telemetry` (`745 LOC` in `evaluation`), sharing no common `SystemdSandbox` / `PinnedTelemetry` helper.

---

### 5.6 Proof-Surface Collapse

1. **Pure `ExecutionAuthority` Mealy machine + GADT-indexed `Command α` (`core/HydraWorker/*`):**
   - Extracting a pure transition kernel on `Std.TreeMap (Key × Nat) EntryState` and indexing `Control.Command`, `NamedAuthority.Command`, and `Managed.Command` as `Type → Type` eliminates `ExecutionAuthority/Observation.lean`, `import all` private-field leaks, and all `unexpectedReply`/`mismatch` `vcgen` branches in `worker-laws`.
2. **Parameterized straight-line Mealy dialogue in `HydraSessions` (`session/HydraWorkerSession/Protocol/WorkerControl/Exchange.lean:1-346`):**
   - `Exchange.lean` proves forward execution (`realizes`) and trace completeness/inversion (`sound`, `last_observation`, `wrong_origin`) for a repeated 3-step `StraightLine` pattern (`com req → assign stepRel → com state`). Generalizing this once into `HydraSessions.StraightLine.mealyDialogue` collapses `Exchange.lean` from 346 LOC to ~75 LOC (-271 LOC) and makes the theorem reusable across all stateful request-reply sessions.

---

### 5.7 Quantified LOC Table — `packages/compute/worker`

| Subpackage | Current LOC | Target Derived LOC | Net $\Delta$ LOC | Primary Collapse Mechanism |
|---|---:|---:|---:|---|
| `api` | 36 | 42 | +6 | GADT-index `WorkerControl.Command : Type → Type` by exact response type |
| `api-recovery` | 294 | 230 | -64 | Reuse `WorkerInstance.valid` & `String.containsSubstr`/`List.IsInfix` in `TerminationEvidence` |
| `core` | 1,726 | 1,140 | -586 | Pure `ExecutionAuthority` transition kernel over `TreeMap` + thin `IO` shell (-240); GADT `Command α` deletes `Reply`/`accepts`/`unexpectedReply`/`mismatch` (-220); `HexDigest 32` `ReservationScope` + drop `Observation.lean` empty stub & JSON `DispatchHandle` deriving (-126) |
| `implementations/filesystem` | 249 | 190 | -59 | `HexDigest 16` boundary nonce (replaces `Array Nat` JSON) + derived `DispatchHandle` JSON |
| `implementations/grpc` | 2,510 | 1,095 | -1,415 | `deriving ProtoMessage` across 7 `Generated`/`Wire` files (-414); shared `ChallengeEchoRpc` across 8 unary services (-650); GADT `Command α` + protobuf `oneof`/typed methods replacing 19-field `ManagedRequest` & duplicate `Managed.Dispatch` (-351) |
| `implementations/nix-execution` | 2,026 | 1,560 | -466 | Single `DispatchHandle` JSON codec (drop 4 shadow structs) (-145); `HexDigest 16` unit names (-20); `TreeMap` `ActivityCache` & shared `PinnedTelemetry`/`SystemdSandbox` helpers (-301) |
| `implementations/nix-execution-recovery` | 505 | 310 | -195 | Algebraic sum `LedgerConfig` & factored `Backend × Family` `LaunchLedger` (-165); unify `executeAdmitted` (-30) |
| `implementations/recovery-postgres` | 240 | 195 | -45 | Factored `Backend × Family` route/service helpers |
| `implementations/recovery-sqlite` | 906 | 710 | -196 | Numeric `INTEGER`/fixed-hex keys instead of ASCII-sorted `TEXT`; unify legacy `ReservationScope` helpers into `Family` |
| `implementations/server` | 533 | 405 | -128 | Unify `completeEvidenced` into `completePublished` (-24); reuse `Nix.Path`/`DerivationEvidence` in `Runtime/Server.lean` (-104) |
| `session` | 1,629 | 1,120 | -509 | Generic `StraightLine.mealyDialogue` in `Exchange.lean` (-271); reuse `Cslib.LTS.MTr` & `ExecutionAuthority.Settlement`, factor `Managed`/`Stale` simulation (-238) |
| **Package Total** | **10,654** | **6,997** | **-3,657 (-34.3%)** | |

---

## 6. Slice-Wide Rollup, Verification Checklist & Top 10 Structural Collapses

### 6.1 Slice 3 Package Summary Table

| Package | Manifest Files | Read in Full | Current LOC | Target Derived LOC | Net $\Delta$ LOC | Reduction % |
|---|---:|---:|---:|---:|---:|---:|
| `packages/compute/evaluation` | 78 | 78 / 78 | 13,050 | 7,270 | -5,780 | -44.3% |
| `packages/compute/metering` | 9 | 9 / 9 | 1,075 | 710 | -365 | -34.0% |
| `packages/compute/placement` | 26 | 26 / 26 | 3,728 | 1,644 | -2,084 | -55.9% |
| `packages/compute/planning` | 26 | 26 / 26 | 2,587 | 1,720 | -867 | -33.5% |
| `packages/compute/worker` | 87 | 87 / 87 | 10,654 | 6,997 | -3,657 | -34.3% |
| **Slice 3 Total** | **226** | **226 / 226** | **31,094** | **18,341** | **-12,753** | **-41.0%** |

### 6.2 Verified Manifest Coverage Checklist

- [x] `reasoning-and-design-guidance.md`: Read 100% in full (lines 1–256 of 256).
- [x] `manifest_slice3.txt`: Read 100% in full (lines 1–226 of 226).
- [x] `packages/compute/evaluation` (lines 1–78 of manifest): **78 / 78 files**, **13,050 / 13,050 LOC** read line 1 to EOF (`api` 13 files = 1,385; `core-ingestion` 7 files = 1,505; `core-journal` 18 files = 1,887; `core-shards` 3 files = 701; `grpc` 7 files = 2,062; `linux` 4 files = 782; `nix-cache` 11 files = 1,147; `postgres` 2 files = 635; `sqlite` 4 files = 756; `session` 9 files = 2,190).
- [x] `packages/compute/metering` (lines 79–87 of manifest): **9 / 9 files**, **1,075 / 1,075 LOC** read line 1 to EOF (`core` 6 files = 826; `darwin` 1 file = 64; `linux` 2 files = 185).
- [x] `packages/compute/placement` (lines 88–113 of manifest): **26 / 26 files**, **3,728 / 3,728 LOC** read line 1 to EOF (`api` 1 file = 182; `core` 7 files = 1,117; `grpc` 14 files = 1,774; `highs` 1 file = 266; `session` 3 files = 389).
- [x] `packages/compute/planning` (lines 114–139 of manifest): **26 / 26 files**, **2,587 / 2,587 LOC** read line 1 to EOF (`core` 20 files = 2,138; `files` 5 files = 362; `systemd` 1 file = 87).
- [x] `packages/compute/worker` (lines 140–226 of manifest): **87 / 87 files**, **10,654 / 10,654 LOC** read line 1 to EOF (`api` 1 file = 36; `api-recovery` 5 files = 294; `core` 16 files = 1,726; `filesystem` 1 file = 249; `grpc` 21 files = 2,510; `nix-execution` 21 files = 2,026; `nix-execution-recovery` 3 files = 505; `recovery-postgres` 4 files = 240; `recovery-sqlite` 4 files = 906; `server` 5 files = 533; `session` 6 files = 1,629).
- [x] Continuation windows (> 800 lines): Verified — maximum single-file length across all 226 files is 792 lines (`HydraEvaluationRpc/Grpc/Client.lean`), so every single file fit 100% within one un-truncated `read_file` window.
- [x] Total manifest audit parity: **226 / 226 files**, **31,094 / 31,094 LOC** (exact match, 0 missing files, 0 missing lines).

---

### 6.3 Top 10 Highest-LOC Structural Collapses in Slice 3 (Ordered by Honest Net $\Delta$ LOC, Non-Overlapping)

*(Note: Every item below accounts for a disjoint slice of code so net reductions never double-count with `deriving ProtoMessage` or other items.)*

1. **Unify the 4-way Evaluation Journal Blob-Chunk Waterfall + SQLite/Postgres Journal Twins (`-1,810 LOC` net)**
   - **Where:** `evaluation/api/.../Journal.lean:74-184, 335-406`, `evaluation/implementations/grpc/HydraEvaluationRpc/Grpc/{Client,}.lean`, `evaluation/implementations/postgres/HydraEvaluationPostgres/{Journal,Protected}.lean`, `evaluation/implementations/sqlite/HydraEvaluationSQLite/{Journal,JournalAuthority}.lean`, `evaluation/session/.../{RangeSession,RangeSession/Global}.lean`.
   - **Mechanism:** Replace the 4 chunk types (`ReportChunk`, `TerminalChunk`, `RecordChunk`, `OpenSourceChunk`), 4-tier client fallback cascade (`Grpc/Client.lean:274-755`), and twin SQLite/Postgres SQL implementations (including SQLite's `ordinal TEXT` `(length(ordinal), ordinal)` dual-CTE hack) with (a) HTTP/2 server-streaming or **one** `StreamKey = source | report Nat | outcome` slice reader and (b) one dialect-parameterized SQL journal store with `INTEGER`/`BIGINT` ordinals.

2. **Retire the 12-File Stateful 5-RPC `SnapshotUpload` Session Table in `placement` (`-1,180 LOC` net, excl. `UploadGenerated.lean` counted in #3)**
   - **Where:** `placement/core/HydraPlacement/Upload.lean`, `placement/implementations/grpc/HydraPlacementRpc/Grpc/Upload/{Client,Delivery,Lifetime,Read,Response,Server,Table,Transaction}.lean`, `Grpc/Upload.lean`, `placement/session/.../PlacementUpload.lean`.
   - **Mechanism:** Replace the custom 5-RPC stateful in-memory session-token + `Std.Mutex` + idle-sweep paging protocol (`Begin`, `Append`, `Finish`, `Read`, `Release`) and dead `PagedUnaryExchange` struct with a single stateless HTTP/2 gRPC stream (`PlanStream`) or configurable frame ceiling on `Scheduler/Plan`.

3. **Compile-Time `deriving ProtoMessage` (`Qq`/CommandElab) + `.repeated` Schema Field Support (`-1,060 LOC` net)**
   - **Where:** All 11 `Generated.lean` / `StartWire.lean` / `Wire.lean` files in Slice 3 (`evaluation/.../Generated.lean` [199], `StartWire.lean` [196]; `placement/.../Generated.lean` [164], `UploadGenerated.lean` [124]; `worker/...` 7 files [524] = 1,207 LOC of right-nested tuple `MessageIso` projections) + 4 duplicate `checkFields`/`singularFields` & `encodeRepeatedBytes` helpers.
   - **Mechanism:** Derive `ProtoSchema`, `MessageIso`, `encode`, `decode`, and canonical field checks from structure declarations via Lean 4 metaprogramming, and support `.repeated` natively in `ProtoSchema` (eliminating `*Batch`/`ResourceVector`/`GroupRequest` wrapper structs).

4. **Shared `ChallengeEchoRpc` Transport Combinator + GADT-Indexed `Command : Type → Type` Across `worker` (`-1,020 LOC` net)**
   - **Where:** `worker/api/.../WorkerControl.lean`, `worker/core/HydraWorker/{Control,WorkerDispatch,NamedAuthority}.lean`, `worker/core/.../NamedAuthority/Worker.lean`, and all 8 unary challenge-echo RPC modules in `worker/implementations/grpc/*`.
   - **Mechanism:** Generalize the `Response : Command → Type` GADT pattern (already proven in `ManagedAdmission/Codec.lean:47-51`) to `WorkerControl.Command`, `NamedAuthority.Command`, `Managed.Command`, and `Joint.Command`, backed by one reusable 32-byte nonce `ChallengeEchoRpc` client/server combinator in `HydraTransport.Grpc`. Eliminates `Control.Reply`, `NamedAuthority.Reply`, `Managed.Result`, `.accepts` predicates, `Managed.Dispatch` shadow struct, and 20+ `unexpectedReply`/`mismatch` branches.

5. **Direct Specialization of `HydraSessions.{AsyncAuthorityCall, AuthorityCall, StraightLine.mealyDialogue}` in `evaluation/session` & `worker/session` (`-970 LOC` net)**
   - **Where:** `evaluation/session/.../{AsyncEvaluationStart,EvaluationStart,EvaluationPrelaunch,EvaluationPages,EvaluationShard}.lean` and `worker/session/.../WorkerControl/{Exchange,}.lean`.
   - **Mechanism:** Instantiate `AsyncAuthorityCall` directly in `AsyncEvaluationStart.lean` (-323 LOC of private `toAsync` wrapper proofs), instantiate `AuthorityCall` directly in `EvaluationStart`/`EvaluationPrelaunch` (-180 LOC), drop duplicated `Transcript` choreography type aliases (-195 LOC), and extract one reusable `StraightLine.mealyDialogue` theorem from `WorkerControl/Exchange.lean` (-271 LOC).

6. **Semilattice / `Std.TreeMap` Report Inbox Replacing Quadratic `Std.HashMap` Specification in `core-ingestion` (`-725 LOC` net)**
   - **Where:** `evaluation/core-ingestion/HydraIngestion/{ReportStream,ReportDelivery,EvaluationFailover,EvaluationJournal}.lean`.
   - **Mechanism:** Replace `Std.HashMap`-backed `Reports` (with $O(N)$ `.toList` linear scans on every lookup/insert and verbose hash-membership proofs) by an extensional `Std.TreeMap` / bounded join-semilattice model where `deliver` is inflationary and idempotent, reducing all failover survival theorems in `EvaluationFailover.lean` to prefix monotonicity of `foldl`.

7. **Canonical `HexBytes` / `DispatchHandle` / `UInt64` JSON Codecs & Factored `LedgerConfig` Sum Types (`-560 LOC` net)**
   - **Where:** 8 `Array Nat`-for-`ByteArray` JSON encodings in `evaluation` + `ExecutionBoundary`/`SystemdUnit` `[Nat]` unit-name stripping in `worker`; 7 flattened 6-field `DispatchHandle` shadow structs in `worker`; 4 negative-field-blacklist JSON manifest decoders in `planning`; 12-`Option` `LedgerOptions` + 9-way `LaunchLedger` in `worker/implementations/nix-execution-recovery`.
   - **Mechanism:** Provide `ToJson`/`FromJson` once for `HexBytes`, `UInt64`, and `ExecutionAuthority.Handle`, and replace multi-`Option` config records with algebraic sums (`LedgerConfig`, `ForecastManifest`, `CompiledProfile`), eliminating ~560 LOC of shadow structs, manual JSON packing, and mutual-exclusion `if`/`unless` trees.

8. **Unify `PhaseTelemetry.project` + `RecordingForecast.project` (`planning`) and Dual Two-Pointer Grid Sweeps (`metering`) (`-335 LOC` net)**
   - **Where:** `metering/core/HydraMetering/PhaseAlignment.lean:24-298`, `planning/core/HydraPlanning/PhaseTelemetry/Projection.lean`, `planning/core/HydraPlanning/RecordingForecast.lean`.
   - **Mechanism:** Unify `PhaseAlignment.sweep` and `PhaseAlignment.sweepSeries` into a single proved two-pointer sweep over `Except ε (WithBot ℕ)`, and express `PhaseTelemetry.project` as the `offsetUsec = 0` specialization of `RecordingForecast.project` (sharing `WorkKind` and `Provenance`).

9. **Dimension-Indexed `Snapshot (d : Nat)` with `Resource.headroom` and `Vector Nat d` Charges in `placement` (`-330 LOC` net)**
   - **Where:** `placement/api/HydraPlacementApi/Snapshot/Basic.lean`, `placement/core/HydraPlacement/{Snapshot,CommonDimensions}.lean`, `placement/implementations/highs/HydraPlacementHighs/Highs.lean`.
   - **Mechanism:** Store `(held : Nat, headroom : Nat)` (`limit := held + headroom`, so `held ≤ limit` holds unconditionally by `Nat.le_add_right`), type `charges : Vector Nat d`, and use `TreeMap` key sets (`CommonDimensions`), deleting `limits_of_resource_check`, `checked_baseline`, `.getD (limit + 1)` sentinels, and `allDistinctByGo_eq_true_iff`.

10. **Separate Pure `ExecutionAuthority` Mealy Kernel (`Std.TreeMap`) from `IO`/`Mutex` Runner in `worker/core` (`-255 LOC` net)**
    - **Where:** `worker/core/HydraWorker/ExecutionAuthority/{Core,Observation,Completion}.lean`, `worker/core/HydraWorker/NamedAuthority/Completion.lean`.
    - **Mechanism:** Factor `ExecutionAuthority/Core.lean` (516 LOC) into a pure transition function over `Std.TreeMap (Key × Nat) EntryState` plus a thin `Mutex`/`Task` interpreter, deleting the empty `Observation.lean` stub, eliminating `import all` encapsulation leaks, replacing $O(N)$ `Array.findIdx?` scans with $O(\log N)$ lookups, and collapsing `worker-laws` `vcgen` proofs into pure transition lemmas.
