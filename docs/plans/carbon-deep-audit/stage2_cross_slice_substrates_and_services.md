# Stage 2C — Cross-Slice Substrate, SQL/RPC, Codec & 22-Service CLI Unification

**Scope:** Horizontal verification sweep across `packages/foundation`, `packages/substrates/{sql,protocol}`, all 12 SQLite/PostgreSQL backend pairs (`completion`, `notifications`, `registry`, `queue`, `admission`, `evaluation`, `elasticity`, `directory`, `store`, `delivery`, `worker-recovery`, `gateways/web`), all 15 Lean `.proto` contracts (`426` `Proto.Wire`/`ProtoSchema`/`MessageIso` sites), `193` manual JSON codecs / `141` `SchemaObj` sites / HTTP route tables, all 22 `services/*Main.lean` entrypoints (`6,113` LOC) + Nix wrappers (`packaging/lean/service-wrapper.nix`), and external wire/DB anchors (`nixos-tests/*.py`, `lean-tests/gateways/BuildIngress.py`, `subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm`, and `hydra-examples/tests/upstream-recovery/{diagnose,redirect,partial,cutover}.py`).

---

## Executive Summary & Non-Overlapping Cross-Slice Ledger

Across the entire repository, four structural substrate bottlenecks force every domain package and executable to hand-roll untyped string plumbing, duplicate state machines across SQL dialects, and trap domain orchestration inside `*Main.lean` files:

1. **Untyped String-In / String-Out SQL Bottleneck ([Batch.lean](../../../packages/substrates/sql/api/HydraSqlApi/Batch.lean#L10)):** Both `HydraSqlPostgresFfi` ([PostgresFfi/Connection.lean](../../../packages/substrates/sql/implementations/postgres-ffi/HydraSqlPostgresFfi/Connection.lean#L20-L30)) and `HydraSqlSQLiteFfi` ([SQLiteFfi/Connection.lean](../../../packages/substrates/sql/implementations/sqlite-ffi/HydraSqlSQLiteFfi/Connection.lean#L17-L23)) **already implement binary `Param` bindings and 64-slot LRU prepared statements in C FFI**, yet almost zero domain adapters call them. Everything funnels through `abbrev Transaction := String → Bool → IO String`, forcing manual hex/quote interpolation, colon/pipe-delimited `splitOn` output parsers, 49 PostgreSQL `CREATE FUNCTION`/`CREATE TRIGGER` definitions + `$tag$` `DO` blocks smuggling replies through `set_config('hydra.*')`, and 1:1 SQLite `CREATE TEMP TABLE _check (ok INTEGER CHECK (ok = 1)); UPDATE OR ROLLBACK` twins that re-implement pure verified Lean state machines in two SQL dialects.
2. **Incomplete `ProtoSchema` ([Proto/Schema.lean](../../../packages/substrates/protocol/implementations/grpc/HydraTransport/Proto/Schema.lean#L16-L149)) & Unshared Challenge-Echo / Unary-Paging Boilerplate:** `ProtoSchema` lacks `.uint64`, `.repeated`, `.submessage`, and `.oneof`, and its `MessageIso.decode` calls lenient `Proto.Wire.decodeFields` instead of `Strict.decodeStrict`. This forces 14 hand-maintained `Generated.lean` tuple-nesting files (`v.2.2.2.2.2.2.2.2.2.2.2.2.1`), raw varint bit-twiddling in `JobsetRunRegistry` and `BuildIngress`, 11 copy-pasted 32-byte challenge-echo unary codecs, and stateful unary-chunking workarounds (`SnapshotUpload` 1,273 LOC; `BlobChunk` 4-tier fallback ~1,100 LOC) despite `lean-grpc` already linking HTTP/2 streaming.
3. **Manual `ToJson`/`FromJson` (`193` sites), `SchemaObj` (`141` sites), `[Nat]` Byte-Array Hacks (`12+` modules), and Untyped HTTP Routing ([Http.lean](../../../packages/gateways/web/implementations/local/HydraWebLocal/Http.lean#L1-L943)):** `HydraFoundation/Config.lean` already defines `HexBytes` (`ToJson`/`FromJson` at [Config.lean](../../../packages/foundation/core/HydraFoundation/Config.lean#L12-L24)), yet 12+ modules serialize `ByteArray` as JSON arrays of `Nat` (`[12, 241, ...]`), while every config/API struct hand-writes `SchemaObj` field whitelists and `Json.mkObj` serializers without `deriving`.
4. **22 Handwritten `parseArgs` Services (`6,113` LOC, `0/22` using `lean4-cli`, `3,378` LOC trapped domain logic) & Split Nix Wrapper Conventions ([service-wrapper.nix](../../../packaging/lean/service-wrapper.nix#L29-L48)):** Half of the services receive tool paths via `runtimeEnv` (`HYDRA_WEB_*`, `HYDRA_WORKER_*`, `HYDRA_EVALUATOR_*`), while 9 Postgres/HiGHS services prepend 1 to 5 positional `extraArgs` (`[psql, nix, nix-store, ...]`) parsed via `dispatchWrappedAt 1/2/3/5`, and every Postgres binary hand-rolls `try ... finally closePool`.

| Cross-Slice Pillar | Current Targeted LOC | Target LOC (incl. new shared machinery) | Honest Net System-Wide Δ LOC |
|---|---:|---:|---:|
| **1. Typed SQL / FFI Transaction, Dialect & Migration Algebra** (`substrates/sql` 1,929 LOC + 12 SQLite/PG pairs 12,840 LOC, excl. `vcgen` law files counted in Stage 1) | 14,769 | 9,970 | **−4,799 LOC** |
| **2. Unified Protobuf / gRPC (`deriving ProtoMessage`, `ChallengeEchoRpc`, HTTP/2 Streaming)** (`protocol` + 7 RPC packages, excl. `*Laws`) | 6,415 | 3,365 | **−3,050 LOC** |
| **3. Unified JSON / Config / HTTP Codec (`deriving StrictFromJson, ToJson`, `@[json_enum]`, `HexBytes`, `route!`)** | 4,620 | 2,470 | **−2,150 LOC** |
| **4. Unified 22-Service `HydraService.run` + `lean4-cli` & Runtime Extraction** (`services/*Main.lean` CLI/lifecycle/config collapse only; 3,378 LOC moved domain logic counted at **0 move-delta**) | 6,113 (`services/`) | 1,095 (`services/`) + 3,098 (extracted libs before Pillars 1–3) | **−1,920 LOC** |
| **Total Non-Overlapping Cross-Slice Substrate & Service Collapse** | **31,917** | **19,998** | **−11,919 LOC** |

*(Note: Companion `*Laws` proof reductions from retiring SQL string codecs, `SnapshotUpload` protocol laws, and manual proto roundtrip theorems save an additional ~4,800 LOC tracked in the Stage 1 slice ledgers; zero lines are double-counted above.)*

---

## 1. Unified Typed SQL / FFI Transaction & Migration Algebra

### 1.1 Root Cause in `packages/substrates/sql`: FFI Already Exists, `Transaction` Hides It

Inspection of all 19 files under `packages/substrates/sql/` confirms a striking architectural inversion:

- **Binary FFI Parameter & Prepared-Statement Engines Already Exist:**
  - PostgreSQL FFI ([HydraSqlPostgresFfi/Connection.lean](../../../packages/substrates/sql/implementations/postgres-ffi/HydraSqlPostgresFfi/Connection.lean#L20-L30)): defines `inductive Param | null | text (s : String) | int8 (n : Int64) | bytea (b : ByteArray) | textArray (xs : Array String) | byteaArray (xs : Array ByteArray)` plus a 64-slot LRU prepared-statement cache (`queryRowsPrepared` at [L239-L261](../../../packages/substrates/sql/implementations/postgres-ffi/HydraSqlPostgresFfi/Connection.lean#L239-L261)) returning `Array (Array (Option String))`.
  - SQLite FFI ([HydraSqlSQLiteFfi/Connection.lean](../../../packages/substrates/sql/implementations/sqlite-ffi/HydraSqlSQLiteFfi/Connection.lean#L17-L23)): defines `inductive Param | null | int (value : Int64) | text (value : String) | blob (value : ByteArray)` plus `execBatchParams` / `queryLinesParams` ([L51-L72](../../../packages/substrates/sql/implementations/sqlite-ffi/HydraSqlSQLiteFfi/Connection.lean#L51-L72)).
- **Why Domain Packages Bypass Them:**
  - [HydraSqlApi/Batch.lean](../../../packages/substrates/sql/api/HydraSqlApi/Batch.lean#L10) narrows the entire SQL abstraction to `abbrev Transaction := String → Bool → IO String` (raw SQL text + `readOnly : Bool` → newline-separated stdout string).
  - [HydraSqlPostgres/Service.lean](../../../packages/substrates/sql/implementations/postgres/HydraSqlPostgres/Service.lean#L51-L54) (`useFfiClient`) and [HydraSqlSQLite/Client.lean](../../../packages/substrates/sql/implementations/sqlite/HydraSqlSQLite/Client.lean#L15-L20) (`useFfi`) fall back to spawning `psql` / `sqlite3` subprocesses **only** when:
    1. `HYDRA_SQL_DISABLE_FFI` or `HYDRA_TEST_SHARD_CUT_SQLITE` is set, OR
    2. `executable.fileName != some "sqlite3"` / `psql.fileName != some "psql"` — used by Python/shell fault-injection proxy scripts in integration tests (most notably [lean-tests/gateways/BuildIngress.py](../../../lean-tests/gateways/BuildIngress.py#L72-L83), `alter-winner` at [L173-L183](../../../lean-tests/gateways/BuildIngress.py#L173-L183), and `delay-lookup` at [L250-L273](../../../lean-tests/gateways/BuildIngress.py#L250-L273), plus stdin sentinel markers `-- hydra-journal-committed` in [HydraEvaluationPostgres/Journal.lean](../../../packages/compute/evaluation/implementations/postgres/HydraEvaluationPostgres/Journal.lean#L36) and `-- hydra-batch-finished` in [HydraSqlPostgres/Transaction.lean](../../../packages/substrates/sql/implementations/postgres/HydraSqlPostgres/Transaction.lean#L24)).
- **Substrates Duplication (`packages/substrates/sql`, 1,929 LOC → 1,180 LOC, −749 LOC):**
  - `PostgresFfi/Persistent.lean` (166 LOC) and `SQLiteFfi/Persistent.lean` (153 LOC) are near-identical `Std.Mutex` connection wrappers; `PostgresFfi/Pool.lean` (96 LOC) and `SQLiteFfi/Pool.lean` (58 LOC) duplicate `ReadWritePool` (`1` writer + `Array` readers + round-robin `IO.Ref Nat`, where `readers[idx % readers.size]!` panics if `readSlots = 0`). Unifying into one generic `ManagedConnection (Conn : Type)` and `ReadWritePool Conn (n : Nat) [NeZero n]` indexed by `Fin n` eliminates ~240 LOC and removes the out-of-bounds panic.
  - `HydraSqlApi/Batch.lean` (`joinStatements`, 27 LOC) and `HydraSql/Batch.lean` (`batchStatements`, 26 LOC) are duplicate statement joiners; `Reply.lean` and `ReplyPlain.lean` duplicate result parsers.

### 1.2 Complete Census of `pg_advisory_xact_lock*` (`26` occurrences / `25` sites across 14 files) and `CREATE FUNCTION` / `CREATE TRIGGER` (`49` occurrences)

Every `pg_advisory_xact_lock*` and procedural DDL site in `/home/connorbaker/Packages/hydra` was audited line-by-line:

| Category | Exact Count & File Citations | Verdict: Stay in SQL vs Move / Centralize |
|---|---|---|
| **A. Schema-DDL Bootstrap Locks** (`pg_advisory_xact_lock(hashtext('...'))` or fixed 2-int keys, plus `pg_advisory_xact_lock_shared` on read paths) | **22 occurrences across 13 files:** [EvaluationPostgres/Protected.lean](../../../packages/compute/evaluation/implementations/postgres/HydraEvaluationPostgres/Protected.lean#L65), [EvaluationPostgres/Journal.lean](../../../packages/compute/evaluation/implementations/postgres/HydraEvaluationPostgres/Journal.lean#L161), [AdmissionPostgres/GrantProposalJournal.lean](../../../packages/control/admission/implementations/postgres/HydraAdmissionPostgres/GrantProposalJournal.lean#L25), [DirectoryPostgres/ExecutorDirectory.lean](../../../packages/control/directory/implementations/postgres/HydraDirectoryPostgres/ExecutorDirectory.lean#L23), [QueuePostgres/GroupEvaluationBudget.lean](../../../packages/control/queue/implementations/postgres/HydraQueuePostgres/GroupEvaluationBudget.lean#L214), [QueuePostgres/RegistrationAdmission.lean](../../../packages/control/queue/implementations/postgres/HydraQueuePostgres/RegistrationAdmission.lean#L308-L309) & [L388](../../../packages/control/queue/implementations/postgres/HydraQueuePostgres/RegistrationAdmission.lean#L388), [RegistryPostgres/JobsetRunRegistry.lean](../../../packages/control/registry/implementations/storage-postgres/HydraRegistryPostgres/JobsetRunRegistry.lean#L20) & [L36](../../../packages/control/registry/implementations/storage-postgres/HydraRegistryPostgres/JobsetRunRegistry.lean#L36) (`_shared`), [RegistryPostgres/RealizationRegistration.lean](../../../packages/control/registry/implementations/storage-postgres/HydraRegistryPostgres/RealizationRegistration.lean#L23), [Web/Jobsets/EvaluationAdmission.lean](../../../packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/EvaluationAdmission.lean#L162), [Web/Jobsets/PostgresMode.lean](../../../packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/PostgresMode.lean#L103) & [L138](../../../packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/PostgresMode.lean#L138), [CompletionPostgres/Evidence.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Evidence.lean#L116) & [L244](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Evidence.lean#L244), [CompletionPostgres/Gate.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Gate.lean#L163), [CompletionPostgres/PromotionRoute.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/PromotionRoute.lean#L38), [CompletionPostgres/ResourceReserved.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/ResourceReserved.lean#L106), [CompletionPostgres/Store.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Store.lean#L19), [L55](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Store.lean#L55), [L124](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Store.lean#L124) | **STAY IN PG, CENTRALIZE TO 1 HELPER:** PostgreSQL concurrent `CREATE SCHEMA IF NOT EXISTS` / `CREATE TABLE IF NOT EXISTS` races on `pg_namespace` / `pg_type` catalog tuples without an advisory lock. Replace 22 ad-hoc inline lock calls with one `SqlMigration.runWithSchemaLock (schemaName : SqlIdent)` helper executed at `openStore` (not re-sent on every hot read/write!). |
| **B. Pre-Row Key Contention Locks** (serializing `INSERT` before a target row or parent singleton lock exists under `READ COMMITTED`) | **4 occurrences across 3 files:** 1–2. [NotificationsPostgres/Postgres.lean](../../../packages/storage/notifications/implementations/postgres/HydraNotificationsPostgres/Postgres.lean#L143) & [L187](../../../packages/storage/notifications/implementations/postgres/HydraNotificationsPostgres/Postgres.lean#L187) (`sortedAdvisoryLockSQL` sorting `hashtextextended(scope:id, 0)` to serialize `enqueue` vs racing `acknowledge` without deadlocks when no row exists yet); 3. [CompletionPostgres/PromotionRoute.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/PromotionRoute.lean#L61) (`pg_advisory_xact_lock(218913222, hashtext(encode(wanted_scope, 'hex')))` before initial `routes` row exists); 4. [RegistryPostgres/JobsetRunRegistry.lean](../../../packages/control/registry/implementations/storage-postgres/HydraRegistryPostgres/JobsetRunRegistry.lean#L49) (`pg_advisory_xact_lock(874258192, hashtext(encode(input_scope, 'hex')))` in unallocated `MAX(invocation)+1` sequence mode where no `allocation` row is locked `FOR UPDATE`) | **MUST STAY IN PG:** Under PostgreSQL `READ COMMITTED`, `SELECT ... FOR UPDATE` locks zero tuples when the key does not exist yet. Keep these 4 exact key-level advisory locks wrapped in `PgTx.lockKeySpace (domain : Int32) (keys : Array ByteArray)` (with automatic deterministic key sorting to guarantee deadlock freedom). |

### 1.3 Rigorous Boundary: What MUST Stay in PostgreSQL/SQLite vs Move to Verified Lean Inside `FOR UPDATE` / `BEGIN IMMEDIATE`

A database trigger or `SECURITY DEFINER` function is essential **if and only if** it enforces an invariant across *independent, potentially stale or unprivileged processes/sessions* where an older process might write directly to a table without knowing a newer process rotated authority, or where least-privilege SQL role separation (`Gate`) is the security boundary. Conversely, when a single transaction **already acquires an exclusive row/table lock (`SELECT ... FOR UPDATE` in PG, `BEGIN IMMEDIATE` in SQLite)** on the authoritative root row (`slot_pool`, `group_evaluation_pool`, `warm_fleet`, `warm_workers`, `attempts`) and every writer goes through that lock, re-implementing 150–600 LOC of pure Lean domain state machines inside PL/pgSQL `DO $tag$` blocks + `set_config` GUC smuggling AND again inside SQLite `CREATE TEMP TABLE _check (ok INTEGER CHECK (ok = 1))` scripts is pure accidental complexity.

#### MUST STAY IN SQL (Database-Enforced Cross-Process Fencing & Append-Only Integrity)

1. **Primary-Writer & Split-Brain Fencing ([Transaction.lean](../../../packages/substrates/sql/implementations/postgres/HydraSqlPostgres/Transaction.lean#L126-L133), [Gate.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Gate.lean#L107-L114) & [L211-L219](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Gate.lean#L211-L219)):**
   - `primaryWriteGuard` (`pg_is_in_recovery()`), `WriterPin.assertion` (`pg_control_system().system_identifier`, `current_database()`, `data_directory`), and `hydra_authority_gate.admit` (`SECURITY DEFINER` acquiring `FOR SHARE` on `hydra_promotion_route.routes`). This is the privilege and promotion-epoch boundary against split-brain writers.
2. **Cross-Process Warm-Pool & Capability-GUC Fencing Triggers (`P0401`–`P0409`):**
   - `guard_activation_barrier`, `track_warm_worker_activation_barrier`, and `seed_warm_worker_activation_barrier` ([HydraElasticityPostgres/Managed.lean](../../../packages/control/elasticity/implementations/postgres/HydraElasticityPostgres/Managed.lean#L397-L446)): inspected directly via `pg_trigger` catalog queries in [ResourceReserved.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/ResourceReserved.lean#L43-L70) (`readActivationBarrierRo`) and [HydraManagedWarmSetupPostgresMain.lean](../../../services/managed-warm-setup-postgres/HydraManagedWarmSetupPostgresMain.lean#L511). When `warm_workers.instance` rotates, `track_warm_worker_activation_barrier` immediately invalidates `token_sha256` inside the DB so a racing/stale scheduler process attempting to `INSERT` into `recoverable_grants` is fenced with `SQLSTATE P0401` even before upgrading. *(Critical coupling: `sha256(NEW.instance || ':' || (opening_seq + 1)::text)` in [Managed.lean](../../../packages/control/elasticity/implementations/postgres/HydraElasticityPostgres/Managed.lean#L411) and `mintActivationToken` in [HostGroupActivation.lean](../../../packages/control/elasticity/implementations/scheduler-postgres/HydraElasticitySchedulerPostgres/WarmPool/HostGroupActivation.lean#L94) must remain byte-identical.)*
   - `require_election` (`elected_epoch` trigger on `warm_fleet`, [Managed.lean](../../../packages/control/elasticity/implementations/postgres/HydraElasticityPostgres/Managed.lean#L360-L366)): prevents a non-elected legacy scaler binary from bumping `epoch` without advancing `pulse`.
   - `guard_intake` + `reset_intake` ([Managed/Intake.lean](../../../packages/control/elasticity/implementations/postgres/HydraElasticityPostgres/Managed/Intake.lean#L51-L68)) and `guard_term` (`leased_epoch`, `leased_policy`, `leased_gate`, `leased_grant`) + `keep_held_actor` ([Managed/Intake.lean](../../../packages/control/elasticity/implementations/postgres/HydraElasticityPostgres/Managed/Intake.lean#L219-L242)): enforce `current_setting('hydra.warm_intake')` / `current_setting('hydra.warm_term')` session capability tokens across independent processes (`P0404`, `P0407`).
3. **Launch-Settlement & Deferred Referential Integrity Triggers:**
   - `require_launch_settlement` ([CompletionPostgres/Launch.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Launch.lean#L141-L157) and SQLite `BEFORE UPDATE` trigger in [WorkerRecoverySQLite/Recovery.lean](../../../packages/compute/worker/implementations/recovery-sqlite/HydraWorkerRecoverySQLite/Recovery.lean#L57-L67)), `require_slot_grant` ([CompletionPostgres/Reserved.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Reserved.lean#L29)), and `DEFERRABLE INITIALLY DEFERRED` foreign keys ([ResourceReserved.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/ResourceReserved.lean#L133)): guarantee at the storage engine level that no bug in any client can clear `slot_grants.held = false` while a claimed launch lacks durable retirement/quiescence evidence.
4. **Declarative Constraints & Append-Only Table Triggers ([Postgres/Codec.lean](../../../packages/substrates/sql/implementations/postgres/HydraSqlPostgres/Codec.lean#L114-L150)):**
   - `PRIMARY KEY`, `UNIQUE`, `FOREIGN KEY`, `CHECK`, and declarative `immutableTableTriggerSql` triggers (`retain_policy_history` — explicitly asserted via `pg_trigger` in [hydra-examples/tests/upstream-recovery/partial.py](https://github.com/ConnorBaker/hydra-examples/blob/7bac239ae487f60619dd53de544a6da5e33b6727/tests/upstream-recovery/partial.py#L92-L93)! — `retain_precommitted_intents`, `retain_installation_receipts`, `retain_prejoin_recoveries`, `retain_prejoin_incidents`, `retain_turnover`, `keep_scope`, `keep_destination`, `hydra_named_publication.immutable`).

#### MOVE TO PURE VERIFIED LEAN INSIDE `SELECT ... FOR UPDATE` / `BEGIN IMMEDIATE` (~2,950 LOC of Duplicated Procedural SQL Retired)

1. **`HydraQueuePostgres/GroupEvaluationBudget.lean` ([L131-L675](../../../packages/control/queue/implementations/postgres/HydraQueuePostgres/GroupEvaluationBudget.lean#L131-L675)):**
   - **Evidence:** Line 134 *already* executes `PERFORM 1 FROM hydra_queue_evaluation_budget.group_evaluation_pool WHERE singleton FOR UPDATE;`, serializing every budget transaction on the singleton row! Yet lines 143–675 re-encode `HydraQueue.GroupEvaluationBudget.State` (`effectiveDemand`, `canAdmit`) in 530+ LOC of JSONB `CROSS JOIN LATERAL` subqueries, `RAISE EXCEPTION 'hydra_group_budget_saturated'`, `EXCEPTION WHEN OTHERS`, and `set_config('hydra.gep_admitted', ...)` GUC replies.
   - **Collapse:** Under `FOR UPDATE` on `group_evaluation_pool`, read active `group_evaluation_holds` via prepared FFI query, run the **already-verified pure Lean `GroupEvaluationBudget.State`** transition, and execute parameterized `INSERT`/`UPDATE`. Eliminates ~480 LOC of untyped PL/pgSQL.
2. **`HostGroupActivation` (`$activate$`, [HostGroupActivation.lean](../../../packages/control/elasticity/implementations/scheduler-postgres/HydraElasticitySchedulerPostgres/WarmPool/HostGroupActivation.lean#L402-L537)) & `PostgresHostGroup.recoverPrejoinHost` (`$prejoin_atomic$`, [PostgresHostGroup.lean](../../../packages/control/elasticity/implementations/scheduler-postgres/HydraElasticitySchedulerPostgres/WarmPool/PostgresHostGroup.lean#L776-L940)):**
   - **Evidence:** Both transactions already lock `warm_fleet` + `warm_workers WHERE claimant = $1 FOR UPDATE` (plus `recoverable_requests, slot_grants FOR UPDATE` in `$prejoin_atomic$`), then run 135–165 LOC of imperative PL/pgSQL cursor loops, `EXECUTE format(...)`, JSONB accumulator concatenation, and `set_config('hydra.act_reply' / 'hydra.prejoin_retired')`, only to `Json.parse` the GUC string back into Lean 3 lines later!
   - **Collapse:** Keep the exact table schemas (`prejoin_recoveries`, `prejoin_incidents`, `warm_worker_activations`), exact immutability triggers (`retain_prejoin_*`), and exact cross-process trigger `guard_activation_barrier`, while running the verified Lean `ActivationState` and `PrejoinRecovery` transition functions inside `PgTx.withReadCommitted` under `FOR UPDATE`. Preserves 100% of [cutover.lean.inc](https://github.com/ConnorBaker/hydra-examples/blob/7bac239ae487f60619dd53de544a6da5e33b6727/tests/upstream-recovery/cutover.lean.inc#L1-L61) and [replay.lean.inc](https://github.com/ConnorBaker/hydra-examples/blob/7bac239ae487f60619dd53de544a6da5e33b6727/tests/upstream-recovery/replay.lean.inc#L1-L111) rows and error messages while deleting ~240 LOC of PL/pgSQL + GUC JSON roundtrips.
3. **`HydraCompletionPostgres` Stored Functions (`resolve_request`, `resolve_authorized_request`, `record_grant_request`, `resolve_recoverable_request`, `reserve_slot_grant`, `release_slot_grant`, `claim_launch`, `ResourceReserved.grant`, `PromotionRoute.{provision,reserve,publish}`) AND `HydraCompletionSQLite` `TEMP TABLE ... UPDATE OR ROLLBACK` Scripts:**
   - **Evidence:** [CompletionPostgres/Store.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Store.lean#L25-L185) + [Reserved.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Reserved.lean#L40-L195) + [ResourceReserved.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/ResourceReserved.lean#L230-L520) and [CompletionSQLite/Store.lean](../../../packages/storage/completion/implementations/sqlite/HydraCompletionSQLite/Store.lean#L35-L210) + [ResourceReserved.lean](../../../packages/storage/completion/implementations/sqlite/HydraCompletionSQLite/ResourceReserved.lean#L140-L510) implement the exact same verified `HydraCompletionApi` algebra twice in procedural SQL. Worse, SQLite stores `UInt64` keys as decimal `TEXT` and emulates aborting conditionals via `CREATE TEMP TABLE _hydra_check (ok INTEGER CHECK (ok = 1)); INSERT INTO _hydra_check ...; DROP TABLE _hydra_check;`, forcing PG to add `ORDER BY request_id::text COLLATE "C"` ([CompletionPostgres/ResourceReserved.lean](../../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/ResourceReserved.lean#L425)) solely to match SQLite's ASCII string sort!
   - **Collapse:** One dialect-parametric `CompletionSqlEngine (M : TxAccess → Type → Type) [MonadSqlTx M]` locks the `slot_pool` / `recoverable_requests` rows (`FOR UPDATE` in PG; `BEGIN IMMEDIATE` in SQLite), decodes typed rows via `FromSqlRow`, runs the **single verified pure Lean `HydraCompletionApi` transition**, and writes parameterized updates (still guarded by `hydra_authority_gate.admit`, `guard_activation_barrier`, and `require_launch_settlement` triggers in the DB!).
4. **`HydraEvaluationPostgres/Journal.lean` Stored Functions (`begin_attempt`, `prelaunch_attempt`, `append_report`, `append_reports_batch`, `seal_attempt`) & `HydraEvaluationSQLite/Journal.lean` Decimal-Width `TEXT` Workarounds:**
   - **Evidence:** [EvaluationPostgres/Journal.lean](../../../packages/compute/evaluation/implementations/postgres/HydraEvaluationPostgres/Journal.lean#L48-L210) locks `attempts ... FOR UPDATE` inside 5 PL/pgSQL functions returning colon-delimited strings, while [EvaluationSQLite/Journal.lean](../../../packages/compute/evaluation/implementations/sqlite/HydraEvaluationSQLite/Journal.lean#L308-L323) stores `ordinal TEXT` and writes a 16-line two-branch `UNION ALL` CTE (`current_width` vs `longer`) just to paginate integers stored as strings!
   - **Collapse:** Store `ordinal BIGINT` / `INTEGER` (64-bit signed integer suffices for report ordinals up to $2^{63}-1$) and share one `SqlEvaluationJournal` over `MonadSqlTx`, deleting all 5 PL/pgSQL functions and the dual-CTE string-width pagination hack.

### 1.4 Concrete Lean 4.37.1 Design: `MonadSqlTx`, Typed Row/Param Codecs & Fault-Injection Hook

```lean
namespace Hydra.Sql

inductive TxAccess | readOnly | readWrite

inductive SqlVal where
  | null
  | int64  (v : Int64)       -- UInt64 stored via order-preserving bias: v.toInt64 ⊕ Int64.minValue (or BIGINT/NUMERIC where PG18 schema is pinned)
  | text   (v : String)
  | bytes  (v : ByteArray)
  | bytesArr (v : Array ByteArray) -- native PG bytea[] / JSON-or-temp-table batch in SQLite

class ToSqlParams (α : Type) where
  toSqlParams : α → Array SqlVal

class FromSqlRow (α : Type) where
  fromSqlRow : Array (Option SqlVal) → Except String α

/-- Validated SQL identifier (`[a-z_][a-z0-9_]*`), eliminating runtime identifier-quote failures. -/
structure SqlIdent where
  raw : String
  valid : isValidSqlIdent raw = true

class MonadSqlTx (M : TxAccess → Type → Type) [∀ a, Monad (M a)] where
  exec       : String → ∀ {α} [ToSqlParams α], α → M .readWrite Nat
  queryRows  : ∀ {α β} [ToSqlParams α] [FromSqlRow β], String → α → M mode (Array β)
  queryOpt   : ∀ {α β} [ToSqlParams α] [FromSqlRow β], String → α → M mode (Option β)
  abortTx    : String → M .readWrite α   -- clean ROLLBACK without TEMP TABLE CHECK(0) hacks!

/-- Dialect capabilities so shared engines emit `FOR UPDATE` + key advisory locks on PG
    and `BEGIN IMMEDIATE` on SQLite without duplicating state-machine logic. -/
structure SqlDialect (M : TxAccess → Type → Type) where
  forUpdateClause : String                                  -- " FOR UPDATE" vs ""
  lockKeys        : Int32 → Array ByteArray → M .readWrite Unit -- pg_advisory_xact_lock vs pure ()
  upsertNothing   : String → String                         -- ON CONFLICT (...) DO NOTHING
```

**Preserving Test Fault-Injection Without Forcing String-In/String-Out on All Adapters:**
Instead of funneling every query through `psql`/`sqlite3` stdout text just to support test proxy scripts (`BuildIngress.py` `switch-sqlite` / `alter-winner` / `delay-lookup` and `HYDRA_TEST_SHARD_CUT_SQLITE`), provide an explicit optional `SqlInterceptor` hook in `SQLiteFfi.Pool` / `PostgresFfi.Pool` controlled by test env vars (or update `BuildIngress.py` cleanly — see Section 5), while keeping `PreparedCache` FFI as the 100% default data path.

### 1.5 Complete 12-Pair SQLite / PostgreSQL Unification Matrix

| Subsystem Pair | Current Files & LOC (PG + SQLite + Shared SQL) | Key Duplication Eliminated | Target LOC | Honest Net Δ LOC |
|---|---:|---|---:|---:|
| **0. `substrates/sql`** (`api`, `core`, `postgres*`, `sqlite*`) | 19 files — **1,929 LOC** | Unify `Persistent`/`Pool` (`Fin n`), merge `Batch`/`Reply`, add `MonadSqlTx` + `SqlMigration` (~190 LOC new) | 1,180 | **−749** |
| **1. `storage/completion`** (`sql`, `sqlite`, `postgres`) | 18 files — **3,345 LOC** | Unify `Store`, `History`, `Reserved`, `ResourceReserved`, `Evidence`, `Launch`, `PromotionRoute`; keep `Gate.lean` (`SECURITY DEFINER`), `guard_activation_barrier` reader, `require_launch_settlement` | 2,195 | **−1,150** |
| **2. `storage/notifications`** (`sqlite`, `postgres`) | 2 files — **458 LOC** | Unify `enqueue`/`poll`/`acknowledge`/subscriber state into `SqlNotificationEngine` + `PgTx.lockKeySpace` | 248 | **−210** |
| **3. `control/registry`** (`storage`, `storage-sqlite`, `storage-postgres`, `shard-sqlite`, `sqlite-loopback`) | 8 files — **1,115 LOC** | Unify `JobsetRunRegistry` & `RealizationRegistration` (retire duplicate singular `register_intent` PL/pgSQL & string-concat codecs) | 745 | **−370** |
| **4. `control/admission`** (`sqlite`, `postgres`) | 5 files — **642 LOC** | Unify `GrantProposalJournal` (`sqlite` + `postgres`), migrate `Subscribers`/`SharedRealization` to `MonadSqlTx` | 432 | **−210** |
| **5. `compute/evaluation`** (`sqlite`, `postgres`) | 6 files — **1,195 LOC** | Unify `Journal` + `JournalAuthority`/`Protected`; retire 5 PG stored functions & SQLite dual-CTE `ordinal TEXT` pagination | 765 | **−430** |
| **6. `control/queue`** (`sqlite` SQL modules, `postgres` SQL modules) | 11 SQL files — **1,760 LOC** | Delete 480 LOC of `GroupEvaluationBudget` PL/pgSQL JSONB/GUC code; unify `Cursor`, `HeldRound`, `Checkpoint`, `RegistrationAdmission` | 1,110 | **−650** |
| **7. `control/elasticity`** (`sqlite`, `postgres`, `scheduler-postgres` SQL blocks) | 6 SQL-heavy files — **1,180 LOC** | Move `$activate$` & `$prejoin_atomic$` PL/pgSQL cursor/GUC blocks to pure Lean under `FOR UPDATE`; keep `Managed.lean` & `Intake.lean` DB fencing triggers | 890 | **−290** |
| **8. `control/directory`** (`postgres` vs `memory`) | 3 files — **312 LOC** | Migrate `ExecutorDirectory` & `Refresh` from colon-delimited string parsing to `FromSqlRow` prepared FFI queries | 222 | **−90** |
| **9. `storage/store`** (`replica-sqlite`) | 1 file — **164 LOC** | Migrate `HydraStoreReplicaSQLite/Registry.lean` to `MonadSqlTx` + binary `ByteArray` params (retire `X'...'` string building) | 114 | **−50** |
| **10. `control/delivery`** (`postgres/NamedDelivery`, `NativePublication` SQL) | 5 SQL files — **790 LOC** | Unify `Journal`/`Read`/`NativePublication` SQL queries on `MonadSqlTx`; keep `hydra_named_publication.immutable` trigger | 590 | **−200** |
| **11. `compute/worker`** (`recovery-sqlite`, `recovery-postgres`) | 4 SQL files — **610 LOC** | Share `ReservationScope` & launch-claim/quiescence row codecs over `MonadSqlTx`; keep `require_launch_settlement` triggers | 450 | **−160** |
| **12. `gateways/web`** (`SQLiteMode`, `PostgresMode`, `EvaluationAdmission`, `CatalogSql`, `PostgresCatalog`, `NamedQueue/Catalog`, `SubscribersSQLite`, `ParityStore`) | 8 SQL files — **1,269 LOC** | Unify `PolicyPin` (`SQLiteMode`/`PostgresMode`/`EvaluationAdmission`), share `Catalog` row decoding via `FromSqlRow`, unify `Subscribers` | 1,029 | **−240** *(additional ~250 LOC saved in JSON/HTTP layer)* |
| **Total (`substrates/sql` + All 12 SQLite/PG Pairs)** | **96 SQL files — 14,769 LOC** | **`substrates/sql` (−749) + 12 domain backend pairs (−4,050)** | **9,970** | **−4,799 LOC** |

*(Note: Row totals reflect the non-overlapping SQL/FFI portion of those files = **14,769 LOC → 9,970 LOC, Net −4,799 LOC**; JSON/Proto lines in adjacent modules are accounted strictly in Sections 2 and 3.)*

---

## 2. Unified Protobuf / gRPC Codec, `ChallengeEchoRpc` & Streaming Layer

### 2.1 Audit of All 15 Lean `.proto` Contracts & `426` `Proto.Wire` / `ProtoSchema` / `MessageIso` Sites

Sweeping all 17 `.proto` files in the repository (15 Lean `.proto` files + 2 Rust queue-runner/builder protos in `subprojects/proto/v1/`) and all `426` `Proto.Wire`/`ProtoSchema`/`MessageIso` occurrences exposes **four structural defects** in `packages/substrates/protocol/implementations/grpc/`:

1. **`ProtoSchema` ([Proto/Schema.lean](../../../packages/substrates/protocol/implementations/grpc/HydraTransport/Proto/Schema.lean#L16-L149)) Lacks `.uint64`, `.repeated`, `.submessage`, and `.oneof`:**
   - `FieldKind` ([L16-L22](../../../packages/substrates/protocol/implementations/grpc/HydraTransport/Proto/Schema.lean#L16-L22)) only supports `.uint32`, `.bool`, `.text`, `.bytes`, and `.nonEmptyMessage`.
   - Because `.uint64` is missing, `.proto` schemas either degrade 64-bit numbers to decimal `string` fields (`request_id`, `claimant`, `invocation`, `ordinal`) parsed manually via `Strict.canonicalUInt64`, OR abandon `ProtoSchema` altogether for raw varint bit-twiddling:
     - [HydraRegistryRpc/JobsetRunRegistry/Grpc.lean](../../../packages/control/registry/implementations/grpc/HydraRegistryRpc/JobsetRunRegistry/Grpc.lean#L123-L212) (135 LOC of manual `putVarint`, `readUInt64Field`, `encodeFields`).
     - [HydraQueueRpc/BuildIngress.lean](../../../packages/control/queue/implementations/grpc/HydraQueueRpc/BuildIngress.lean#L21-L98), [BuildIngress/Wire.lean](../../../packages/control/queue/implementations/grpc/HydraQueueRpc/BuildIngress/Wire.lean#L19-L36), and [BuildIngress/Receive.lean](../../../packages/control/queue/implementations/grpc/HydraQueueRpc/BuildIngress/Receive.lean#L24-L115) (230+ LOC of raw byte-list pattern matching `| [26, 0] => some .conflict`, `| 18 :: _ :: 8 :: rest => ...`, `takeBlob`, `takeScalar`).
   - Because `.repeated` is missing, `.proto` files define **dummy 1-field wrapper messages** (`ResourceVector`, `AlternativeBatch`, `RequestBatch`, `SelectionBatch` in `scheduler.proto`; `ReportBatch` in `report_pages.proto`; `Rows` in `activities.proto`; `Offers`, `GroupMembers` in `managed.proto`) and hand-encode `repeated` loops via `Proto.Wire.encodeBytes acc 1 (Elem.encode x)` + `Proto.Wire.fieldBytesMany fields 1` (e.g., [EvaluationRpc/Grpc/Client.lean](../../../packages/compute/evaluation/implementations/grpc/HydraEvaluationRpc/Grpc/Client.lean#L139-L152)).
2. **`MessageIso.decode` Uses Lenient `Proto.Wire.decodeFields` Instead of `Strict.decodeStrict`:**
   - [Proto/Schema.lean](../../../packages/substrates/protocol/implementations/grpc/HydraTransport/Proto/Schema.lean#L143-L147) silently accepts duplicate singular fields, non-canonical varints, and wrong wire types! Every RPC adapter therefore writes a **second** parallel schema validator (`singularFields` in [EvaluationRpc/Grpc/Client.lean](../../../packages/compute/evaluation/implementations/grpc/HydraEvaluationRpc/Grpc/Client.lean#L68-L80), `checkFields` in [PlacementRpc/Grpc/Upload.lean](../../../packages/compute/placement/implementations/grpc/HydraPlacementRpc/Grpc/Upload.lean#L126), `Strict.decodeCanonical` re-encode checks across all 11 challenge-echo RPCs).
3. **14 Hand-Maintained `Generated.lean` / `StartWire.lean` Tuple-Projection Files (~1,350 LOC):**
   - `MessageIso` represents $N$-field structs as right-nested `Prod` tuples `α₁ × α₂ × ... × Unit`, producing unreadable projections like `v.2.2.2.2.2.2.2.2.2.2.2.2.1` ([Managed/Generated.lean](../../../packages/compute/worker/implementations/grpc/HydraWorkerRpc/NamedAuthority/Managed/Generated.lean#L106)) across 14 files (`EvaluationRpc/Grpc/{Generated,StartWire}.lean`, `PlacementRpc/Grpc/{Generated,UploadGenerated}.lean`, `DeliveryRpc/NamedDelivery/Generated.lean`, `ElasticityRpc/Planning/Baseline/Generated.lean`, `WorkerRpc/...` × 8).
4. **11 Copy-Pasted 32-Byte Challenge-Echo Unary Adapters + Duplicate `CallError`/`UnaryError` in `HydraTransport/Grpc.lean`:**
   - [HydraTransport/Grpc.lean](../../../packages/substrates/protocol/implementations/grpc/HydraTransport/Grpc.lean#L411-L505) defines `CallError` (`L412`) and `UnaryError` (`L480`) with identical constructors (`invalidRequest`, `transport`, `status`, `invalidReply`).
   - 11 unary gRPC modules repeat the identical 80–130 LOC pattern: mint 32 random bytes via `IO.getRandomBytes 32` (or HTTP/2 `Correlation.field` header in `BuildIngress`), require canonical request bytes (`req.encode == rawBytes`), echo the request/challenge in field 1 of the reply, and verify `reply.challenge == sentChallenge ∧ reply.encode == rawReplyBytes`:
     1. `HydraDeliveryRpc/NamedDelivery/Grpc.lean` + `Archive.lean`
     2. `HydraElasticityRpc/Planning/Baseline/Grpc.lean`
     3. `HydraWorkerRpc/Grpc/Activities.lean`
     4. `HydraWorkerRpc/Grpc/Footprint.lean`
     5. `HydraWorkerRpc/Grpc/Footprint/Group.lean`
     6. `HydraWorkerRpc/Grpc/Joint.lean`
     7. `HydraWorkerRpc/Grpc/RouteCheck.lean`
     8. `HydraWorkerRpc/NamedAuthority/Grpc.lean`
     9. `HydraWorkerRpc/NamedAuthority/Managed.lean`
     10. `HydraWorkerRpc/NamedAuthority/ManagedAdmission.lean`
     11. `HydraEvaluationRpc/Grpc/Client.lean` (`ReadMethod.wrap`/`unwrap`/`echo`/`extract` authority echo)

### 2.2 Honest `grpc_tools.protoc` Compatibility Audit (`12` Nix Test Derivations, `7` `.proto` Contracts)

A repository-wide audit of every `grpc_tools.protoc` invocation confirms **12 Nix derivations** compile **7 `.proto` files** into standard Python `protobuf`/`grpcio` stubs:

| `.proto` File | External Python `grpc_tools.protoc` Callers | Wire Compatibility Status |
|---|---|---|
| `HydraPlacementRpc/Grpc/scheduler.proto` | `nixos-tests/scheduler-grpc.nix:23` (`scheduler-grpc.py:193` uses `SerializeToString(deterministic=True)`!), `nixos-tests/planner-gate.nix:12` | **MUST KEEP `proto3` WIRE** (incl. `ResourceVector` / `*Batch` submessages unless `.proto` + 2 `.py` tests updated together) |
| `HydraRegistryRpc/JobsetRunRegistry/registry.proto` | `nixos-tests/{native,envoy,kubernetes}-ingress-recovery.nix`, `nixos-tests/kubernetes-gateway-api.nix`, `examples/nixos-ha/{test,automatic/test}.nix` (6 derivations) | **MUST KEEP `proto3` WIRE** |
| `HydraEvaluationRpc/Grpc/jobset_control.proto` | `nixos-tests/evaluator-start.nix:78`, `nixos-tests/evaluation-shards.nix:282` | **MUST KEEP `proto3` WIRE** |
| `HydraEvaluationRpc/Grpc/report_pages.proto` | `nixos-tests/evaluator-start.nix:78`, `nixos-tests/evaluation-shards.nix:282` | **MUST KEEP `ReadPage` / `ReadPageAtAuthority` `proto3` WIRE** |
| `services/build-ingress/build_ingress.proto` | `examples/headless/default.nix:42` (`lean-tests/gateways/BuildIngress.py`), `nixos-tests/scheduled-headless.nix:13` (`scheduled-headless-client.py`) | **MUST KEEP `proto3` WIRE** (note: Python sends implicit-zero `Key(generation=0)` omitting field 2; Lean server MUST decode omitted `uint64` as `0`, while Python accepts explicit or implicit `0` in replies!) |
| `HydraWorkerRpc/Grpc/control.proto` | `nixos-tests/postgres-native-worker-gateway.nix:286` | **MUST KEEP `proto3` WIRE** |
| `nixos-tests/lean-completion.proto` | `nixos-tests/lean-grpc.nix:12` | **TEST FIXTURE ONLY** |
| **8 Internal Lean-Only `.proto`s:** `scheduler_upload.proto`, `authority.proto`, `managed.proto`, `admission.proto`, `activities.proto`, `footprint.proto`, `joint.proto`, `delivery.proto`, `baseline.proto` | **0 Python / external callers** (100% Lean-to-Lean) | **FREE TO EVOLVE / REPLACE** (`scheduler_upload.proto` deleted outright by HTTP/2 streaming!) |

### 2.3 Concrete Lean 4.37.1 Design: `ProtoSchema` v2 + `deriving ProtoMessage` + `ChallengeEchoRpc` + HTTP/2 Streaming

#### A. Complete `ProtoSchema` v2 + `deriving ProtoMessage` (`Qq` + `Lean.Elab.Deriving`, ~145 LOC in `HydraTransport.Proto`)

Upgrade `HydraTransport.Proto` once to cover full `proto3` wire semantics with **single-pass strict decoding** baked in:

```lean
inductive ScalarKind where
  | uint32 | uint64 | bool | text | bytes

inductive FieldKind where
  | scalar     (k : ScalarKind) (explicit : Bool := false) -- explicit=true for `optional` scalars
  | submessage (encode : α → ByteArray) (decodeStrict : ByteArray → Except String α) (explicit : Bool := true)
  | repeated   (elem : RepeatedKind α)                     -- unpacked length-delimited or packed/unpacked varint
  | oneof      (cases : Array (Nat × FieldKindCase α))     -- mutually exclusive tag set (e.g. SubmitReply.outcome)

class ProtoMessage (α : Type) where
  encode       : α → ByteArray
  decodeStrict : ByteArray → Except String α -- enforces canonical varints, wire types, no duplicate singular/oneof tags
  decode_encode : ∀ (x : α), WellFormedProto x → decodeStrict (encode x) = .ok x
```

- **Field Attributes for Exact `protoc` Compatibility:**
  - `@[proto_field N]` handles non-contiguous tag numbers (e.g., `StartAtAuthorityRequest.authority` at tag `8` in [StartWire.lean](../../../packages/compute/evaluation/implementations/grpc/HydraEvaluationRpc/Grpc/StartWire.lean#L103), `AuthorityPageRequest` tags `9, 10` in [EvaluationRpc/Grpc/Generated.lean](../../../packages/compute/evaluation/implementations/grpc/HydraEvaluationRpc/Grpc/Generated.lean#L172)).
  - `Option Scalar` maps automatically to `proto3` `optional` (`explicit := true`), `Option Submsg` maps to optional message field, `Array α` maps to `repeated` (`explicit` per element), and tagged Lean `inductive` types inside `@[proto_oneof]` map directly to `proto3` `oneof` (`SubmitReply.outcome`, `ObserveReply.outcome`, `PageReply` disposition).
  - **100% `protoc` Interoperability:** `decodeStrict` accepts standard `protoc` implicit-zero omission (`Key(request=R, generation=0)` sent by Python `BuildIngressStub` without field 2 decodes cleanly to `generation := 0`), while rejecting non-canonical overlong varints, duplicate singular fields, or multiple `oneof` branches in a single pass — **eliminating both all 14 `Generated.lean` files AND all separate `singularFields`/`checkFields`/varint decoders**!

#### B. Unified `TypedUnaryRpc` & GADT-Indexed `ChallengeEchoRpc` (~95 LOC in `HydraTransport.Grpc`)

```lean
structure UnaryMethod (Req Resp : Type) [ProtoMessage Req] [ProtoMessage Resp] where
  service        : String
  method         : String
  maxReqBytes    : Nat := 64 * 1024
  maxRespBytes   : Nat := 4 * 1024 * 1024

/-- Indexed command-family RPC with automatic 32-byte random challenge + canonical request echo. -/
class ChallengeEchoSpec (Cmd : Type → Type) where
  service      : String
  methodName   : Cmd α → String
  encodeCmd    : (c : Cmd α) → ByteArray → ByteArray         -- attaches 32-byte challenge
  decodeCmd    : ( method : String ) → ByteArray → Except String (Σ α, Cmd α × ByteArray)
  encodeReply  : {α : Type} → (c : Cmd α) → ByteArray → α → ByteArray -- echoes challenge/request
  decodeReply  : {α : Type} → (c : Cmd α) → ByteArray → ByteArray → Except String α
```

- Collapses all **11 challenge-echo gRPC modules** (`DeliveryRpc`, `ElasticityRpc/Baseline`, 8 `WorkerRpc` modules, and `EvaluationRpc` authority wrappers) + merges `CallError`/`UnaryError` into one `Hydra.Transport.Grpc.CallError`, saving **~950 LOC** across client/server pairs.

#### C. Native HTTP/2 Server & Bidirectional Streaming (`Grpc.Server.registerServerStream` / `Grpc.Stream`)

[HydraTransport/Grpc.lean](../../../packages/substrates/protocol/implementations/grpc/HydraTransport/Grpc.lean#L539) already imports and wraps `_root_.Grpc.Stream.ClientStreamHandler` from `lean-grpc`! Using native HTTP/2 streaming retires two massive unary-paging subsystems:

1. **Retire `HydraPlacementRpc/Grpc/Upload*` (`12` files, `1,273` impl LOC, 0 external callers):**
   - Today, oversized placement snapshots use a 5-RPC stateful session-token protocol (`Begin`, `Append`, `Finish`, `Read`, `Release` in [Upload.lean](../../../packages/compute/placement/implementations/grpc/HydraPlacementRpc/Grpc/Upload.lean#L148-L162)) backed by an in-memory `Std.Mutex` slot table, idle-timeout reaper, and retained byte budget (`Upload/{Transaction,Lifetime,Registration,Render,Client,Server}.lean`).
   - Replace with **one stateless bidirectional streaming RPC** `PlanStream(stream UploadChunk) returns (stream SelectionBatch)` on `PlacementPlanner` (keeping unary `Plan(Snapshot) returns (PlanReply)` intact for `nixos-tests/scheduler-grpc.py` and `planner-gate.nix`!). Net reduction: **−1,120 impl LOC** (plus ~1,600 law LOC in Stage 1 Slice 2).
2. **Simplify `HydraEvaluationRpc` 4-Tier `BlobChunk` Range-Fallback Waterfall:**
   - Keep unary `ReadPage` / `ReadPageAtAuthority` intact (required by `nixos-tests/evaluator-start.nix` and `evaluation-shards.nix`), and add server-streaming `StreamAttemptReports` for large report streams while collapsing the 4 redundant `BlobPayload` sub-variants (`report`, `terminal`, `record`, `openSource` in [EvaluationRpc/Grpc/Client.lean](../../../packages/compute/evaluation/implementations/grpc/HydraEvaluationRpc/Grpc/Client.lean#L244-L280)) into one indexed byte-slice stream. Net reduction: **−520 impl LOC**.

| Protobuf / gRPC Target Area | Current Impl LOC | Target Impl LOC | Honest Net Δ LOC |
|---|---:|---:|---:|
| `HydraTransport/{Grpc,Proto}` (merge `CallError`/`UnaryError`, add `ProtoSchema` v2 + `deriving ProtoMessage` + `ChallengeEchoRpc`) | 918 | 838 | **−80** |
| 14 `Generated.lean` / `StartWire.lean` / `UploadGenerated.lean` files → `deriving ProtoMessage` | 1,352 | 260 | **−1,092** |
| `JobsetRunRegistry/Grpc.lean` + `BuildIngress/{,Wire,Receive}.lean` raw varint codecs → `deriving ProtoMessage` | 595 | 257 | **−338** |
| 11 Challenge-Echo Unary Adapters (`WorkerRpc` × 8, `DeliveryRpc` × 2, `ElasticityRpc/Baseline` × 1) | 1,490 | 590 | **−900** |
| 11 `PlacementRpc/Grpc/Upload*` non-generated files → stateless `PlanStream` bidi stream (keeping `Envelope`/`Policy` guards; unary `Plan` untouched) | 1,133 | 733 | **−400** |
| `EvaluationRpc/Grpc/{Client,Grpc,Start}.lean` (collapse 4-way `BlobChunk` waterfall + duplicate `singularFields`) | 927 | 687 | **−240** |
| **Total Non-Overlapping Protobuf / gRPC Impl Collapse** | **6,415** | **3,365** | **−3,050 LOC** |

---

## 3. Unified JSON / Config / HTTP Codec Layer

### 3.1 Audit of `193` Manual `ToJson`/`FromJson` Instances, `141` `SchemaObj` Sites, & `12+` `[Nat]` Byte-Array Hacks

1. **`Array Nat`-for-`ByteArray` Anti-Pattern (`12+` modules across `foundation`, `evaluation`, `admission`, `worker`, `web`):**
   - [HydraFoundation/Config.lean](../../../packages/foundation/core/HydraFoundation/Config.lean#L12-L24) **already defines** `Hydra.Hex.HexBytes` with `ToJson` and `FromJson` instances encoding binary payloads as compact lowercase hex strings.
   - Yet [HydraFoundation/Config.lean](../../../packages/foundation/core/HydraFoundation/Config.lean#L465-L468) (`randomByteArrayJson`) still serializes random 32-byte tokens as JSON integer arrays (`[14, 255, 0, ...]`, 4–5× wire bloat), and **12+ domain modules** hand-write `(fromJson? (α := Array Nat) raw).andThen (ensure (·.all (· < 256)))`:
     - `gateways/web`: [HydraWeb/Jobsets/Durable.lean](../../../packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/Durable.lean#L147-L170) (`ProducerBinding.journalSource`, `ProducerBinding.operation`).
     - `compute/worker`: `HydraWorkerFilesystem/ExecutionBoundary.lean` and `HydraWorkerLinux/SystemdUnit.lean` (which even manually strips `'['`, `']'`, `','` from systemd environment text!).
     - `control/admission`: `RemoteEvaluationWork/Descriptor.lean`, `NamedCapacity/Binding.lean`.
     - `compute/evaluation`: `Profiles/Binding.lean`, `ShardAuthority/JournalBinding.lean`, `Terminal.lean`, `ManagedIets/Descriptor.lean`, plus 4 Nix-cache / Linux detached handoff descriptors.
   - **Fix:** Standardize every internal binary JSON field on `Hydra.Hex.HexBytes` (or fixed-width `HexDigest n` where length is statically known, e.g., `HexDigest 32` for SHA-256 / 32-byte tokens), deleting all `< 256` validation loops and `Array Nat` allocations. *(Note: none of these `[Nat]` fields cross the Perl Catalyst UI HTTP boundary — verified against all 1,402 lines of [JobsetGateway.pm](../../../subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm#L1-L1402)!)*

2. **Why `193` Manual `ToJson`/`FromJson` and `141` `SchemaObj` Instances Exist — and the Critical Perl UI Constraint Discovered in `JobsetGateway.pm`:**
   - Lean 4's stock `deriving FromJson, ToJson` is avoided in 193 places for three exact reasons:
     1. Stock `deriving FromJson` **silently ignores unknown JSON keys**, whereas Hydra configs and protocol payloads require strict unknown-field rejection (`SchemaObj.parse` in [HydraFoundation/Config.lean](../../../packages/foundation/core/HydraFoundation/Config.lean#L130-L185)) + accumulative error reporting (`Validate String α`).
     2. **Explicit `null` vs Omitted `Option` Fields:** Full inspection of [JobsetGateway.pm](../../../subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm#L699-L703) (`sub _record { keys %$row == @_ && !grep { !exists $row->{$_} } @_ }`) proves that the Perl Catalyst UI **enforces exact key counts**:
        - Some `Option` fields **MUST serialize as explicit `null`** when `none`: `Timing.{finishedAtMs, elapsedMs}` ([L165](../../../subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm#L165)), `HistoryPage.{through, next}` ([L557](../../../subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm#L557)), `CatalogRun.attempt` ([L804](../../../subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm#L804)), `CatalogBuild.ordinal` ([L813](../../../subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm#L813)), and `Work.{status, assigned, request}` ([L764](../../../subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm#L764)).
        - Other `Option` fields **MUST be omitted** when `none`: `Work.{grant, proposal}` ([L756-L763](../../../subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm#L756-L763)), `ShardConfig.Plan.inventoryRowLimit` ([Durable.lean](../../../packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/Durable.lean#L53-L57)), `ProducerBinding.historyEpoch` ([Durable.lean](../../../packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/Durable.lean#L147-L153)), and `RunDetail.parent` ([JobsetGateway.pm](../../../subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm#L689)).
     3. **JSON Number (`_nat`) vs Canonical Decimal String (`_uint64_string` / `_decimal_string`):** [JobsetGateway.pm](../../../subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm#L738-L746) & [L866-L936](../../../subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm#L866-L936) strictly requires JSON numbers for `runId`, `handle.id`, `after`, `position`, `held`, `capacity`, `charged`, `free`, and **canonical decimal strings** for 64-bit identifiers/counters (`epoch`, `grant.operation`, `grant.claimant`, `grant.assignment`, `realizationRoutes`, `cutMs`, `lastAtMs`, `elapsedUsec`, `cpuUsec`, `cpuMilli`, `memory.bytes`).
     4. **Lowercase / Kebab-Case Nullary Enumerations:** ~35 nullary `inductive` types (`WorkStatus`, `CatalogSource`, `ActivityKind`, `ExecutionMode`, `BlockingReason`, `TerminationMode`, etc.) hand-write bidirectional `match` tables for `"pending"`, `"reserved-retained"`, `"host-termination"`.

### 3.2 Concrete Lean 4.37.1 Design: `deriving StrictFromJson, ToJson` + `@[json_enum]` + `DecimalUInt64`

Extend `HydraFoundation.Config` with two ~120-LOC `Lean.Elab.Deriving` handlers using `Qq`:

1. **`deriving StrictFromJson, ToJson` for `structure`s:**
   - Synthesizes the exact `SchemaObj` key whitelist from structure field names (plus optional `@[json_name "foo"]` overrides), parses via `Validate` applicative accumulation (`<$>` / `<*>`), and supports a post-decode hook `class JsonValidatable (α : Type) where validateDecoded : α → Validate String Unit` (so cross-field domain invariants stay declarative).
   - Default `Option α` field encoding emits `null` (matching Lean's `ToJson (Option α)` and Perl `_record` defaults); annotating a field `@[json_omit_none]` omits the key when `none` (and decodes missing OR `null` on `StrictFromJson`).
   - Provide `structure DecimalUInt64` (or `@[json_decimal]` field attribute) encoding `UInt64`/`Nat` as canonical decimal JSON strings (`_uint64_string`) while keeping bare `Nat` as JSON numbers (`_nat`).
   - Automatically derives the `decode_encode` roundtrip lemma via a shared simp-tactic macro, collapsing repetitive proof blocks in `HydraFoundationProof/Config.lean` and domain `*Laws` packages.
2. **`@[json_enum]` / `deriving JsonEnum` for Nullary Inductives (`@[json_enum .camelCase | .kebabCase | .snakeCase]`):**
   - Synthesizes total `asString : E → String`, `ofString? : String → Option E`, `ofString?_asString : ∀ x, ofString? (asString x) = some x`, `ToJson E`, and `FromJson E`.

### 3.3 Declarative HTTP Routing (`route!` Macro + Indexed `ParityReply`) in `HydraWebLocal/Http.lean`

Full inspection of [HydraWebLocal/Http.lean](../../../packages/gateways/web/implementations/local/HydraWebLocal/Http.lean#L1-L943) shows:
- Lines 599–637 *already* sketch an ad-hoc `RouteSpec` list, yet ~600 LOC around it manually pattern-matches URL segment lists (`["api", "v1", "jobsets", project, name, "runs", "page", limit, after, id]`), manually URI-unescapes and validates `validRouteName`, `parseNat`, `Selection` JSON path tokens, and dispatches untyped `ParityQuery → IO Json` replies where mismatched top-level JSON tags are only caught dynamically by Perl's `_json_object` 34-tag check ([JobsetGateway.pm](../../../subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm#L81-L89)).
- **Unified Design:**
  1. **Typed Path Segment Codecs (`class PathSegment α`):** `RouteName` (enforcing non-empty, no `/`, not `.`/`..`, matching `valid_route_name`), `EpochToken`, `CanonicalNat`, `StoreHash32`, and `UriJson α [StrictFromJson α]` (for `Selection` and `LogStep` path segments).
  2. **Compile-Time `route!` Table Macro:**
     ```lean
     route! GET  "/api/v1/jobsets" : RouteName × RouteName / "runs" / "page" : BoundedLimit 32 / "first"
       => fun (project, name) limit => ...
     route! POST "/api/v2/jobsets/attempt-logs" [body : AttemptLogBinding, maxBytes := 4096]
       => fun binding => ...
     ```
  3. **Command-Indexed `ParityQuery : Type → Type` GADT:** Index each parity query by its exact typed response structure and top-level envelope tag (`"projects"`, `"projectInfo"`, `"diagnostics"`, `"comparison"`, etc.), guaranteeing at compile time that every `/api/v1` and `/api/v2` response satisfies `JobsetGateway.pm`'s single-tag invariant (`@tags == 1`).

| JSON / Config / HTTP Target Area | Current LOC | Target LOC | Honest Net Δ LOC |
|---|---:|---:|---:|
| `HydraFoundation/Config.lean` (add `deriving StrictFromJson, ToJson`, `@[json_enum]`, `DecimalUInt64`; delete `randomByteArrayJson` `[Nat]` codec) | 512 | 642 | **+130** |
| 12+ `[Nat]`-for-`ByteArray` codecs across `web`, `worker`, `admission`, `evaluation` → `HexBytes` / `HexDigest 32` | 410 | 95 | **−315** |
| `141` `SchemaObj` + `193` manual `ToJson`/`FromJson` & nullary enum tables across `packages/` | 2,755 | 1,290 | **−1,465** |
| `HydraWebLocal/Http.lean` + `Parity.lean` (`route!` macro + `PathSegment` + indexed `ParityQuery`) | 943 | 443 | **−500** |
| **Total Non-Overlapping JSON / Config / HTTP Collapse** | **4,620** | **2,470** | **−2,150 LOC** |

---

## 4. Unified 22-Service CLI & Runtime Extraction

### 4.1 Ground-Truth Sweep of All 22 `services/*Main.lean` Executables (`6,113` LOC) & Nix Wrappers

Reading all 22 `services/*Main.lean` entrypoints and all 18 `services/*/package.nix` recipes alongside [packaging/lean/service-wrapper.nix](../../../packaging/lean/service-wrapper.nix#L1-L55), [packaging/lean/default.nix](../../../packaging/lean/default.nix#L45-L76), and [subprojects/hydra/gateway.nix](../../../subprojects/hydra/gateway.nix#L1-L176) reveals three systemic sources of bloat:

1. **`0 / 22` Services Use Pinned `lean4-cli` (`Cli`):** Even though `Cli` (`lean4-cli`) is already pinned and prebuilt in the Nix dependency closure, 18 binaries write custom recursive `parseArgs : List String → ...` state machines (~980 LOC), manually formatting `--help` text and re-implementing flag parsers (`--once`, `--poll-ms`, `--verify-journal`, `--termination-proof` + `--never-admitted`, `HOST:PORT`).
2. **Split Nix Wrapper Convention (`runtimeEnv` vs Positional `extraArgs` + `dispatchWrappedAt 1/2/3/5`):**
   - `web-gateway`, `direct-gateway`, `lean-evaluator`, `worker`, `trigger-registry`, `scheduler`, `phase-collect`, and `build-ingress` receive Nix store tool paths cleanly via **`runtimeEnv`** (`HYDRA_WEB_*`, `HYDRA_EVALUATOR_*`, `HYDRA_WORKER_*`, `HYDRA_TRIGGER_REGISTRY_*`, `HYDRA_SCHEDULER_SQLITE`, `HYDRA_TELEMETRY_SYSTEMCTL`).
   - By contrast, **9 services** use `service-wrapper.nix`'s positional `extraArgs` (`exec program extraArgs "$@"`), forcing Lean `main` to strip 1 to 5 leading positional tool paths via `HydraFoundation.Cli.dispatchWrappedAt`:
     - `prefixCount = 1` (`[psql]`): `evaluation-reconciler-postgres`, `managed-admission-postgres`, `managed-warm-scaler-postgres`, `managed-warm-setup-postgres`.
     - `prefixCount = 2`: `postgres-promote` (`[psql, sqlite]`), `scheduler-highs` (`[highs, timeout]`).
     - `prefixCount = 3` (`[psql, nix, nix-store]`): `managed-warm-issuer-postgres`, `scheduler-postgres`.
     - `prefixCount = 5` (`[--scoped|--pod, psql, nix, nix-store, manager, detachedWorker]`): `managed-warm-worker-postgres`!
   - **Crucial Compatibility Catch:** [packaging/lean/default.nix](../../../packaging/lean/default.nix#L68-L75) exports **unwrapped** `mkLeanProgram` binaries into `leanRuntime.components` / `productionLibrary`, so `nixos-tests/scheduler-grpc.nix:80` and external `hydra-examples/tests/upstream-recovery/{redirect,partial}.py` (`[setup, psql, action, path]` at [redirect.py](https://github.com/ConnorBaker/hydra-examples/blob/7bac239ae487f60619dd53de544a6da5e33b6727/tests/upstream-recovery/redirect.py#L72)) pass leading positional tool paths directly to unwrapped binaries! (See §4.2 & §5 for how `ServiceEnv` unifies `runtimeEnv` + `--psql` flags while keeping `hydra-managed-warm-setup-postgres`'s unwrapped positional `psql` fallback intact for `diagnose.py`!)
3. **`3,378` LOC of Trapped Domain & Orchestration Logic Inside `services/*Main.lean`:**
   - Per `AGENTS.md` (*"Group libraries by responsibility under `packages/`, put concrete adapters under each responsibility's `implementations/`, and keep executable entry points in `services/`"*), `services/*Main.lean` should contain **only** CLI declaration, config/env loading, and `HydraService.run` lifecycle wiring (20–105 LOC each). Today, `HydraManagedWarmSetupPostgresMain.lean` (897 LOC), `HydraWebGatewayMain.lean` (812 LOC), `HydraWorkerMain.lean` (753 LOC), `HydraManagedWarmIssuerPostgresMain.lean` (480 LOC), `HydraEvaluationReconcilerPostgresMain.lean` (468 LOC), `HydraLeanEvaluatorMain.lean` (448 LOC), and `HydraSchedulerPostgresMain.lean` (363 LOC) trap 3,378 LOC of unverified domain orchestration outside `packages/`.

### 4.2 Concrete Lean 4.37.1 Design: `HydraFoundation.Service` + `lean4-cli` (`[Cli| ... ]`)

Extend [HydraFoundation/Cli.lean](../../../packages/foundation/core/HydraFoundation/Cli.lean) (+95 net LOC) with one unified service harness:

```lean
namespace Hydra.Service

structure ToolPaths where
  psql     : System.FilePath := "psql"     -- resolved from --psql <|> HYDRA_PSQL <|> HYDRA_WEB_PSQL
  sqlite   : System.FilePath := "sqlite3"  -- resolved from --sqlite <|> HYDRA_SQLITE <|> HYDRA_WEB_SQLITE
  nix      : System.FilePath := "nix"      -- resolved from --nix <|> HYDRA_NIX
  nixStore : System.FilePath := "nix-store"

inductive RunStyle where
  | oneShot
  | pollLoop (once : Bool) (intervalMs : Nat)
  | daemon   (awaitShutdown : IO Unit → IO Unit)

/-- Guarantees SQLite & Postgres FFI pool teardown (`closePool`), uniform exit codes
    (0 = ok, 1 = runtime error with exact stderr format, 2 = CLI usage error),
    strict JSON config loading, and SIGINT/SIGTERM drain handling. -/
def run (cmd : Cli.Cmd) (args : List String) : IO UInt32 := do
  try
    cmd.validate args
  finally
    Hydra.Sql.Postgres.closePool
    Hydra.Sql.SQLite.closePool
```

- **Shared `Cli.ParseableType` Instances Built Once:**
  - `EndpointAddr` (`HOST:PORT` validated via `Std.Net.IPv4Addr` / `DomainName` + `UInt16`, replacing 11 copies of `parseHostPort`).
  - `TerminationFlags` (`--termination-proof` + `--never-admitted` + `--evidence`, replacing 4 copies across `worker`, `scheduler`, `scheduler-postgres`, `managed-warm-scaler-postgres`).
  - `JsonConfig α [StrictFromJson α]` (reads file, runs `StrictFromJson`, reports field-path validation errors).
- **Nix Wrapper Unification (`service-wrapper.nix`):** Migrate all 18 `services/*/package.nix` wrappers to `runtimeEnv` (`HYDRA_PSQL`, `HYDRA_SQLITE`, `HYDRA_NIX`, `HYDRA_NIX_STORE`, `HYDRA_HIGHS`, `HYDRA_TIMEOUT`, `HYDRA_PROCESS_MANAGER`, `HYDRA_WARM_EXECUTOR`), while `HydraService.normalizeLegacyToolPrefix` optionally accepts a leading absolute executable path (`/nix/store/.../bin/psql`) when `HYDRA_PSQL` is unset so unwrapped invocations like `[setup, psql, action, config]` in external `diagnose.py` continue to work with zero friction.

### 4.3 Complete 22-Service `Current → Target` LOC Ledger (Zero Double-Counting)

*Accounting Rule:* Moving `3,378` LOC of trapped domain logic from `services/*Main.lean` into `packages/` counts as **0 net LOC delta** on its own. Column 5 (`Target Extracted Lib LOC`) records the size of that moved logic **before** any SQL/Proto/JSON collapses from Pillars 1–3 (counting only internal config/helper deduplication against `HydraFoundation`), so zero lines are double-counted across pillars.

| # | Service (`services/<dir>/*Main.lean`) | Current Main LOC | Trapped Domain Logic Moved to `packages/` | Target Main LOC (`Cli` + `Service.run`) | Target Extracted Lib LOC (pre-Pillars 1–3) | Target Extraction Module & CLI Collapse Summary | Honest Net Δ LOC |
|---:|---|---:|---:|---:|---:|---|---:|
| 1 | [HydraBuildIngressMain.lean](../../../services/build-ingress/HydraBuildIngressMain.lean) | 28 | 0 | 20 | 0 | `[Cli\|]` + `EndpointAddr` + `JsonConfig` | **−8** |
| 2 | [HydraDirectGatewayMain.lean](../../../services/direct-gateway/HydraDirectGatewayMain.lean) | 104 | 0 | 38 | 0 | Retire manual arg/port/env checks → `[Cli\|]` + `ServiceEnv` | **−66** |
| 3 | [HydraEvaluationReconcilerPostgresMain.lean](../../../services/evaluation-reconciler-postgres/HydraEvaluationReconcilerPostgresMain.lean) | 468 | 340 | 48 | 315 | Extract loop/shard-budget orchestration → `HydraQueuePostgres.EvaluationReconciler`; retire `parseArgs` + `closePool` | **−105** |
| 4 | [HydraLeanEvaluatorMain.lean](../../../services/lean-evaluator/HydraLeanEvaluatorMain.lean) | 448 | 260 | 62 | 240 | Extract profile/authority listener bootstrap → `HydraEvaluationRpc.Server`; retire 110-LOC flag parser | **−146** |
| 5 | [HydraManagedAdmissionPostgresMain.lean](../../../services/managed-admission-postgres/HydraManagedAdmissionPostgresMain.lean) | 71 | 0 | 32 | 0 | `[Cli\|]` + `RunStyle.pollLoop` + automatic `closePool` | **−39** |
| 6 | [HydraManagedBuildMain.lean](../../../services/managed-build/HydraManagedBuildMain.lean) | 57 | 0 | 26 | 0 | `[Cli\|]` positional subcommand + `Service.run` | **−31** |
| 7 | [HydraManagedWarmExecutorMain.lean](../../../services/managed-warm-executor/HydraManagedWarmExecutorMain.lean) | 45 | 0 | 24 | 0 | `[Cli\|]` + `JsonConfig` | **−21** |
| 8 | [HydraManagedWarmIssuerPostgresMain.lean](../../../services/managed-warm-issuer-postgres/HydraManagedWarmIssuerPostgresMain.lean) | 480 | 360 | 48 | 330 | Extract delivery order issuance → `HydraDeliveryPostgres.IssuerService`; retire `dispatchWrappedAt 3` + `closePool` | **−102** |
| 9 | [HydraManagedWarmScalerPostgresMain.lean](../../../services/managed-warm-scaler-postgres/HydraManagedWarmScalerPostgresMain.lean) | 88 | 0 | 38 | 0 | `[Cli\|]` + `TerminationFlags` + `closePool` | **−50** |
| 10 | [HydraManagedWarmSetupPostgresMain.lean](../../../services/managed-warm-setup-postgres/HydraManagedWarmSetupPostgresMain.lean) | 897 | 745 | 72 | 685 | Extract 3-DB precommit/attach/expand/recover engine → `HydraElasticityPostgres.Installation` (preserving `diagnose.py` CLI & stderr!) | **−140** |
| 11 | [HydraManagedWarmWorkerPostgresMain.lean](../../../services/managed-warm-worker-postgres/HydraManagedWarmWorkerPostgresMain.lean) | 322 | 215 | 45 | 195 | Extract `--scoped`/`--pod` worker bootstrap → `HydraWorkerServer.ManagedWarmPostgres`; retire `dispatchWrappedAt 5` | **−82** |
| 12 | [HydraPhaseCollectMain.lean](../../../services/phase-collect/HydraPhaseCollectMain.lean) | 152 | 85 | 32 | 78 | Extract telemetry collector → `HydraPlanningFiles.PhaseCollect`; `[Cli\|]` | **−42** |
| 13 | [HydraPhaseForecastMain.lean](../../../services/phase-forecast/HydraPhaseForecastMain.lean) | 30 | 0 | 20 | 0 | `[Cli\|]` one-shot forecast command | **−10** |
| 14 | [HydraPostgresPromoteMain.lean](../../../services/postgres-promote/HydraPostgresPromoteMain.lean) | 256 | 175 | 42 | 160 | Extract route promotion workflow → `HydraCompletionPostgres.PromoteCli`; retire `dispatchWrappedAt 2` | **−54** |
| 15 | [HydraPublicationArchiveMain.lean](../../../services/publication-archive/HydraPublicationArchiveMain.lean) | 47 | 0 | 24 | 0 | `[Cli\|]` + `EndpointAddr` | **−23** |
| 16 | [HydraRunMain.lean](../../../services/run/HydraRunMain.lean) | 269 | 188 | 38 | 175 | Extract local evaluation+build runner → `HydraDirect.RunCli`; `[Cli\|]` | **−56** |
| 17 | [HydraSchedulerMain.lean](../../../services/scheduler/HydraSchedulerMain.lean) | 221 | 85 | 58 | 75 | Extract SQLite subcommand handlers → `HydraQueueSQLite.SchedulerCli`; `[Cli\|]` subcommand tree | **−88** |
| 18 | [HydraSchedulerHighsMain.lean](../../../services/scheduler-highs/HydraSchedulerHighsMain.lean) | 67 | 0 | 30 | 0 | `[Cli\|]` + `HYDRA_HIGHS`/`HYDRA_TIMEOUT` env + `EndpointAddr` | **−37** |
| 19 | [HydraSchedulerPostgresMain.lean](../../../services/scheduler-postgres/HydraSchedulerPostgresMain.lean) | 363 | 225 | 68 | 205 | Extract PG scheduler/host-group subcommands → `HydraQueuePostgres.SchedulerCli`; `[Cli\|]` subcommands | **−90** |
| 20 | [HydraTriggerRegistryMain.lean](../../../services/trigger-registry/HydraTriggerRegistryMain.lean) | 135 | 55 | 38 | 50 | Extract registry listener bootstrap → `HydraRegistryRpc.Server`; `[Cli\|]` | **−47** |
| 21 | [HydraWebGatewayMain.lean](../../../services/web-gateway/HydraWebGatewayMain.lean) | 812 | 385 | 92 | 355 | Extract multi-backend assembly & `--reconcile`/`--provision-*`/`--audit-*` → `HydraWeb.Bootstrap` (preserving `gateway.nix` CLI!) | **−365** |
| 22 | [HydraWorkerMain.lean](../../../services/worker/HydraWorkerMain.lean) | 753 | 260 | 105 | 235 | Extract `--serve-named-authority`/`--issue-direct`/retirement modes → `HydraWorkerServer.Bootstrap`; retire 210-LOC `parseArgs` | **−413** |
| — | **Shared `HydraFoundation.Service` addition** ([HydraFoundation/Cli.lean](../../../packages/foundation/core/HydraFoundation/Cli.lean)) | 0 | 0 | +95 | 0 | `HydraService.run`, `ToolPaths`, `EndpointAddr`, `TerminationFlags`, `JsonConfig`, `closePool` | **+95** |
| | **TOTAL (All 22 Executables)** | **6,113** | **3,378** | **1,095** *(1,000 in `services/` + 95 shared)* | **3,098** | **100% of `services/*Main.lean` reduced to ≤ 105 LOC on `lean4-cli`** | **−1,920 LOC** |

---

## 5. Master Wire, CLI & Database Compatibility Boundary Matrix

Because breaking changes **are** allowed internally across Lean libraries and services, while external non-Lean test harnesses, cross-version upgrade fixtures, and the Perl Catalyst web frontend assert exact wire/DB contracts, every boundary must be classified explicitly before execution.

### 5.1 HARD INVARIANTS (MUST Stay Wire-, Schema-, or Anchor-Compatible — or Update External Consumer in Lockstep)

| Boundary Surface | Exact External Consumer & File Citations | Exact Contract That MUST Be Preserved |
|---|---|---|
| **1. Two `Init`-Only Client Probe Modules** | Standalone zero-dependency probe builds verified by `packaging/LeanImports.lean`: [HydraDeliveryApi/NamedDelivery/Core.lean](../../../packages/control/delivery/api/HydraDeliveryApi/NamedDelivery/Core.lean) and [HydraDirectoryApi/ExecutorDirectory/Observation.lean](../../../packages/control/directory/api/HydraDirectoryApi/ExecutorDirectory/Observation.lean) | **MUST import `Init` ONLY.** Do not import `Mathlib`, `Batteries`, `Std.Data.TreeMap`, `Cli`, or `HydraFoundation` in these two leaf modules. Every other runtime library and service in `packages/` and `services/` already links the full pinned closure. |
| **2. 7 `protoc`-Compiled `.proto` Wire Schemas** | 12 Nix derivations running `python3 -m grpc_tools.protoc`: `scheduler.proto` (`nixos-tests/{scheduler-grpc,planner-gate}.nix`), `registry.proto` (6 HA/K8s/Envoy NixOS tests), `jobset_control.proto` & `report_pages.proto` (`evaluator-start.nix`, `evaluation-shards.nix`), `build_ingress.proto` (`examples/headless/default.nix`, `scheduled-headless.nix`), `control.proto` (`postgres-native-worker-gateway.nix`), `lean-completion.proto` (`lean-grpc.nix`) | Standard `proto3` wire format, package/service/RPC paths, field numbers, and submessage wrappers (`ResourceVector`, `RequestBatch`, `ReportBatch`). `deriving ProtoMessage` **MUST** decode `protoc`-omitted zero scalars (e.g., `Key(request=R, generation=0)` sent by Python `BuildIngressStub` in [BuildIngress.py](../../../lean-tests/gateways/BuildIngress.py#L164) without tag `16`). |
| **3. Perl Catalyst Web UI HTTP & JSON Contract (`/api/v1/*`, `/api/v2/*`)** | [subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm](../../../subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm#L1-L1402) and [subprojects/hydra/gateway.nix](../../../subprojects/hydra/gateway.nix#L29-L170) | 1. All `/api/v1/*` and `/api/v2/*` URL paths, HTTP status codes (`200`, `202`, `400`, `404`, `409`, `501`, `503`), and error `code` strings (`unknown_jobset`, `expired_history`, `expired_catalog`, `trigger_conflict`, `unsupported_parity`, etc.).<br>2. Single-key top-level JSON envelope from the 34-tag whitelist (`_json_object` at [L81-L89](../../../subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm#L81-L89)).<br>3. Exact field presence (`_record` exact key count: explicit `null` for `Timing.*`, `HistoryPage.{through,next}`, `CatalogRun.attempt`, `Work.{status,assigned,request}`; `@[json_omit_none]` for `Work.{grant,proposal}`, `RunDetail.parent`).<br>4. JSON number (`_nat`) vs canonical decimal string (`_uint64_string`) distinction per field (§3.1).<br>5. `hydra-web-gateway` CLI flags invoked by `gateway.nix`: `CONFIG PORT`, `--reconcile CONFIG`, `--audit-shard-inventory CONFIG PROJECT JOBSET TRIGGER`, `--provision-notifications DB`, `--provision-postgres-notifications SVC_FILE SVC`, `--provision-postgres-notification-source CONFIG`, plus `HYDRA_WEB_{IETS,NIX,NIX_STORE,SQLITE,PSQL}` env vars. |
| **4. `hydra-examples/tests/upstream-recovery/` Cross-Version PG18 Tables, Triggers, CLI & Splice Anchors** | [diagnose.py](https://github.com/ConnorBaker/hydra-examples/blob/7bac239ae487f60619dd53de544a6da5e33b6727/tests/upstream-recovery/diagnose.py#L1-L237), [redirect.py](https://github.com/ConnorBaker/hydra-examples/blob/7bac239ae487f60619dd53de544a6da5e33b6727/tests/upstream-recovery/redirect.py#L1-L135), [partial.py](https://github.com/ConnorBaker/hydra-examples/blob/7bac239ae487f60619dd53de544a6da5e33b6727/tests/upstream-recovery/partial.py#L1-L374), [cutover.py](https://github.com/ConnorBaker/hydra-examples/blob/7bac239ae487f60619dd53de544a6da5e33b6727/tests/upstream-recovery/cutover.py#L1-L74), [cutover.lean.inc](https://github.com/ConnorBaker/hydra-examples/blob/7bac239ae487f60619dd53de544a6da5e33b6727/tests/upstream-recovery/cutover.lean.inc#L1-L61), [replay.lean.inc](https://github.com/ConnorBaker/hydra-examples/blob/7bac239ae487f60619dd53de544a6da5e33b6727/tests/upstream-recovery/replay.lean.inc#L1-L111) | 1. **PG18 Table & Trigger Names Queried Directly by Python/SQL:** `hydra_installation_intent.precommitted(kind, planned_pins)`, `hydra_resource_reserved.{report_policy, report_policy_history, installation_receipts, warm_fleet, group_migrations, prejoin_recoveries, prejoin_incidents, slot_grants, recoverable_grants, launches}`, and trigger `retain_policy_history` on `report_policy_history` ([partial.py](https://github.com/ConnorBaker/hydra-examples/blob/7bac239ae487f60619dd53de544a6da5e33b6727/tests/upstream-recovery/partial.py#L14-L17) & [L92-L93](https://github.com/ConnorBaker/hydra-examples/blob/7bac239ae487f60619dd53de544a6da5e33b6727/tests/upstream-recovery/partial.py#L92-L93)).<br>2. **PG18 Cross-Process Fencing SQLSTATEs & Barrier Hash:** `P0401`–`P0409` (`guard_activation_barrier` token formula `sha256(NEW.instance || ':' || (opening_seq + 1)::text)`, `require_election`, `guard_intake`, `guard_term`), `[known_refusal]` tag.<br>3. **`hydra-managed-warm-setup-postgres` Unwrapped CLI & Exact `stderr` Refusals:** Unwrapped invocation `[setup, psql, ...options, config]` (`--attach-group`, `--expand-group`, `--inspect-installation`, `--inspect-attach-installation`, `--continue-setup`, `--continue-attach-group`, `--recover-receipt`, `--recover-attach-receipt`, `--verify-journal`) and exact `'uncaught exception: ' + reason` stderr messages ([redirect.py](https://github.com/ConnorBaker/hydra-examples/blob/7bac239ae487f60619dd53de544a6da5e33b6727/tests/upstream-recovery/redirect.py#L81-L103), [partial.py](https://github.com/ConnorBaker/hydra-examples/blob/7bac239ae487f60619dd53de544a6da5e33b6727/tests/upstream-recovery/partial.py#L51-L59)).<br>4. **`diagnose.py` / `cutover.py` Lean Fixture Splice Anchors:** If running `diagnose.py` against `HEAD`, preserve fixture markers in `lean-tests/elasticity/warm-pool-postgres-host-group.lean` (`let wireHistory :=`, `let actor19 ←`, `let actor22 ←`, `finally\n    Hydra.Sql.Postgres.closePool`, `recoverPrejoinHost`, `registerGroupMember`, `inspectGroup`). |
| **5. Rust `subprojects/proto/v1/*` Protos** | `subprojects/proto/v1/{nix-support,store,streaming}.proto` (legacy C++/Rust builder subproject) | Completely disjoint from Lean `packages/`; leave untouched. |

### 5.2 CLEANLY BREAKABLE / REFACTORABLE INTERNAL CONTRACTS (Zero External Non-Repo Coupling)

| Internal Surface | Why It Can Break Cleanly Inside `/home/connorbaker/Packages/hydra` | Migration Action |
|---|---|---|
| **1. 8 Lean-Only Internal gRPC Protocols** (`scheduler_upload.proto`, `authority.proto`, `managed.proto`, `admission.proto`, `activities.proto`, `footprint.proto`, `joint.proto`, `delivery.proto`, `baseline.proto`) | Zero external callers, zero `grpc_tools.protoc` consumers; both client and server live in the same Nix-pinned Lean monorepo build. | Delete `scheduler_upload.proto` + 12 `Upload*` files in favor of `PlanStream` HTTP/2 streaming; replace dummy 1-field `repeated` wrapper messages (`Rows`, `Offers`, `GroupMembers`) with direct `repeated` fields via `deriving ProtoMessage`; unify all 11 challenge-echo adapters onto `ChallengeEchoRpc`. |
| **2. All Internal PL/pgSQL Stored Functions, `DO $tag$` Blocks, `set_config('hydra.*')` GUC Replies & Colon/Pipe-Delimited SQL Output Formats** | Never called by external clients; only invoked by the matching Lean SQL adapter in the same binary (`resolve_request`, `reserve_slot_grant`, `begin_attempt`, `append_reports_batch`, `register_run`, `register_intent`, `$activate$`, `$prejoin_atomic$`, `GroupEvaluationBudget` PL/pgSQL). *(Watch-item: update `alter-winner` stdout regex in [lean-tests/gateways/BuildIngress.py](../../../lean-tests/gateways/BuildIngress.py#L178) when moving `ResourceReservedSQLite` off colon-delimited `sqlite3` subprocess stdout!)* | Delete procedural PL/pgSQL & SQLite `TEMP TABLE _check` duplicates; execute pure verified Lean state machines over `MonadSqlTx` (`PreparedCache` binary FFI params + `FOR UPDATE` / `BEGIN IMMEDIATE`). |
| **3. Ephemeral SQLite Schemas & Internal Decimal-`TEXT` Integer Columns** | SQLite databases in tests and local runs are disposable per-deployment ledgers; storing `UInt64`/`ordinal` as `TEXT` (requiring dual-CTE `(length(ordinal), ordinal)` queries in `EvaluationSQLite/Journal.lean` and `::text COLLATE "C"` in `CompletionPostgres/ResourceReserved.lean`) has no external reader. *(Note: keep `hydra_realization_range` / `hydra_realization_intents` / `hydra_queue_ledger_pin` table names asserted in [BuildIngress.py](../../../lean-tests/gateways/BuildIngress.py#L51-L53) & [L89-L110](../../../lean-tests/gateways/BuildIngress.py#L89-L110), or update `BuildIngress.py` in the same commit.)* | Migrate internal SQLite `ordinal` / `UInt64` keys to 64-bit `INTEGER` (with order-preserving signed bias for full `UInt64` range), eliminating string-width sorting hacks across both SQLite and PostgreSQL. |
| **4. Internal `[Nat]` JSON Byte-Array Encodings (`12+` modules)** | Verified absent from `JobsetGateway.pm` and all external Python HTTP/gRPC schemas; used exclusively in internal Lean-to-Lean JSON bindings (`ProducerBinding`, `ExecutionBoundary`, `RemoteEvaluationWork/Descriptor`, detached Iets descriptors). | Replace 100% with `Hydra.Hex.HexBytes` / `HexDigest 32` (`Config.lean:12-24`). |
| **5. Nix `service-wrapper.nix` Positional `extraArgs` (`dispatchWrappedAt 1/2/3/5`) on the Other 21 Services** | Wrapped derivations (`services/*/package.nix`) encapsulate their own flags/env; in-repo `nixos-tests/*.nix` and `examples/headless/run.py` live in the same repository (`scheduler-grpc.nix:80`, `run.py:113-131`, `BuildIngress.py:238`). | Switch all 18 `package.nix` wrappers from positional `extraArgs` to `runtimeEnv` (`HYDRA_PSQL`, `HYDRA_SQLITE`, `HYDRA_NIX`, `HYDRA_HIGHS`, etc.) + `lean4-cli` `--psql`/`--sqlite` flags, keeping `normalizeLegacyToolPrefix` on unwrapped `hydra-managed-warm-setup-postgres` (and `hydra-scheduler-highs` if desired) for zero-breakage compatibility with `diagnose.py`. |
