# Full-Codebase Carbon Denotational Derivation Audit

**Baseline:** commit [`b567dd8ef`](../../) (post-Campaign 17, **`-3,325` net LOC** pushed on `vibe-coding/denotational-design`)  
**Scope audited:** **`1,110 / 1,110` `.lean` files (`233,895` LOC)** read line 1 to EOF — `722` non-law files (`120,895` LOC), `329` law/proof files (`95,635` LOC), and `59` Blueprint/manual files (`17,365` LOC) — with **zero** files skipped and **zero** repo edits.

> [!IMPORTANT]
> **Headline Result (De-Duplicated, Relocation-Balanced, Conal-Critiqued)**
> - **Whole repo (`1,110` files):** `233,895` → **`132,761` LOC** (**`-101,134` LOC / `-43.2%`**)
> - **`packages/` + `services/` (`1,051` files):** `216,530` → **`124,911` LOC** (**`-91,619` LOC / `-42.3%`**)
> - **`docs/manual/` Blueprint (`59` files):** `17,365` → **`7,850` LOC** (**`-9,515` LOC / `-54.8%`**; `416 → 165` claims, **`-60.3%`**)
> - **New shared infrastructure explicitly charged:** `+1,660` LOC (`+1,320` impl/api, `+200` laws/proof, `+140` docs/manual)
> - **Misplaced runtime relocations explicitly balanced to zero:** `±4,031` LOC (`+1,085` moved out of `*Laws` + `+2,946` moved out of `services/*Main.lean` into `packages/`)
> - **Stage 2B extra non-overlapping horizontal discovery:** up to `-2,480` additional cross-slice non-law LOC beyond Stage 1 (catalogued separately in [stage2_cross_slice_domain_isomorphisms.md](./carbon-deep-audit/stage2_cross_slice_domain_isomorphisms.md)).

---

## 1. Why Earlier Campaigns Only Saw Modest Cuts

Four root causes explain why Campaigns 1–17 shrank slowly (or even grew during feature waves) despite repeated generalization passes:

1. **False "zero runtime Mathlib/Cslib/Cli" dogma:** Earlier campaigns treated `Mathlib`, `Cslib`, `Cli` (`lean4-cli`), `Qq`, and `Aesop` as forbidden in runtime code. In fact, `packaging/lean/prebuilt.nix` already pins and prebuilds them (`hydra-lib-placement` and `hydra-direct-gateway` already link Mathlib/Batteries in production). Only **two** `clients.pure` probe modules (`HydraDeliveryApi.NamedDelivery.Core` and `HydraDirectoryApi.ExecutorDirectory.Observation`) must remain `Init`-only. Three small mechanical gates keep `Cli`/`Qq`/`Aesop` blocked today:
   - [LeanImports.lean](../../packaging/LeanImports.lean#L22-L31) (`externalPackage` rejects `Aesop`, `Cli`, `Qq`)
   - [prebuilt.nix](../../packaging/lean/prebuilt.nix#L68-L78) (add `Aesop`, `Cli`, `Qq` to `mathlib` bundle)
   - [check-isolation.py](../../scripts/check-isolation.py#L48) (`shared_mathlib` asserts `len(readers) == 1`; relax to `>= 1` and expand `family` at L868)
   - *Layering note:* `leafAllows` ([LeanImports.lean](../../packaging/LeanImports.lean#L160-L171)) forbids runtime layers from importing `foundation/semantics`, so merge `foundation/core-algebras` into **`foundation/core`**, not `foundation/semantics`.
2. **Blueprint manual infrastructure mechanically forces cloning:**
   - [FormulaTeX.lean](../../docs/manual/HydraDocs/Publishing/FormulaTeX.lean#L59-L159) hardcodes a 37-constant allowlist and **throws errors on `Subtype`, `Fin`, dependent parameters, and Mathlib bundled morphisms**.
   - [SessionData.lean](../../docs/manual/HydraDocs/Diagrams/SessionData.lean#L31-L58) (`{session_fsm}`) + [Exchanges.lean](../../docs/manual/HydraDocs/Publishing/Exchanges.lean#L55-L83) (`Exchanges.check`) mechanically force **12 cloned unary session packages** (`~1,850` LOC bloat).
   - [LibraryReuse.lean](../../docs/manual/HydraDocs/Verification/LibraryReuse.lean#L234-L242) explicitly wrote down the false runtime Mathlib/`TreeMap` ban.
   - [FlowData.lean](../../docs/manual/HydraDocs/Diagrams/FlowData.lean#L45-L60) and [Scheduled.lean](../../docs/manual/HydraDocs/Diagrams/Scheduled.lean#L2-L87) import 12 concrete SQLite/gRPC modules, pin 25 adapter symbols, and **silently discard them (`_`)**.
3. **Domain logic duplicated in SQL & trapped in `services/` and `*Laws`:**
   - `HydraSqlPostgresFfi` and `HydraSqlSQLiteFfi` **already implement binary `Param` bindings and 64-slot LRU prepared statements in C FFI**, yet domain code funnels through `abbrev Transaction := String → Bool → IO String` ([Batch.lean](../../packages/substrates/sql/api/HydraSqlApi/Batch.lean#L10)), pushing verified pure Lean logic into PL/pgSQL and SQLite `TEMP TABLE` scripts.
   - **0 / 22 `services/`** import pinned `Cli`; **`3,378` LOC (55%)** of `services/` is domain/SQL logic trapped as `private` code inside 5 `*Main.lean` files.
   - **`1,085` LOC** of executable runtime code sits misplaced inside `*Laws` packages (e.g., [ManagedRetention.lean](../../packages/storage/completion/implementations/sqlite-laws/HydraCompletionSQLiteLaws/Runtime/ManagedRetention.lean#L18-L256) is a 255-LOC SQLite DDL/DML engine with zero SQL theorems).
4. **Over-exposed / dead proof surface & single-window blind spots:**
   - [laws_exposure_index.txt](./carbon-deep-audit/laws_exposure_index.txt) found **`4,538` `public` declarations** across the `329` law files: **`1,617` not referenced anywhere in `docs/manual/` (`NO_BP`)**, **`1,311` with zero cross-package references (`NO_EXT_PKG`)**, and **`865` BOTH**.
   - Earlier grep-based sweeps missed cross-slice domain-aliased reimplementations (e.g., `14` cursor/watermark implementations, `14` write-once singleton policy tables, `8` ticketed handoffs, `11` challenge-echo gRPC services, and a **6-package SQLite `TEXT`-sorting contagion** leaking ASCII `"10" < "2"` into PostgreSQL `generation::text COLLATE "C"` and gRPC wire order).

---

## 2. De-Duplicated Whole-Repo Master LOC Ledger

From [stage2_proof_blueprint_and_critique.md](./carbon-deep-audit/stage2_proof_blueprint_and_critique.md):

| Layer | Baseline (`b567dd8ef`) | New Infra (`+`) | Relocations (`±`, net `0`) | Gross Deletions (`-`) | Target Derived LOC | Net Δ LOC | Net % |
|---|---:|---:|---:|---:|---:|---:|---:|
| `packages/` (`impl` + `api` + `core` + `sessions`) | 114,782 | +1,320 | +4,031 | -39,019 | **81,114** | **-33,668** | **-29.3%** |
| `services/` (all 22 executables) | 6,113 | 0 | -2,946 | -1,867 | **1,300** | **-4,813** | **-78.7%** |
| `packages/` (`*Laws` + `foundation/proof`) | 95,635 | +200 | -1,085 | -52,253 | **42,497** | **-53,138** | **-55.6%** |
| **Subtotal (`packages/` + `services/`)** | **216,530** | **+1,520** | **0** | **-93,139** | **124,911** | **-91,619** | **-42.3%** |
| `docs/manual/` (Blueprint) | 17,365 | +140 | 0 | -9,655 | **7,850** | **-9,515** | **-54.8%** |
| **WHOLE REPO (`1,110` files)** | **233,895** | **+1,660** | **0** | **-102,794** | **132,761** | **-101,134** | **-43.2%** |

### Whole-Repo Cross-Slice Census ([cross_slice_census_summary.md](./carbon-deep-audit/cross_slice_census_summary.md))
`1,024` `vcgen` calls · `842` `unless`/`if ... throw` defensive guards (`608` + `234`) · `426` `Proto.Wire`/`ProtoSchema`/`MessageIso` sites · `196` `SQL_DDL` definitions (`25`/`26` `pg_advisory_xact_lock*`) · `193` manual `ToJson`/`FromJson` instances · `141` `SchemaObj` parsers · `128` `.contains "..."` error-string checks · `113` `Std.Mutex` · `80` `IO.mkRef` · `18` recursive `parseArgs` loops · `22` cross-subsystem structure clusters · `7` inductive clusters · `38` signature clusters · `86` exact 6-line clones.

---

## 3. Highest-Leverage Structural Findings & Real Bugs Caught

1. **6-package SQLite `TEXT`-sorting contagion (`Stage 2B`):** Storing `UInt64` keys as decimal `TEXT` leaked ASCII `"10" < "2"` into PostgreSQL (`generation::text COLLATE "C"` in [ResourceReserved.lean](../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/ResourceReserved.lean#L354-L406)) and the gRPC wire spec ([Codec.lean](../../packages/compute/worker/implementations/grpc/HydraWorkerRpc/NamedAuthority/Managed/Codec.lean#L254-L268)). One `UInt64 ≃ Int64` order-preserving bias (`xor 0x8000000000000000`) restores numeric `lexOrd` across SQLite, PostgreSQL, and gRPC.
2. **English error-string matching failover hazard (`Stage 2B`):** `128` `.contains "..."` checks including `!lower.contains "postgresql"` in [Poll.lean](../../packages/control/queue/implementations/postgres/HydraQueuePostgres/NamedEvaluationMaterialization/Successor/Poll.lean#L123-L133) and `"[known_refusal]"` prefixes. Replace with FFI `SQLSTATE` / `sqlite3_extended_errcode` + typed `HydraError`.
3. **JSON-punctuation systemd unit names & 12+ `Array Nat`-for-`ByteArray` hacks (`Stage 1 S3` / `Stage 2C`):** `ExecutionBoundary → SystemdUnit` strips `"["`, `"]"`, `","` from JSON-encoded byte arrays to build unit names. Replace everywhere with `Hydra.Hex.HexBytes` / `HexDigest 32`.
4. **PL/pgSQL & SQLite `TEMP TABLE` logic duplicating pure verified Lean (`Stage 1 S1–S2` / `Stage 2C`):**
   - **Move to pure verified Lean under `SELECT ... FOR UPDATE` / `BEGIN IMMEDIATE`:** `GroupEvaluationBudget` (`~480` LOC JSONB/GUC PL/pgSQL), `$activate$` & `$prejoin_atomic$`, `HydraCompletion` stored procs + SQLite `TEMP TABLE _check`, `SqlEvaluationJournal` (5 PG procs + SQLite dual-CTE `ordinal TEXT`), `Registry`, `Notifications`, `GrantProposalJournal`, `Queue`, and `Web` policy/catalog adapters.
   - **MUST STAY IN SQL (cross-process / role-fencing invariants):** `hydra_authority_gate.admit` (`SECURITY DEFINER`) + `WriterPin`/`primaryWriteGuard`, `guard_activation_barrier` + `track_warm_worker_activation_barrier` (`P0401`, keeping `sha256(NEW.instance || ':' || (opening_seq + 1)::text)`), `require_election`, `guard_intake`/`guard_term`/`keep_held_actor` (`P0404`/`P0407`), `require_launch_settlement` + deferred FKs, declarative immutability triggers, and the **4** pre-row key-contention advisory locks (the other **22** schema locks collapse into one `SqlMigration.runWithSchemaLock`).
5. **Private `Std.Http` cracking & dead/misplaced `*Laws` (`Stage 1 S6–S8` / `Stage 2D`):**
   - [StdHttpBridge.lean](../../packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Http/StdHttpBridge.lean#L1-L128) uses `import all Std.Http.Server.Connection` to expose 30 private internals solely to copy-paste `Std.Http`'s loop twice and prove equality by `rfl`.
   - `10` zero-theorem law files + `3` theorem-free sub-modules (`833` LOC), `6` `100% NO_BP+ext=0` files + `7` dead blocks (`1,986` LOC, incl. `274`-LOC `FootprintRoundtrip.lean`), `5` hollow 1-lemma `-laws` Lake packages (`205` LOC, kept alive by `checkNonEmptyLaws`), and `58+` empty `vcgen`/`section` shells.
   - `16` public predicates in `HydraWorkerLaws/ExecutionAuthority` leaking `((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock s).state`.
   - `15+` `∧`-tuple / 1-line alias files (`~2,650` LOC) in `HydraSystemLaws` and `HydraWebGatewayLaws`.
6. **External wire/DB contracts explicitly preserved (`Stage 2C §5`):**
   - `2` `Init`-only probe modules (`HydraDeliveryApi.NamedDelivery.Core`, `HydraDirectoryApi.ExecutorDirectory.Observation`).
   - `7` `grpc_tools.protoc`-compiled `.proto` files across `12` Nix test derivations (incl. Python's implicit-zero omission of `Key(generation=0)` in `BuildIngress.py:164`).
   - Perl Catalyst `JobsetGateway.pm` exact `_record` key-count / `null`-vs-omitted / 34-tag envelope rules.
   - `diagnose.py` / `redirect.py` / `partial.py` / `cutover.py` PG18 anchors & unwrapped positional `psql` fallback on `hydra-managed-warm-setup-postgres`.

---

## 4. Mechanized Lean 4.37.1 Verification & Corrections (`Stage 2A`)

Every major upstream API proposed in Stage 1 was checked via read-only `lake exe loogle` and `lake env lean -DwarningAsError=true --stdin` ([stage2_mathlib_and_lean_validation.md](./carbon-deep-audit/stage2_mathlib_and_lean_validation.md)):

| Stage 1 Proposal | Mechanized 4.37.1 Result | Exact Verified Replacement |
|---|---|---|
| `Std.TreeMap` / `Std.TreeSet` for extensionality | **NOT extensional** (`tm1 ≠ tm2` proved; no `DecidableEq`) | **`Std.ExtTreeMap` / `Std.ExtTreeSet`** (`Std`-only, `DecidableEq`, `LawfulBEq`, `ext_getElem?`, `ext_mem`) |
| `Finsupp.instAdd` in runtime `GroupEvaluationBudget` | **`noncomputable`** in Mathlib v4.37.1 | Computable `Std.ExtTreeMap String Nat` (`mergeWith`) at runtime → homomorphic `Finsupp` in `*Laws` |
| `Std.Lex` / `Mathlib.Data.Prod.Lex` | Missing / **deprecated** | `lexOrd`, `compareOn` (`Init.Data.Ord`) + `Mathlib.Order.Prod.Lex.Basic` |
| `Std.WP` replacing all of `Hydra.WP` | Missing `EST`/`ST`/`EIO`/`BaseIO` instances & `Spec.forIn_array` | Unified ~180–250 LOC `EST`/`ST` bridge (still deletes ~2,000+ duplicated `EIO`/`BaseIO` LOC) |
| `Mathlib.Data.PEquiv` / `Function.update_same` / `Equiv.list` | Deprecated / renamed | `Mathlib.Basic.PEquiv`, `Function.update_self`, `Equiv.listEquivOfEquiv` |
| `Quiver.Path.toList` | Returns vertices, drops edge payloads | 3-line `Path.edgesMap` / `Prefunctor.mapPath` into `Quiver.SingleObj` |
| `String.containsSubstr` / `String.toNat?_toString` | Removed / missing | `Init`'s `String.contains` (accepts `String`) / typed token structs or `Nat.digits_inj_iff` |
| `Cli` (`34f029c3`) repeated `--flag` | Rejects duplicate flags | `` `[Cli| ... ] `` + `ParseableType` instances + `--flag a,b` `Array` or positional args |

**4 kernel-verified prototypes (`exit 0`, `-DwarningAsError=true`)** are embedded in [stage2_mathlib_and_lean_validation.md](./carbon-deep-audit/stage2_mathlib_and_lean_validation.md): `deriving StrictFromJson`, `deriving HasTupleIso` (auto-proved `left_inv`/`right_inv`), extensional `Std.ExtTreeMap` `DirectorySnapshot`, `Cli` `` `[Cli| ... ] `` service command, and `runPureStep` over `HydraFoundationProof.WP`.

### Conal Elliott Critique — Rejected / Adjusted Proposals (`Stage 2D`)
- **Rejected (negative ROI / `HEq` traps / caller-burden shift):** `@[derive_ops_map]` macro (`+110` MetaM for `95` LOC) → capability classes; `route!` macro → `PathPrism` value table; `Transfer (grouped : Bool)` & `ScheduledSource : Bool → Type` (`HEq`/`cast` trap) → uniform `PlacementGroup` (`0 < ps.size`) + boundary `WireFormat`; public `Snapshot (d : Nat)` `Vector Nat d` → `Resource := { held, headroom }` + `Std.ExtTreeMap`; `Nix.Client`-indexed `Bundle` → pure `StoreScope`.
- **Calibrated for Rule 15:** `deriving ProtoMessage` targets `ProtoSchema` + `MessageIso` (`by rfl`) + `Decidable (ValidFieldNums s)` (never `Qq` byte-parser proof synthesis); multi-tenant Postgres stores keep per-key `SELECT ... FOR UPDATE` and SQL `BIGINT` keyset scans rather than loading full tables into Lean.

---

## 5. Dependency-Ordered Campaign Wave Plan

| Wave | Scope | Net Δ LOC |
|---|---|---:|
| **Wave 0** | Unlock `Aesop`/`Cli`/`Qq` in `LeanImports.lean`/`prebuilt.nix`/`check-isolation.py`; fix `FormulaTeX.lean`, `SessionData.lean`, `LibraryReuse.lean`, `FlowData.lean`; delete dead/empty/self-referential `*Laws` & `StdHttpBridge`; relocate `1,085` LOC misplaced runtime out of `*Laws` (`±0` net) & `2,946` LOC out of `services/*Main.lean` (`±0` net) | **`-9,630`** |
| **Wave 1** | Consolidate Blueprint (`416 → 165` claims, remove fake composition & backwards edges), prune `865+` dead/over-exposed public law decls & `15+` `∧`-tuple wrappers, merge hollow `-laws` packages + `foundation/core-algebras` → `foundation/core` | **`-14,115`** |
| **Wave 2** | Adopt `Std.ExtTreeMap`/`Std.ExtTreeSet`, `HexBytes`, `UInt64 ≃ Int64` order-bias fix, `deriving StrictFromJson` / `HasTupleIso` / `ProtoMessage` v2 (`.uint64`, `.repeated`, `.submessage`), `Cli` across all 22 `services/`, `Mathlib`/`Cslib` replacements | **`-23,317`** |
| **Wave 3** | Unified `MonadSqlTx` FFI engine (move PL/pgSQL + SQLite `TEMP TABLE` to pure Lean while keeping role-fencing/immutability triggers & 4 contention locks), `ChallengeEchoRpc`, HTTP/2 `PlanStream` / `BlobQuery`, `KeysetScan`, `BoundedAllocator`, `TicketedHandoff`, `WorkKind`, `HydraError` (`SQLSTATE`) | **`-29,565`** |
| **Wave 4** | Pure denotational transition cores + `runPureStep` effect-port interpreters, unified `Hydra.WP` (`EST`/`ST` bridge), collapse `HydraSystemLaws` & twin SQLite/Postgres `*Laws` | **`-24,507`** |
| **Total** | **`233,895 → 132,761` LOC** | **`-101,134` (`-43.2%`)** |

---

## 6. Complete Supporting Audit Trail (Read-Only Reports)

- **Stage 1 — Full-Read Vertical Slices (`1,110 / 1,110` files, line 1 to EOF):**
  - [stage1_slice1.md](./carbon-deep-audit/stage1_slice1.md) — Foundation, Substrates, Storage (`187` files, `31,425 → 22,492`)
  - [stage1_slice2.md](./carbon-deep-audit/stage1_slice2.md) — Queue, Registry, Admission (`148` files, `26,090 → 16,748`)
  - [stage1_slice3.md](./carbon-deep-audit/stage1_slice3.md) — Evaluation, Worker, Placement, Planning, Metering (`226` files, `31,094 → 18,341`)
  - [stage1_slice4.md](./carbon-deep-audit/stage1_slice4.md) — Gateways, Elasticity, Delivery, Directory, Test-Support, 22 Services (`161` files, `32,286 → 22,357`)
  - [stage1_slice5.md](./carbon-deep-audit/stage1_slice5.md) — `foundation/proof`, `grpc-laws`, `system-laws`, 3 exemplars (`66` files, `26,029 → 6,880`)
  - [stage1_slice6_laws.md](./carbon-deep-audit/stage1_slice6_laws.md) — Queue, Registry, Admission laws (`80` files, `23,837 → 8,605`)
  - [stage1_slice7_laws.md](./carbon-deep-audit/stage1_slice7_laws.md) — Evaluation, Worker, Placement, Metering, Planning laws (`85` files, `23,726 → 12,045`)
  - [stage1_slice8_laws.md](./carbon-deep-audit/stage1_slice8_laws.md) — Gateways, Storage, Elasticity, Delivery, Directory, Nix laws (`98` files, `22,043 → 11,387`)
  - [stage1_slice9_blueprint.md](./carbon-deep-audit/stage1_slice9_blueprint.md) — `docs/manual/` Blueprint (`59` files, `17,365 → 7,850`)
- **Deterministic Whole-Repo Census:**
  - [cross_slice_census_summary.md](./carbon-deep-audit/cross_slice_census_summary.md) · [cross_slice_idiom_matrix.txt](./carbon-deep-audit/cross_slice_idiom_matrix.txt) · [cross_slice_type_clusters.txt](./carbon-deep-audit/cross_slice_type_clusters.txt) · [cross_slice_signature_clusters.txt](./carbon-deep-audit/cross_slice_signature_clusters.txt) · [cross_slice_code_clones.txt](./carbon-deep-audit/cross_slice_code_clones.txt) · [laws_exposure_index.txt](./carbon-deep-audit/laws_exposure_index.txt)
- **Stage 2 — Horizontal Validation, Expansion & Critique:**
  - [stage2_mathlib_and_lean_validation.md](./carbon-deep-audit/stage2_mathlib_and_lean_validation.md)
  - [stage2_cross_slice_domain_isomorphisms.md](./carbon-deep-audit/stage2_cross_slice_domain_isomorphisms.md)
  - [stage2_cross_slice_substrates_and_services.md](./carbon-deep-audit/stage2_cross_slice_substrates_and_services.md)
  - [stage2_proof_blueprint_and_critique.md](./carbon-deep-audit/stage2_proof_blueprint_and_critique.md)

## Open Decisions Before Starting Wave 0
1. **Authorize Wave 0–4 execution** (including Blueprint claim pruning `416 → 165` and relaxing `LeanImports.lean`/`prebuilt.nix`/`check-isolation.py` to allow `Aesop`/`Cli`/`Qq` in runtime packages).
2. **`SnapshotUpload` 5-RPC retirement toggle (`-1,880` LOC):** Confirm whether internal placement RPCs may switch to configurable large-frame Gzip `UnaryEndpoint` / HTTP/2 `PlanStream` (0 external callers), or must retain sub-256 KiB proxy chunking.
3. **FFI-only vs subprocess SQL test wrappers:** Confirm whether `BuildIngress.py` fault-injection tests can use a Lean wrapper / FFI mock instead of keeping the `String → Bool → IO String` `psql`/`sqlite3` subprocess fallback (keeping unwrapped positional `psql` fallback only where `hydra-examples` `redirect.py`/`partial.py` calls `hydra-managed-warm-setup-postgres`).
