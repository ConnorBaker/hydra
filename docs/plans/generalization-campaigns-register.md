# Generalization Campaigns Register (`G1`–`G15`)

Baseline commit: `6ba895d11954886390c43de3124fd38a3cda3b38` on `vibe-coding/denotational-design`.
Source audit: [monomorphization_and_specialization_register.md](monomorphization_and_specialization_register.md).

## Guardrails (All Campaigns)
- `/home/connorbaker/Packages/hydra-examples` is strictly read-only.
- Keep legacy upstream Rust Hydra workspace (`Cargo.toml`, `subprojects/{hydra-queue-runner, hydra-builder, hydra-evaluator, hydra-ad-hoc, hydra-ws, crates/*}`), `subprojects/nar-transfer`, and `subprojects/hydra-cpu-{policy,arbitration}` intact.
- `HydraFoundationProof/WP.lean` and `WP/Core.lean` remain Mathlib-free.
- `0` `.lean` files `> 1,000` LOC in `packages/` or `services/`.
- `0` hollow tombstone `-laws` packages, `0` new conjunctive wrapper theorems, `0` `> 3`-symbol Blueprint nodes, `0` non-theorems on `:::theorem`, `0` open Blueprint obligations, `0` commit SHAs / version pins / `/nix/store/` paths in `docs/manual/`.
- `0` SQLite modules in `HydraElasticityPostgresLaws` and `HydraDirectoryPostgresLaws` transitive closures.
- Never edit or commit `packaging/lean-imports.json` inside shard branches; regenerate once during integration.
- Preserve `diagnose.py` anchors (`EvaluatorOutageProgress.lean`, `HostGroupElection.lean`), 5-arg `registerGroupMember`, 12 `redirect.py` refusal messages, and all 49 package / 28 app names asserted by `scripts/isolation.nix`.

---

## Campaign 1 — Foundations, SQL FFI, Protocol, Store/Nix, & Test Support

| Shard | Findings | Exclusive Ownership | Status | Branch / Commit | Notes |
|---|---|---|---|---|---|
| `C1-A` | `G3`, `G7`, `G8`, `G9` | `packages/foundation/{core,core-algebras,semantics,proof}/**` + 9 law files (unused imports / `Delivery`,`Repair` / `notifications` proof) | `done` (pending merge) | `campaign1/c1-a` / `167d5c668` | `+559/-122` LOC (new helpers + `Opaque.lean`); `WP`/`WP/Core` Mathlib-free; `core-algebras` kept zero-Mathlib. **CHECK AT INTEGRATION:** `Opaque.lean` uses Mathlib `Equiv`, `Hex.lean` added `Lean.Data.Json`, `Cli.lean` added `Std.Async.{Signal,Timer}` — verify against `check-isolation.py` & `HydraManagedBuildMain` closure! |
| `C1-B` | `G5`, `G9` | `packages/substrates/sql/**` | `done` (pending merge) | `campaign1/c1-b` / `b9f6c6a16` | `-98` LOC net; shared `Transaction`/`beginTransactionSql`/`SlotTracker`, deleted 126-LOC dead SQLite `Pool` + dead Postgres fns, bounded 4-reader on-disk SQLite pool, dropped C-FFI sentinel. Check adjacent `package.nix` for new `hydra-lib-sql-api` dep during integration! |
| `C1-C` | `G2`, `G6`, `G9` | `packages/substrates/protocol/**`, `EvaluationStart`, `EvaluationPrelaunch`, `AsyncEvaluationStart`, `ReservationGrant`, `JobsetGateway{,/Service}` | `done` (pending merge) | `campaign1/c1-c` / `81628eabc` | `+1155` LOC (new `AsyncAuthorityCall.lean` 295 LOC + `CanonicalCodec` + `AuthorityCall.Dep` + `UnaryHandlerSpec` hoist; 2191 jobs OK; 0 `sorry`). Follow-up: retire concrete `Phase`/`Message`/`State`/`Step` copies once callers & Blueprint `{session_fsm}` migrate. |
| `C1-D` | `G9`, `G12` | `packages/substrates/nix/**`, `packages/storage/store/**`, `packages/control/delivery/{api,core,laws,implementations/{nix,files,sqlite,sqlite-laws}}/**` | `done` (pending merge) | `campaign1/c1-d` / `373f90736` | `+338/-189` LOC (2721 jobs OK). **CHECK AT INTEGRATION:** `HydraDeliveryFiles` → `HydraStore.Retention` layer rule in `LeanImports.lean --check`! Deferred to C2/C3: `NativePublication` `opaque box` (`SystemLaws`), 3 external base32 Nix validators (`Parity.lean:63`, `InputStaging/Artifact.lean:24`, `ParallelEvaluation.lean:200`). |
| `C1-E` | `G7`, `G15` | `packages/control/test-support/**`, `lakefile.toml`, `lake-manifest.json`, `packaging/LeanImports.lean`, `scripts/check-isolation.py` (L189), `flake.nix` (`apps`), `lean-tests/default.nix`, `HydraRunMain.lean`, `services/run/lakefile.toml`, `HydraWorkerMain.lean`, 10 `lean-tests/{substrates,storage}/**/*.lean` | `done` (pending merge) | `campaign1/c1-e` / `6ca177c97` | `+838/-766` LOC; `HydraTestSupport` created, all 10 IO tests in `{substrates,storage}/` migrated, 30/30 apps preserved, 5-way sharded `lean-tests/default.nix`. **NOTE:** `hydra-lib-test-support` raised `packages` count `278→279`; check `scripts/isolation.nix`! |

### Campaign 1 Integration & Verification
- Merge order: `C1-A` → `C1-B` → `C1-C` → `C1-D` → `C1-E` (`--no-ff`, zero conflicts)
- Regenerated `packaging/lean-imports.json`
- Checks: `LeanImports.lean --check` (8,339 jobs OK), `check-isolation.py` (35 exes / 76 variants OK), SHA-URL scrub OK, fresh Blueprint (`416` nodes, `24,165` links, `0` open obligations), `0` files `> 1,000` LOC, `WP`/`WP/Core` Mathlib-free, full Nix matrix (`.#checks.x86_64-linux.lean-laws` all 5 shards, `.#hydra-design-manual`, `.#hydra-lean-runtime.productionLibrary`, `.#hydra-scheduler-unwrapped`)
- Adversarial review (`b8a2527b`): all 3 Major + clean Minor fixes applied; caught `Persistent.lean:81` `sameFile` ordering bug during `control-sqlite` (`RegistrationPages.lean`) and fixed cleanly.
- Commit: **`bd64d61d4`** on `vibe-coding/denotational-design` (`committed`, not pushed).

---

## Campaign 2 Prep Wave (`C2-P1`..`C2-P3`) — Foundation, SQL & Nix/Store Primitives

Armed with Pass 3 (`G16`–`G36`), Pass 4 (`G37`–`G56`), and Campaign 1 review findings. Branched off `bd64d61d4`.

| Shard | Findings | Exclusive Ownership | Status | Branch / Commit | Notes |
|---|---|---|---|---|---|
| `C2-P1` | `G21`, `G25`, `G29`, `G30`, `G33`, `G34`, `G38`–`G45`, `G47`–`G49`, `G51`, `G56` | `packages/foundation/{core,core-algebras,semantics,proof}/**` | `done` (pending merge) | `campaign2/c2-p1` / `53fdf55d0` | `+1584/-107` LOC (9 new modules; 1928 jobs OK, Mathlib-free `WP*`/`core-algebras`/`Proof/Config`, JSON-free `Hex`/`Fs`/`Process`/`Time`/`Async`/`Concurrency`/`Opaque`). Caught `Demand.lean` as sole remaining Mathlib import in `core/`! |
| `C2-P2` | `G16`, `G17`, `G18`, `G19`, `G28`, `KeyedResourcePool` | `packages/substrates/sql/**` | `done` (pending merge) | `campaign2/c2-p2` / `39e28928f` | `+467/-82` LOC (155 jobs OK, smoke probe OK); pure `Except String` parsers, `Contention.lean`, `KeyedPool.lean`, Postgres `Codec.lean`/`immutableTableTriggerSql`/`runPsqlCommands`, SQLite `sqlBlob`/`tempCheck`. |
| `C2-P3` | `G26`, `G31`, `G36`, `G37`, `derivationMode` | `packages/substrates/nix/**`, `packages/storage/store/**` | `done` (pending merge) | `campaign2/c2-p3` / `ea6675605` | `-5` net LOC (2139 jobs OK); structural `DerivationJson`, `Availability` reachability, `Artifact` `deriving ReflBEq, LawfulBEq`, `derivationMode : Bool`, deleted `selectedGraph`. Follow-ups logged: docs `readInputDerivation` prose, `verifyCaptured` vs `verifyCapturedWith`, 5 `ReflBEq` structs. |

---

### Campaign 2 Prep Integration & Verification
- Merge order: `C2-P1` → `C2-P2` → `C2-P3` (`--no-ff`, zero conflicts)
- Applied all 7 Major + clean Minor fixes from adversarial review (`20f76c60`), fixed `JobsetRegistration.lean:278` and added `"-lhydra_pg_ffi", "-lpq"` on all 5 `nixos-tests` executables referencing `postgres-ffi`, logged `G57`–`G65` (total register: **`G1`–`G65`**).
- Checks: static isolation OK (`core-algebras`/`Opaque`/`WP*`/`Proof/Config` Mathlib-free, `{Hex,Fs,Process,Time,Async,Concurrency,Opaque}` JSON-free, `0` files `> 1,000` LOC, `docs/manual/` pins OK), `LeanImports.lean --check` (8,366 jobs OK), fresh Blueprint OK, `check-isolation.py` OK, Nix matrix (`.#checks.x86_64-linux.lean-laws` all 5 shards, `.#hydra-design-manual`, `.#hydra-lean-runtime.productionLibrary`) OK.
- Commit: **`78ccbe556`** on `vibe-coding/denotational-design` (`committed`, not pushed).

---

## Campaign 2 — 5 Parallel Domain Shards (`C2-A`..`C2-E`, off `78ccbe556`)

| Shard | Findings | Exclusive Ownership | Status | Branch / Commit |
|---|---|---|---|---|
| `C2-A` | `G3`, `G5`, `G8`, `G9`, `G16`–`G18`, `G29`, `G30`, `G33`, `G34`, `G36`, `G37`, `G47`, `G56` | `packages/storage/completion/**`, `packages/storage/authority/{core,laws}/**`, `packages/compute/worker/implementations/recovery-{sqlite,postgres}/**` | `done` (pending merge) | `campaign2/c2-a` / `d77890e47` | `+687/-316` LOC (2368 jobs / 14 targets OK). Watch: `Key` `deriving DecidableEq` vs external `rfl` proofs. Logged `G66+`: `Evidenced.State` sweep, `WithLineage` → `core-algebras`, `Prod.Lex` law bridge, `ReplayReply` raw `decode`, `tempCheckUpdate`. |
| `C2-B` | `G2`, `G3`, `G9`, `G10`, `G12`, `G16`, `G25`, `G28`, `G30`, `G33`, `G34`, `G36`–`G41`, `G43`, `G47`–`G49`, `G52`, `G56` | `packages/compute/evaluation/{api,core-ingestion,core-journal,core-shards,laws,implementations/**}`, `services/lean-evaluator/**` | `done` (pending merge) | `campaign2/c2-b` / `754ebe89f` | `-18` net LOC (3492 jobs / 11 targets OK); `StoreM`, `foldPagesM`, `UnaryHandlerSpec`/`serveSingleUncompressedFrame`, deleted 3 dead fns, `runChildUntil`, `Fs`/`Time`/`Hex`/`Sql` adoptions, `CausalAdmission` `Temporal`, `IetsStats` `Config` lemmas, `usable_sdiff_iff`. Check `linux`/`core-shards` direct `lakefile.toml` deps at integration; logged `G66`–`G69`. |
| `C2-C` | `G2`, `G3`, `G7`, `G9`, `G11`, `G21`, `G22`, `G25`, `G33`–`G43`, `G46`, `G50`, `G54`–`G56` | `packages/compute/worker/{api,api-recovery,core,laws,session,implementations/{filesystem,grpc,grpc-laws,nix-execution,nix-execution-laws,nix-execution-recovery,server,server-laws}}/**`, `packages/compute/{placement,planning,metering}/**`, `services/{phase-collect,phase-forecast,scheduler,scheduler-highs}/**` | `done` (pending merge) | `campaign2/c2-c` / `0b8663479` | `+264/-199` LOC (35 targets OK); deleted 3 dead fns, `serveSingleUncompressedFrame`, `PagedUnaryExchange`, `MeterSpec`, `Highs` `weightOf`, `serveCommand` + `--upload-bytes`, `ValidityWindow`/`Provenance`, `Fs`/`Time`/`Process`/`Hex`/`Config` adoptions. Logged `G66+` (`LiveAdmission`, `placement` deps, `HydraWorkerLaws`, `UnaryHandlerSpec` status codes, `PhaseAlignment.sweep`, `MealyLog` short-circuit). |
| `C2-D` | `G1`, `G3`, `G5`, `G8`, `G10`, `G16`, `G18`, `G19`, `G21`, `G24`, `G27`, `G29`, `G30`, `G34`–`G39`, `G43`–`G50`, `G55`, `G56` | `packages/control/registry/**`, `packages/control/directory/{api,laws,session,implementations/{memory,scheduler}}/**`, `packages/control/admission/{core,laws,implementations/{grpc,sqlite}}/**`, `packages/control/queue/{core,laws,implementations/{grpc,grpc-laws,nix,nix-laws,sqlite,sqlite-laws}}/**`, `services/{build-ingress,trigger-registry}/**` | `done` (pending merge) | `campaign2/c2-d` / `123aa25fb` | `+867/-484` LOC (4272 jobs / 33 targets OK); `RegistrySqlDialect` + `RealizationSqlDialect` + **SQLite `byKey` fix**, `GrantProposalJournal` via `TwoStageLedger`, `advanceUsing` merge, `HeldScan` unifying `Scan`/`Sweep`, `PollOps` bridge, `ExecutorDirectory` `VersionedCell`, `OutputSelector`/`PrelaunchMode`, deleted 3 dead fns. 4 direct `lakefile.toml` deps added (regenerated at integration). |
| `C2-E` | `G7`, `G9`, `G14`, `G16`, `G20`, `G34`, `G37`, `G43`–`G49`, `G54`–`G56` | `packages/gateways/jobset/{api,laws,implementations/{direct,direct-laws,sqlite}}/**`, `packages/gateways/web/**`, `services/{direct-gateway,publication-archive}/**` | `done` (merged) | `campaign2/c2-e` / `2235907b7` | `-177` net LOC (4405 jobs OK + `@hydra-web-gateway` 3787 jobs OK); declarative `RouteSpec`, `defaultParityQuery`/`ParityReadOverlay`, `ExecutionTopology`, `acquireShared`, `AttemptLogs` `SchemaObj`/`decodeCanonical`, `Catalog` `LawfulBEq`/`DecidableEq`, deleted dead `Scheduled.lean` helpers. |

### Campaign 2 Integration & Verification
- Merge order: `C2-A` → `C2-B` → `C2-C` → `C2-D` → `C2-E` (`--no-ff`, zero conflicts; `160 files changed, +3,132/-2,508`).
- Split `{Async, Concurrency, Fs, Process, Time}.lean` into `packages/foundation/core-io` (`hydra-lib-foundation-io`) so `hydra-direct-gateway` and `hydra-web-gateway` share identical `hydra-lib-foundation` & `hydra-lib-jobset-api` DSOs (`G90`).
- Added 10 missing direct per-package `lakefile.toml` deps, removed accidental `Mathlib` import from runtime `HydraCompletionPromotion/Coordinator.lean`, and regenerated `packaging/lean-imports.json`.
- Adversarial review (`41325977`): fixed all 3 Major (`Fs.publishOnce` staging cleanup, `ParityReadOverlay.includeBuildPendingReasons`, `RemoteService.acquireShared` single decode + `throwOnUnconfirmedFailure`) and clean Minor items (`DerivationPublication` stderr detail, `Hydra.Time.pollUntil?` + `HydraLeanEvaluatorMain`), plus logged `G66`–`G90` in [monomorphization_and_specialization_register.md](monomorphization_and_specialization_register.md).
- Downstream law/test fixes: `ReplicatedController`, `Settlement`, `RecordingFile`/`Trace`, `Service.publishOnce_ok`, `RegistrationAdmission`, `NamedPublication.History`, `PreparedPlacement`, `NativeAdmission`, and `ManagedWarmEntry`.
- Checks: static checks OK (`core-algebras`/`core-io`/`Opaque`/`WP*`/`Proof/Config` Mathlib-free, `core-io`/`Hex`/`Opaque` JSON-free, `0` files `> 1,000` LOC, docs pins OK, SQLite↔Postgres isolation OK, runtime imports OK), `LeanImports.lean --check` (`8,375` Lake jobs + all standalone fixtures OK), fresh Blueprint (`416` nodes, `24,165` local reader links, `0` open obligations, `errors: []`, `ok: true`), `check-isolation.py` (`35` exes / `76` variants OK), full Nix matrix (`.#checks.x86_64-linux.lean-laws` all 5 shards, `.#hydra-design-manual`, `.#hydra-lean-runtime.productionLibrary`, `.#hydra-scheduler-unwrapped`) **PASS**.
- Commit: **`54477c871`** on `vibe-coding/denotational-design` (`committed`, not pushed).

---

## Campaign 3 — 4 Parallel Shards (`C3-A`..`C3-D`, off `54477c871`)

| Shard | Findings | Exclusive Ownership | Status | Branch / Commit | Notes |
|---|---|---|---|---|---|
| `C3-A` | `G1`, `G4`, `G5`, `G7`, `G16`, `G18`–`G22`, `G38`–`G46`, `G48`, `G51`, `G69`, `G75`, `G81`, `G86`, `G87` | `LiveAdmission.lean`, `admission/implementations/postgres/**`, `delivery/implementations/{postgres,postgres-laws}/**`, `directory/implementations/{postgres,postgres-laws}/**`, `elasticity/**`, `VisitM.lean`, `Reconciliation.lean`, `queue/implementations/{postgres,postgres-laws}/**`, `DurableQueue.lean`, `HydraRegistryShardSQLite/Registry.lean`, `web/implementations/{gateway,local}/**`, `Port.lean`, 11 Postgres/web `services/*/*.lean` | `done` (merged) | `campaign3/c3-a` / `7d47cc3aa` | `51 files`, `+668/-1,085` (**-417 net LOC**; 5,082 jobs OK); `PostgresHostGroup.lean` `1,000 → 924` LOC, `GrantProposalJournal`, `Cursor.lean`, triggers, `Contention`, `deliverTransferWith`, `extractCitationPolicyHex`, `observeDeliveredWith`, `RosterExpansion` `-73`, `PostgresHostGroup` laws `-52`, `Readiness` `-49`, `HydraWebGatewayMain`/`SetupMain`/`IssuerMain`/`WorkerMain`/3 signal daemons, `Port.lean` `defaultParityQuery` (`G86`). 7 direct `lakefile.toml` deps added. |
| `C3-B` | `G5`, `G8`, `G9`, `G10`, `G65`, `G67`–`G70`, `G72`, `G73`, `G76`, `G79`, `G80`, `G82`, `G83`, `G88`, `G89` | `packages/foundation/{core,core-algebras,core-io,semantics,proof}/**`, `notifications/{laws,implementations/{json-laws,sqlite-laws,postgres-laws}}/**`, `completion/{core,implementations/{postgres,postgres-laws,sql-laws,sqlite}}/**`, `WarmSQLite.lean`, `HydraSqlSQLite/Client.lean`, `protocol/implementations/{grpc,grpc-laws}/**`, `placement/{core,laws,implementations/grpc}/**`, `metering/implementations/linux/**`, `planning/implementations/systemd/**`, `IetsInventoryJournal/{Reader,Partition}.lean`, `Allocation.lean`, `HydraRegistryStorage/JobsetRunRegistry.lean`, `RequestRange.lean` | `done` (merged) | `campaign3/c3-b` / `c4ad448bf` | `33 files`, `+741/-286` (26 targets / 3,102 jobs OK); `RawSql` notifications law kernel, `WithLineage` & `replayOption` in `core-algebras`, `maxSignedInt64`/`parseUInt64`/`isNixBase32Char`, `resettableLazy`/`Singleflight.{start,tryPoll}`, `peel_eio` hygiene + `forIn_EIO_inv`, `serveSingleUncompressedFrame` `allowCompressed`, `Temporal`, `tempCheckUpdate`, `tree_closure_sound`. 6 direct `lakefile.toml` deps added. |
| `C3-C` | `G2`, `G3`, `G12`, `G13`, `G25`, `G32`, `G47`–`G49`, `G52`, `G53`, `G71` | `packages/control/system-laws/**`, `packages/control/delivery/implementations/{nix,nix-laws}/**`, `HydraEvaluationRpc/Grpc/Start/Client.lean`, `docs/manual/**` | `done` (merged) | `campaign3/c3-c` / `491b377b0` | `15 files`, `+195/-418` (**-223 net LOC**, 6,237 jobs OK); deleted `ReplicatedJobsetService.lean`, retired `NativePublication` `Box`, dropped `Start/Client` runtime self-decode (**reverted in integration fix pending `G102`**), `HeldService` onto `Temporal`/`HeldScan`, `weighted_balance`, `usable_sdiff_iff`, `CheckedSummary`, `SessionCore`, `core-io` doc note. Blueprint `416` nodes / `24,165` links / `0` open obligations. |
| `C3-D` | `G15`, `G22`, `G23`, `G24` | `subprojects/hydra-cpu-policy/src/{main,tests}.rs`, `subprojects/hydra-cpu-arbitration/{arbitration,test}.py`, `packaging/lean/service-wrapper.nix`, `services/*/package.nix`, `lean-tests/**` (excl. 4 `diagnose.py` anchors), `nixos-tests/*.py` | `done` (merged) | `campaign3/c3-d` / `71a79facb` | `46 files`, `+938/-645` (new `fixtures.nix`/`hydra_fixture.py`/`service-wrapper.nix` + `N=3` tests; `default.nix` `-260`, 18 `services/*/package.nix` `-56`, 18 `lean-tests/*.lean` `-70`). `cpu-policy`/`cpu-arbitration` **PASS**, `lean-laws` eval OK, 18/18 tests OK, 4 anchors untouched. Logged `G91`–`G94`. |

### Campaign 3 Integration & Verification
- Merge order: `C3-A` → `C3-B` → `C3-C` → `C3-D` (`--no-ff`, zero conflicts; `29eba2b45`).
- Adversarial review (`ebb10167`, 0 Blocker / 2 Major / 8 Minor) fixes applied in **`edf2aedc4`**:
  - **M1 (`G113`):** Reverted `Start/Client.lean`, `Observation.lean`, and `Restart.lean` to `54477c871` so `evaluation-start-transport-refinement` stays unconditional until `G102` proves `Proto.Wire.decodeFields_encode`.
  - **M2 + Minor #5 (`G106`):** Widened `REQUEST = struct.Struct("!Id")` in `subprojects/hydra-cpu-arbitration/arbitration.py`, caught `(OSError, Stale, struct.error)` in `request()`, and validated `len(parts) >= 3` before `parts[2]` in `run_watchdog`.
  - **Minor #1 (`G110` partial):** Added `ifMissing : Bool := false` guard mode (`DO $fn$` + `DO $trg$`) to `Hydra.Sql.Postgres.immutableTableTriggerSql` (`Codec.lean`) and enabled it in `Successor/Settlement.lean`.
  - **Minor #6 (`G114`):** Replaced `lib.concatStringsSep " " extraArgs` with `lib.escapeShellArgs extraArgs` in `packaging/lean/service-wrapper.nix`.
  - **Minor #8:** Omitted `Content-Type: application/json` when `payload is None` in `lean-tests/hydra_fixture.py`.
- Isolation fix (**`G115`**): Moved zero-dependency `Opaque.lean` from `packages/foundation/core/HydraFoundation/Opaque.lean` to `packages/foundation/core-algebras/HydraFoundationAlgebras/Opaque.lean` (updating `HydraDeliveryNix/NativePublication.lean` and `lakefile.toml`) so `hydra-direct-gateway` and `hydra-web-gateway` share identical `hydra-lib-foundation` and `hydra-lib-jobset-api` DSOs.
- Direct `lakefile.toml` dep cleanup: added `hydra-lib-foundation` to `queue/implementations/postgres-laws` and `hydra-lib-sql-api` to `services/scheduler-postgres`; removed unused `hydra-lib-foundation` from `elasticity/implementations/scheduler-postgres-laws`; regenerated `packaging/lean-imports.json`.
- Test fixes caught by Nix matrix: updated `lean-tests/gateways/NamedAdmission.lean:3045` (`"SET pending = decode("` → `"SET pending = pg_catalog.decode("`) and `lean-tests/gateways/RemoteEvaluationAdmission.py:242-245` (replaced removed `urlopen(Request(...))` with `http_json`).
- Checks (100% PASS):
  - Static checks: Mathlib-free (`core-algebras`, `core-io`, `Opaque`, `WP*`, `Proof/{Config,Hex,Distinct}`), JSON-free (`core-io`, `Hex`, `Opaque`), zero `Mathlib`/`Cslib` in runtime `implementations/`/`services/`, `0` files `> 1,000` LOC in `packages/` or `services/`, `0` pins in `docs/manual/`, `0` SQLite↔Postgres cross-imports.
  - `python3 scripts/check-isolation.py`: `Checked 35 Lean executables and their consumers across 76 variants` **PASS**.
  - `LeanImports.lean --check`: `Build completed successfully (8375 jobs)` + all standalone `lean-tests/` fixtures **PASS**.
  - Fresh Blueprint (`lake exe vbp build`, `lake exe vbp check`, `check-blueprint-graph.cjs`): `{"apiStability":"unstable","errors":[],"htmlCacheEntries":1553,"manifestEntries":1553,"ok":true}`, `416` nodes, `24,165` local reader links, `0` open obligations.
  - Full Nix matrix (`.#checks.x86_64-linux.lean-laws` all 5 shards, `.#checks.x86_64-linux.cpu-policy`, `.#checks.x86_64-linux.cpu-arbitration`, `.#hydra-design-manual`, `.#hydra-lean-runtime.productionLibrary`, `.#hydra-scheduler-unwrapped`) **PASS**.
- Commit: **`edf2aedc4`** on `vibe-coding/denotational-design` (`committed`, not pushed).
- Diffstats:
  - Campaign 3 (`54477c871..edf2aedc4`): `148 files changed, +2,530/-2,352` excl. `packaging/lean-imports.json` (`149 files, +2,586/-2,409` total).
  - Campaigns 1–3 (`6ba895d11..edf2aedc4`): `421 files changed, +11,021/-6,434` excl. `packaging/lean-imports.json` (`422 files, +11,194/-6,589` total).
- Register coverage: **`G1`–`G115`** in [monomorphization_and_specialization_register.md](monomorphization_and_specialization_register.md).

---

## Campaign 4 — Remaining Queued Generalizations (`G91`–`G113`, off `edf2aedc4`)

- Prep commit: **`6b38ff7e5`** (`2,099` jobs OK; `Hydra.Hex.{decodeUtf8,bytesToNat}`, `decodeUtf8_eq`, removed unused `Hydra.Config.parseUInt64`, exposed `Hydra.Sql.decodeBlob`, derived `BEq, DecidableEq` on `Service`/`ServiceTarget`, `createFunction` on `immutableTableTriggerSql`, renamed `serveSingleUncompressedFrame` → `serveSingleFrame`, `ExecutorDirectory.{Entry,Snapshot}.refreshableAt`).
- Shards merged cleanly (`--no-ff`, zero conflicts; `65 files, +231/-249` LOC):
  - `C4-A` (`82d528ef9`, `4,633` jobs OK): `19 files`, `+77/-80` LOC (`G91`–`G97`, `G100`/`G108`, `G110`–`G112`; `G98` deferred due to Python test message contract).
  - `C4-B` (`0f6414833`, `4,589` jobs OK): `10 files`, `+36/-32` LOC (`G93` partial, `G103`, `G113`; `G99` deferred due to standalone `darwin/libproc` copy, `G101` deferred due to `.offset` callers).
  - `C4-C` (`1edf2b397`): `36 files`, `+118/-137` LOC (`34` standalone `lean-tests/` migrated onto `HydraTestSupport.Assertions` + 6 shell gate loops onto `mkGateWait`; all 8 excluded files untouched).
- Adversarial review (`34507f04`, 0 Blocker / 2 Major / 5 Minor): fixed `tempCheck` (`OR ROLLBACK` + newline-separated statements) + `ResourceReserved.lean:487` split, pre-decode `maxAuthorityRequestBytes` guard in `Start/Client.lean`, `deriving BEq, DecidableEq` on `InvocationRange` & `RangePin`, and `pg_catalog.{pg_trigger,to_regprocedure}` in `Codec.lean`.
- Removed unused `hydra-lib-foundation` dep from `packages/control/queue/implementations/postgres-laws/lakefile.toml`, regenerated `packaging/lean-imports.json`.
- Checks (100% PASS): static isolation checks OK, `python3 scripts/check-isolation.py` (`35` exes / `76` variants OK), `LeanImports.lean --check` (`8,375` jobs OK + all standalone fixtures OK), fresh Blueprint (`416` nodes, `24,165` local reader links, `0` open obligations, `errors: []`, `ok: true`), full Nix matrix (`1,074` derivations: `lean-laws` all 5 shards, `cpu-policy`, `cpu-arbitration`, `hydra-design-manual`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`) **PASS**.
- Commit: **`89b952833`** on `vibe-coding/denotational-design` (`committed`, not pushed; `78 files, +262/-283` excl. `lean-imports.json`, `79 files, +304/-325` total).

---

## Campaign 5 — Upstream Handoff Items (`H12`–`H15`, off `89b952833`)

Read-only source: `/home/connorbaker/Packages/hydra-examples/docs/upstream/handoff.md`.

| Shard | Items | Status | Branch / Merge Commit | Notes |
|---|---|---|---|---|
| `C5-A1` | `H12`, `H13` | `done` (merged) | `6c412df5f` / `42acb4be7` | `H12`: `Position.exhausted` in `Checkpoint.lean`, marker-only boundary seal persistence & empty-inventory check in `ManagedWarm.lean`, drain-until-exhausted loop in `Reconcile.lean`, PG18 test `SealedMultiPageRecovery.lean`. `H13`: `DbIdentity` (`db`, `sysId`) persisted in `PlannedPins` (optional defaulted fields) and checked before writes, `installGroup`/`verifiedGroup` completion & verification of `group_migrations` + `report_policy_history` + `retain_policy_history`, predictive `--verify-journal` on `--inspect-*`/`--continue-*`, leased-intake continuation refusal, PG18 test `SetupPartialInterruption.lean`. |
| `C5-A2` | `H14` | `done` (merged) | `0193e3cf9` / `8f767526d` | Step A2 in `PostgresHostGroup.lean` (`948` LOC) checks legacy `prejoin_recoveries` before Step B — refuses conflicting `mode`, migrates exact `(claimant, mode, evidence)` matches into `prejoin_incidents`, returns `replayed = true, retired = []` without closing replacement gates or retiring newer grants. Pure laws in `HydraElasticitySchedulerPostgresLaws/WarmPool/PostgresHostGroup.lean` (3 theorems) + PG18 test `PrejoinCrossVersionReplay.lean`. |
| `C5-Prep` | `H15` | `done` | `3ecad18cc` | Pure algebra `packages/control/queue/core/HydraQueue/GroupEvaluationBudget.lean`. |
| `C5-B1` | `H15` | `done` (merged) | `7ecc9b94d` / `72eaf4af5` | Postgres adapter `HydraQueuePostgres/GroupEvaluationBudget.lean` (`898` LOC) + opt-in `evaluationGroupBudget` threaded across `Scheduled`, `Reconcile`, `Successor` (`Poll`, `Settlement`), `Reconciler/{Config,Runtime}`, `HydraManagedWarmSetupPostgresMain.lean` (`916` LOC), `HydraEvaluationReconcilerPostgresMain.lean` (`--inspect-group-evaluation-budget CONFIG`), `HydraWebGatewayMain.lean`, `GroupFleet/Config.lean`, PG18 test `SharedGroupEvaluationBudget.lean`. |
| `C5-B2` | `H15` laws, `H12`–`H15` docs | `done` (merged) | `fca338d09` / `28c42c89a` | 12 zero-extra-axiom theorems in `HydraQueueLaws/GroupEvaluationBudget.lean`; deployment manual updated in `docs/manual/HydraDocs/Deployment/{Evaluators,Autoscaling}.lean` (`0` pins). |

### Campaign 5 Integration, Adversarial Review & Verification
- Post-merge fixes & wiring (`b01985aee`):
  - Wired `SealedMultiPageRecovery.lean`, `SetupPartialInterruption.lean`, `PrejoinCrossVersionReplay.lean`, and `SharedGroupEvaluationBudget.lean` into `lean-tests/default.nix`.
  - Adversarial review (`ad7b6c75`, 3 Major + Minor #6): rejected swap chains (`pred.swappingFrom.isSome`) and duplicate active swaps targeting the same predecessor in pure + Postgres `GroupEvaluationBudget.lean` (+ `UNIQUE` partial index `group_evaluation_grants_active_swap_idx`); added `effectiveLaneHeldCount` excluding `isSupersededBySwap` rows in `State.fitsPolicy` and SQL `effectiveDemandViolationSql` (+ updated `HydraQueueLaws/GroupEvaluationBudget.lean`); removed redundant pre-`admitWithGroupBudget` `acquireHold` in `Reconcile.lean`; wrapped `cancelTakeoverSwap` in `.toBaseIO` in `Successor/Settlement.lean`.
  - Updated 5 `Successor.{ensure,reserve}` / `Poll.poll` call sites in `HydraQueuePostgresLaws/NamedEvaluationMaterialization/Successor.lean` to pass `none` for the optional `groupBudget` parameter.
  - Regenerated `packaging/lean-imports.json`.
- Checks (100% PASS):
  - Hygiene: `hydra-examples` untouched by us; 0 diff on all 4 `diagnose.py`-anchored test files; `0` `.lean` files `> 1,000` LOC in `packages/` or `services/`; `0` `Mathlib`/`Cslib` in runtime `implementations/` or `services/`; `0` `sorry`/`admit`/`axiom`/`unsafe` in production or `-laws`; `0` commit-SHA URLs or `/nix/store/` pins in `docs/manual/`.
  - `python3 scripts/check-isolation.py`: `Checked 35 Lean executables and their consumers across 76 variants` **PASS**.
  - `LeanImports.lean --check` + fresh Blueprint (`lake exe vbp build`, `lake exe vbp check`, `check-blueprint-graph.cjs`): `{"apiStability":"unstable","errors":[],"htmlCacheEntries":1553,"manifestEntries":1553,"ok":true}`, `416` nodes, `24,165` local reader links, `0` open obligations.
  - Full Nix matrix (`.#checks.x86_64-linux.lean-laws`, `.#checks.x86_64-linux.cpu-policy`, `.#checks.x86_64-linux.cpu-arbitration`, `.#hydra-design-manual`, `.#hydra-lean-runtime.productionLibrary`, `.#hydra-scheduler-unwrapped`) **PASS** (all 4 new PG18 tests passed inside `hydra-lean-laws-postgres-core`).
- Commit: **`b01985aee`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).
- Diffstats:
  - Campaign 5 (`89b952833..b01985aee`): `26 files changed, +3,414/-91` excl. `lean-imports.json` (`27 files, +3,426/-96` total).
  - Cumulative (`6ba895d11..b01985aee`): `477 files changed, +14,616/-6,727` excl. `lean-imports.json` (`478 files, +14,838/-6,924` total).

---

## Campaign 6 — Multi-Hold CPU Arbitration, Polymorphic Laws, `N`-Batch Release & Test Support (`G61`, `G70`, `G74`, `G77`, `G81`, `G104`, `G105`, `G118` partial)

Branched off `b01985aee` (5 parallel disjoint shards).

| Shard | Findings | Status | Branch / Merge Commit | Notes |
|---|---|---|---|---|
| `C6-A` | `G104` | `done` (merged) | `e75626735` / `c79632e92` | `Trace.holds: BTreeSet<String>`, `"hold\tID[\tID...]"`, multi-standby `arbitrate(cpus)`, `read_policy_line`, `Workers.lean` prose, `N=3` tests (`cpu-policy` 6/6, `cpu-arbitration` PASS). |
| `C6-B` | `G61`, `G70`, `G77` | `done` (merged) | `0378fe562` / `2fbae7a95` | Collapsed `HydraSqlApi/{Batch,Reply}` aliases; polymorphized `ProposalRetirement.{CallOf,LedgerOf}` & `GrantAuthorization.Recovery` (+ `Pool.toUnitReservedState`); polymorphized `HydraWorkerLaws/ExecutionAuthority/{Observation,Launch,Settlement,Caches}` (`4,581` jobs OK, zero extra axioms). |
| `C6-C` | `G74`, `G81`, `G118` (`Delivery`) | `done` (merged) | `56f063cd9` / `40435fe97` | Generalized `ReleasePolicy.{Policy,Delivery}`, `ReleaseValidator.Observations`, and `StandingEvaluation.Release.Assembly` to `N` receipt batches (+ 0/1/3-batch `#guard` checks); parameterized `Remote.PageHistory` over `Payload : Type := ByteArray` (`4,611` jobs OK, zero extra axioms). |
| `C6-D1` | `G105` Batch 3A | `done` (merged) | `870b6785d` / `f9dd4668a` | Migrated 36 `lean-tests/control/*.lean` fixtures onto `HydraTestSupport.Assertions` (`+83/-112`, 36/36 `-DwarningAsError=true`). |
| `C6-D2` | `G105` Batch 3B | `done` (merged) | `dc81d6b63` / `c87b4ebce` | Migrated 49 `lean-tests/{compute,gateways}/*.lean` fixtures (`12` compute + `37` gateways) onto `HydraTestSupport.Assertions` (`+169/-225`, 49/49 `-DwarningAsError=true`). |

### Campaign 6 Integration, Adversarial Review & Verification
- Adversarial review (`3667d1d6`, 0 Blocker / 1 Major / 3 Minor — all in `C6-A`; `C6-B`, `C6-C`, `C6-D1`, `C6-D2` clean) fixed in **`401dd8f66`**:
  - Major: check `len(armed_standbys) >= len(needed)` before issuing any `request()` in `arbitration.py` (avoids wasted freeze/thaw cycle on partial standby availability).
  - Minor #1: single shared `deadline = time.monotonic() + TICK` inside `read_policy_line`.
  - Minor #2: defensive `!members.iter().any(|m| m.target.key == leader)` check in `main.rs`.
  - Minor #3: added `multi_hold_edge_cases()` in `test.py` (partial standby skip, `>4096`-byte multi-chunk line, slow-trickle deadline rejection).
- Checks (100% PASS):
  - Hygiene: 0 diff on all 4 `diagnose.py` anchors; `0` `.lean` files `> 1,000` LOC in `packages/` or `services/`; `0` `Mathlib`/`Cslib` in runtime `implementations/` or `services/`; `0` pins in `docs/manual/`.
  - `python3 scripts/check-isolation.py`: `Checked 35 Lean executables and their consumers across 76 variants` **PASS**.
  - `LeanImports.lean --check` + fresh Blueprint (`lake exe vbp build`, `lake exe vbp check`, `check-blueprint-graph.cjs`): `{"apiStability":"unstable","errors":[],"htmlCacheEntries":1553,"manifestEntries":1553,"ok":true}`, `416` nodes, `24,165` local reader links, `0` open obligations.
  - Full Nix matrix (`669` derivations: `checks.x86_64-linux.lean-laws`, `checks.x86_64-linux.cpu-policy` 6/6, `checks.x86_64-linux.cpu-arbitration` incl. `multi-hold arbitration ok` & `multi-hold edge-cases ok`, `hydra-design-manual`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`) **PASS**.
- Commit: **`401dd8f66`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).
- Diffstats:
  - Campaign 6 (`b01985aee..401dd8f66`): `104 files changed, +1,293/-886` excl. `lean-imports.json` (`105 files, +1,378/-971` total).
  - Cumulative (`6ba895d11..401dd8f66`): `567 files changed, +15,847/-7,551` excl. `lean-imports.json` (`568 files, +16,151/-7,830` total).

---

## Campaign 7 — `NonEmpty`/`Opaque` Reuse, `G77`/`G117` Collapse, `GroupFleet` Unification, Dead-Law Pruning & Final `HydraTestSupport` Migration

Prep commit: **`91e50f5c5`** (added zero-dep `HydraFoundationAlgebras.NonEmpty` and extended `HydraTestSupport.Assertions` with `checkMsg`, `expectDecEq`, `rejectExcept`).

| Shard | Findings | Status | Branch / Merge Commit | Notes |
|---|---|---|---|---|
| `C7-A` | `G77`, `G117` | `done` (merged) | `aa8909d45` / `5efbf0eee` | Polymorphized `UsesExecution`/`UsesExecutionAt`, `Scoped.{OriginOf,RouteOf,DeliveryOf,StateOf}`, removed `ConcreteExecution`, pruned dead `Caches`/`Settlement` proofs, collapsed `AsyncEvaluationStart.{discard_iff,complete_stutters,project_trace}` onto `AsyncAuthorityCall` (`+183/-257`). |
| `C7-B` | `G116`, `G118` | `done` (merged) | `160e18504` / `4ebdd32ae` | Factored `GroupEvaluationBudget.{isEffectiveHold,effectiveEntryDemand}`, unified `GroupConfig.read` onto `validateSharedGroupCore` + `decodeHexTextIO` alias, collapsed `ManagedWarm.compatible` onto `compatibleBatch`, removed 112-LOC dead `Reconcile.*` laws (`+94/-218`, `5,643` jobs OK). |
| `C7-C` | `G119`, `G120` | `done` (merged) | `b6aaae342` / `43f656c76` | Added `hydra-lib-foundation-algebras` to `evaluation/api/lakefile.toml`, backed `JournalAuthority.{box,readerBox}` with `Hydra.Opaque.Representation`, polymorphized `JournalAuthority.Reader`, added `FamilySelection.outputs`/`FamilyPolicy.inputs` via `Hydra.NonEmpty` (`+57/-18`, `5,664` jobs OK). |
| `C7-D` | `G13`, `G121` | `done` (merged) | `d0782390d` / `79a96521e` | Removed dead `ProtectedAdmission` + merged split namespaces in `Start/Observation.lean`, factored `SettledCpu.ForecastBranch`, pruned dead `private` blocks across 6 `HydraSystemLaws` files (`+56/-419`, net **-363 LOC**, `6,242` jobs OK incl. `HydraDocs`). |
| `C7-E` | `G105` Batch 4 | `done` (merged) | `b92f134fe` / `e50058196` | Migrated 10 remaining `lean-tests/` fixtures onto `HydraTestSupport.Assertions` (10/10 `-DwarningAsError=true`, `+35/-25`). |

### Campaign 7 Integration, Adversarial Review & Verification
- Integration & adversarial review (`9bb7455f`, 0 Blocker / 2 Major / 5 Minor) committed in **`9b9427c98`**:
  - Renamed 3 `Scoped.Delivery.{apply,commandFor}` sites to `Scoped.DeliveryOf.{apply,commandFor}` in `HydraWorkerRpcLaws/WorkerDispatch/Grpc/Completion.lean` (`2,460` jobs OK).
  - Moved `validateGroupQueue c.routes q` before `evaluationGroupBudget` checks in `GroupFleet/Config.lean` to preserve exact error precedence.
  - Added `ManagedWarm.compatible` precondition doc comment; removed unused `open Hydra.Agent.Control (DispatchHandle)` in `Completion.lean` and unused `Box.toRepresentation` in `JournalAuthority.lean`.
  - Regenerated `packaging/lean-imports.json`.
- Checks (100% PASS):
  - Hygiene: 0 diff on all 4 `diagnose.py` anchors; `0` `.lean` files `> 1,000` LOC in `packages/` or `services/`; `0` `Mathlib`/`Cslib` in runtime `implementations/` or `services/`; `0` pins in `docs/manual/`.
  - `python3 scripts/check-isolation.py`: `Checked 35 Lean executables and their consumers across 76 variants` **PASS**.
  - `LeanImports.lean --check` + fresh Blueprint (`lake exe vbp build`, `lake exe vbp check`, `check-blueprint-graph.cjs`): `{"apiStability":"unstable","errors":[],"htmlCacheEntries":1553,"manifestEntries":1553,"ok":true}`, `416` nodes, `24,165` local reader links, `0` open obligations.
  - Full Nix matrix (`753` derivations: `checks.x86_64-linux.lean-laws`, `cpu-policy`, `cpu-arbitration`, `hydra-design-manual`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`) **PASS**.
- Commit: **`9b9427c98`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).
- Diffstats:
  - Campaign 7 (`401dd8f66..9b9427c98`): `35 files changed, +498/-942` (net **-444 LOC**) excl. `lean-imports.json` (`36 files, +512/-955` total).
  - Cumulative (`6ba895d11..9b9427c98`): `588 files changed, +16,252/-8,400` excl. `lean-imports.json` (`589 files, +16,569/-8,691` total).


---

## Campaign 8 — Functorial `Completion`/`Evidenced`, `HydraDeliveryPostgres` Unification, Multi-Output `NamedReceipt`, & Dead-`private` Pruning (`G8`, `G66`, `G118`–`G121`)

Downstream `hydra-examples` check (`2026-12-25 21:04 UTC`, read-only): confirmed `b01985aee` passed `H12` sealed multi-page recovery (`129/129`, 1 child, 0 holds across 12 visits), two-gateway HTTP lookup, pending Start (`withStartSlot`), and detached-producer drain; source-compared through `401dd8f66` / `91e50f5c5` with zero regressions and zero new upstream requests (`H16+`).

| Shard | Findings | Status | Branch / Merge Commit | Notes |
|---|---|---|---|---|
| `C8-A` | `G8`, `G66`, `G120` | `done` (merged) | `64ebff139` / `8756a4625` | Parameterized `Completion.{ObservationOf,HistoryOf}`, `Authorized.{EntryOf,StateOf}`, `GrantRecovery.StateOf`, and `Journal.{CommandOf,JournalOf}` over `Outcome` (`[DecidableEq Outcome]` scoped to `Resolve`/`JournalOf`); replaced `Evidenced.State`'s dependent proof side-table with 1-field `raw : GrantRecovery.StateOf ... (Decision Reference)` (`authority := raw.map Decision.status`); simplified `CompletionHistory.lean` & updated 40 files incl. `latest_cons` / `recoverFence` deletions (`+1,373/-685`, `6,272` jobs OK incl. `HydraSystemLaws` & `HydraDocs`). |
| `C8-B` | `G118` | `done` (merged) | `5c9eab28c` / `892d63c28` | Factored `Managed.observeSingleTrigger`, `Journal.Scope.ofQuery`, `Journal.GroupObservation`, `Managed.GroupSelectionWith`, and `Managed.readGroupWith`; unified `Managed.readGroup` and `Managed.issueGroup` (`issueGroup_checked` statement byte-identical, zero extra axioms; `5 files, +101/-45`, `3,205` jobs OK). |
| `C8-C` | `G119` | `done` (merged) | `1bff9e77c` / `71affeb94` | Promoted Mathlib-free `WP.List.mapM_EIO_inv` & added `WP.Spec.guard_OptionT_WP`; replaced `Receiver.readRows` with `rows.mapM readRow` + `Publication.scheduled_rows` proof via `mapM_EIO_inv` (kept `toJson e == toJson issued`); generalized `HydraStore/NamedReceipt.lean` & `HydraStoreNixLaws/NamedReceipt.lean` to multi-output `ClaimRoots` (`+237/-78`, `2,699` jobs OK). |
| `C8-D` | `G121` | `done` (merged) | `099d7dd0b` / `a90e6fa72` | Pruned 26 verified zero-caller non-`@[spec]` `private` declarations + unused Mathlib imports across 12 law files, redefined `Notifications.Runtime.one` directly via `oneWithM EIO.toBaseIO`, removed `one_eq_oneWithM` (`14 files, +4/-649`, net **-645 LOC**). |

### Campaign 8 Integration, Adversarial Review & Verification
- Static/isolation checks: `python3 scripts/check-isolation.py` (`Checked 35 Lean executables and their consumers across 76 variants` **PASS**); Mathlib-free (`core-algebras`, `core-io`, `WP*`, `Proof/{Config,Hex,Distinct}`), JSON-free (`core-algebras`, `core-io`, `Hex`), `0` files `> 1,000` LOC, `0` runtime `Mathlib`/`Cslib`, `0` `sorry`/`admit`/`axiom`/`unsafe` added, `0` diff on all 4 `diagnose.py` anchors, `0` real pins in `docs/manual/`.
- Adversarial review (`ccee1582`, **`PASS_WITH_FIXES`**: 0 Blocker / 0 Major / 6 Minor) + integration fixes committed in **`d51f7ce16`**:
  - Removed 3 dead lines in `CompletionSession.lean:281-283`, unused `Observation.toCompletion` (`EvidencedCompletion.lean`), unused `HistoryOf.map` (`Completion.lean`), unused `observeRoots_returns` (`HydraStoreNixLaws/NamedReceipt.lean`), unused `import Std.Data.TreeMap.Raw.Lemmas` (`IetsStats.lean`), and stale docstring wording (`Browser.lean`).
  - Removed `@[spec]` from `WP.Spec.guard_OptionT_WP` (keeping `DerivationFootprint.lean`'s local `@[spec high]` wrapper) to preserve existing `vcgen` behavior in `HydraWorkerLaws.ExecutionAuthority.Observation` and `HydraWebGatewayLaws.Jobsets.NamedPublication`.
  - Updated 5 non-anchor standalone `lean-tests/` fixtures (`NamedDecision.lean`, `CompletionRestart.lean`, `RecoverableResolution.lean`, `BuildNotificationJournals.lean`, `PostgresGate.lean`) for `ObservationOf` / `EntryOf` constructors and `deriving instance Lean.ToJson, Lean.FromJson for ..., ObservationOf, ...`.
  - Regenerated `packaging/lean-imports.json`.
- Full verification (100% PASS):
  - Task A (`task-27602`): `LeanImports.lean --check` (8,384 Lake jobs + all standalone `lean-tests/` fixtures) + fresh Blueprint (`{"apiStability":"unstable","errors":[],"htmlCacheEntries":1553,"manifestEntries":1553,"ok":true}`, `416` nodes, `24,165` local reader links, `0` open obligations) **PASS**.
  - Task B (`task-27603`): Full Nix matrix (`.#checks.x86_64-linux.lean-laws` all 5 shards, `.#checks.x86_64-linux.cpu-policy`, `.#checks.x86_64-linux.cpu-arbitration`, `.#hydra-design-manual`, `.#hydra-lean-runtime.productionLibrary`, `.#hydra-scheduler-unwrapped`) **PASS**.
- Commit: **`d51f7ce16`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).
- Diffstats:
  - Campaign 8 (`9b9427c98..d51f7ce16`): `71 files changed, +1,700/-1,469` excl. `lean-imports.json` (`72 files, +1,704/-1,473` total).
  - Cumulative (`6ba895d11..d51f7ce16`): `630 files changed, +17,897/-9,814` excl. `lean-imports.json` (`631 files, +18,216/-10,107` total).

---

## Campaign 9 — Closing Remaining Open Generalization Items (`G117`, `G119`, `G120`, `G121`)

Branched off `d51f7ce16` (4 parallel disjoint shards).

| Shard | Findings | Status | Branch / Merge Commit | Notes |
|---|---|---|---|---|
| `C9-A` | `G117` | `done` (merged) | `87e16edfc` / `1550efdfd` | Added `RequestReplyChoreo.{DeliveredWith,deliveredWith_iff}`, delegated `AuthorityCall.{delivered_iff,Dep.delivered_iff}`, added `AuthorityCall.{simulate_caller,simulate_caller',Dep.simulate_caller}`, collapsed `project_to_authorityCall` in `EvaluationStart`, `ReservationGrant`, and `JobsetGateway`, pruned zero-caller shims (`6 files, +111/-117`, `6,248` jobs OK). |
| `C9-B` | `G119` | `done` (merged) | `1c8e13987` / `e0b565c08` | Promoted `Receipt.root_resolves`, added multi-output `named_receipt_roots_transfer` / `NamedReceipt.Handoff.{observeRoots_active,observe_toRoots}` / `Joint.named_roots_replay`, factored `Joint.Coherent.{of_sameObservation,root_resolves}`, deduplicated `Joint.verified_rows`/`VerifiedRead.coherent`/`Retention.destinationReader_transfer`, dropped 10 redundant `public import`s (`3 files, +214/-60`, `6,242` jobs OK). |
| `C9-C` | `G120` | `done` (merged) | `e63468584` / `aee7191ce` | Added shared `Hydra.Jobset.ProjectInfo.insertJobset` and `Hydra.Web.Jobsets.{workersOfMachines,activeJobsetQueueEntries}` in `Port.lean`; converted `HydraWebLocal/Jobsets.lean` & `Reconciler/Config.lean` `FromJson` onto `Hydra.Config` combinators; factored `withDecodedJson`/`postJsonSpec`/`matchHistoryPageCursor` & `eqIgnoreAsciiCase` in `HydraWebLocal/Http.lean`; exposed `Client.defaultEndpoint` & `planWithEndpointBefore` in `HydraPlacementRpc/Grpc/Upload/Client.lean` (`8 files, +159/-157`, `4,843` jobs OK). |
| `C9-D` | `G121` | `done` (merged) | `dcbba8993` / `567b2ace3` | Added Mathlib-free `Array.{mapIdxM_BaseIO_getElem?,mapM_EIO_getElem?,forIn_EIO_inv}` (no new `@[spec]`); added backend-neutral `GrantProposal.Recorded` & `Recorded.{Issued,Issued.recover}`; decoupled `HydraSystemLaws/Queue/DurableQueue/HeldService.lean` from SQLite (moved `realizationHit`/`realization` into `NamedRealizationConsumer/Dispatch.lean`); pruned dead `NativeFamily`/`NativeAttribution.Reuse` (`-129` LOC) & removed unused `hydra-lib-web-laws-local` from `packages/control/system-laws/lakefile.toml` (`9 files, +283/-407`, `6,245` jobs OK). |

---

## Campaign 10 — `hydra-examples` Upstream Handoff (`H15.1`, `H15.2`, `H15.3`, `H15-takeover`, `H13`)

Read-only source: `/home/connorbaker/Packages/hydra-examples` commit `9b7f9d74b66422e59fdae1ae6aa6cbf2bd651247` (`docs/upstream.md`, `docs/testing.md`, `WIP.md`).

| Shard | Items | Status | Branch / Merge Commit | Notes |
|---|---|---|---|---|
| `C10-A` | `H15.1`, `H15.3`, `H15-takeover` | `done` (merged) | `c529d497e` / `baba04236` | **`H15.1`**: removed `targetReqId` filter in `Reconcile.admitWithGroupBudget` so even-sized rosters no longer resonate with the 2-source `registration_cursor`. **`H15.3`**: changed `LaneObservation.queuedRegistrations` to `Option Nat` with explicit `ToJson`/`FromJson` emitting `null` when unobserved; added peer config comparison + destination identity check to `--inspect-group-evaluation-budget CONFIG [PEER_CONFIG ...]`. **`H15-takeover`**: added `completeTakeoverSwapWith` checking `(assignment, claimant, demand)` + `WHERE NOT held`, reordered `reconcileLane` to read `localHeld` before `heldRows` with `ON CONFLICT DO NOTHING` (non-resurrecting), and delegated `releaseHold` to `reconcileLane` when another local op is held (`6 files, +399/-270`). |
| `C10-B` | `H15.2` | `done` (merged) | `d3276b5ab` / `235afa737` | Validated `evaluationGroupBudget` in `HydraManagedWarmIssuerPostgresMain.lean:checkGroupQueue` (canonical JSON equality, rejecting `null`/altered fields) and ran read-only `GroupEvaluationBudget.Postgres.verifySetupLane` in `openReadOnlyGroupLinkM` and `issueGroup` prior to trigger lookup (`1 file, +17/-2`). |
| `C10-C` | `H13` | `done` (merged) | `93eee183f` / `dff352323` | Added optional top-level `srcOid`, `ledOid`, `manOid : Option Nat := none` to `PlannedPins` (preserving `DbIdentity` `{db, sysId}` and all 12 `redirect.py` refusal messages); queried `pg_database.oid::bigint` in `inspectIdentity`; verified OIDs before writes in `--inspect-*`/`--continue-*`; added `requireLegacyPrecommitted` refusing empty targets on legacy OID-less intents; kept receipt replay before precommit OID checks; updated `docs/manual/HydraDocs/Deployment/{Evaluators,Autoscaling}.lean` & `SetupPrecommitRecovery.lean` (`4 files, +255/-33`). |

### Campaigns 9–10 Integration, Adversarial Review & Verification
- Independent adversarial review (`2566c1f6`): `PASS_WITH_FIXES` (`0 Blocker / 2 Major / 6 Minor`); all Major fixes (`reconcileLane` read order + `ON CONFLICT DO NOTHING`, `completeTakeoverSwapWith` tuple/conflict checks) and Minor Finding 4 (peer `c.destination` check) + Finding 6 test + live-PG18 `oid::bigint` & `receiptCount` fixes committed in **`7a7eb9699`** (`7 files, +63/-47`).
- Checks (100% PASS):
  - `python3 scripts/check-isolation.py`: `Checked 35 Lean executables and their consumers across 76 variants` **PASS**.
  - `LeanImports.lean --check` + fresh Blueprint (`task-27926`): `{"apiStability":"unstable","errors":[],"htmlCacheEntries":1553,"manifestEntries":1553,"ok":true}`, `416` nodes, `24,165` local reader links, `0` open obligations.
  - Full Nix matrix (`task-27927`, `10m39s`): `.#checks.x86_64-linux.lean-laws` (all 5 shards), `cpu-policy`, `cpu-arbitration`, `hydra-design-manual`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped` **PASS**.
  - Live PostgreSQL 18.7 runtime probes: `SharedGroupEvaluationBudget: ok`, `SetupPrecommitRecovery` OK, `H15.3 OK: single-B=(None,0) single-A=(2,None) dual=(2,0) mismatched-dest=refused`, `H15.2 OK: stripped/null/altered refused pre-lookup; not-submitted=missing scheduled trigger; budget-a-1=missing grouped realization`.
  - Hygiene: `hydra-examples` untouched by us; `0` `.lean` files `> 1,000` LOC (`GroupEvaluationBudget.lean` `918`, `HydraManagedWarmSetupPostgresMain.lean` `945`); `0` `sorry`/`admit`/`axiom`/`unsafe`; `0` `Mathlib`/`Cslib` in runtime/`WP`; `0` pins in `docs/manual/`.
- Commit: **`7a7eb96996a29741a6253fbf36b982a14815c2cf`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).
- Diffstats:
  - Campaign 9 (`d51f7ce16..567b2ace3`): `26 files changed, +767/-741`.
  - Campaign 10 (`567b2ace3..7a7eb9699`): `13 files changed, +701/-319` (`12 files` excl. `lean-imports.json`).
  - Campaigns 9–10 (`d51f7ce16..7a7eb9699`): `39 files changed, +1,468/-1,060` (`38 files, +1,460/-1,052` excl. `lean-imports.json`).
  - Cumulative (`6ba895d11..7a7eb9699`): `634 files changed, +19,163/-10,646` (`633 files, +18,838/-10,347` excl. `lean-imports.json`).

---

## Campaign 11 — Unblocking `G102`, Resolving Deferred Items (`G98`, `G99`, `G101`), & `H16` Fenced Worker Activation

Prep commit: **`1144efdfa`** (`packaging/patches/lean-grpc-total-decode.patch` replacing `while`/`for` loops in `Proto.Wire` with total recursion `decodeVarintGo`, `decodeFieldsAux`, `decodePackedUInt32Aux`, `decodeVarint_lt`; wired into `flake.nix` and `packaging/lean/dependencies.nix`).

| Shard | Items | Status | Branch / Merge Commit | Notes |
|---|---|---|---|---|
| `C11-A` | `G98`, `G99` | `done` (merged) | `8396a1848` | Added `(includeOutput : Bool := true)` to `Hydra.Process.runChecked`, migrated `HydraElasticityKubernetes/WarmPool.lean:invoke` (+ `Readiness.lean`, `ManagedWarmScaler.py`, `WarmPool.py`); migrated `HydraPlacementApi/Snapshot/Basic.lean` to `HydraFoundation.Distinct` (`List.allDistinct`), updated `darwin/libproc/package.nix`, deleted `Snapshot.unique` (`11 files, +40/-50`, `4,433` jobs OK). |
| `C11-B` | `G101` | `done` (merged) | `2f0245d63` | Added `WithLineage.offset`, `WithLineage.Covers`, `Decidable`, and `trans_nat`/`trans`; replaced `Promotion.Position` structure + bridges with `abbrev Position := WithLineage String Nat`; kept explicit `"lineage"`/`"offset"` `ToJson`/`FromJson` in `RouteObservation.lean` (`5 files, +48/-35`, `2,614` jobs OK). |
| `C11-C` | `G102` | `done` (merged) | `1d3cd72a2` | Proved total `Proto.Wire` & `Strict.decodeStrict` round-trip theorems (`WireRoundtrip.lean` + `StrictRoundtrip.lean`, zero `sorry`/Mathlib/Cslib), deleted `Legacy.checkAttributed` and runtime self-decode in `startAtAuthorityOn` (`Start/Client.lean`), proved unconditional `Legacy.submission_codec` / `Authority.submission_codec` (`Observation/{Legacy,Authority}.lean`), updated `EvaluatorGrpcDeadline.lean` (`5 files, +2,158/-35`, `2,542` jobs OK; standard axioms only). |
| `C11-D` | `H16` | `done` (merged) | `4b95f2d0b` | Added `HostBlockingReason.activationPending`, `Election.activationBarrierDdl` + `Election.provisionWith`, DB grant/claim fences in `Managed.lean`, `HostGroupActivation.lean` (`ActivationState`, `ActivationBinding`, `activateGroupMemberCore`), barrier checks across `PostgresHostGroup.lean`/`GroupFleet/{Config,Runtime}.lean`/`Reconciler/Config.lean`/`HydraSchedulerPostgresMain.lean`/`HydraManagedWarmSetupPostgresMain.lean`/`HydraManagedWarmIssuerPostgresMain.lean`, `Autoscaling.lean` docs, pure laws, and `HostGroupFencedActivation.lean` (`14 files, +1,246/-55`, `7,387` jobs OK). |

### Campaign 11 Integration, Adversarial Review & Verification
- Independent adversarial review (`21676dcf`): `PASS_WITH_FIXES` (`0 Blocker / 1 Major / 4 Minor`); fixes committed in **`2d7e82797`** (`17 files, +2,361/-2,229`):
  - **Major (`H16`):** Added `BEFORE INSERT ON hydra_resource_reserved.recoverable_grants` trigger `guard_activation_barrier` (`ERRCODE = 'P0001'`) closing bypasses outside `openPools` (`replan`, `Successor`, `Settlement`) + symmetric `IF NOT FOUND` in `NEW.instance IS NULL` trigger branch + direct SQL `record_grant_request` bypass test in `HostGroupFencedActivation.lean`.
  - **Layer fix (`G99`):** Removed `hydra-lib-foundation-proof` from `packages/compute/placement/core/lakefile.toml` and proved `allDistinct_eq_true_iff_nodup` privately in `HydraPlacement/Snapshot.lean`.
  - **Direct deps:** Added `hydra-lib-foundation-io` (`kubernetes-laws/lakefile.toml`) and `hydra-lib-worker-recovery` (`scheduler-postgres/lakefile.toml`).
  - **`≤ 1,000`-LOC splits (`G102`):** Split `WireRoundtrip.lean` → `WireRoundtrip.lean` (`692`) + `StrictRoundtrip.lean` (`552`), and `Observation.lean` → `Observation/Legacy.lean` (`860`) + `Observation/Authority.lean` (`846`) + `Observation.lean` (`6`).
  - **Standalone `G101` test updates:** Updated `{ ... with offset := ... }` / `{ ... with offset }` to `pos := ...` in `PromotionPartitionFence.lean:174`, `PostgresGate.lean:166,460`, and `PromotionRoute.lean:27`.
- Checks (100% PASS):
  - `task-28292`: `LeanImports.lean --check`, fresh `lake exe vbp build` & `vbp check` (`{"apiStability":"unstable","errors":[],"htmlCacheEntries":1553,"manifestEntries":1553,"ok":true}`), `node scripts/check-blueprint-graph.cjs _out/site/html-multi` (`416` nodes, `24,165` local reader links, `0` open obligations), and `python3 scripts/check-isolation.py` (`Checked 35 Lean executables and their consumers across 76 variants`).
  - `task-28302`: Full Nix matrix (`.#checks.x86_64-linux.lean-laws` all 5 shards, `cpu-policy`, `cpu-arbitration`, `hydra-design-manual`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`) **PASS** (`9m2s`).
  - Live PG18: `HostGroupElection` and `HostGroupFencedActivation` both verified.
  - Hygiene: max modified file `983` LOC, `0` forbidden tokens, `0` runtime Mathlib/Cslib, `0` doc pins, `0` anchor diffs.
- Commit: **`2d7e82797b49324a626f13d0dbf04c6288ab1939`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).
- Diffstats:
  - Campaign 11 (`7a7eb9699..2d7e82797`): `47 files changed, +4,549/-922` (`46 files, +4,535/-914` excl. `lean-imports.json`).
  - Cumulative (`6ba895d11..2d7e82797`): `655 files changed, +23,664/-11,520` (`654 files, +23,328/-11,216` excl. `lean-imports.json`).


---

## Campaign 12 — Dependent Carriers (`TxAccess`, `PgHex`, `SqlAppCode`, `Canonical*`, `PreflightedInstall`), `EST`/`ST` `WP`, `H15` Takeover, & `H16` Requests #1–#3

Read-only `hydra-examples` check (`a652b0f`): confirmed `2d7e82797` passed all four strict `H15` nine-request races (`0f2706a`) and reproduced the exact three `H16` setup/expansion blockers (`a652b0f`) fixed and tested here.

| Shard | Items | Status | Merge / Commit | Notes |
|---|---|---|---|---|
| `C12-P1` | `G3`, `G4`, `G5`, `G7` | `done` (merged) | `2c0daae4a` / `09528d3af` | Mathlib-free `HydraFoundationProof/WP/ST.lean` (`EST`/`ST` `WP`), proof-carrying `CanonicalRoster`, `SchemaObj.{nestedObj,canonicalField,optCanonicalField}`, `runChecked` `rejectStderr`/`trimStdout`. |
| `C12-P2` | `G3`, `G5` | `done` (merged) | `ef4ca81cd` / `09528d3af` | `Hydra.Sql.{TxAccess,Tx,ReadOnlyTx,WriteTx}`, `PgHex` + `raiseAppCode`, `SqlAppCode` (`P0401`–`P0409`), `readUntilOn` via `runChildUntil`, `runBatch` via `runChecked`. |
| `C12-P3` | `G3`, `G4`, `G5`, `G60` | `done` (merged) | `d66389f67` / `09528d3af` | `CanonicalLimits`/`CanonicalCharges` + $O(n)$ `alignTo`, `LedgerLineageM`/`ExecutionM`, shared launch-journal codecs in `HydraCompletionSql/Codec.lean`, `ReservedSQLite.mkStore`, removed raw `decode(` in completion Postgres. |
| `C12-A` | `G3`, `G4`, `H16` | `done` (merged) | `aef20383b` / `bc1e374b6` | Promoted `WarmPool.Postgres.{Fleet,Binding,bind,fleetMatch,guardFleet,guardFleetRead}`, `pinMatchSql`, `hasActivationBarrierRo`, `HostGroupError` + `ActivationOutcome`, `CanonicalRoster.expand` laws, SHA-256 `mintActivationToken` parity, `recoverPrejoinHost` `checkBarrierCompat`. |
| `C12-B` | `G3`, `G7`, `H15`, `H16` #2 | `done` (merged) | `57ea11845` / `bc1e374b6` | `ScheduledConfig` shared schemas across `IssuerMain`/`GroupFleet`/`Reconciler`/`WebGateway`, `H16` #2 atomic `DO $replan_atomic$` fallback check, `H15` concurrent takeover `stage_tokens` + single-snapshot `reconcileLane` + 3 safety theorems, polymorphic `RetiringAdmission`/`RegistrationAdmission`/`HeldRound`, `PgHex` migration. |
| `C12-C` | `G7`, `H16` #1/#3 | `done` (merged) | `b12273384`..`8594d1623` | `seed_warm_worker_activation_barrier` trigger + explicit expansion seeding, `InstallKind`/`DestinationMode`/`PreflightedInstall` in `HydraManagedWarmSetupPostgresMain.lean`, `H16` #1 pre-write `checkAttachBarrierRo` + omitted inheritance, extended `HostGroupFencedActivation`/`SetupPartialInterruption`/`SharedGroupEvaluationBudget`. |

### Campaign 12 Adversarial Review, Verification & Push
- Review fixes (`9691fbe99`, `e46170ab9`, `f50637e98`, `8a58bf7a4`, `33c431754`, `bce9663a6`, `ca20fdf8d`):
  - `ManagedWarm.replanQuiesced`: atomic `DO $replan_quiesced$`, `PgHex.parse` + `{table}.*`, deleted unused `checkFallbackActivation`.
  - `Scheduled.groupedModeFlagsSchema (allowScalerElection)` (`false` in `SharedGroupConfig.read`, `true` in `GroupConfig.read`).
  - `GroupEvaluationBudget.reconcileLane`: guarded `releaseIfAbsent && c.slotStatus == "absent" && c.swappingFrom.isNone`.
  - Distinct `missing_table`/`missing_trigger`/`disabled_trigger` diagnostics (`Managed.lean`, `GroupExpansion.lean`); rejected explicit `"workerActivationBarrier": null` in `runAttachGroup`; added `"scalerElection"` to `recoverPublished` allowlist.
  - Test updates caught by Checks A & B: qualified `Hydra.Agent.ExecutionBoundary.Binding` (`WarmLedgerPostgres`, `ManagedWarmEntry`, `ManagedWarmWorkerService`); matched `SET instance = pg_catalog.decode` (`WarmLedgerPostgres`); fixed `HostGroupFencedActivation` range, provision ordering, fixed peer-20 port, and claimant-21 ordering; decoded `swappingFrom` JSON number as `Nat` (`SharedGroupEvaluationBudget`).
- Checks (100% PASS):
  - Check A (`task-28716`): `LeanImports.lean --check`, fresh Blueprint (`{"apiStability":"unstable","errors":[],"htmlCacheEntries":1553,"manifestEntries":1553,"ok":true}`), `check-blueprint-graph.cjs` (`416` nodes, `24165` local reader links, `0` open obligations), `check-isolation.py` (`Checked 35 Lean executables and their consumers across 76 variants`).
  - Check B (`task-28879`): `.#checks.x86_64-linux.lean-laws` (all 5 shards), `cpu-policy`, `cpu-arbitration`, `hydra-design-manual`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`.
  - Hygiene: `0` `.lean` files `> 1,000` LOC, `0` runtime `Mathlib`/`Cslib`, `0` `sorry`/`admit`/`axiom`/`unsafe`, `0` SQLite imports in `HydraElasticityPostgresLaws`/`HydraDirectoryPostgresLaws`.
- Commit: **`ca20fdf8d`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).
- Follow-up sweep (`G122`–`G145`) logged in `monomorphization_and_specialization_register.md` and assigned into Campaigns 13–15.


---

## Campaign 13 — `ProtoSchema`, `CallError`, `ModeReply`, Outbound RPC Self-Decode Elimination, `G1` `Transfer` Unification, & `G122`–`G124`/`G139`/`G144`

Read-only `hydra-examples` checks (`f2502c7`, `7736d50`): confirmed Campaign 12 (`ca20fdf8d`) **fixed** the `H15` takeover over-admission bug across all 3 schedules and **passed** the `H16` activation charges, attachment identity, and conditional replacement controls; noted request #3 upgrade-boundary guidance (older barrier roster missing insert trigger / missing activation row) for `C15-C` `Autoscaling.lean` docs.

| Shard | Items | Status | Branch / Commit | Notes |
|---|---|---|---|---|
| `C13-A` | `G2`, `G102` | `done` (merged) | `campaign13/c13-a` / `13c0e0566` | Created `ProtoSchema.lean` (`999` LOC); shrunk `StrictRoundtrip.lean` `552 → 199` LOC; canonical `CallError`/`receiveChecked`/`callInvokedUnary`; unified `Start.{Legacy,Authority}` over `ModeReply : Option JournalAuthority.Id → Type` (`Core.lean` `648` LOC). |
| `C13-B` | `G2`, `G102` | `done` (merged) | `campaign13/c13-b` / `7dc71d036` | `Hydra.Agent.Grpc.Error` → `abbrev CallError`; `Joint.Route extends NamedAuthority.Route`; removed outbound RPC self-decodes (sites 1–7 & 10) with unconditional round-trip proofs (`Roundtrip.lean`, `FootprintRoundtrip.lean`, `NamedAuthority/Roundtrip.lean`); updated `ManagedNixEvidence.lean`, `JointRealizationConsumer.lean`, `HydraWorkerMain.lean` (`58e3dbf8d`, `0666210e4`). |
| `C13-C` | `G1`, `G122`–`G124`, `G139`, `G144` | `done` (merged) | `campaign13/c13-c` / `850c06cda` | Total `PgHex.ofBytes`/`ofDigest` + `encodeDispatchDescriptorPg`; shared `readActivationBarrierRo` & `fallbackReplacementSql`; removed `Launch.lean`/`Cursor.lean` `NULL::bytea` fallbacks & dup `Cursor.lean` wrappers; `PgHex` policy helpers + `pg_catalog.decode`; `Transfer (grouped : Bool)`/`ChildHandle`/`TransferConfig`/`tryHistoricalLinks`/`observeLiveTransfer`/`Settlement` generalization/`Journal.scheduledFor`/`Managed.issueFor`; deleted `PostgresSql.readOnlyTx` (`23 files, +640/-541`, `4,072` jobs OK). |

### Campaign 13 Adversarial Review, Verification & Push
- Independent adversarial review (`27d19f93`): `PASS_WITH_FIXES` (`0 Blocker / 1 Major / 8 Minor`).
  - **Major #1 (`4f435b95f`):** Eliminated all 11 remaining `.toOption.getD "NULL::bytea"` silent fallbacks across `ResourceReserved.lean` (7), `Evidence.lean` (3), `Store.lean` (1), and `ManagedObservation.lean`.
  - **Minor #1 (`4f435b95f`):** Re-threw non-unmatched DB errors from `tryHistoricalLinks` in `Successor.lean`.
  - **Minor #4 (`4f435b95f`):** Deleted unused `ActivationBarrierSchema`.
  - **Minor #7 (`4f435b95f`):** Rejected `none` for `expectedBinding`/`operation` in authority-qualified `Start/Client.lean:decodeReplyFor`.
  - **Minors #3 & #5 (`f5aca036b`):** Moved `observeSingleTrigger` into `Journal/Group.lean`, dropped `import ...Managed` from `Journal/Group.lean` & `Journal.lean` (restoring `web-gateway` DSO isolation), delegated `Journal.scheduled` to `Journal.scheduledFor false`.
  - **`Roster.lean` (`0da90cc8a`):** Kept `Group.Config := TransferConfig true` at 4 fields (preserving `EvaluatorOutageProgress.lean` `diagnose.py` anchor and `GroupExpansion.lean`) and `Config` at 5 fields (preserving `ScheduledRoster.lean`).
  - *(Minor #2 `FootprintRoundtrip` composition queued in `C14-B`.)*
- Checks (100% PASS):
  - `task-29059` + `task-29087`: `LeanImports.lean --check`, fresh Blueprint (`{"apiStability":"unstable","errors":[],"htmlCacheEntries":1553,"manifestEntries":1553,"ok":true}`), `check-blueprint-graph.cjs` (`416` nodes, `24165` local reader links, `0` open obligations), `check-isolation.py` (`Checked 35 Lean executables and their consumers across 76 variants`).
  - `task-29115`: `.#checks.x86_64-linux.lean-laws` (all 5 shards), `cpu-policy`, `cpu-arbitration`, `hydra-design-manual`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`.
  - Hygiene: `0` `.lean` files `> 1,000` LOC, `0` runtime `Mathlib`/`Cslib`, `0` `sorry`/`admit`/`axiom`/`unsafe`.
- Commit: **`f5aca036b`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).


---

## Campaign 14 — `G8`, `G10`–`G13`, `G78`, `G125`–`G138`, `G140`, `G145`, & 100% SQLite Decoupling of `HydraSystemLaws`

Read-only `hydra-examples` check through `8b74e70`: confirmed Campaign 12 (`ca20fdf8d`) passed downstream setup (six attachments and both expansions), conditional replacement, and both revised supervisor runs on PostgreSQL 18.7; no new bugs (only the request #3 upgrade-boundary doc note queued for `C15-C` `Autoscaling.lean`).

| Shard | Items | Status | Branch / Commit | Notes |
|---|---|---|---|---|
| `C14-A` | `G8`, `G125`, `G132`, `G135`, `G136`, `G137`, `G140`-completion, `G145` | `done` (merged) | `campaign14/c14-a` / `53de760e3` | `33 files, +750/-398`; hoisted `GuardOutcome`/`replayOrGuard` to Mathlib-free `core-algebras`; deleted `ProposalRetirement.Coherent` + 4 coherence theorems; wired `AuthorityPromotion.{ConstrainedStep,MonotoneProjection}` across all 7 failover files; `RealizationRegistration.ensureBatch` + `BatchEnsure` aliases; Mathlib-free/JSON-free `StrictSortedBy` + indexed `alignTo`; `Coordinator.{RoutesM,BackendM,runM}` `[Monad m]`; `ExecutorDirectory` `PgHex`/`ServiceAddress`/positive `revision`; `Registry` `PgHex`/indexed `ensureBatchUsing`; shared `GrantProposalJournal.buildState` + strict `Sql.parseNat`; `parseUInt32Hex?` + `VerifiedPlan`; `WP.{of_except_ok,EIO.toBaseIO_ok}`. |
| `C14-B` | `G10`, `G11`, `G78`, `G126`–`G131`, C13 Minor #2 | `done` (merged) | `campaign14/c14-b` / `47fa0258e` | `22 files, +1,152/-432`; Mathlib-free/JSON-free `ShardAuthority/Types.lean` (moved to `HydraEvaluationApi` at integration for `check-isolation.py`) + `Registry` `abbrev`s; polymorphic `CausalAdmission.lean` w/ `Nat` defaults; $O(\text{slots}+\text{points})$ `PhaseAlignment.sweepSeries` + `sweepSeries_eq_map` + `Projection.lean`; shared pure `Journal` parsers + `{ b : ByteArray // b.size = 32 \| 64 }`; `WarmSQLite.GateMode` (JSON-free); `DirectObservation.{ReservedScope,BoundedBlob}`; `PhaseTelemetry.{Source,ProfileColumns}` (zero-FFI fix at integration); `Upload/Client` `HexDigest 32` + bounded `finishExtent`; `PhaseSampler.{SourceM,collectM}`; `FootprintRoundtrip.group_decodeRequest_encodeRequest`. |
| `C14-C` | `G12`, `G133`, `G134`, `G138`, `G140`-store | `done` (merged) | `campaign14/c14-c` / `6d7e3be35` | `18 files, +363/-218`; `ArtifactReceipt` abbrev, deleted `transferCaptured`, multi-output `SelectionReceipt`, multi-root `DerivationReplica` (preserving `"nix-cited-publication-bridge"`), `Retention.toPreparation`/`nixRetention`; hoisted `Hydra.Sql.decodeCanonicalJsonHex` + `casClassifySql`; `NamedDelivery` `HexDigest 32` + strict parsers; `NotificationsPostgres` `PgHex.parse identity (some 32)`; `StoreReplicaSQLite/Registry` `sqlBlob`/`decodeTextBlob`/local `isStrictSortedBy`. |
| `C14-D` | `G13` | `done` (merged) | `campaign14/c14-d` / `27ccd6997` | `44 files, +2,867/-2,656`; **100% SQLite decoupling of `HydraSystemLaws`** (`0` imports, all 8 SQLite deps dropped + 5 unused deps dropped from `system-laws/lakefile.toml`; 4 backend-neutral ports abstracted; SQLite proofs moved to `HydraQueueSQLiteLaws`); deleted 3 zero-theorem shims; folded 5 split files (all `≤ 858` LOC); relocated 7 of 8 single-package theorem files + `DistributedRefinement.lean` (`NativeTriggerRegistry.lean` deferred due to disjoint gRPC vs. PG sibling deps). |

### Campaign 14 Adversarial Review, Integration Fixes, Verification & Push
- Independent adversarial review (`83151a25`): `1 Blocker / 1 Major / 6 Minor`.
  - **B1 (fixed in `ebc33d147`):** Replaced unconstrained `∃ success` in `NamedDelivery/Publication.lean` with explicit `DispatchReadPort` parameter across `Issued`, `DispatchRead`, `Issued.dispatch`, `published`, `ScheduledMember`, `retainScheduled_direct`, and `delivered_sender` (`Grpc.lean`).
  - **M1 (queued as `G146` in `C15-D`):** Hoist backend-neutral queue ports into `HydraQueueLaws` and construct concrete SQLite adapter instances in `HydraQueueSQLiteLaws`.
  - **Minors (fixed in `ebc33d147`):** Removed duplicate `public import HydraWeb.Jobsets.Remote` in `History.lean:17`; tightened `ServiceAddress.ofAddress?` against whitespace/control chars; added `private mk ::` + `bytesDecoded` on `ReservedScope`; deduplicated `extraPaths` in `DerivationReplica.Origin.restoreRoots`. (`StrictSortedBy.ofArray` `lt_irrefl` queued as `G147` in `C15-D`.)
- Integration & build fixes (`ebc33d147`):
  - Removed 5 duplicate doc imports (`Evaluators.lean`, `Evaluation.lean`, `Stores.lean`).
  - Reconciled direct deps (`queue/sqlite-laws`, `directory/postgres`, `system-laws`, `planning/files`, `evaluation/laws`).
  - Dropped `hydra-lib-sql-sqlite` from `HydraPlanningFiles/PhaseTelemetry.lean` (using `Hydra.Hex.encode`) so `hydra-phase-forecast` remains zero-FFI.
  - Added `private nowMs`/`finish` wrappers in `PhaseSampler.lean` and updated `HydraPlanningLaws/Forecast/PhaseCollection.lean` (`2,186` jobs OK).
  - Moved zero-import `ShardAuthority/Types.lean` from `HydraEvaluationShards` into `HydraEvaluationApi` so `check-isolation.py` enforces `HydraEvaluationLaws` isolation (`2,592` jobs OK).
- Checks (**100% PASS**):
  - Check A (`task-29344` + `task-29376`): `LeanImports.lean --check` (all `8,405` Lake targets + standalone fixtures), fresh Blueprint (`{"apiStability":"unstable","errors":[],"htmlCacheEntries":1553,"manifestEntries":1553,"ok":true}`, `416` nodes, `24,165` links, `0` open obligations), `check-isolation.py` (`Checked 35 Lean executables and their consumers across 76 variants`).
  - Check B (`task-29345`, `--max-jobs 1`, `885` derivations): `.#checks.x86_64-linux.lean-laws` (all 5 shards), `cpu-policy`, `cpu-arbitration`, `hydra-design-manual`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`.
  - Hygiene: `0` `.lean` files `> 1,000` LOC (max modified `879` LOC in `CausalAdmission.lean`), `0` runtime `Mathlib`/`Cslib`, `0` SQLite in `system-laws`/`HydraElasticityPostgresLaws`/`HydraDirectoryPostgresLaws`, `0` `sorry`/`admit`/`axiom`/`unsafe`, `0` doc pins, all 4 `diagnose.py` anchors untouched.
- Diffstat (`f5aca036b..ebc33d147`): `119 files changed, +5,170/-3,756` excl. `lean-imports.json` (`120 files, +5,229/-3,819` total).

---

## Campaign 15 — `G14`, `G15`, `G141`–`G143`, `G146`–`G150`, Auto-Promote Fencing, Shared Subscribers Parity, & Live-PG18 `fencedBackend` Fix

Read-only `hydra-examples` check: still at `8b74e70` (no new upstream blockers; request #3 upgrade-boundary guidance added to `Autoscaling.lean`).

| Shard | Items | Status | Branch / Commit | Notes |
|---|---|---|---|---|
| `C15-A` | `G14`, `G141`, `G143`-gateway | `done` (merged) | `campaign15/c15-a` / `a71a599e4` / `5b3c811c2` | `19 files, +647/-264`; algebraic `PostgresRegistrySource`, `EvaluatorTopology`, `DirectRealization`, `ExecutionMode`, `StaticEndpoint`, `WorkerScope`, `RealizationBackend`; retired `validateRemoteModes` → `validateRuntimeModes`; `PostgresMode.bindingHex : PgHex`, `Evidence.identity : HexDigest 16`, `Hydra.Sql.parseNatIO`/`parseBoolIO`, `AttemptLogs.TerminalStatus`; applicative `SchemaObj` in `HydraWebGatewayMain.lean`. |
| `C15-B` | Shared Subscribers Parity | `done` (merged) | `be33902e8` | `HydraJobsetApi` (`SubscriberState`, `SubscriberEntry`, `BuildSubscribers`, `validSubscriberToken`, 4 routes/control/response codecs); `HydraWebLocal/{Parity,Http}.lean` (`Http.lean` `943` LOC); `HydraWeb/Jobsets/Remote/{Parity,SubscribersSQLite}.lean`; Perl UI (`GatewayParity.pm`, `Jobset.pm`, `jobset-gateway-parity.tt`, `jobset-gateway-run.tt` with `encode_json` & `HTML.escape`); `lean-tests/gateways/GatewaySharedSubscribers.lean`; `Roadmap.lean`. |
| `C15-C` | Auto-Promote, `G15`, `G142`, `G143`-sched/issuer, Docs | `done` (merged) | `campaign15/c15-c` / `f15042b4c` / `920fae562` | `36 files, +690/-350`; `discoverPromotionRequest?` + `HydraPostgresPromoteMain.lean` (`--auto-promote --fence-command CMD`) + PG18 `AutoPromoteFencing.lean`; consolidated 9 `nixos-tests/` verifiers into `hydra-check-suite` (`check-isolation.py`: `27` Lean exes / `68` variants); `HydraManagedWarmSetupPostgresMain.lean` `934 → 897` LOC (`recordHashedRecord`/`lookupHashedRecordRo`, strict `SchemaObj.fieldD`); `optOnce` + `Hydra.Sql.parseNat`/`parseUInt64` in `HydraSchedulerPostgresMain.lean`; applicative `SchemaObj` in `HydraManagedWarmIssuerPostgresMain.lean`; `Autoscaling.lean`/`Roadmap.lean`/`Evaluators.lean` updates. |
| `C15-D` | `G146`–`G150` | `done` (merged) | `campaign15/c15-d` / `ec0f9bf16` / `9942ed7ea` | `30 files, +1,614/-1,321`; hoisted 3 queue ports into `HydraQueueLaws` + 5 concrete SQLite conformance instances in `HydraQueueSQLiteLaws`; required `_lt_irrefl` in `StrictSortedBy.ofArray` + `O(n)` `checkArray` + swapped `StoreReplicaSQLite/Registry.lean`; hoisted `Hydra.Sql.{parseBool,parseBoolIO,parseCanonicalUInt64}`; replaced private `of_except_ok`/`toBaseIO_ok` with `Hydra.WP.*`; factored `WorkerDispatchWitness` & hoisted zero-SQLite `OpenPrefix.lean`/`Streaming.lean` into `HydraQueueLaws`. |

### Campaign 15 Adversarial Review, Live-PG18 Bug Fix, Verification & Push
- Adversarial review (`1cd0992f`): `PASS_WITH_FIXES` (`0 Blocker / 3 Major / 7 Minor`), all fixed in `be33902e8`:
  - **M1:** Serialized `withdrawSubscriberReason` (+ cancel) inside `store.atomically` (`HydraWebLocal/Parity.lean`) and `Std.Mutex Unit` (`SubscribersSQLite.lean`), propagating `.invalid` cancel errors.
  - **M2 + Minors:** Rejected duplicate `--fence-evidence`/`--fence-command`/`--interval`, disallowed `--auto-promote` with `--fence-evidence`, checked `systemId` in `observeWalTail`/`requireCaughtUpStandby`, verified `dynamicReq.candidate.writer == plan.request.candidate.writer` on `.pending`.
  - **M3:** Verified benign (`defaultParityQuery` returns `.notFound` before `overlay.subscribers?`).
  - **Minors:** `pg_catalog.decode('ff', 'hex')` (`PostgresMode.lean`), `Hydra.Sql.parseNat` (`PostgresCatalog.lean`), `Hydra.Sql.parseCanonicalUInt64` (`CatalogSql.lean`, `HydraSchedulerPostgresMain.lean`), `validSubscriberToken` UTF-8 byte & C1 control bounds, `notifications.isSome && !shards.isEmpty` (`Remote/Config.lean`), cross-shard test call sites (`ManagedNixEvidence.lean`, `NixpkgsReleaseJournal.lean`, `NamedResources.lean`).
- **Live PG18 bug caught & fixed in `AutoPromoteFencing.lean` + `HydraCompletionPostgres/Promotion.lean` (`be33902e8`):**
  - `AutoPromoteFencing.lean` omitted `recovery_target_timeline = 'current'` (PG18 defaults to `'latest'`); added it + stderr refusal assertions (Cases 1–3) + promoted gate release assertion (`writer = 'standby-b' AND epoch = 1 AND accepting`).
  - `checkFencedPromoted` required `Gate.parseState` to succeed even right after `pg_promote(true, 10)` and before `Gate.stageFencedCandidate` (when `gate = none && candidate.active == true`). Fixed `checkFencedPromoted` (`Option (Nat × Nat × Option Gate.Applied)`), `fencedFence` (idempotent fork-offset recovery when `gate = none && candidate.active`), `fencedReplay` (only `some .activated` is `.writer`), and `fencedActivate` (`openGate == some .activated`).
- Checks (**100% PASS**):
  - Check A (`task-29601`): `LeanImports.lean --check` (all Lake targets + standalone fixtures), fresh Blueprint (`{"apiStability":"unstable","errors":[],"htmlCacheEntries":1553,"manifestEntries":1553,"ok":true}`, `416` nodes, `24,164` links, `0` open obligations), `check-isolation.py` (`Checked 27 Lean executables and their consumers across 68 variants`).
  - Targeted local build: `@hydra-lib-completion-postgres`, `@hydra-lib-completion-postgres-laws`, `@hydra-postgres-promote` (`1,851` jobs OK) + `AutoPromoteFencing.lean` `-DwarningAsError=true`.
  - Check B (`task-29694`, `--max-jobs 1`): `.#checks.x86_64-linux.lean-laws` (all 5 shards incl. `AutoPromoteFencing.lean` and `GatewaySharedSubscribers.lean`), `cpu-policy`, `cpu-arbitration`, `hydra-design-manual`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`.
  - Hygiene: `0` `.lean` files `> 1,000` LOC (max modified `970` LOC in `SQLiteHeldProgress.lean`), `0` runtime `Mathlib`/`Cslib`, `0` SQLite in `system-laws`/`HydraElasticityPostgresLaws`/`HydraDirectoryPostgresLaws`, `0` `sorry`/`admit`/`axiom`/`unsafe`, `0` doc pins, all 4 `diagnose.py` anchors untouched.
- Commit: **`be33902e8`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).
- Diffstat (`ebc33d147..be33902e8`): `102 files changed, +3,664/-1,975` (`101 files, +3,642/-1,962` excl. `lean-imports.json`).
- All register items **`G1`–`G150`** marked resolved.

---

## Campaign 16 — Final Project-Wide Reviews (`2d7e82797..be33902e8`) & Hardening

Two parallel read-only final reviews per `docs/manual/HydraDocs/Review.lean`:
- **Independent Reviewer (`fe4d583a`):** `PASS_WITH_FIXES` (`0 Blocker / 1 Major / 7 Minor / 8 Follow-up`). Verified 195 unique packages / 175 unique libs, 1,107/1,107 manifest entries, 0 services importing `*Laws*`, 0 `api`/`core` importing `implementations/`, Mathlib-free substrates clean, 0 concrete `/nix/store/` or SHA pins, 416 `lean :=` attachments all `≤ 3` symbols, 273 `:::theorem` blocks with 0 non-theorems, legacy Rust intact.
- **Adversarial Reviewer (`dcd452fb`):** `PASS_WITH_FIXES` (`1 Blocker / 6 Major / 7 Minor`). Verified 0 `sorry`/`admit`/`axiom`/`unsafe`, 0 files `> 1,000` LOC (max `999`), 0 runtime `Mathlib`/`Cslib` in services, 0 SQLite imports in `system-laws`/`HydraElasticityPostgresLaws`/`HydraDirectoryPostgresLaws`, 0 doc pins, 4/4 `diagnose.py` anchors intact, `NamedDelivery/Publication.lean` `DispatchReadPort` sound, G146 `sqliteStorage` non-vacuous, `WP/ST.lean` clean, all dependent-type carriers sound.

### Fixes Shipped in `b7ada75e5`
- **Dependent `FenceAttestation` & preflight (Adversarial B1, M2–M4; Independent M2, F10–F11):**
  - Added `FencePayload`, `FencePayload.matchesPlan`, and private-constructor `FenceAttestation (plan : Plan)` in `HydraCompletionPostgres/Promotion.lean` (+ `Gate.fenceEvidenceQuery`), with proofs `systemId_eq`, `expected_route_eq`, and `operation_eq` in `HydraCompletionPostgresLaws/Promotion.lean`.
  - Replaced `Option Gate.Applied` with `PromotedGate` sum + existing `fence_evidence` guard; added `preflightFencedStandby` run before fencing; hardened `validFenceEvidence` (`"timed out"`, `"connection refused"`, `'\x00'`) while keeping `EvaluatorOutageProgress.lean` untouched.
  - Hardened `HydraPostgresPromoteMain.lean`: direct-exec CLI-only `--fence-command PROG` (no `/bin/sh -c`, no `config.fenceCommand`), startup `\x00`/conflict/duplicate-flag validation, removed dup `WalTailStatus`; updated `AutoPromoteFencing.lean` (`IO.setAccessRights`, Cases 1–4 + wrong-epoch) and `Roadmap.lean`.
- **JSON-free `ReplyPlain` split (Independent M3–M4; Adversarial M13f):**
  - Split `HydraSqlApi/ReplyPlain.lean` out of `Reply.lean`; switched `HydraCompletionSql/Codec.lean` to `ReplyPlain` (making `WarmSQLite.lean` & `Codec.lean` 100% transitively JSON-free) and aliased `parseBoolIO := Hydra.Sql.parseBoolIO`; added explicit `import HydraSqlApi.Reply` in `HydraCompletionSQLite/ResourceReserved.lean`; guarded empty `claimants` in `WarmSQLite.enroll`.
- **Gateway pagination, subscriber concurrency, & Perl auth (Independent M1, M6, M7, F14; Adversarial M5–M7, M10, M12):**
  - Exported JSON-free `subscriberBuildKey` and `BuildSubscribers.mkCanonical` in `HydraJobsetApi/Service/Types/Parity.lean`; tightened `ParityControl.valid` (trimmed `source`, `validScopeSegment` usernames).
  - Paginated `collectCatalogRuns` in `HydraWeb/Jobsets/Remote/Parity.lean`.
  - Moved `hooks.run`/`hooks.cancelBuildEntry` outside `store.atomically` with `cancellingSubscribers` in `HydraWebLocal/Parity.lean`.
  - Added durable `hydra_gateway_subscriber_cancels` marker and `.invalid`/`.conflict`/`.unsupported` propagation in `SubscribersSQLite.lean`.
  - Added constant-time `HYDRA_GATEWAY_ADMIN_TOKEN` check when `HYDRA_WEB_PUBLIC_ORIGIN` is set in `Root.pm` (+ `gateway-parity.t` tests); switched `GatewayParity.pm` and `Jobset.pm` to `JSON::MaybeXS->new(canonical => 1)->encode`.

### Final Verification & Push (`b7ada75e5`)
- **Check A (`task-29814`):** `LeanImports.lean --check` (all Lake targets + standalone fixtures), fresh Blueprint (`416` nodes, `24,164` local reader links, `0` open obligations, `errors: []`, `ok: true`), `check-isolation.py` (`27` Lean executables across `68` variants) **PASS**.
- **Check B (`task-29823`, `--max-jobs 1`):** `.#checks.x86_64-linux.lean-laws` (all 5 shards), `cpu-policy`, `cpu-arbitration`, `hydra-design-manual`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl` **PASS**.
- **Hygiene:** `0` JSON imports in transitive closures of `WarmSQLite`, `Codec`, `ReplyPlain`, `Types.Parity`; `0` diff on all 4 `diagnose.py` anchors; max modified file `714` LOC; `hydra-examples` (read-only) remains at `8b74e70`.
- **Commit:** **`b7ada75e5`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).
- **Diffstats:**
  - Campaign 16 (`be33902e8..b7ada75e5`): `20 files changed, +602/-388`.
  - Cumulative Campaigns 12–16 (`2d7e82797..b7ada75e5`): `305 files changed, +17,460/-9,115` (`304 files, +17,351/-9,018` excl. `lean-imports.json`).
- **Remaining optional follow-ups (documented, non-blocking):** `HydraSqlApi.Tx` legacy `asTransaction.toWrite` runtime guard; transitive SQLite reachability in 7 `system-laws` modules via web gateway; `StrictSortedBy` reuse for joint outputs; retiring 6-line `OpenPrefix`/`Streaming` re-export shims; extracting shared Perl/TT publication diagnostics partial; cryptographically signed fence attestations for multi-host HA.

---

## Campaign 17 — Denotational Derivation & Subtractive Collapse (`b7ada75e5..b567dd8ef`)

First strictly subtractive derivation campaign (`packages/` + `services/` LOC reduced **`219,855` → `216,530`**, **`-3,325` net LOC**: `impl/api: -888`, `services: +0`, `laws/proof: -2,437`; `59 files changed, +3,219/-6,542`):

| Shard | Commit | Scope | Net Δ LOC |
|---|---|---|---|
| `C17-A` | `3d9a53ccc` | Runtime `HydraTransport/Proto/Schema.lean` (`MessageIso.encode`/`.decode`), converted all 64 singular-field protobuf messages across 13 `Generated`/`Wire`/`StartWire` files, shrunk `Roundtrip`/`FootprintRoundtrip`/`Observation/Core`. | `-1,668` |
| `C17-B` | `479457351` | Generalized `(ε, σ)` proofs to `HydraFoundationProof/WP/ST.lean` (`EIO`/`BaseIO` specialized to 1-line delegations, keeping `EIO.wpInst`/`BaseIO.wpInst` keyed for `vcgen` discrimination-tree compatibility); tightened `WP/Tactic.lean`. | `-624` |
| `C17-C` | `af4a94880` | Shared `RawSql` (`Notifications`), `RegistrySqlDialect.mkRegistry` (`Registry`), and JSON-free `mkBasicStore`/`mkGuardedStore`/`readEvidencedUsing` (`CompletionSql`); derived SQLite/Postgres adapters & laws. | `-622` |
| `C17-D` | `7b1182bff` | Unified `ManagedWarm` (`nextPageBatched`, `deliverTransfer`), factored `Reconcile` (`repairCheckpoint`/`stageCheckpoint`), `Successor/Selection`, `QueuePostgresLaws`, and tightened 4 session files (all 4 `{session_fsm}` inductives intact). | `-392` |
| Integration + Review + Fixes | `b567dd8ef` | Split `ProtoSchema.lean` + `ProtoSchema/MessageIso.lean`; flipped `AuthorityReply.encode := AuthorityReply.iso.encode`; fixed `Upload/Core.lean`, `Resolve.lean`, `RegistrationAdmission.lean` (`@[expose]` on `RegistrySqlDialect.byInvocationUsing`); applied review `90ad7a0a` Minor #1–#4 (deleted orphaned `resolve`, `basic_store_queries`, `encodeSchema_size_le_self_cons`; tightened `singleStep` local guards in `ManagedWarm.lean`); removed 6 duplicate `@[grind =]` attributes in `WP/ST.lean` eliminating 56.5s `whnf` timeouts in `Successor.lean`; replaced `priorBatchStatement` with `NamedEvaluationMaterialization.priorNamesStatement` routing through `snapshotQuery` (fixing `NamedAdmission.lean:3274` caught by Check B and cutting 35 more lines). | `-19` net (incl. split & docs) |

- **Independent & Adversarial Review (`90ad7a0a`):** `PASS_WITH_FIXES` (`0 Blocker / 0 Major / 5 Minor`). All 64 converted protobuf messages verified byte-for-byte wire-compatible. Minor #5 (`ScalarKind.toStrict?` total, `inferInstanceAs` for `EIO`/`BaseIO` WP) tracked for follow-up.
- **Verification (100% PASS):**
  - Check A (`task-30088`): `LeanImports.lean --check`, fresh Blueprint (`416` nodes, `24,164` links, `0` open obligations, `errors: []`, `ok: true`), `check-isolation.py` (`27` Lean executables across `68` variants).
  - Check B (`task-30173`, `--max-jobs 1`): `.#checks.x86_64-linux.lean-laws` (all 5 shards incl. `hydra-lean-laws-postgres-named`), `cpu-policy`, `cpu-arbitration`, `hydra-design-manual`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`.
  - Hygiene: `0` `.lean` files `> 1,000` LOC, `0` `sorry`/`axiom`/`unsafe`/tactic-`admit`, `diagnose.py` anchors untouched.
- **Commit:** **`b567dd8ef17c621059e14f7be46d0003f95482ff`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).

---

## Campaign 18 — Wave 0 + Wave 1: Unlock Tooling, Prune Dead Law Surface, Retire 5 Hollow `-laws` Packages, & Build Wave 2 Infra (`b567dd8ef..bd59ae7d0`)

First Wave 0 + Wave 1 execution of the full-codebase Carbon denotational derivation audit (`233,895 → 227,543` total Lean LOC, **`-6,352` net Lean LOC**: `packages+services` `216,530 → 210,255` [`-6,275`: `impl/api/core/session` `115,535`, `services` `6,113`, `laws/proof/system-laws` `88,607`], `docs/manual` `17,365 → 17,288` [`-77`]; `177 files changed, +1,356/-7,975`, charging `+~750` LOC of new Wave 2 `Config/Derive`, `ServiceCli`, `PureStep`, and `Mutex` infrastructure).

| Shard / Step | Commit | Scope | Net Δ LOC |
|---|---|---|---|
| Step 1 (Prep) | `91d03caf1` | Unlocked `Aesop`, `Cli`, `Qq`, and runtime `Cslib` in `packaging/LeanImports.lean`, `packaging/lean/prebuilt.nix`, and `scripts/check-isolation.py`. | `+4` |
| `C18-A` | `ae270b042` | `docs/manual/**`: upgraded `FormulaTeX`, `SessionData`, `Exchanges`, `SourcePages`; removed false Mathlib/`TreeMap` ban & alias mandate; dropped 25 `._4` tuple pins & 12 concrete adapter imports; fixed deployment `uses`, 16 empty headings, raw slugs; unpinned Step-3 deletion targets & 5 hollow `-laws` packages (`416 → 411` Blueprint nodes). | `-107` |
| `C18-B` | `7af9d3b77` | Compute/storage/gateways/elasticity/delivery/directory/Nix-CLI `-laws`: deleted `FootprintRoundtrip.lean`; pruned `PostgresHostGroup` (`-499`), `HydraPlacementRpcLaws` empty `vcgen` sections & dead error inductives keeping Option C `SnapshotUpload` intact (`-216`), `GrantAuthorization` (`-145`), `CompletionPostgresLaws` (`-150`), `Coverage` (`-111`), `Positive` (`-73`), `JointExecution`/`RetentionRelease` (`-105`), `UsageWindow` (`-43`), empty shells; relocated `ManagedRetention` runtime to `HydraCompletionSQLite/ManagedRetention.lean` (67-line proof shim kept). | `-2,418` |
| `C18-C` | `ed152fd75` | Control queue/registry/admission `-laws` & `system-laws`: deleted `GroupEvaluationBudget.lean` & `GroupExpansion.lean`; pruned `RegistrationService.lean` (`-336`), `ShardAuthority/Refinement.lean` (`-252`), `StandingEvaluation`, `Roster/Selection`, `SQLiteHeldProgress` dup, empty shells. | `-1,661` |
| `C18-D` | `323124891` | `packages/foundation/{core,proof}/**`: added `Config/Derive.lean` (`StrictFromJson`, `HasTupleIso`, `EnumBijection`, `decideExcept`, `refineExcept`), `ServiceCli.lean` (added `Cli` to `packages/foundation/core/lakefile.toml`), `PureStep.lean` + `Mutex.lean` (`runPureStep`, `mutexRunPureStep`, zero duplicate `@[grind =]`). | `+660` |
| Step 3 + Review Fixes | `bd59ae7d0` | `git rm` 20 unpinned dead files; pruned `BuildIngress.TransportRefinement`, `Hydra.Demand.Shared`, `Segment.reopenCpu_audited`; retired all 5 hollow `-laws` packages (`hydra-lib-{planning-systemd,delivery-files,delivery-rpc,delivery-sqlite,directory-postgres}-laws`; `lake-manifest.json` `214 → 209`); pruned 4 unused `[[require]]` deps; synced `Verification.lean:337`; regenerated `packaging/lean-imports.json`; applied all review `cae6795b` fixes. *(Kept `RemoteJobset.lean` and `ReportMaterialization/Derivation{,/Query}.lean` in place per `check-isolation.py:200` and `PositiveDiscovery` dependency.)* | `-3,102` |

- **Independent & Adversarial Review (`cae6795b`):** `PASS_WITH_FIXES` (`0 Blocker / 6 Major / 3 Minor`). All findings fixed and verified:
  - Restored `RegistrationResult`/`Registration` in `HydraRegistryLaws/StandingEvaluation.lean` (`Interfaces.lean:167`).
  - Replaced `FromJson` fallback in `Config/Derive.lean` with `StrictJsonField` + explicit scalar/container `StrictFromJson` instances (recursive strictness; required `Lean.Json` fails when omitted; range-checked `UInt16`/`UInt32`) and added `checkDerivableStructure` rejecting parameterized/`extends`/dependent/`Prop`/private-field structures (`ALL REVIEW REPROS PASSED`, `403 jobs`).
  - Hardened `ServiceCli.lean` `SafeAbsPath` against `..` components and ASCII control characters.
  - Restored `FormulaTeX.lean` `Fin`/`Subtype`/dependent-parameter guards and `appArg!.isFVar` (deduplicated symbol list); updated `FormulaTests.lean`.
  - Expanded `Exchanges.lean` `canonicalProtocols` to all 26 `Hydra.Protocol.*` exchanges cited in `lean :=` links.
  - Added duplicate-state/empty-label checks in `SessionData.fromTable`; fixed `StrictJson → StrictFromJson` in `LibraryReuse.lean:234`; aligned `check-isolation.py:929-933` comment/error message with non-direct reader check.
- **Verification (100% PASS):**
  - Check A (`task-30491` + `task-30511`): `LeanImports.lean --check` (`8,360 / 8,360`), fresh Blueprint (`411` nodes, `23,871` local reader links, `0` open obligations, `errors: []`, `ok: true`, all 26 canonical protocols enforced), `check-isolation.py` (`27` Lean executables across `68` variants).
  - Check B (`task-30517`, `--max-jobs 1`, `1,091` derivations, `21m43s`): `.#checks.x86_64-linux.lean-laws` (all 5 shards), `cpu-policy`, `cpu-arbitration`, `hydra-design-manual`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`.
  - Hygiene: `0` `.lean` files `> 1,000` LOC under `packages/`/`services/`; `0` new `sorry`/`axiom`/`unsafe`/tactic-`admit`/`native_decide`; `clients.pure` strictly `Init`-only; `0` patches to `lean-grpc`.
- **Commit:** **`bd59ae7d0013ab9e2772a350d5f50fe14c098013`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).


---

## Campaign 19 & 19R — `ProtoSchema` v2, Isolated `Cli` Group, Verified `TransitionTable`s, `FormulaTeX`, & Full Adversarial Remediation (`bd59ae7d0..da46767d2`)

Total Lean LOC: **`227,543 → 226,313` (`-1,230` net vs C18; `-7,582` net vs C17 `b567dd8ef` `233,895`)** across `1,090` Lean files (`packages+services`: `210,911` [`impl/api/core/session`: `116,438`, `services`: `5,147`, `laws/proof/system-laws`: `89,326`], `docs/manual`: `15,402`, `0` files `> 1,000` LOC; `145 files changed, +6,757/-7,935` vs `bd59ae7d0`; `290 files changed, +7,024/-14,821` vs `b567dd8ef`).

### Highlights & Remediation (`adversarial_review_c18_c19_plan_vs_actual.md`)
- **Transport / Protobuf / gRPC:** `ProtoSchema` v2 + `deriving ProtoMessage` across 13 `Generated`/`StartWire`/`UploadGenerated`/`Wire` files (`jobset_control.proto` synced with `InspectListener`/`DrainListener`; 4 dead `*Batch`/`ResourceVector` structs removed); `WireEntry.schema` `emitDefault := true` (`TriggerRegistryGateway.py:370` fixed); `Strict.FieldKind.bool`, `Strict.readBool`, `maxLen64`, raw-slice `Strict.decodeStrict` across `BuildIngress/Receive.lean`, `PlacementRpc/Grpc.lean`, `EvaluationRpc/Grpc/Client.lean`, and `JobsetRunRegistry/Grpc.lean` (vacuous `canonicalVarint?` removed); `Strict.readUInt32` preserves proto3 zero-padded 10-byte varints (`WorkerCompletionEcho.lean`) while rejecting `>= 2^64` overflow; `ScalarKind.lookupField` `.bool` uses `fieldUInt64?` and `.text` uses `String.fromUTF8?` with `validateSchemaFields` duplicate/UTF-8 checks; `ProtoSchema.lean` split (`431` + `DecodeStrict.lean` `827` LOC); `ChallengeEchoSpec` + `serveSingleFrameUnary` wired across `Baseline/Grpc.lean` & `Footprint.lean`; dead helpers deleted (`ScalarKind.toStrict?`, `encodeRepeated`, `decodeRepeated`, `ProtoMessage.decodeCanonical`, `ProtoMessage.decode_encode`, `callInvokedUnary`, `NonceClientSpec`).
- **Foundation, Packaging & Services:** `cli`-mirrors-`batteries` subset override in `packaging/lean/prebuilt.nix` (`hydra-phase-forecast` links only `libhydra-lean-cli.so`, zero `libhydra-lean-mathlib.so`) + `libhydra-lean-cli.so` vs `libhydra-lean-mathlib.so` disjointness check in `scripts/isolation.nix`; runtime `Cslib`/`Aesop`/`Qq` ban restored in `packaging/LeanImports.lean` and `len(readers) != 1` restored in `scripts/check-isolation.py`; `HydraFoundation.PureStep` moved to runtime `packages/foundation/core` (`Init`/`Std`-only, `EIO ε` + `IO`) with `@[spec]` lemmas in `HydraFoundationProof.PureStep`; `package.nix` `runtimeEnv` + flag/env-aware `extractLeadingTools` (incl. `m-C1a`/`m-C1b` fixes); all 8 no-op service shims removed + 7 unused `hydra-lib-foundation-io` requires pruned; `EndpointAddr` IPv6 `ToString` + `Inhabited`, pure-`Init` `SafeAbsPath`; `Config/Derive.lean` dead helpers deleted, `UInt64.{lt,le}_iff_toOrderedInt64_{lt,le}` proved, `StrictFromJson` field defaults / `Option (Option α)` / canonical decimal `UInt64` / NUL-free `FilePath` / multi-type deriving / `toKebabCase` fixed; `HydraWebLocal/Http.lean` `998 → 937` LOC (direct constructor `Method` matching) & `Pipeline.lean` `import all Std.Http.Server.Connection` deleted.
- **Storage, Directory & Blueprint Truthfulness:** `Std.ExtTreeMap` in `ResourceReservation` (`Binding.encode` → `CanonicalCharges.ofArray`) & `ExecutorDirectory` (`deriving DecidableEq`); `HydraDocs/Diagrams/SessionData.lean` rebuilt **all 15/15** `TransitionTable`s from typed constructor witnesses with kernel `*_states_cover` & `*_transitions_cover` theorems (dead `extract`/`session_fsm` deleted); `FormulaTeX.lean` supports `Fin`/`Subtype`/`ClosureOperator`/`MonoidHom` with explicit domain hypotheses, `isClass?`, and `DFunLike.coe`; restored & pinned `GroupEvaluationBudget.lean`, `GroupExpansion.lean`, 5 `HostGroupActivation` theorems in `PostgresHostGroup.lean`, and 2 `fencedPromotionAdmissible` theorems in `Promotion.lean`; deleted uninhabited `Visit.Port`; restored `Autoscaling.lean` operator CLI table & `Minimal configuration (` JSON block (`GroupHostConfigDoc.lean`); restored `Protocols.lean:437` open-scope caveat and `(tags := "open-obligation")` on 2 claims (`415` Blueprint nodes, `23,651` local reader links, `2` honest open obligations).
- **Independent Adversarial Recheck (`Review.lean` Step 3):** Slice 1 (`c3323b5f`): **PASS**; Slice 2 (`9dccc452`): **PASS** (35 `#guard` assertions, standard axioms only); Slice 3 (`e7a9dbab`): **PASS**.
- **Verification (100% PASS):**
  - Check A (`task-30966` + `task-31019`): `LeanImports.lean --check` (`8,373 / 8,373` + standalone fixtures), fresh Blueprint (`ok: true`, `415` nodes, `23,651` links, `2` open obligations), `check-isolation.py` (`27` Lean executables across `68` variants).
  - Check B (`task-31099`, `--max-jobs 1`): `.#checks.x86_64-linux.lean-laws` (all 5 shards incl. `TriggerRegistryGateway.py`, `GroupHostConfigDoc.lean`, `WorkerCompletionEcho.lean`), `cpu-policy`, `cpu-arbitration`, `hydra-design-manual`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`.
- **Commit:** **`da46767d27ff93d5b35275ccc3f2b09fbc0a6553`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).

---

## Campaign 20 — Foundation Derivings, `@[proto_tags]`, Blueprint `415 → 171`, Service Orchestrator Extractions, & Full Verification (`da46767d2..5bf61823b`)

Total Lean LOC (`packages+services+docs/manual`): **`226,313 → 218,427` (`-7,904` net across `packages+services+docs/manual`; `-7,907` net across all `*.lean` vs `da46767d2`, `128 files changed, +4,716/-12,620`; `-15,468` cumulative vs post-C17 `b567dd8ef` `233,895`)**:
- `packages+services`: **`210,529`** (`impl/api/core/session`: `118,864`, `services/`: **`2,462`** [down from `5,147`], `laws/proof/system-laws`: `89,203`) across `1,038` `.lean` files (max file `973` LOC: `SQLiteHeldProgress.lean`, `0` `> 1,000` LOC).
- `docs/manual`: **`7,898`** (down from `15,402`, **`-7,504` / `-48.7%`**); Blueprint claims **`415 → 171`** (`118 :::theorem` + `53 :::definition`, `0` non-theorems on `:::theorem`, `2` honest `open-obligation` claims).
- Total across all `1,348` `.lean` files (incl. `lean-tests/`, `nixos-tests/`, `examples/`, `packaging/`): `295,775` LOC.

### Why Wave 1–2 Landed at `-15.5k` Cumulative Instead of Carbon's `-48k` Desktop Estimate
- All 38 `HydraSystemLaws` files (`15,637` LOC) remain actively cited by the `171` consolidated Blueprint claims and/or `lean-tests/`; deleting sole safety proofs of live `services/`-reachable modules was rejected per our strict over-pruning rule.
- Domain `*Session` modules (`9,044` LOC) already delegate proofs to `HydraSessions` while retaining distinct domain phase inductives required by `Protocols.lean` and `SessionData.lean`'s 15 kernel-covered `TransitionTable`s.
- The remaining multi-thousand-line structural reductions sit in **Wave 3** (`MonadSqlTx` binary-param FFI replacing duplicate PL/pgSQL + SQLite `TEMP TABLE` engines, numeric `UInt64.toOrderedInt64` cursors, `SingletonPin`, `TicketedHandoff`, structured `SQLSTATE` `HydraError`, Option C ~80-LOC pure `ExtTreeMap` Mealy `SnapshotUpload`, Lean/FFI fault-injection mock) and **Wave 4** (pure `StateM`/`PureStep` transition cores + twin SQLite/Postgres `*Laws` collapse).

### Summary of Changes
- **Foundation & Proto/gRPC:** `StrictToJson`, `JsonEnumCamel` (with `EnumBijection`) in `HydraFoundation/Config/Derive.lean`; structure-level `@[proto_tags]` / `@[proto_emit_defaults]` attributes + wire-type and `UInt32.size` validation in `validateSchemaFieldsGo`; `CanonicalCodec.ofProtoMessage(_roundtrip)` and `ChallengeEchoSpec.call_ok`. Scrubbed all `0`-caller Step 1 helpers.
- **4 Disjoint Shards:**
  - `C20-A`: Blueprint `415 → 171` (`-7,504` LOC in `docs/manual`), decoupled `HydraSystemLaws` from `StdHttpBridge` and `HydraEvaluationNixCacheLaws.Profiles`.
  - `C20-B`: Pure Kubernetes `PatchPlan` + `planPatch_spec`, factored `HostBlockingReason`, `ExecutionAuthority/Core` `PureStep`, tightened `CompletionSession`/`Visits`/`History`/`Release`/`Subscribers`.
  - `C20-C`: 4 `ChallengeEchoSpec` clients, 7 `@[proto_tags]`/`@[proto_emit_defaults]` wire structs, `DispatchCodec` repeated-bytes delegation, `CanonicalCodec.ofProtoMessage_roundtrip`, `BuildIngress/Grpc` `build_read` collapse.
  - `C20-D`: 9 service orchestrator extractions into owning `packages/` libraries (`services/` `5,147 → 2,462` LOC; `HydraSchedulerMain.lean` kept out of `hydra-lib-queue-sqlite` to preserve isolation), `JsonEnumCamel`/`StrictFromJson`/`StrictToJson` across 5 modules.
- **Step 3 Scrub & Post-Review Integration Fixes:** Retired `StdHttpBridge.lean` (single shared `Hydra.Web.Http.Observation.bodyData`) and `HydraEvaluationNixCacheLaws/{InputStaging,Profiles}.lean`; pruned 20+ unused `lakefile.toml` `[[require]]` entries; refactored 3 pure `Std.Mutex State` transitions in `HydraWebLocal/Jobsets.lean` onto `Hydra.mutexRunPureStepEIO` so `hydra-direct-gateway` and `hydra-web-gateway` share identical `hydra-lib-foundation` and `hydra-lib-jobset-api` slices; synced `scripts/check-manual-layout.py` to `.katex-base` and `session_table`; restored exact `"workerLocality.accounting must be perOffer or perStore"` error in `HydraQueueSQLite/DurableQueue/Config.lean` caught by `WorkerLocality.py:375`.
- **Independent Adversarial Plan-vs-Actual Review (`adversarial_review_c20_plan_vs_actual.md`):** Reviewer 1 (`b71cc176`) **`PASS`**, Reviewer 2 (`a8b0ab0d`) **`PASS`**, Reviewer 3 (`84785f91`) **`PASS`**.
- **Verification (100% PASS):**
  - Check A (`task-31635`): `scripts/check-isolation.py` (`27` Lean executables across `68` variants), `LeanImports.lean --check`, `vbp check` (`ok: true`, `675` entries), `check-blueprint-graph.cjs` (`171` nodes, `11,204` local reader links, `2` open obligations), max file `973` LOC, `0` banned Lean tokens added.
  - Check B (`task-31644` + `task-31737`, `--max-jobs 1`): `.#checks.x86_64-linux.lean-laws` (all 5 shards incl. `nix-integration`, `postgres-named`, `postgres-core`, `control-sqlite`, `core`), `cpu-policy`, `cpu-arbitration`, `hydra-lean-interface-client`, `hydra-design-manual`, `hydra-design-manual.tests.layout`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`.
- **Commit:** **`5bf61823bc8e835eac77426d8f8daf7f40a42386`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).

---

## Campaign 21 (Wave 3A) — `Sql.Session` FFI, Option C `SnapshotUpload`, Numeric Cursors, `HexBytes` & `PostgresHost` Collapse (`5bf61823b..3e9d71e8b`)

Total Lean LOC (`packages+services+docs/manual`): **`218,427 → 218,888` (`+461` net; `97 files changed, +2,445/-1,919` across `*.lean`, `124 files changed, +2,745/-2,070` overall — Wave 3A lays shared binary-param FFI, `Session`, `TicketedHandoff`, `StoreUri`, and session-pinned transport substrates for Wave 3B reductions)**:
- `packages+services`: **`210,990`** (`impl/api/core/session`: `119,434`, `services/`: **`2,462`**, `laws/proof/system-laws`: **`89,094`** [`-109` vs C20]) across `1,036` `.lean` files (max file `973` LOC: `SQLiteHeldProgress.lean`, `0` `> 1,000` LOC).
- `docs/manual`: **`7,898`** (`59` files); Blueprint **`171` nodes, `11,204` local reader links, `2` honest `open-obligation` claims**.
- Total across all `1,346` `.lean` files (incl. tests/examples/packaging): `296,300` LOC.
- **Zero patches** to `lean-grpc` or `packaging/lean/dependencies.nix`. `/home/connorbaker/Packages/hydra-examples` untouched (pre-existing dirty tree at `c7cba24`).

### Summary of Changes
- **Shared Substrates:** `postgres_ffi.c` (`hydra_pg_query_cells_prepared`) & `sqlite_ffi.c` (`hydra_sqlite_query_cells_params`, `strdup_sqlite_err` `[SQLITE_ERRCODE N]`, `SQLITE_NOMEM` check), `HydraSqlApi/Contention.lean` (`extractSqliteErrcode` trailing tag, `classifySqliteErrcode`), `HydraSqlApi/Session.lean` (universe-polymorphic `ConnTx`/`Session`), `HYDRA_TEST_SQLITE_FAULT` (strict parser + `.writeNew` marker, `sqlite3` `fileName` gate preserved), `HydraFoundationAlgebras/TicketedHandoff.lean` (pure `Init`), `HydraNixApi/StoreUri.lean` (`binaryCacheSelector`), `Expected.acceptsEvidence`, `withSchemaLockSql`, `Hashable Hydra.Hex.HexBytes`.
- **Option C `SnapshotUpload`:** `Std.ExtTreeMap` `Lifetime.Entries`, folded `Upload/{Delivery,Server,Table,Transaction}.lean` into `Upload.lean` + `Upload/Read.lean`, `IO.monoMsNow` kept inside mutex (restored `Server.Applied`/`beforeEdit`/`applied` + `Upload.advances`), session-pinned DNS (`UnaryEndpoint.callCheckedSelectingBefore`/`callCheckedSocketBefore` + `Client.openSessionEndpoint`), `Upload.configuredPlanner` gated on `size > requestBytes` (and `Finish` fits) wired into `HydraWeb/Bootstrap.lean` and `GroupFleet/{Config,Runtime}.lean`, `checkConfiguredPlanner` regression test in `PlacementUpload.lean`.
- **`GroupEvaluationBudget` & `EvalJournal`:** Interactive `ConnTx` transactions under `FOR UPDATE` running pure `GroupEvaluationBudget.State.*` (mutating PL/pgSQL `DO` blocks & GUCs removed; `Postgres.Service` threaded everywhere incl. `Reconciler/Runtime.lean` `.autoRoute`), `TicketedHandoff` wired into `Reconcile.lean`; interactive `ConnTx` path in `HydraEvaluationPostgres/{Journal,Protected}.lean` (PL/pgSQL fallback retained for raw-`Transaction` callers); SQLite `ordinal`/`next_ordinal` migrated to `INTEGER` with `pragma_table_info` guard (`matchesIntegerOrdinals`) and `checkOrdinal` bounds across all 9 entrypoints.
- **Numeric Cursors, `withSchemaLockSql`, `HexBytes` & `PostgresHost` Collapse:** Numeric ordering across `HeldPage`/`ResourceReserved` (PG & SQLite), `Recovery.unsettledSQLite`, `NamedEvaluationMaterialization/Journal.lean`, `Managed/Codec.lean` (`positionLt`), and `Sealing.lean`; `withSchemaLockSql` across DDL sites (fixed nested `DO` in `PostgresMode.lean` and `COLLATE "C"` escaping in `GrantProposalJournal.lean`), parameterized `HydraStoreReplicaSQLite/Registry.lean` (`PRAGMA journal_mode = DELETE;` before `BEGIN IMMEDIATE`); `Hydra.Hex.randomHex 16` / `isLowerHex 32` / `SystemdUnit`, `HexBytes` `nextToken` across both SQLite & Postgres `Reconciler/Config.lean` (`ProducerBinding` reverted to `Array Nat` pending paired Wave 3B migration with `RemoteEvaluationWork.Descriptor`); `WarmPool/PostgresHost.lean` folded into `GroupFleet/{Config,Runtime}.lean`.
- **Independent Adversarial Plan-vs-Actual Review (`adversarial_review_c21_plan_vs_actual.md`):** Reviewer 1 (`68d63e82`) **`PASS`**, Reviewer 2 (`fae4d043`) **`PASS`**, Reviewer 3 (`15a5ca1f`) **`PASS`**.
- **Verification (100% PASS):**
  - Check A (`task-32252`): `scripts/check-isolation.py` (`27` Lean executables across `68` variants), `LeanImports.lean --check`, `vbp check` (`ok: true`, `675` entries), `check-blueprint-graph.cjs` (`171` nodes, `11,204` local reader links, `2` open obligations), `0` files `> 1,000` LOC, `0` real banned tokens.
  - Check B (`task-32370`, `--max-jobs 1`): `.#checks.x86_64-linux.lean-laws` (all 5 shards: `core`, `postgres-core`, `postgres-named`, `control-sqlite`, `nix-integration`), `cpu-policy`, `cpu-arbitration`, `hydra-lean-interface-client`, `hydra-design-manual`, `hydra-design-manual.tests.layout`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`.
- **Commit:** **`3e9d71e8b02373cb82f4692b6496e60e90fbf00d`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).

---

## Campaign 22 (Wave 3B) — Pure-Lean Elasticity `ConnTx`, `WorkKind`, `GrantProposalJournal` & `WP/ST` Collapse (`3e9d71e8b..ce70b077b`)

Total Lean LOC (`packages+services+docs/manual`): **`218,888 → 217,898` (`-990` net; `34 files changed, +646/-1,637` across `*.lean` [`-991` net], `37 files changed, +663/-1,656` overall [`-993` net]; `-15,997` cumulative vs post-C17 `b567dd8ef` `233,895`)**:
- `packages+services`: **`210,020`** (`1,034` files; max `973` LOC: `SQLiteHeldProgress.lean`, `0` `> 1,000` LOC):
  - `impl/api/core/session`: **`119,347`** (`714` files; `-87` vs C21; max `937` LOC: `Http.lean` — `PostgresHostGroup.lean` shrank **`971 → 839` LOC**)
  - `services/`: **`2,462`** (`22` files; `0` delta; max `415` LOC: `HydraWorkerMain.lean`)
  - `laws/proof/system-laws`: **`88,211`** (`298` files; **`-883`** vs C21; max `973` LOC: `SQLiteHeldProgress.lean`)
- `docs/manual`: **`7,878`** (`59` files; `-20` unused law import lines); Blueprint **`171` nodes, `11,204` local reader links, `2` honest `open-obligation` claims**.
- **ALL `.lean` files** (incl. tests/examples/packaging): **`287,835` LOC** (`1,311` files).
- **Zero patches** to `lean-grpc` or `packaging/lean/dependencies.nix`. `/home/connorbaker/Packages/hydra-examples` untouched (pre-existing state at `c7cba24`).

### Summary of Changes
- **Elasticity `ConnTx` Derivation (`C22-A`):** Migrated `HostGroupActivation` (`$activate$`) and `PostgresHostGroup` (`$prejoin_atomic$`) from PL/pgSQL + `set_config` GUC JSON roundtrips to interactive `Hydra.Sql.Session.withWrite` (`ConnTx`) under `FOR UPDATE`, keeping all immutability/barrier triggers, 5 `--never-admitted` checks, H11 atomic rollback, strict `has` bool parsing, `(SQLSTATE P0403)` tagging, and Blueprint pin `activateGroupMemberOutcome_refines`; `PostgresHostGroup.lean` dropped `971 → 839` LOC.
- **`WorkKind` Axis & SQL Dedup (`C22-B`):** Added `HydraFoundation.WorkKind` (exposed `WorkKind.beq` + `LawfulBEq WorkKind`), unified `Snapshot.Kind` and `PhaseProfile.Kind` onto it, added direct `hydra-lib-foundation` dep in `hydra-lib-metering`, removed identity conversion shims across planning/admission/queue/system-laws (incl. `Manifest.lean` dropping `import all HydraFoundation.WorkKind` and `eq_of_beq`), replaced `!lower.contains "postgresql"` in `Successor/Poll.lean` with structured `Hydra.Sql.hasSqlBackendMarker`, and factored `GrantProposalJournal.{Postgres,SQLite}` onto `GrantProposalJournal.fromSqlBackend`.
- **Dead Law & `WP/ST` Collapse (`C22-C/D`):** Deleted `0`-caller `HydraNotificationsLaws/Batch.lean` (`-87` LOC) and unpinned `WarmPool/Postgres/Supervisor.lean` (`-140` LOC, removing unused `hydra-lib-worker-laws` dep from `postgres-laws/lakefile.toml`), collapsed `HydraFoundationProof/WP/ST.lean` (`-693` LOC) directly into `WP/Core.lean`, `WP.lean`, and `WP/Tactic.lean`, pruned `14` zero-caller public decls across `Mutex`/`WP/Core`/`WP`/`WP/Tactic`, and scrubbed `20` unused law imports in `docs/manual/HydraDocs/`. *(Reverted net-positive `C22-C` `Notifications` `SqlDialect` + `ScheduledRead` `ServedAt` wrapper indirection after Reviewer 2 flagged it as bloat.)*
- **Independent Adversarial Plan-vs-Actual Review (`adversarial_review_c22_plan_vs_actual.md`):** Reviewer 1 (`f9e27e41`) **`PASS`**, Reviewer 2 (`de0bb1fd`) **`PASS`** (confirmed at `2a0377f0b`), Reviewer 3 (`78a35fa2`) **`PASS`**.
- **Verification (100% PASS):**
  - Check A (`task-32631`): `scripts/check-isolation.py` (`27` Lean executables across `68` variants), `LeanImports.lean --check`, fresh Blueprint (`ok: true`, `675` entries, `171` nodes, `11,204` local reader links, `2` open obligations), max LOC `973`, `0` added forbidden tokens, `dependencies.nix` clean.
  - Check B (`task-32644`, `--max-jobs 1`, `1,091` derivations, `21m24s`): `.#checks.x86_64-linux.lean-laws` (all 5 shards: `core`, `control-sqlite`, `postgres-core` incl. live PostgreSQL `HostGroupElection` / `HostGroupFencedActivation` / `PrejoinCrossVersionReplay`, `postgres-named`, `nix-integration`), `cpu-policy`, `cpu-arbitration`, `hydra-lean-interface-client`, `hydra-design-manual`, `hydra-design-manual.tests.layout`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`.
- **Commit:** **`ce70b077bea732e5d4a6668d5edbeb52f2855bae`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).


---

## Campaign 23 (Wave 4A) — `GroupExpansion` `ConnTx`, Dead-Subsystem Pruning & Top-LOC Law Compression (`ce70b077b..27b742dce`)

Total Lean LOC (`packages+services+docs/manual`): **`217,898 → 215,878` (`-2,020` net; `58 files changed, +1,051/-3,071` across `*.lean`, `61 files changed, +1,054/-3,079` overall [`-2,025` net]; `-18,017` cumulative vs post-C17 `b567dd8ef` `233,895`)**:
- `packages+services`: **`208,000`** (`1,033` files; **`-2,020`** vs C22; max **`937` LOC**: `HydraWebLocal/Http.lean`, down from `973` `SQLiteHeldProgress.lean`; `0` `> 1,000` LOC):
  - `impl/api/core/session`: **`118,514`** (`713` files; **`-833`** vs C22 `119,347`; max `937` LOC: `HydraWebLocal/Http.lean`)
  - `services/`: **`2,462`** (`22` files; `0` delta; max `415` LOC: `HydraWorkerMain.lean`)
  - `laws/proof/system-laws`: **`87,024`** (`298` files; **`-1,187`** vs C22 `88,211`; max **`856` LOC**: `NativeAttribution/Destination.lean` & `NamedDelivery/Publication.lean`)
- `docs/manual`: **`7,878`** (`59` files; Blueprint **`171` nodes, `11,204` local reader links, `2` honest `open-obligation` claims**).
- **ALL `.lean` files** (incl. tests/examples/packaging): **`291,478` LOC** (`1,340` files).
- **Zero patches** to `lean-grpc` or `packaging/lean/dependencies.nix`. `/home/connorbaker/Packages/hydra-examples` untouched (pre-existing state at `c7cba24`).

### Summary of Changes
- **`C23-A` (`-146` LOC):** Migrated `GroupExpansion.lean` (`782 → 733` LOC) off all **9** PL/pgSQL `DO $...$` blocks and `EnrollRow`/`CursorRow` JSON roundtrips onto interactive `ConnTx` (`svc.session.withWrite`) with typed `SqlParam` bindings (`.bytes`, `.text`, `.null`), fail-closed `requirePrimaryConn` (checking both `pg_is_in_recovery()` AND `current_setting('default_transaction_read_only') = 'off'`), fail-closed `requirePgBool`, required cursor revisions with `$n::text::bigint` casts, and decoding/rewrapping non-empty markers before clearing on `revision == "0"`. Factored `findFallbackCall?`/`prepareFallbackSql` in `ManagedWarm.lean` (`748 → 743` LOC). Removed verified `0`-caller runtime declarations (`Settlement.isPredecessorRetired`, `NamedEvaluationMaterialization.priorStatement`, `NamedEvaluationConsumer.{PrelaunchMode, Route.prelaunchMode}`, `Successor.PollOps.toReconciliationOps`, `DurableQueue.RegistrationAdmission.{authorizeUsingOf, guardGrantOf}`, `GroupEvaluationBudget.isActiveSwapPair`, `RealizationEligibility.Policy.allowsWithLog`, `GroupFleet.Runtime.coldRoutePred`).
- **`C23-B` (`-692` LOC):** Collapsed `HydraFoundationIo/Async.lean` (`184 → 44` LOC, `-140` LOC), deleted `0`-importer `HydraTestSupport/Grpc.lean` (`-43` LOC) and unused `hydra-lib-transport` dep from `test-support/lakefile.toml`, pruned `0`-caller combinators/helpers across `HydraFoundation/{Config,Cli}`, `HydraSemantics/{WithReceipts,FencedCell,KeysetScan}`, `HydraSqlApi/{Batch,Contention,ReplyPlain}`, `HydraSqlPostgres/Codec`, `HydraSqlPostgresFfi/Persistent`, `HydraSqlSQLite/Client`, `HydraTransport/Grpc`, `HydraEvaluationRpc/Grpc/{Start,Start/Client}`, `HydraPlanning/ForecastGuard`, `HydraWorkerRecoverySQLite/Recovery`, `HydraCompletion{Postgres/Launch,Routing/Provider,Sql/Codec}`, `HydraNotifications/{Notifications,Notifications/Runtime}`, and `HydraStore/VerifiedTransfer`; removed unused PL/pgSQL `append_reports_batch` from `HydraEvaluationPostgres/Journal.lean` (keeping 4 raw-`Tx` functions and `appendReportsBatchConn`); completed `WorkKind` tail cleanup (`Snapshot/Basic.lean`, `Advice.lean`, `DurableQueue.lean`, `MeasuredQueue.lean`).
- **`C23-C` (`-724` LOC):** Compressed `HydraTransportLaws` (`2,515 → 2,295` LOC, `-220` LOC) via shared `sizeCheck_ok`, `callChecked_split`, `strictStep_dispatch`, `decodeFieldsAux_key`, `field_match_false`, and scrubbed verified `0`-caller law auxiliaries across `HydraFoundationProof/Hex.lean` (`-222` LOC), `HydraRegistryShardSQLiteLaws/ShardAuthority/Refinement{,/Core}.lean` (`-211` LOC), `Observation.lean`, `BuildIngress/Grpc.lean`, `Successor.lean`, `JobsetRegistration.lean`, `EvaluationRpc/Start/Observation/Core.lean`, `Store/PublicationRefinement/Joint/Core.lean`, and `SchedulerProgress.lean`.
- **`C23-D` (`-463` LOC):** Compressed the 5 largest law modules (`4,482 → 4,019` LOC): `SQLiteHeldProgress.lean` (`973 → 854`, `-119`), `WorkerDispatch/Grpc/Completion.lean` (`961 → 850`, `-111`), `CausalAdmission.lean` (`879 → 774`, `-105`), `ReportRanges/Reader.lean` (`838 → 762`, `-76`), and `Remote/Poll.lean` (`831 → 779`, `-52`), preserving all public theorem signatures and concrete conformance witnesses (`sqlitePreparedRowVisit`, `sqliteColdScan`).
- **Docs & Imports:** Updated `docs/manual/library-reuse-evidence.md` (`Hex.encode_injective` & `ConfigT`/`ConfigM` Wave 4 notes) and regenerated `packaging/lean-imports.json`.
- **Independent Adversarial Plan-vs-Actual Review (`adversarial_review_c23_plan_vs_actual.md`):** Reviewer 1 (`b21e51ba`) **`PASS`** (after `4566223ec` fixes), Reviewer 2 (`32a608b5`) **`PASS`**, Reviewer 3 (`bb80d132`) **`PASS`**.
- **Verification (100% PASS):**
  - Check A (`task-32825`): `scripts/check-isolation.py` (`27` Lean executables across `68` variants), `LeanImports.lean --check`, fresh Blueprint (`ok: true`, `675` entries, `171` nodes, `11,204` local reader links, `2` open obligations), max LOC `937`, `0` added forbidden tokens, `dependencies.nix` clean.
  - Check B (`task-32863`, `--max-jobs 1`, `1,260` derivations, `23m44s`): `.#checks.x86_64-linux.lean-laws` (all 5 shards incl. live PostgreSQL `GroupExpansion.lean`, `ManagedWarmGroup.lean`, `HostGroupFencedActivation.lean`, `PostgresEvaluator.lean`, `PostgresPrelaunch.lean`, `SealedMultiPageRecovery.lean`, `EvaluatorOutageProgress.lean`, `DurableQueue.lean`, `MeasuredQueue.lean`), `cpu-policy`, `cpu-arbitration`, `hydra-lean-interface-client`, `hydra-design-manual`, `hydra-design-manual.tests.layout`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`.
- **Commit:** **`27b742dcefb24e9ef2d4bb8db2c8524a0b0dc9a4`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`).


---

## Campaign 24 (Wave 4B) — Guard Postgres `Service.session`, Unify `WorkStatus`, Compress Web-Local & Top Laws (`27b742dce..9489378f4`)

Total Lean LOC (`packages+services+docs/manual`): **`215,878 → 214,140` (`-1,738` net; `49 files changed, +1,521/-3,259`; `-19,755` cumulative vs post-C17 `b567dd8ef` `233,895`)**:
- `packages+services`: **`206,262`** (`1,033` files; max **`858` LOC**: `HydraWebLocal/Http.lean`, down from `937`; `0` `> 1,000` LOC):
  - `impl/api/core/session`: **`117,739`** (`713` files; `-775` vs C23 `118,514`)
  - `services/`: **`2,462`** (`22` files; `0` delta; max `415` LOC: `HydraWorkerMain.lean`)
  - `laws/proof/system-laws`: **`86,061`** (`298` files; `-963` vs C23 `87,024`; max `HydraSystemLaws` file `782` LOC, down from `856`)
- `docs/manual`: **`7,878`** (`59` files; Blueprint **`171` nodes, `11,203` local reader links, `2` honest `open-obligation` claims**).
- **Zero patches** to `lean-grpc` or `packaging/lean/dependencies.nix`. `/home/connorbaker/Packages/hydra-examples` untouched (pre-existing state at `c7cba24`).

### Summary of Changes
- **`C24-A` (`-315` LOC):** Added fail-closed `useFfiClient` guard in `HydraSqlPostgres/Service.lean` (`156 → 160`) for `Session.withTx`; pruned `0`-caller decls in `HeldRound.lean` (`114 → 74`), `ReportMaterialization/Core.lean` (`328 → 308`), and `GroupIssue.lean` (`126 → 105`); factored shared `autoSuccessorSeed`/`decodeAutoSuccessorReply`/`decodeFrozenPage` in `Successor.lean` (`540 → 538`, keeping single-pass reads + `crossed successor grant` guard + `recorded` before `tryHistoricalLinks`); factored `syncGroupBudget`/`resolvePredecessorEvidence`/`parsePgBool`/`parseReleaseCount`/`releaseSlotSql` in `Settlement.lean` (`800 → 701`); trimmed `GroupEvaluationBudget.lean` (`902 → 818`) and `Setup.lean` (`861 → 808`).
- **`C24-B` (`-476` LOC):** Unified `Hydra.Jobset.WorkStatus → Hydra.Jobset.Status` across `Catalog.lean`, `Service.lean`, `CatalogSql.lean`, and `Jobsets.lean` (dropping `directWork`); compressed `Http.lean` (`937 → 858`), `Jobsets.lean` (`886 → 822`), and `Parity.lean` (`445 → 405`); pruned `0`-caller decls across `FencedCell.lean`, `Notifications.lean`, `Relay/Core.lean`, `BlockingReason.lean`, `JobsetGateway/Core.lean`, `Service/Types/{Activity,Core,Parity}.lean`, and `Protocol/JobsetGateway.lean` (kept `PublicationDispatch.{matches_unique,propose_refuses_mismatch}`).
- **`C24-C` (`-261` LOC):** Compressed 12 domain `*Laws` files (`PostgresHostGroup.lean` `302 → 218` + dropped unused `activateGroupMemberCore_refines`, `NotificationRecovery/Core`, `Notifications`, `NativeAttribution`, `ScheduledRead`, `SuccessorEvaluation`, `GrantAuthorization`, `GrantRecovery`, `ExecutionAuthority`, `NamedEvaluationMaterialization/History`, `Grpc/Upload/History`, `NixExecutionBoundary/Service`).
- **`C24-D` (`-701` LOC):** Scrubbed 8 unpinned `0`-caller decls (`multi_history_collection_iff`, `paused_cannot_confirm`, `evaluator_turnover_fenced`, `Run.fits_selected`, `abbrev HeldScan.Hit`, `poll_started`, `withdraw_preserves_siblings_and_gates_interrupt`, `retirement_recovery_preserves_live_reasons`) and compressed top-7 `HydraSystemLaws` files (`Publication` `856 → 782`, `Destination` `856 → 775`, `Pause` `814 → 741`, `PublicationRefinement` `743 → 676`, `SettledCpu` `732 → 658`, `SharedWriter` `709 → 641`, `Grpc` `654 → 600`).
- **Independent Adversarial Plan-vs-Actual Review (`adversarial_review_c24_plan_vs_actual.md`):** Reviewer 1 (`336dd83a`) **`PASS`** (P1 `Successor.lean:434-463` fixed in `707e87471`), Reviewer 2 (`77e8ce52`) **`PASS`** (P1 `PublicationDispatch.lean` fixed + `Http.lean` build verified), Reviewer 3 (`0bceddef`) **`PASS`** (2 P2 docstrings trimmed).
- **Verification (100% PASS):**
  - Check A (`task-33058`, `13m38s`): `scripts/check-isolation.py` (`27` Lean executables across `68` variants), `LeanImports.lean --check`, fresh Blueprint (`ok: true`, `675` entries, `171` nodes, `11,203` local reader links, `2` open obligations), max LOC `858`, `dependencies.nix` clean.
  - Check B (`task-33072`, `--max-jobs 1`, `923` derivations, `18m46s`): all 9 targets (`lean-laws` all 5 shards, `cpu-policy`, `cpu-arbitration`, `hydra-lean-interface-client`, `hydra-design-manual`, `hydra-design-manual.tests.layout`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`).
- **Commit:** **`9489378f4a8c51921a39996b08069ce5c47529cf`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`; squashed from `27b742dce..707e87471` with verified identical tree).


---

## Campaign 25 (Wave 4C) — `TrackedSlots`, `MealyLog` Commit, Notifications Twins & `ReportStream` `ExtTreeMap` (`9489378f4..3209148c3`)

Total Lean LOC (`packages+services+docs/manual`): **`214,140 → 213,619` (`-521` net; `29 *.lean files changed, +665/-1,186`, `30 files changed, +670/-1,191` overall; `-20,276` cumulative vs post-C17 `b567dd8ef` `233,895`)**:
- `packages+services`: **`205,741`** (`1,033` files; max **`858` LOC**: `HydraWebLocal/Http.lean`; `0` `> 1,000` LOC):
  - `impl/api/core/session`: **`117,306`** (`713` files; `-433` vs C24 `117,739`)
  - `services/`: **`2,462`** (`22` files; `0` delta; max `415` LOC: `HydraWorkerMain.lean`)
  - `laws/proof/system-laws`: **`85,973`** (`298` files; `-88` vs C24 `86,061`)
- `docs/manual`: **`7,878`** (`59` files; Blueprint **`171` nodes, `11,204` local reader links, `2` honest `open-obligation` claims**).
- **Zero patches** to `lean-grpc` or `packaging/lean/dependencies.nix`. `/home/connorbaker/Packages/hydra-examples` untouched.

### Summary of Changes
- **`C25-A` (`-71` LOC before P2 `-2` imports):** Added `TrackedSlots α` and `SlotState α` in `HydraSqlApi/SlotTracker.lean` (`50 → 125`), unifying `PostgresFfi/{Persistent,Pool}.lean` (`250 → 213`, `128 → 106` after removing unused `Std.Sync.Mutex` import) and `SQLiteFfi/{Persistent,Pool}.lean` (`247 → 213`, `127 → 109` after removing unused `Std.Sync.Mutex` import and updating stale `SlotTracker` doc comment), removing dead `ClientState.allowCreate`; collapsed `HydraNotificationsSQLite/SQLite.lean` (`253 → 239`, byte-identical `sqlStmt`) and `HydraNotificationsPostgres/Postgres.lean` (`373 → 350`, `mutationSql`).
- **`C25-B` (`-243` LOC):** Added `MealyLog.Machine.{commit,commit_refines}` (`152 → 162`, zero imports, Mathlib-free, JSON-free); routed `CompletionJournal.lean` (`184 → 180`) via `JournalOf.machine` (+ ripple update in `HydraAuthorityLaws/Execution/GrantRecovery.lean` `532 → 534`); added `ConstrainedStep.projection` in `AuthorityPromotion.lean` (`212 → 209`); compressed `ProposalRetirement.lean` (`520 → 451`) and `HydraCompletionApi/{Completion,AuthorizedCompletion,GrantRecovery,EvidencedCompletion,BlockingReason}.lean` (`282 → 253`, `330 → 290`, `550 → 490`, `299 → 285`, `284 → 248`), preserving all `packaging/lean/interface.nix` exports (`Reserved`, `ReservedEvidence`, `ManagedRetention`).
- **`C25-C` (`-177` LOC after reverting `SystemdTelemetry` `+5`):** Collapsed all 5 `HydraNotifications` `IO`/`[Monad m]` twins (`Notifications.lean` `204 → 182`, `Inbox.lean` `54 → 36`, `Subscribers.lean` `52 → 36`, `BuildDecisions.lean` `81 → 56`, `Runtime.lean` `57 → 57`); unified `HydraMetering/PhaseAlignment.lean` (`300 → 312`) and `HydraMeteringLaws/PhaseAlignment.lean` (`118 → 29`) onto one parametric two-pointer sweep; refactored `SourceM extends MeterSpec` in `PhaseSampler.lean` (`144 → 125`); reverted `SystemdTelemetry.lean` + its law file to `9489378f4` to remove `+5` LOC net churn and preserve non-short-circuiting abstract `World` trace.
- **`C25-D` (`-28` LOC):** Migrated `ReportStream.Reports.positions` from `Std.HashMap` to extensional `Std.ExtTreeMap` (`ReportStream.lean` `339 → 313`, `ReportDelivery.lean` `466 → 465`, `ReportReordering.lean` `163 → 162`, ripple edit in `Remote/Poll.lean` `779 → 779`); collapsed `project_eq_of_positions` and `project_eq_of_same_events` onto `Std.ExtTreeMap.ext_getElem?`.
- **Independent Adversarial Plan-vs-Actual Review (`adversarial_review_c25_plan_vs_actual.md`):** Reviewer 1 (`802d8561`) **`PASS`**, Reviewer 2 (`13773251`) **`PASS`**, Reviewer 3 (`d9a022e5`) **`PASS`** (`0` P0, `0` P1 across all 3 slices; P2 cleanups applied in `a61d52943`).
- **Verification (100% PASS):**
  - Check A (`task-33203`, `13m5s`): `scripts/check-isolation.py` (`27` Lean executables across `68` variants), `LeanImports.lean --check`, fresh Blueprint (`ok: true`, `675` entries, `171` nodes, `11,204` local reader links, `2` open obligations), max LOC `858`, protected paths clean.
  - Check B (`task-33213`, `--max-jobs 1`, `1,141` derivations, `19m19s`): all 9 targets (`lean-laws` all 5 shards, `cpu-policy`, `cpu-arbitration`, `hydra-lean-interface-client`, `hydra-design-manual`, `hydra-design-manual.tests.layout`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`).
- **Commit:** **`3209148c37af90b874c3594bd3af506d899880c0`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`; squashed from `9489378f4..a61d52943` with verified identical tree).


---

## Campaign 26 — JSON-Free `HydraSqlApi`, Empty-Slot `PhaseAlignment`, Wrapper Pruning & Follow-Ups (`3209148c3..9b91aa0ca`)

Total Lean LOC (`packages+services+docs/manual`): **`213,619 → 213,536` (`-83` net; `24 *.lean files changed, +241/-322` [`-81` net], `26 files changed, +254/-332` overall [`-78` net]; `-20,359` cumulative vs post-C17 `b567dd8ef` `233,895`)**:
- `packages+services`: **`205,658`** (`1,032` files; max **`858` LOC**: `HydraWebLocal/Http.lean`; `0` `> 1,000` LOC):
  - `impl/api/core/session`: **`117,221`** (`712` files; `-85` vs C25 `117,306`)
  - `services/`: **`2,462`** (`22` files; `0` delta; max `415` LOC: `HydraWorkerMain.lean`)
  - `laws/proof/system-laws`: **`85,975`** (`298` files; `+2` vs C25 `85,973`)
- `docs/manual`: **`7,878`** (`59` files; Blueprint **`171` nodes, `11,203` local reader links, `2` honest `open-obligation` claims**).
- **Zero patches** to `lean-grpc` or `packaging/lean/dependencies.nix`. `packaging/lean/interface.nix`, `docs/manual/`, and `/home/connorbaker/Packages/hydra-examples` untouched.

### Summary of Changes
- **Group 1 (`PhaseAlignment` empty-slot fix):** Guarded positive-duration `pointIntersects` with `start < stop`, added `pointIntersects_empty`, and required `hwidth : 0 < width` in `mem_collect` (`HydraMetering/PhaseAlignment.lean`).
- **Group 2 (100% JSON-free `HydraSqlApi`):** Moved all 7 pure JSON decoding helpers from `HydraSqlApi/Reply.lean` to `HydraFoundation/Config.lean` preserving exact error strings/canonical checks; folded `ReplyPlain.lean` into `HydraSqlApi/Reply.lean` and deleted `ReplyPlain.lean`; updated both `ReplyPlain` importers (`SubscribersSQLite.lean`, `HydraCompletionSql/Codec.lean`), added direct `hydra-lib-foundation` dep to `admission/implementations/sqlite/lakefile.toml`, and updated all 7 callers (`SqlHelpers.lean`, `GrantProposalJournal.lean`, `Subscribers.lean`, `Read.lean`, `Cursor.lean`, `NamedEvaluationMaterialization.lean`, `ResourceReserved.lean`).
- **Group 3 (`C25-B` wrapper pruning & docstrings):** Deleted 16 verified `0`-caller duplicate monomorphized wrappers (`Completion.lean` 7, `GrantRecovery.lean` 7, `CompletionJournal.lean` 2); updated 3 law proofs (`CompletionContext.lean`, `Persistence.lean`, `BackendSubstitution.lean`) to `HistoryOf`/`JournalOf`; restored concise docstrings on `ConstrainedStep.*` and `JournalOf.{replayFrom,repliesFrom}`.
- **Group 4 (`HydraIngestion` `DecidableEq (Except ε α)`):** Deduplicated as `public scoped instance` inside `namespace Hydra.Evaluator.ReportStream` and removed the duplicate `local instance` in `ReportDelivery.lean`.
- **Group 5 (`Postgres.lean` & `Setup.lean`):** Restored byte-identical SQL whitespace (`pad`) in `HydraNotificationsPostgres/Postgres.lean` for both `lock = true` and `lock = false`; narrowed `Setup.lean`'s unconfirmed-install `try/catch` past pure `evaluatorLimits`/`evaluatorRoutes` checks.
- **Independent Adversarial Plan-vs-Actual Review (`adversarial_review_c26_plan_vs_actual.md`):** Reviewer 1 (`f3243c0c`) **`PASS`**, Reviewer 2 (`b159db76`) **`PASS`**, Reviewer 3 (`977519fd`) **`PASS`** (`0` P0, `0` P1, `0` code fixes required).
- **Verification (100% PASS):**
  - Check A (`task-33415`, `11m59s`): `scripts/check-isolation.py` (`27` Lean executables across `68` variants), `LeanImports.lean --check`, fresh Blueprint (`ok: true`, `675` entries, `171` nodes, `11,203` local reader links, `2` open obligations), max LOC `858`, protected paths clean.
  - Check B (`task-33419`, `--max-jobs 1`, `1,269` derivations, `21m50s`): all 9 targets (`lean-laws` all 5 shards, `cpu-policy`, `cpu-arbitration`, `hydra-lean-interface-client`, `hydra-design-manual`, `hydra-design-manual.tests.layout`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`).
- **Commit:** **`9b91aa0ca6c99a8e63b7408bd5bf353d6f7e8443`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`; squashed from `3209148c3..a620c1b33` with verified identical tree).

---

## Campaign 27 — 2-Stage Horizontal Cross-Package Consolidation Wave 1 (`9b91aa0ca..f7900f17a`)

Total Lean LOC (`packages+services+docs/manual`): **`213,536 → 209,652` (`-3,884` net; `113 files changed, +598/-4,483` [`-3,885` net] overall; `-24,243` cumulative vs post-C17 `b567dd8ef` `233,895` — `24.0%` of Carbon's `-101,134` target)**:
- `packages+services`: **`201,774`** (`1,032` files; max **`858` LOC**: `HydraWebLocal/Http.lean`; `0` `> 1,000` LOC):
  - `impl/api/core/session`: **`117,249`** (`712` files; `+28` vs C26 `117,221` after Stage 1 substrate minus C27-A/C rollouts)
  - `services/`: **`2,462`** (`22` files; `0` delta; max `415` LOC: `HydraWorkerMain.lean`)
  - `laws/proof/system-laws`: **`82,063`** (`298` files; **`-3,912` vs C26 `85,975`**)
- `docs/manual`: **`7,878`** (`59` files; Blueprint **`171` nodes, `11,204` local reader links, `2` honest `open-obligation` claims**).
- **Zero patches** to `lean-grpc` or `packaging/lean/dependencies.nix`. `packaging/lean/interface.nix`, `docs/manual/`, `HydraSqlApi` (100% JSON-free), and `/home/connorbaker/Packages/hydra-examples` (`f99fc77`) untouched.

### Summary of Changes
- **Stage 1 (`9c8b29c9d`, `+244/-61` + `fc2265dbc` `+13/-2`):**
  - `HydraFoundation/Config/Derive.lean`: `mkStrictFromJsonHandler` now emits `Lean.FromJson` (cleaned `AttemptLogs.lean`, `Http.lean`, `Reconciler/Config.lean`); added `HasSchemaObj`, `ConfigFromJson`, `SchemaFromJson`, and `optOptFieldD` (preserving tri-state `Option (Option α)` absent vs explicit `null` vs value).
  - `HydraTransport/Proto/Schema.lean`: added `@[proto_non_empty <num>+]` validating positive, unique, matched `ByteArray` tags and factored shared `parseProtoTagNums`.
  - `HydraNotificationsJsonLaws/Recovery.lean`: added `RawSql.{Ops, Refines, {RecordSpec,LostRecordSpec,AcknowledgeSpec,LostAcknowledgeSpec}.result_of, LookupSpec.result_of, PendingSpec.inventory_of}`.
- **Stage 2 (`4` parallel disjoint worktree shards, zero merge conflicts):**
  - **`C27-A` (`-85` LOC, `9` files):** Rolled out `JsonEnumCamel` (`Activity.lean`), `StrictToJson` (`Service.lean` `RunDetail`, `Durable.lean` `Plan`), `ConfigFromJson` (`Entry.lean`, `Jobsets.lean`, `Definition.lean`), `SchemaFromJson` (`Notifications.lean`, `PostgresHostGroup.lean` `HostMember`), and scoped `WorkerInstance` JSON codecs (`HostGroupActivation.lean`). Correctly skipped `Position` (`pos` vs `"offset"`), `ActivationBinding` range validator, and all 10 custom-validated Item #10 decoders (incl. `RegistryRoute.scopeOwners`).
  - **`C27-B` (`-1,423` LOC, `32` files):** Collapsed twin SQLite/Postgres notification `*Laws` (`Refinement.lean`, `Recovery.lean`, `NotificationRecovery/Core.lean`) onto `RawSql.{Ops, Refines}`; dropped unused `HydraNotificationsSQLiteLaws.Recovery` import in `NotificationInbox.lean`; unified monomorphic `GrantRecovery.State.{Step,authority_steps,receiptsHom,...}` onto polymorphic `GrantRecovery.StateOf.*` (deleting duplicate `Recorded.{Step,ofStateStep,receiptsHom}`); pruned verified `0`-caller non-attribute surface across `HydraFoundationProof`, `HydraAuthorityLaws`, `HydraCompletionLaws`, `HydraStoreLaws`, `HydraStoreNixLaws`, `HydraNotificationsLaws`, `HydraJobsetLaws`, and `HydraWebGatewayLaws`.
  - **`C27-C` (`-719` LOC, `15` files):** Adopted `@[proto_non_empty 1 3]` + `deriving Inhabited, ProtoMessage` on `ControlRequest` (`HydraWorkerRpc/Grpc/Wire.lean`); pruned verified `0`-caller unpinned surface and factored proof boilerplate across `HydraTransportLaws`, `HydraWorkerRpcLaws`, `HydraPlacementRpcLaws`, `HydraQueueRpcLaws`, and `HydraSystemLaws/EvaluationRpc/Start/Observation/*`.
  - **`C27-D` (`-1,882` LOC, `46` files):** Pruned verified `0`-caller unpinned surface + cascaded dead private helpers and compressed proofs across `HydraEvaluationLaws`, `HydraNixExecutionLaws`, `HydraWorkerLaws`, `HydraAdmissionLaws`, `HydraElasticityLaws`, `HydraQueueLaws`, `HydraQueueNixLaws`, `HydraQueuePostgresLaws`, `HydraQueueSQLiteLaws`, `HydraRegistryShardSQLiteLaws`, `HydraRegistryLaws`, `HydraMeteringLaws`, `HydraPlacementLaws`, `HydraNixLaws`, and `HydraSystemLaws/Placement/RecordingForecast/Rate.lean` while preserving all 14 excluded/sole-invariant/conformance law files intact.
- **Integration fixes (`bd627153b`, `226007d0f`):** Dropped redundant `State.{reserve,grant,resolve}` unfolds in 5 files (`RecoverableRows.lean`, `CompletionSession.lean`, `HeldDecision.lean`, `DecisionRecovery.lean`, `RecoveredReport.lean`), regenerated `packaging/lean-imports.json`, restored `public theorem assignment_change` in `ExecutionAuthority.lean`, and qualified `GrantRecovery.State.successfulDispatch` in `BuildIngress/Binding.lean` (caught by Check A via `import all`).
- **Independent Adversarial Plan-vs-Actual Review ([adversarial_review_c27_plan_vs_actual.md](./adversarial-reviews/c27_plan_vs_actual.md)):** Reviewer 1 (`a569b799`) **`PASS`** (after `fc2265dbc` `optOptFieldD` P1 fix recheck), Reviewer 2 (`487596d9`) **`PASS`** (incl. `226007d0f` recheck), Reviewer 3 (`789a7395`) **`PASS`** (**3/3 `PASS`**).
- **Verification (100% PASS):**
  - Check A (`task-33663`, `11m52s`): `scripts/check-isolation.py` (`27` Lean executables across `68` variants), `LeanImports.lean --check` (all Lake targets + standalone fixtures), fresh Blueprint (`{"apiStability":"unstable","errors":[],"htmlCacheEntries":675,"manifestEntries":675,"ok":true}`, `171` nodes, `11,204` local reader links, `2` open obligations).
  - Check B (`task-33669`, `--max-jobs 1`, `1,114` derivations, `20m14s`): all 9 targets (`lean-laws` all 5 shards, `cpu-policy`, `cpu-arbitration`, `hydra-lean-interface-client`, `hydra-design-manual`, `hydra-design-manual.tests.layout`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`).
- **Commit:** **`f7900f17a45f85f86b5dcf0cf9797aa674ac3d92`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`; squashed from `9b91aa0ca..226007d0f` with verified identical tree).


---

## Campaign 28 — Non-Additive RPC/`ConnTx`/Evidence Consolidation, 3 Dropped Deps & Dead Law Pruning (`f7900f17a..149ff3333`)

Total Lean LOC (`packages+services+docs/manual`): **`209,652 → 208,074` (`-1,578` net; `71 files changed, +1,179/-2,702` [`-1,523` net] overall; `-25,821` cumulative vs post-C17 `b567dd8ef` `233,895` — `25.5%` of Carbon's `-101,134` target)**:
- `packages+services`: **`200,196`** (`1,028` files; max **`858` LOC**: `HydraWebLocal/Http.lean`; `0` `> 1,000` LOC):
  - `impl/api/core/session`: **`117,044`** (`711` files; **`-205`** vs C27 `117,249`)
  - `services/`: **`2,462`** (`22` files; `0` delta; max `415` LOC: `HydraWorkerMain.lean`)
  - `laws/proof/system-laws`: **`80,690`** (`295` files; **`-1,373`** vs C27 `82,063`)
- `docs/manual`: **`7,878`** (`59` files; Blueprint **`171` nodes, `11,204` local reader links, `2` honest `open-obligation` claims**).
- **Zero patches** to `lean-grpc` or `packaging/lean/dependencies.nix`. `packaging/lean/interface.nix`, `docs/manual/`, `HydraSqlApi` (100% JSON-free), and `/home/connorbaker/Packages/hydra-examples` (`f99fc77`) untouched.
- **3 dropped package dependencies:** `mathlib` removed from `hydra-lib-queue-nix-laws` and `hydra-lib-placement`; `hydra-lib-semantics` removed from `hydra-lib-completion-postgres-laws`. (`scripts/check-isolation.py` updated to read the exact-SHA `mathlib` pin from `hydra-lib-placement-laws/lakefile.toml`.)

### Summary of Changes
- **Stage 1 (`95eb10181`, `-41` net LOC):** Deleted legacy `UnaryError`/`projectChecked`/`UnaryEndpoint.receiveChecked*`/`receiveChecked_observed`; added `UnaryHandlerSpec.register` & `ChallengeEchoSpec.tryCall` (`HydraTransport/Grpc.lean`); added `Hydra.Agent.TerminationEvidence.Spec` (`| host | raw`), `resolveFor`, `resolveWithActor` (`HydraWorkerRecovery/TerminationEvidence.lean`).
- **4 Parallel Disjoint Worktree Shards (zero merge conflicts, `-1,440` net LOC):**
  - **`C28-A` (`217ebe3f7`, `-75` LOC, `19` files):** Rolled out `UnaryHandlerSpec.{handler,register}`, `ChallengeEchoSpec.tryCall`, and `serveSingleFrameUnary` across all 11 RPC adapters (`Activities`, `Footprint`, `Footprint/Group`, `Joint`, `RouteCheck`, `NamedAuthority/{Grpc,Managed,ManagedAdmission}`, `NamedDelivery/{Grpc,Archive}`, `Baseline/Grpc`); collapsed `HydraEvaluationRpc/Grpc/Client.lean` (`receiveChecked`) & `JobsetRunRegistry/Grpc.lean`; deleted 4 orphaned `NamedAuthority/Roundtrip.lean` theorems and dead `HydraWorkerRpcLaws` decls.
  - **`C28-B` (`7ff94a0be`, `-156` LOC, `17` files):** Retired all 4 duplicate PL/pgSQL mutation functions (`begin_attempt`, `prelaunch_attempt`, `append_report`, `seal_attempt`) and all raw-`Transaction` wrappers in `HydraEvaluationPostgres/{Journal,Protected}.lean` (added `readPageConn`, kept all schema locks/authority checks/triggers); factored shared JSON-free range/limit helpers into `HydraEvaluationApi/Journal.lean`; deleted duplicate `PredecessorEvidenceSpec`, `LostEvidenceSpec`, and `OriginPair` outright (zero aliases); `git rm HydraCompletionSQLiteLaws/Runtime/ManagedRetention.lean`.
  - **`C28-C` (`e73c97aa8`, `-463` LOC, `12` files):** `git rm HydraPlacementLaws/BudgetSelection.lean`; deleted duplicate `FirstSince` (using `Hydra.Semantics.Temporal.FirstSince`); migrated `HydraWebLocal/Parity.lean` to `Std.ExtTreeMap` + `Hydra.mutexRunPureStep`; compressed `CommonDimensions`/`Snapshot`; reused `Hydra.Time.{remainingMs,clampPollMs}` in `HydraSqlPostgresFfi/Persistent.lean`; pruned dead blocks in `Coverage.lean` and `ExecutionAuthority/{Caches,Launch,Settlement}.lean`.
  - **`C28-D` (`41bcdce56`, `-746` LOC, `12` files):** Unified `ScheduledRead.lean` + deleted `SuccessorEvaluation.lean`; audited `MutablePublication.lean` (kept: live in `StoreRetention.lean`, dropped unused import from `Joint/Core.lean`); pruned verified `0`-caller unpinned blocks in `GrantAuthorization.lean`, `HydraCompletionPostgresLaws/Store.lean`, `Roster/Selection.lean`, and queue laws (all sole safety suites & SQLite conformance witnesses preserved untouched).
- **Integration, Review Fixes & Check B Fix (`26f7f59d5`, `58d0363ab`, `ed625e7ab`, `d0f3d843f`):**
  - Rewrote ALL of `HydraEvaluationPostgres/Protected.lean` (`provision`, `advance`, `verify`, `readBeginSource`, `readBounded`, `runRangeQuery`, `openProtectedSession`, `openProtected`) onto `Hydra.Sql.Session` / `ConnTx` (`private readCells` preserves `Protected id : Type`), deleting `repeatableReadTransaction`, `DO $verify$`, `Config.executor`, `Config.target`, `literal`, `matchesHistory`, `guarded`, `bytea`, `attemptWhere`, and `HydraSqlPostgres.Codec`.
  - Strict `outcome` column arity checks (`some none` vs `none`) in `lockAttemptRow` & `readPageConn`.
  - Restored real post-commit backend termination fault injection (`dropArmedSession`: `COMMIT; SELECT pg_terminate_backend(pg_backend_pid());`) in `PostgresEvaluator.lean` & `PostgresPrelaunch.lean`; deleted dead `dropPrelaunchReply`/`drop_reply`.
  - Deleted `0`-importer `packages/compute/placement/core/HydraPlacement/BudgetSelection.lean` (50 LOC) and dropped `mathlib` from `hydra-lib-placement/lakefile.toml`.
  - **PostgreSQL `::text` output-alias rule (caught by `SealedMultiPageRecovery.lean`):** Qualified table aliases in all 3 `SELECT <col>::text ... ORDER BY <col>` sites (`Journal.lean`: `appendReportsBatchConn`, `readPageConn`; `GroupEvaluationBudget.lean`: `loadLanes`). **Rule for C29+:** Never leave an unqualified `ORDER BY col` when `col::text` is in the `SELECT` list without an alias!
- **Independent Adversarial Plan-vs-Actual Review ([adversarial_review_c28_plan_vs_actual.md](./adversarial-reviews/c28_plan_vs_actual.md)):** Reviewer 1 (`126cb8ae`) **`PASS`**, Reviewer 2 (`01086f76`) **`PASS`** (after `58d0363ab` and `d0f3d843f` rechecks), Reviewer 3 (`b23669dd`) **`PASS`** (incl. `58d0363ab` recheck) — **3/3 `PASS`**.
- **Verification (100% PASS):**
  - Check A (`task-33956`, `12m21s`) + post-SQL-fix `LeanImports.lean --check` (`task-34002`): `scripts/check-isolation.py` (`27` Lean executables across `68` variants), `LeanImports.lean --check`, fresh Blueprint (`ok: true`, `675` entries, `171` nodes, `11,204` local reader links, `2` open obligations), live `SealedMultiPageRecovery: 128/129 recovery and exhausted no-selection (0/127/128/129) verified`.
  - Check B (`task-34013`, `--max-jobs 1`, `8m58s` on cached store): all 9 targets (`lean-laws` all 5 shards incl. live PG18 `PostgresEvaluator`, `PostgresPrelaunchPromotion`, `SealedMultiPageRecovery`, `GroupExpansion`, `HostGroupElection`, `HostGroupFencedActivation`, `cpu-policy`, `cpu-arbitration`, `hydra-lean-interface-client`, `hydra-design-manual`, `hydra-design-manual.tests.layout`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`).
- **Commit:** **`149ff333338a1ff07c41241186348a3e5a51faa8`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`; squashed from `f7900f17a..d0f3d843f` with verified identical tree).


---

## Campaign 29 — `PostgresSql` Wrapper & Legacy `register_run` Deletion, `BuildIngress` Unification, `ExtTreeMap` Migration, `Sweep`/`HeldScan` Embedding & 4 Unused Deps Dropped (`149ff3333..f11d69980`)

- **Squashed Commit:** **`f11d69980c4cbd89d7b8f4dccd3a8515981cffda`** (pushed to `origin/vibe-coding/denotational-design`; tree identity `b94c39369f7b8829fe53f3ac92c3651a2a2c06c7` verified; working tree clean).
- **Diff Stat:** `59 files changed, 721 insertions(+), 1317 deletions(-)` (**`-596` net overall**; `1` file deleted: `HydraQueueRpcLaws/BuildIngress/Served.lean`).
- **Lean LOC Totals (`packages+services+docs/manual`):** **`208,074 → 207,495` (`-579` net; `-26,400` cumulative vs post-C17 `b567dd8ef` `233,895` / `26.1%` of `101,134` target)** across **`1,086` files**:
  - `packages+services`: **`199,618` LOC** (`1,027` files; crossed below 200k; max **`858` LOC**: `HydraWebLocal/Http.lean`; `0` files `> 1,000` LOC)
    - `impl/api/core/session`: **`116,982` LOC** (`711` files)
    - `services/`: **`2,462` LOC** (`22` files; max `415` LOC: `HydraWorkerMain.lean`)
    - `laws/proof/system-laws`: **`80,174` LOC** (`294` files; max `854` LOC: `SQLiteHeldProgress.lean`)
  - `docs/manual`: **`7,877` LOC** (`59` files; max `762` LOC: `SessionData.lean`; `171` nodes, `11,204` links, `2` open obligations)

### Shards & Key Changes
- **`C29-A` (`-49` net LOC):** Migrated `ProjectInfo.insertJobset` & `defaultParityQuery` `.projects` (`HydraJobsetApi/Service/Types/Port.lean`) to `Std.ExtTreeMap String ProjectInfo compare` (`.valuesArray`, dropping `.qsort`), deleted duplicate `insertOpJobset` in `HydraWebLocal/Parity.lean`; deleted zero-caller 4-arg `$legacy$` `hydra_jobset_run_registry.register_run` SQL overload (`JobsetRunRegistry.lean`); deleted all 12 `PostgresSql` 1-line pass-through wrappers + `private abbrev blob` (`HydraQueuePostgres/Cursor.lean`, `NamedEvaluationMaterialization.lean`, and all callers/tests; 0 remaining); migrated internal `Std.HashMap → Std.ExtTreeMap` in `NamedEvaluationMaterialization/ManagedWarm.lean`, `RegistrationAdmission/ManagedWarm.lean`, `GroupFleet/Runtime.lean`, `WarmPool/HostGroupActivation.lean`, and `HydraCompletionPostgres/ResourceReserved.lean`; compressed `HydraQueuePostgresLaws/RegistrationAdmission.lean`.
- **`C29-B` (`-156` net LOC):** Deleted `Subscribers.appliedEdit` (`MonadAttach.attach` proof-erasing wrapper) in `HydraAdmissionSQLite/Subscribers.lean`; non-additive `*Of` collapse (`Event`/`Sweep`/`run` with default type args, zero compatibility `abbrev`s) + `Std.ExtTreeMap` in `RetiringAdmission.lean`; pruned unused imports & compressed `LiveAdmission.lean` and `DecisionRecovery.lean` (`710 → 613`); dropped **4 unused `[[require]]` deps** (`hydra-lib-planning`, `hydra-lib-registry-api`, `hydra-lib-registry-realization-api`, `hydra-lib-sessions`) from `packages/control/admission/laws/lakefile.toml`. Kept `ReservationGrantTrace.lean`'s `private opaque representation` intact (verified required by `lean-tests/control/SQLiteProposalRetirement.lean:26` `fail_if_success constructor`).
- **`C29-C` (`-66` net LOC):** Rewired `BuildIngress.handle` onto `UnaryHandlerSpec` (`handleSpec`), collapsed `Grpc.lean` onto `UnaryHandlerSpec.handler_ok_bounded`, deleted `HydraQueueRpcLaws/BuildIngress/Served.lean` (`196` LOC) folding into `Default.lean` (`397` LOC) with compact `split_comma`, dropped `Served` imports from `Acknowledgment.lean`; deleted dead `MessageIso.encodeField_size_mono`; migrated `WorkerLocality` (`Roster.lean`, `Grouped.lean`, `Roster/Refine.lean`) to `Std.ExtTreeMap`/`Std.ExtTreeSet` and factored `attempt_changed` across `WorkerLocality` law files.
- **`C29-D` (`-273` net LOC):** Migrated `NamedEvaluationConsumer` route maps to `Std.ExtTreeMap String _ compare`; embedded `toHeldScan` + `lo_zero` directly in `Sweep` (eliminating 15-field copy + manual projection); removed unused `Service.lean` import from `docs/manual/HydraDocs/Implementation/Workers.lean`; deleted 3 zero-caller `HeldRound.Postgres.Cursor` alias theorems in `JointRealizationConsumer.lean`; compressed 8 `vcgen`-dense files in `HydraQueuePostgresLaws` and `HydraSystemLaws`.
- **Adversarial Review Fixes (`2c74e0051`, `-51` net LOC):** Added `[Std.LawfulEqOrd Op]` to `RetiringAdmission.lean`; deleted 51 lines of triplicated `Ord UInt64` / `Std.TransOrd UInt64` / `Std.TransOrd (α × β)` proofs across the 3 `WorkerLocality` files (reusing `Std.Data.ExtTreeMap`'s built-in `UInt64.instOrd`, `UInt64.instTransOrd`, `Std.instTransOrdProd`); collapsed `Publication.lean:206` to `rwa [← hrep]`; used `.valuesArray` in `Parity.lean:177,251`; restored EOF newline in `DecisionRecovery.lean`.

### Verification
- **Adversarial Review ([adversarial_review_c29_plan_vs_actual.md](./adversarial-reviews/c29_plan_vs_actual.md)):** **`PASS` × 3** (`f094e7f7`, `fcc91622`, `71523bdd`) on initial and recheck.
- **Full Check A (`task-34236`, `12m53s`):** `check-isolation.py` (`27` exes / `68` variants), `LeanImports.lean --check`, fresh Blueprint (`ok: true`, `675` entries, `171` nodes, `11,204` links, `2` open obligations) — **PASS**.
- **Full 9-Target Check B (`task-34253`, `--max-jobs 1`, `15m43s`):** `229` derivations built; all 9 targets (`lean-laws`, `cpu-policy`, `cpu-arbitration`, `hydra-lean-interface-client`, `hydra-design-manual`, `hydra-design-manual.tests.layout`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`) — **PASS (`CHECK B COMPLETE`)**.


---

## Campaign 30 — `Start.Legacy` & `ReportRanges.pullM` Unification, `ExtTreeMap` & `UnaryHandlerSpec` Sweep, Unused `cslib` Dep Removal (`f11d69980..88455320c`)

Total Lean LOC (`packages+services+docs/manual`): **`207,495 → 207,039` (`-456` net; `60 files changed, +622/-1,071`, `-449` net overall; `-26,856` cumulative vs post-C17 `b567dd8ef` `233,895` / `26.6%` of `101,134` target)** across **`1,086` files**:
- `packages+services`: **`199,163` LOC** (`1,027` files; max **`858` LOC**: `HydraWebLocal/Http.lean`; `0` files `> 1,000` LOC)
  - `impl/api/core/session`: **`116,999` LOC** (`711` files)
  - `services/`: **`2,462` LOC** (`22` files; max `415` LOC: `HydraWorkerMain.lean`)
  - `laws/proof/system-laws`: **`79,702` LOC** (`294` files; max `854` LOC: `SQLiteHeldProgress.lean`)
- `docs/manual`: **`7,876` LOC** (`59` files; Blueprint `171` nodes, `11,204` local reader links, `2` open obligations)

### Shards & Key Changes
- **`C30-A` (`-231` net LOC):** Migrated `Start.Legacy.{decodeRequest, decodeReply}` (`HydraEvaluationRpc/Grpc/Start/Client.lean`) to `Strict.decodeCanonical`; deleted `req5Schema`, `reply5Schema`, `decodeStrict_req5`, `decodeStrict_reply5` from `HydraTransportLaws/Proto/StrictRoundtrip.lean` (`185 → 65` LOC); deleted `startRequest_encode_active_eq`/`startReply_encode_active_eq` (`Observation/Core.lean`) and 4 forwarding wrappers + `export Core` (`Observation/Legacy.lean`, `306 → 237` LOC); dropped `Observation.Legacy` imports from `Authority.lean` & `Restart.lean`; migrated all 5 maps in `HydraEvaluationNixCache/Profiles.lean` to `Std.ExtTreeMap`.
- **`C30-B` (`-163` net LOC):** Deleted `ReportRanges.loopM`, added `(inconsistentMsg : String := "inconsistent range during reconstruction")` to `pullBlobM`, and defined `pullM` directly via `pullBlobM (Ext := Unit)` in `HydraEvaluation/ReportRanges/Reader.lean`; deleted `ReadOp`/`loopFree`/`pullFree`/`ReturnsFold` (`Cslib.FreeM` scaffolding) from `HydraEvaluationLaws/ReportRanges/Reader.lean`; compressed `HydraEvaluationRpcLaws/{Page/Observation, ReportRanges/Fallback, ReportRanges/Serving}.lean`, `Remote/Poll.lean`, `ShardReportIdentity.lean` (deleted 0-caller `admit_first`), `ShardAuthority.lean` (deleted 0-caller `replay`); deleted 3 empty namespace shells (`Telemetry/Report.lean`, `PlacementRpcLaws/Grpc/Routes.lean`, `AuthorityLaws/Execution/BackendSubstitution.lean`); dropped unused `ShardReportIdentity` import from `docs/manual/HydraDocs/Semantics.lean`.
- **`C30-C` (`-4` net LOC):** Migrated `Std.HashMap`/`Std.HashSet → Std.ExtTreeMap`/`Std.ExtTreeSet` across 14 Web/Placement/Planning/Store/Service files (`HydraWebLocal/Jobsets.lean`, `HydraWeb/Jobsets/{Durable, NamedQueue/Core, NativeAdmission, Publication, Remote/Config, Remote/Journal, Remote/Service}.lean`, `HydraPlacementRpc/Grpc.lean`, `HydraPlanning/Planning/LocalityFile.lean` + `Manifest.lean`, `HydraStore/RealizationObservations.lean` + `RealizationRefinement.lean`, `HydraPublicationArchiveMain.lean`); deleted 2 empty shells (`Http/Historical.lean`, `Jobsets/ScopedRegistration.lean`) and compressed 6 `HydraWebGatewayLaws` files.
- **`C30-D` (`-48` net LOC):** Migrated `DurableQueue.lean` (`charges`, `withdrawalIndex`) and `NamedRealizationConsumer` `clients` across runtime & laws (`NamedRealizationConsumer.lean`, `Port.lean`, `SQLiteHeldProgress.lean`, `Dispatch.lean`, `Service.lean`) to `Std.ExtTreeMap`; rewired `JobsetRunRegistry.Grpc.handle` onto `UnaryHandlerSpec` (preserving all 4 test-asserted error strings) and simplified `HydraRegistryRpcLaws/JobsetRunRegistry/{Grpc,Observation,History,Page}.lean`; deleted 2 empty shells in `HydraQueuePostgresLaws/RegistrationAdmission.lean`; compressed 4 `HydraQueueLaws`/`HydraRegistryLaws` files.
- **Deps & Review Fixes:** Dropped newly unused `cslib` `[[require]]` dependency from `packages/compute/evaluation/laws/lakefile.toml` and regenerated `packaging/lean-imports.json` (`exit 0`); applied Reviewer 1 fixes (`!request.profile.isEmpty` guard in `Start.Legacy.decodeReply` + `hkeyNE` in `Observation/Legacy.lean`, and docstring fix on `Serving.callBlobM_ok`).

### Verification
- **Adversarial Review ([c30-plan-vs-actual.md](./adversarial-reviews/c30-plan-vs-actual.md)):** **`PASS` × 3** (`9c460072`, `f20d7334`, `a9519b72`; Reviewer 1 rechecked `9d5d81ba2` → **`PASS`**).
- **Full Check A (`task-34392`, `11m42s`):** `check-isolation.py` (`27` exes / `68` variants), `LeanImports.lean --check`, fresh Blueprint (`ok: true`, `675` entries, `171` nodes, `11,204` local reader links, `2` open obligations) — **PASS**.
- **Full 9-Target Check B (`task-34518`, `--max-jobs 1`, `17m36s`):** `474` derivations built; all 9 targets (`lean-laws`, `cpu-policy`, `cpu-arbitration`, `hydra-lean-interface-client`, `hydra-design-manual`, `hydra-design-manual.tests.layout`, `hydra-lean-runtime.productionLibrary`, `hydra-scheduler-unwrapped`, `hydra-perl`) — **PASS (`CHECK B COMPLETE`)**.
- **Commit:** **`88455320c776b6ed78d8857f67ef4a76248f21a4`** on `vibe-coding/denotational-design` (**pushed** to `origin/vibe-coding/denotational-design`; squashed from `f11d69980..9d5d81ba2` with verified identical tree `1f704cf36e5f604aefa5f1f291176bc8f789c640`).
