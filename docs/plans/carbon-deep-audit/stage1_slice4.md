# Stage 1 Deep Denotational & Lean 4.37.1 Derivation Audit — Slice 4

**Scope:** `packages/control/{delivery,directory,elasticity,test-support}` (excl. `*laws`), `packages/gateways/{jobset,web}` (excl. `*laws`), and `services/` (all 22 executable services) — **161 files, 32,286 LOC**.

**Method & Baseline Facts:**
- Read every single file in `manifest_slice4.txt` (161/161) from line 1 to EOF with zero skimming or sampling.
- Applied Conal Elliott's denotational design rules (`reasoning-and-design-guidance.md`): separate story from implementation (Rule 3), correctness as homomorphism (Rule 4), compose before approximating (Rule 5), simple vs familiar & factor encodings out (Rule 6), reuse standard algebraic/host libraries rather than ad-hoc mini-languages (Rule 7), solve homomorphism equations in one unknown (Rule 8), prove meaning not property patches (Rule 9), and narrow domains to total types rather than partial checks (Rule 11).
- Evaluated against the verified packaging environment (`lake-manifest.json` + Nix prebuilt `.olean` closure): `Mathlib`, `Batteries`, `Cslib`, `Std` (`TreeMap`, `TreeSet`, `DTreeMap`, `Do`/`WP`), `Cli` (`lean4-cli`), `Qq` (`quote4`), `Aesop`, `Plausible`, and Lean 4 compile-time metaprogramming (`deriving`, macros, elaborators) are available across runtime packages and services. Only `HydraDeliveryApi.NamedDelivery.Core` and `HydraDirectoryApi.ExecutorDirectory.Observation` remain `Init`-only pure client probe modules.

---
## 1. `packages/control/delivery` (39 files, 4,084 LOC)

> **Constraint check:** `packages/control/delivery/api/HydraDeliveryApi/NamedDelivery/Core.lean` (38 LOC) is one of the two pure client probe modules that must remain `Init`-only. All other 38 files (4,046 LOC) are runtime/session modules eligible for full `Std`/`Batteries`/`Mathlib`/`Cslib` and metaprogramming collapse.

### 1.1 Denotational Gaps (Conal Rules 3, 4, 6, 8, 9)
- **Wire encoding conflated with semantic domain (`HydraDelivery/NamedDelivery.lean:23-54, 88-141`; `HydraDelivery/NamedDelivery/Issue.lean:77-181`; `HydraDelivery/NamedDelivery/Issuance.lean:16-36`):**
  - `Order` (`NamedDelivery.lean:23-50`) stores `history` and `scope` as raw `String`s and `request`, `generation`, `operation`, `assignment`, `claimant` as decimal `String`s; `Issuance.Selection` (`Issuance.lean:29`) stores `invocation : String`; `Direct.Request` (`Direct/Command.lean:31`) stores `assignment : String`.
  - Worse, `Issue.assembleChecked` (`Issue.lean:77-105`) takes typed `UInt64`/`Nat` fields from `Winner`, formats them to `String` via `toString` (`Issue.lean:80-83`) to build a wire `Order`, and **immediately re-parses them back** via `order.validate` (`Issue.lean:88`)! Because essence and wire encoding are entangled (violating Rules 3 and 6), `Issue.lean:113-181` spends **69 LOC** (`validate_interpret` + `attributed`) doing `split at h <;> try contradiction` parser-inversion proofs over `toString` → `parseCanonicalUInt64`.
  - **Denotational fix:** Promote `CheckedOrder` (`HexDigest 32`, `UInt64`, `Nat`, `SafeAbsPath`, `Expected`, `Claim`) to be the primary domain `Order`, and derive `OrderWire` as an explicit partial bijection (`Prism OrderWire Order` / `FromJson` + `ProtoMessage` boundary codec). `Issue.assemble` becomes pure typed construction with a ~10-line structural proof.
- **Four ad-hoc imperative write-once file-pair state machines (`Files/NamedDelivery/{Files,Acknowledgement,Command,Issuance}.lean`, `Files/NamedDelivery/Direct/Command.lean`, `Nix/Store/NamedReceipt/Receiver.lean`):**
  - Scheduled issuance (`Files/NamedDelivery/Issuance.lean:28-72`), direct issuance (`Files/NamedDelivery/Direct/Command.lean:58-99`), sender ACK + `.publication` (`Files/NamedDelivery/Command.lean:169-203, 235-256`), and receiver `.delivery.json` (`Receiver.lean:32-123`) all hand-code the same monotone semilattice transition: *write-once immutable binding under `.lock` via atomic `.new` rename, optionally followed by a monotone `none → some firstConfirmation` transition, rejecting conflicting replays*.
  - Factoring a pure algebraic transition `MonotoneCell Binding Confirmation` + one POSIX directory-locked atomic-pair interpreter eliminates 4 bespoke imperative `if ← regular ... else if exported then throw ...` state machines.
- **Three divergent re-encodings of the same 9-conjunct issuance agreement predicate:**
  - `HydraDelivery/NamedDelivery/Publication.lean:77-88` (`bindEntry`), `HydraDeliveryFiles/NamedDelivery/Acknowledgement.lean:38-48` (`validateEvent`), and `HydraDeliveryPostgres/NamedDelivery/Journal/Read.lean:46-54` (`agrees`) all check overlapping subsets of the same attribution equation (`selection`, `receiver`, `directory`, `citation`, `evidence`, `registration?`, `winner`, `Issue.assemble == order`, `checkReport`). A single decidable `VerifiedIssuance` predicate in `HydraDelivery/NamedDelivery/Publication.lean` makes every adapter (Files, Postgres, Archive gRPC, Subscriber) homomorphic to one definition.

### 1.2 Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` Replacements
- **5x ad-hoc random hex / tag generators → `HydraFoundation.Hex` + shared `freshTag`:**
  - `NamedDelivery.lean:243-246` manually converts 32 random bytes via `Nat.digitChar (byte.toNat / 16)` and then runs a runtime check `unless Hydra.Hex.isLowerHex 64 nonce do throw ...`. Replace with a proved-total `Hydra.Hex.HexDigest.random 32 : IO (HexDigest 32)`.
  - `NamedRetention.lean:160`, `NativePublication.lean:131-132`, and `SQLite/NamedDelivery/Worker.lean:38` duplicate `(toJson ((← IO.getRandomBytes 16).data.map UInt8.toNat)).compress`, whereas `Receiver.lean:82,284` already uses `Hydra.Store.NamedReceipt.freshTag`.
- **Imperative `Std.HashSet` path-overlap loops → prefix-free `Std.TreeSet` path algebra:**
  - `Acknowledgement.lean:50-68` (`checkPath`, `ackNames`, `checkAckPaths`) and `Receiver.lean:274-281` (`runFamily` prefix checks) manually check string prefixes and `HashSet.containsThenInsert`. Using canonical segment lists `List NonEmptyPathSeg` in a `Std.TreeSet` checks both exact collisions and directory-prefix aliasing (`p.startsWith (dir ++ "/")`) in one pure decidable check.
- **`Command.Summary` (`Command.lean:264-272, 310-324`):**
  - `Summary` (`confirmed`, `skipped`, `unresolved : Nat`) is a 3-counter `AddCommMonoid`; `reconcile` folds `inventory.entries` via `Monoid` summation rather than manual record-update branches.

### 1.3 Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)
- **`deriving ProtoMessage` for `HydraDeliveryRpc/NamedDelivery/Generated.lean` (111 LOC → ~30 LOC):**
  - `Generated.lean:31-110` writes out manual `ProtoSchema` lists and 12-deep nested tuple `MessageIso` projections (`v.2.2.2.2.2.2.2.2.2.2.2.1`) for `Order`, `Request`, `Reply`, `ArchiveRequest`, `ArchiveReply`. A compile-time Lean 4 `deriving ProtoMessage` handler (using `Lean.getStructureInfo` / `Qq` in `HydraTransport.Proto.Schema`) derives `.schema`, `.iso`, `.encode`, `.decode` at declaration time with zero runtime overhead.
- **Generic `CanonicalEchoRpc` combinator for `HydraDeliveryRpc/NamedDelivery/{Grpc,Archive}.lean` (235 LOC → ~85 LOC):**
  - Both `Grpc.lean:30-133` and `Archive.lean:31-100` repeat the exact same canonical-reencoding echo-authenticated unary gRPC wrapper (size check ≤ `limit`, proto decode, `guard (bytes == encodeRequest q)`, reply echoing `encodeRequest q`, `decodeReply` filtering `bytes == encodeReply q r`, `UnaryHandler` status mapping, `2 * limit + 65536` HTTP/2 receive window, `monoMsNow ≥ deadline` guard, `listenH2c` port/limit validation). Extracting one generic `CanonicalEchoRpc` into `HydraTransport.Grpc` collapses ~150 LOC across `Grpc.lean` and `Archive.lean` (and reuses directly in `HydraElasticityRpc`).
- **Redundant custom `FromJson` + `Opaque.Representation` boilerplate:**
  - `Receiver.lean:17-29` hand-rolls `FromJson OrderRecord` and `record` solely to verify canonical JSON round-trip, which `Command.readExact` (`Files.lean:14-19`) already provides via `deriving FromJson, ToJson`.
  - `NativePublication.lean:19-83, 134-150` uses `private opaque box` with ~55 LOC of manual `.wrap`/`.unwrap` boilerplate across 4 structures (`Completed`, `Journal`, `Destination`, `Current`), whereas Lean 4.37.1 `module` `private mk ::` already hides constructors across module boundaries without `import all`.

### 1.4 Dependent Types & Total Domains (Rule 11)
- **Mutually-exclusive `Option` triples/pairs → Sum types:**
  - `Command.Sender` (`Command.lean:21-30, 51-57, 132-145`): `publisher? : Option String` and `directSocket? : Option String` are checked twice at runtime to ensure *exactly one* is `some`. Replace with `inductive PublicationRoute | publisher (exe : SafeAbsPath) | directSocket (sock : SocketPath)`.
  - `Command.Listener` (`Command.lean:33-43, 81-87, 101-106`): `cache? : Option String`, `preStaged? : Option Bool`, `resumeOnly? : Option Bool` allow 24 invalid states (even `preStaged? = some false` throws!) and are re-matched twice. Replace with `inductive ListenerSource | cache (uri : NonEmptyNoNull) | preStaged | resumeOnly`.
- **Boolean mode tags + unlabelled 7-tuples → Indexed GADTs:**
  - `Postgres/NamedDelivery/Journal/Group.lean:105-127` (`ScheduledSource : Bool → Type`) and `Postgres/NamedDelivery/Managed/GroupIssue.lean:106-124` (`IssueSource : Bool → Type`) branch on `grouped : Bool` to compute raw tuple types like `GroupLink × Render × Id × Array UInt64 × UInt64 × ...`. Replace with a named 2-constructor GADT/inductive `ManagedSource`.
  - `GroupIssue.lean:18-50, 69-73`: `GroupSelection link` is a verbatim copy of `GroupSelectionWith link none`; defining `abbrev GroupSelection link := GroupSelectionWith link none` deletes 25 LOC immediately.
- **Total scalar & path subtypes:**
  - Replace repeated `0 < port && port < UInt16.size`, `0 < maxBytes && maxBytes < UInt32.size`, `0 < deadlineMs`, and `!path.contains '\x00' && path.startsWith "/"` checks (scattered across 11 functions) with shared validated boundary types (`NonZeroPort`, `PayloadLimit`, `PosMillis`, `SafeAbsPath`) whose `FromJson` decoders validate once at ingestion.
  - Note: in `Core.lean:20-36` (keeping `Init`-only), `observeOnly : Bool` in `perform` can be replaced by passing `mode : Option Unit` or indexing `perform` directly on whether a prior reference exists, removing `Session.action`'s unreachable `"wrong phase for delivery reference"` error branch (`NamedDelivery.lean:204-209`)!

### 1.5 Parallel / Monomorphized Implementations & Proof-Surface Collapse
- **Scheduled vs Direct file issuance (`HydraDelivery/NamedDelivery/Issuance.lean` + `Files/.../Issuance.lean` [166 LOC] vs `HydraDelivery/NamedDelivery/Direct.lean` + `Files/.../Direct/Command.lean` [192 LOC]):**
  - Both synthesize an `Issue.Citation`, invoke `Issue.assembleChecked`, acquire `Command.withLock destination`, enforce companion mutual exclusion (`.direct` vs `.issuance`), verify replay idempotence, and atomically write companion + `destination`. Parameterizing one `IssuanceRunnerSpec` over the citation projection collapses ~130 LOC and unifies `Direct.issue_matches` and `Issuance.replay_iff` into one theorem.
- **File-backed vs Postgres-backed Named Publication Journal (`Files/NamedDelivery/{Command,Acknowledgement}.lean` [425 LOC] vs `Postgres/NamedDelivery/Journal*.lean` [379 LOC]):**
  - Both implement the identical monotone 2-stage store (`reserve Issuance.Stored` → `deliver` → `commit first Json`), already sharing `Command.retry` (`Postgres/NamedDelivery/Journal.lean:98`), but duplicating state loading and full issuance revalidation. Extracting a `PublicationJournal m` algebra with one pure verification layer shrinks both implementations and collapses downstream `HydraDeliveryLaws` obligations onto the single pure state transition.

### 1.6 Quantified LOC Table — `packages/control/delivery`
| Sub-package | Files | Current LOC | Target Derived LOC | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---:|---|
| `api` (`Init`-only) | 1 | 38 | 34 | -4 | Index `perform` by known-reference presence instead of `Bool` |
| `core` | 8 | 1,035 | 690 | -345 | Typed `Order` domain + boundary `OrderWire` prism (collapses `Issue.attributed`); unified `VerifiedIssuance` predicate |
| `implementations/files` | 7 | 735 | 440 | -295 | Single `MonotoneFilePair` interpreter for scheduled/direct/ACK; sum types for `Sender`/`Listener` routes; `TreeSet` path check |
| `implementations/grpc` | 3 | 346 | 115 | -231 | `deriving ProtoMessage` (-81 LOC) + generic `CanonicalEchoRpc` in `HydraTransport` (-150 LOC) |
| `implementations/nix` | 6 | 925 | 710 | -215 | Module-private constructors replacing `opaque box` wrappers; `Command.readExact` in `Receiver`; shared `freshTag` |
| `implementations/postgres` | 9 | 766 | 535 | -231 | Collapse `GroupSelection`/`GroupSelectionWith`; replace `Bool → Type` raw tuples with GADT; reuse `VerifiedIssuance` |
| `implementations/sqlite` | 4 | 174 | 135 | -39 | Shared `NativePublication` SQL traits + `freshTag` |
| `session` | 1 | 65 | 55 | -10 | Direct phase indexing eliminating impossible `Routed` branches |
| **Total `delivery`** | **39** | **4,084** | **2,714** | **-1,370** | **-33.5% honest net reduction** |

---
## 2. `packages/control/directory` (10 files, 896 LOC)

> **Constraint check:** `packages/control/directory/api/HydraDirectoryApi/ExecutorDirectory/Observation.lean` (68 LOC) is the second of the two pure client probe modules that must remain `Init`-only. All other 9 files (828 LOC) can freely use `Std`/`Batteries`/`Mathlib`/`Cslib`/`Cli` and Lean 4 metaprogramming.

### 2.1 Denotational Gaps (Conal Rules 3, 4, 6, 8, 9)
- **Representation leaks extensional equality (`HydraDirectoryApi/ExecutorDirectory.lean:53-71`; `HydraDirectorySession/Protocol/ExecutorRegistration.lean:105-108`):**
  - `Snapshot` uses `entries : Std.HashMap Role (Nat × Option (Entry Route))` with missing keys interpreted as `(0, none)`. Because `Std.HashMap` has bucket-order variance and permits explicit `(0, none)` (or impossible `(0, some e)`) entries in `entries`, `ExecutorRegistration.lean:105-108` must define a separate equivalence relation `Agrees s t` (*"Two snapshots can store entries in different orders and agree on all directory observations"*), violating Conal Rule 4 (*"Things are equal exactly when their meanings are equal"*).
  - Meanwhile, `Postgres/ExecutorDirectory.lean:28, 148-149` enforces `CHECK (revision > 0)` in SQL and parses `{ r : Nat // 0 < r }`.
  - **Denotational fix:** Model `Snapshot` as `identity : Identity` paired with `entries : Std.TreeMap Role { c : VersionedCell (Option (Entry Route)) // 0 < c.revision }` (computationally realizing `Role →₀ PositiveVersionedCell`, with derived `Ord Role`). Then representation equality `s = t` **is** semantic observational equality `Agrees s t`, `(0, _)` states are unrepresentable, and the Postgres table invariant matches the Lean type 1-to-1.
- **SQL-only operation missing from pure directory algebra (`HydraDirectoryPostgres/ExecutorDirectory/Refresh.lean:13-49` vs `HydraDirectoryApi/ExecutorDirectory.lean:156-166`):**
  - `ExecutorDirectory.lean:156-166` defines the predicate `Snapshot.refreshableAt`, but the actual state transition (`refresh`: insert at rev 1 if rev 0; no-op without bumping revision if `worker` already matches at undrained `address`; bump `revision + 1` and swap `worker` if `worker` differs at undrained `address`) exists **only** as raw PostgreSQL CTE strings in `Postgres/Refresh.lean:13-40`! Defining pure `Snapshot.refresh` in `ExecutorDirectory.lean` makes `Postgres.refresh` a direct homomorphism of the core model rather than an ad-hoc SQL-only semantics.

### 2.2 Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` / `Cli` Replacements
- **`Std.TreeMap` replacing `Std.HashMap` in `Snapshot` (`ExecutorDirectory.lean:58`):** gives canonical sorted representation, `DecidableEq (Snapshot Route)`, and extensional `Eq` without `Agrees`.
- **`Mathlib` `Preorder` instance on `Observation` (in `ExecutorDirectory.lean`, importing `Init`-only `Observation.lean`):** `Observation.Advances` (`Observation.lean:22-34`) is a `Preorder` (reflexive + `Advances.trans`), reusable with order/monotone trace lemmas.
- **`Cli` (`lean4-cli`) + `Hydra.Sql.parseCanonicalUInt64` in scheduler CLI commands (`Scheduler/ExecutorDirectory/Command.lean:15-58, 79-100`; `Scheduler/ExecutorDirectory/Kubernetes/Command.lean:24-47`):**
  - `Command.lean:18-27` re-implements `number` and `claimant` canonical `UInt64` parsing from scratch and hand-matches raw `List String` argument lists (`["provision"]`, `"show" :: fields`, `["register", path, worker, host, port]`, `[action, path]`). Replace with `Cli` subcommands (`provision`, `show`, `register`, `drain`, `withdraw`, `k8s-refresh`).

### 2.3 Lean 4 Metaprogramming (`deriving`, Macros, Elaborators)
- **Derived `ToJson`/`FromJson` for CLI observations (`Scheduler/ExecutorDirectory/Command.lean:38-44, 65-75`):**
  - `Command.lean:38-44` manually constructs `Json.mkObj` for directory observations and compares raw `Json` (`saved == observation current role`, line 71) after partially decoding `"role"` via `Hydra.Config.decodeObj`. A typed `ObservationWire` structure with `deriving ToJson, FromJson, DecidableEq` replaces manual `Json.mkObj` assembly and partial decoding.
- **Typed Postgres row decoder (`Postgres/ExecutorDirectory.lean:137-163`):**
  - `read` concatenates 7 columns with `concat_ws(':', ...)` in SQL, splits on `"\n"` and `":"`, and manually parses `UInt64`, positive `Nat`, hex `journal`, hex `worker`, hex `host`, `port`, and `0/1` `draining`. A typed `FromPgRow` tuple/structure decoder eliminates string-splitting fragility and boilerplate error plumbing.

### 2.4 Dependent Types & Total Domains (Rule 11)
- **Unify `Address` and `Postgres.ServiceAddress` (`ExecutorDirectory.lean:19-24` vs `Postgres/ExecutorDirectory.lean:69-94`; `Admission/Config.lean:28-35`):**
  - `ExecutorDirectory.Address` documents `"Service port in the range 1 through 65535"` in prose while typing `host : String` and `port : Nat`. Consequently, `Postgres/ExecutorDirectory.lean:69-94` spends 26 LOC defining `ServiceAddress` (`hostValid`, `portPos`, `portBound`, `ofAddress?`, `toAddress`), and `Admission/Config.lean:32-34` re-validates `!host.trimAscii.isEmpty && !host.contains '\x00' && 0 < port && port < UInt16.size` a third time! Put `ValidHost` and `NonZeroPort` (`{ p : UInt16 // p ≠ 0 }`) directly into `ExecutorDirectory.Address` once.
- **Non-blank evaluator journal authority in `Role` (`ExecutorDirectory.lean:27-32`; `Postgres/ExecutorDirectory.lean:99-103`; `Admission/Config.lean:48`; `Scheduler/Command.lean:31`):**
  - Postgres encodes `Role.realization claimant` as `journal = ""` (`Postgres/ExecutorDirectory.lean:100`), forcing `key`, `Admission.roster`, and `Command.parseRole` to throw at runtime if `Role.evaluation`'s `authority` is blank. Typing `Role.evaluation (claimant : UInt64) (authority : NonBlankString)` makes `Role → UInt64 × String` a total injection with zero runtime errors.

### 2.5 Parallel Implementations & Proof-Surface Collapse
- **Unified `Provider` homomorphism (`Memory.lean`, `Postgres/ExecutorDirectory.lean`, `Postgres/Refresh.lean`):**
  - Lifting `Snapshot.refresh` into `HydraDirectoryApi/ExecutorDirectory.lean` alongside `Snapshot.update` gives `Provider` a complete pure specification so `HydraDirectoryLaws` proves refinement against canonical `Std.TreeMap`-backed `Snapshot` equality (`=`) rather than custom `Agrees` setoid reasoning.

### 2.6 Quantified LOC Table — `packages/control/directory`
| Sub-package | Files | Current LOC | Target Derived LOC | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---:|---|
| `api` (`Observation.lean` `Init`-only + `ExecutorDirectory.lean`) | 2 | 243 | 215 | -28 | Total `Address`/`Role` domains; `Std.TreeMap` positive-revision `Snapshot`; pure `Snapshot.refresh` |
| `implementations/memory` | 1 | 17 | 17 | 0 | Already minimal `Std.Mutex` interpreter |
| `implementations/postgres` | 2 | 239 | 160 | -79 | Delete duplicate `ServiceAddress` (-26 LOC) & runtime `key` check; typed SQL row codec |
| `implementations/scheduler` | 4 | 244 | 155 | -89 | `Cli` subcommands, derived `ObservationWire` JSON codec, total `Address`/`Role` types |
| `session` | 1 | 153 | 135 | -18 | Drop `Agrees` setoid in favor of canonical `Snapshot` equality `=` |
| **Total `directory`** | **10** | **896** | **682** | **-214** | **-23.9% honest net reduction** |

---
## 3. `packages/control/elasticity` (33 files, 6,475 LOC)

### 3.1 Denotational Gaps (Conal Rules 3, 4, 6, 7, 8, 9)
- **Flattened boolean/option state space in host diagnostics & reconciliation (`WarmPool/BlockingReason.lean:94-228`; `SchedulerPostgres/WarmPool/PostgresHostGroup.lean:155-196, 395-533, 613-721`):**
  - `diagnoseHostMember` (`BlockingReason.lean:94-130`) takes **14 flat `Bool`/`Option` parameters** (`allowReopen`, `allowDrain`, `drainRequested`, `admitted`, `held`, `generation`, `live`, `routeReachable`, `directoryPresent`, `directoryDraining`, `directoryRouteMatches`, `directoryWorker`, `expectedWorker`, `activationPending`), admitting impossible combinations (e.g., `directoryPresent = false` with `directoryWorker = some w`, or `routeReachable = false` with `live = some a`). Because of that flat encoding, `diagnoseHostMember_isEmpty_iff` (`BlockingReason.lean:132-227`) requires **96 lines** of manual case-splitting.
  - Meanwhile, `decideMemberAction` (`PostgresHostGroup.lean:171-196`), `Host.decide` (`WarmPool/Host.lean:126-138`), and `WarmPool.reconcile` (`WarmPool.lean:133-155`) express three closely related single-member lifecycle controllers without a shared pure denotational model.
  - **Denotational fix:** Factor a single structured observation product `MemberView` (`GateState × ProbeResult × Option (Directory.Entry Address) × BarrierStatus`) and a pure readiness predicate `MemberView.Ready policy`. Derive both `diagnose` (each factor's discrepancy from `Ready`) and `decideAction` (minimal monotone step toward `Ready` or `Drained`), collapsing `diagnoseHostMember_isEmpty_iff` to ~10 lines of `simp`.
- **Untyped embedded PL/pgSQL procedures duplicating pure Lean state machines (Rules 3 & 7 — *"Design libraries, not languages"*):**
  - `HostGroupActivation.lean:80-167` defines a clean pure Lean state machine (`ActivationState.{close, reopen, activateFresh, replayActivated}`, `mintActivationToken`), **and then re-implements the exact same logic twice in raw PL/pgSQL strings**: 70 LOC in `Postgres/Managed.lean:375-445` (`activationBarrierDdl` triggers) and 135 LOC in `HostGroupActivation.lean:402-537` (`DO $activate$ ... PERFORM set_config('hydra.act_reply', ...)`).
  - Worse, `PostgresHostGroup.lean:748-941` (`recoverPrejoinHost`) embeds a **175-line imperative PL/pgSQL program** (`DO $prejoin_atomic$`, lines 776-940) executing `CREATE TABLE IF NOT EXISTS` inside a runtime recovery command, imperative cursor loops (`FOR rec IN ... LOOP`), legacy table migration (`Step A2`), and `PERFORM set_config('hydra.prejoin_retired', ...)` to smuggle JSON out of a `DO` block.
  - **Denotational fix:** Move `CREATE TABLE prejoin_{recoveries,incidents}` to schema provisioning, read the locked snapshot (`FOR UPDATE`) into Lean, evaluate a pure, theorem-backed Lean transition `PrejoinRecovery.decide` / `ActivationState.step`, and execute one parameterized batch SQL write CTE. This eliminates ~240 LOC of unverified PL/pgSQL and brings H11 safety (`never retire claimed launches`) under Lean proof rather than SQL prose comments.
- **String-prefix error classification (`HostGroupActivation.lean:32-77`; `PostgresHostGroup.lean:248, 513-518, 559-740`):**
  - Functions throw `IO.userError "[known_refusal] ..."` and callers re-parse error strings via `msg.startsWith "[election_missed]"` / `msg.contains "uncertain warm gate write"` (`classifyHostGroupError`, lines 64-76). Using `ExceptT HostGroupError IO` keeps failure classes typed end-to-end and formats tags once at the JSON/CLI boundary.

### 3.2 Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` Replacements
- **`Mathlib.Order.Monotone.Basic` (`MonotoneOn`) in `Planning/Baseline/Relay/Core.lean:18-59`:** `consistentCpu` checks `(a.clockUsec ≤ b.clockUsec → x ≤ y) ∧ (b.clockUsec ≤ a.clockUsec → y ≤ x)`, which is `MonotoneOn` of the cumulative CPU counter over timestamps.
- **`Std.TreeSet UInt64` in `Postgres/Managed.lean:458-468` (`Election.owner`):** replaces `IO.mkRef (c.claimants, pulse)` + `O(n)` `Array.erase who` per completed turn.
- **Consolidate duplicate 64 KiB file readers & atomic writers (`Files/Planning/Baseline/Relay.lean:48-99` & `Files/WarmPool/Pressure.lean:27-35`):**
  - Both hand-roll 64 KiB bounded regular-file JSON reads (`file.read 65536` + `file.read 1` empty check + `String.fromUTF8?` + `Json.parse`), and `Files/Relay.lean:65-99` hand-rolls temp-file staging + `rename` + `removeFile` cleanup instead of calling `Hydra.Fs.writeAtomic` (already used in `Systemd/WarmPool.lean:82`).
- **Consolidate duplicate 4-level `Baseline.FilePolicy` strict field checkers (`Rpc/Planning/Baseline/Relay.lean:13-30` vs `Scheduler/WarmPool/Settings.lean:28-51`):**
  - Both manually check the identical nested JSON key lists `["sample", "expected", "maxAgeUsec", "persistUsec"]` → `["worker", "scope", "clockId", "incarnation"]` → `["provider", "identity", "domain", "memoryBasis"]`.

### 3.3 Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)
- **`deriving ProtoMessage` + `CanonicalEchoRpc` in `HydraElasticityRpc/Planning/Baseline/{Generated,Grpc}.lean` (206 LOC → ~75 LOC):**
  - `Generated.lean` (77 LOC) has manual `ProtoSchema` + 11-tuple `MessageIso` boilerplate (`v.2.2.2.2.2.2.2.2.2.2.1`); `Grpc.lean` (129 LOC) is the third copy of the canonical-reencoding challenge-echo unary gRPC pattern (`decodeRequest` filtering `bytes == encodeRequest nonce`, `decodeReply` filtering `bytes == encodeReply nonce pair`, `limitUnaryRequest` 5-byte frame header check).
- **`deriving StrictFromJson` / `deriving ToJson` across config and report types (~280 LOC saved):**
  - Hand-written `ToJson`, `FromJson`, and `SchemaObj` codecs appear in `WarmPool/BlockingReason.lean:51-90` (40 LOC), `HostGroupActivation.lean:183-263` (81 LOC), `PostgresHostGroup.lean:49-127` (79 LOC), `GroupFleet/Config.lean:220-268` (49 LOC), `Managed/Intake.lean:180-200` (21 LOC), and `Runtime/WarmPool/Command.lean:26-42, 81-125` (55 LOC). A compile-time `deriving StrictFromJson, ToJson` handler in `HydraFoundation.Config` (rejecting unknown object keys automatically from structure field names) eliminates this entire class of boilerplate.
- **Declarative typed JSON structs for Kubernetes API resources (`Kubernetes/WarmPool.lean:49-265`, ~215 LOC → ~70 LOC):**
  - Replace ~215 LOC of imperative nested `Hydra.Config.decodeObj` pyramids over untyped `Lean.Json` (`Deployment`, `Pod`, `ReplicaSet`, `List`) with small typed structures (`K8sMeta`, `K8sOwnerRef`, `K8sDeployment`, `K8sPod`, `K8sList α`) using `deriving FromJson`.

### 3.4 Dependent Types & Total Domains (Rule 11)
- **Pre-validated `WarmPool.Postgres.Config` (`Postgres/WarmPool.lean:32-128`):**
  - `Config` currently stores raw `String`s for `history`, `wireHistory`, `scope`, raw `Array Limit`, and raw `Array UInt64`, forcing `fleet`, `bind`, and `checkClaimant` to re-parse hex digests, `CanonicalLimits`, and `CanonicalRoster` inside `IO` at **15+ call sites**. Storing `HexDigest 16`, `HexDigest 32`, `CanonicalLimits`, and `CanonicalRoster` inside `Config` makes `Config.bind : Config → Mode → Binding` a **pure total function** and deletes `Fleet` and `fleet`.
- **Replace invalid boolean/option combinations with sum types / GADTs:**
  - `Kubernetes.Config` (`Kubernetes/WarmPool.lean:18-23, 39-47`): `kubectl : Option FilePath` + `k3s : Option FilePath` → `inductive K8sClient | kubectl (p : SafeAbsPath) | k3s (p : SafeAbsPath)`.
  - `SchedulerPostgresHost.AdmissionFields` (`PostgresHost.lean:59-68, 81-87`): `controlledIntake : Option Bool` + `reserveWhileCold : Option Bool` (throwing on `(true, true)`) → decode directly into `IntakeMode` (`live | cold | controlled`).
  - `ActivationState` (`HostGroupActivation.lean:80-167`): 9 fields with coupled `Bool`/`Option` invariants → 3-constructor inductive (`closed | openPending | openActivated`).
  - `GroupConfig` vs `SharedGroupConfig` (`GroupFleet/Config.lean:94-160`): `GroupConfig` has `groupedManaged : Bool` (required to be `true`!) and embeds into `SharedGroupConfig.ofSingle`; unify via `SharedGroupConfig` over non-empty `lanes`.

### 3.5 Parallel Implementations & Proof-Surface Collapse
- **Duplicate `RouteState` & group advertisement/registration flows:**
  - `PostgresHost.routeState` (`PostgresHost.lean:133-145`) and `GroupFleet.parseGroupRouteStatusRow` (`GroupFleet/Runtime.lean:79-111`) compute the exact same `RouteState` (`disabled | dormant | serving`); `parseGroupRouteStatusRow` should decode a `Directory.Entry` + `gate` and call pure `routeState`.
  - `GroupFleet.advertiseGroupM` (`GroupFleet/Runtime.lean:274-322`), `PostgresHostGroup.reconcileGroupWithProbes` (`PostgresHostGroup.lean:395-533`), and `PostgresHostGroup.registerGroupMemberWithHook` (`PostgresHostGroup.lean:613-721`) duplicate parallel `RouteCheck` probing, directory refresh, post-mutation re-observation, and JSON member-report assembly (~190 LOC collapsible into one shared `reconcileMembers` engine).
- **Proof-surface collapse:** Lifting `ActivationState`, `PrejoinRecovery`, and `MemberView` transitions out of PL/pgSQL and `IO` loops into pure total functions collapses `HydraElasticityLaws` obligations from effectful `vcgen` / SQL string reasoning to pure decidable transition theorems.

### 3.6 Quantified LOC Table — `packages/control/elasticity`
| Sub-package | Files | Current LOC | Target Derived LOC | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---:|---|
| `core` | 10 | 865 | 620 | -245 | Structured `MemberView` collapsing `BlockingReason` + 96-line proof; unified pure host/pool step |
| `implementations/files` | 2 | 152 | 90 | -62 | Shared bounded JSON reader + `Hydra.Fs.writeAtomic` |
| `implementations/grpc` | 3 | 261 | 105 | -156 | `deriving ProtoMessage` (-55 LOC) + `CanonicalEchoRpc` (-74 LOC) + `StrictFromJson` (-27 LOC) |
| `implementations/kubernetes` | 2 | 451 | 285 | -166 | Typed K8s resource structs with `deriving FromJson`; `K8sClient` sum type |
| `implementations/postgres` | 3 | 1,193 | 910 | -283 | Total `Postgres.Config` (`HexDigest`, `CanonicalRoster`, pure `bind`); `Std.TreeSet` election pulse; derived `Term` JSON |
| `implementations/runtime` | 1 | 148 | 110 | -38 | Derived `ToJson` report structures |
| `implementations/scheduler` | 3 | 206 | 130 | -76 | `deriving StrictFromJson` replacing manual 4-level field validators |
| `implementations/scheduler-postgres` | 5 | 2,676 | 1,740 | -936 | Pure Lean `ActivationState`/`PrejoinRecovery` replacing 310 LOC embedded PL/pgSQL; `ExceptT HostGroupError`; unified `SharedGroupConfig`, `routeState`, and member reconciler; `deriving StrictFromJson`/`ToJson` |
| `implementations/sqlite` | 2 | 115 | 90 | -25 | Shared `Demand` row decoder across `WarmPool` & `Inspection` |
| `implementations/systemd` | 1 | 244 | 205 | -39 | Validated `SystemdUnit`/`SafeAbsPath` types |
| `session` | 1 | 164 | 155 | -9 | Already concise `Cslib` choreography projection via `Transcript.Spec` |
| **Total `elasticity`** | **33** | **6,475** | **4,440** | **-2,035** | **-31.4% honest net reduction** |

---

## 4. `packages/control/test-support` (4 files, 171 LOC)

### 4.1 Audit Findings (`Assertions.lean`, `Grpc.lean`, `Net.lean`, `Temp.lean`)
- **Clean, minimal test fixture primitives:** `Grpc.lean` (43 LOC), `Net.lean` (32 LOC), and `Temp.lean` (31 LOC) cleanly bracket ephemeral IPv4 loopback listeners, `H2.StreamHandler` / `Grpc.Server` tasks, and temporary SQLite databases (including `-journal`/`-wal`/`-shm` cleanup).
- **Redundant assertion aliases (`Assertions.lean:9-28, 42-49`):** `require`, `check`, `expect`, and `checkMsg` are 4 names for `unless condition do throw (IO.userError message)`, and `reject` / `requireFailure` are 2 names for expected-failure checks. Keep `abbrev` aliases only where needed during migration, and add a thin `Plausible.Testable` runner helper (`checkProperty`) so standalone fixtures can execute property-based checks against pure specifications (Conal Rule 11: *"Where do we get the tests?"* — from homomorphisms!).
- **TOCTOU warning on `freeLoopbackPort` (`Net.lean:28-29`):** `freeLoopbackPort` binds port `0`, closes the socket, and returns the `UInt16` port, creating an inherent OS port-reuse race before the caller rebinds. Prefer passing the bound `TCP.Socket.Server` via `withLoopbackListener` / `withH2Peer` wherever supported, or mark `freeLoopbackPort` explicitly for subprocesses that cannot inherit an open listening FD.

### 4.2 Quantified LOC Table — `packages/control/test-support`
| Sub-package | Files | Current LOC | Target Derived LOC | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---:|---|
| `HydraTestSupport` | 4 | 171 | 150 | -21 | Deduplicate assertion helpers; prefer `withLoopbackListener` over `freeLoopbackPort` |

---
## 5. `packages/gateways/jobset` (18 files, 4,013 LOC)

### 5.1 Denotational Gaps (Conal Rules 3, 4, 6, 8, 9)
- **Effectful record-of-closures `Service` + 13-hook `ParityReadOverlay` (`HydraJobsetApi/Service/Types/Port.lean:77-372`):**
  - First, `Port.lean:163-372` defines `namespace Hydra.Web.Jobsets` (`ParityReadSource`, `ParityReadOverlay`, `defaultParityQuery`) directly inside `HydraJobsetApi`, entangling the pure API contract with web-gateway adapter assembly.
  - Second, `defaultParityQuery` (`Port.lean:243-372`) mixes pure projections of jobset state (`compareRuns`, `compareSteps`, `reproduction`, `products`, `evaluatedJobs`, `aggregateConstituents`, `runDiagnostics`) with effectful **N+1 `IO` query loops** (e.g., `.jobAnalytics` at lines 298-311 calls `src.run` in a `for run in h.runs` loop; `.channels` at lines 348-361 calls `src.read` in a `for s in matching` loop) and 13 optional `IO` override callbacks in `ParityReadOverlay` (lines 177-195).
  - **Denotational fix:** Specify a pure `JobsetWorld` denotation (`Projects`, `JobsetConfigs`, `Runs`, `QueueSnapshot`) and define all 19 `ParityQuery` answers as pure functions on `JobsetWorld`. Then each backend (in-memory local, SQLite, Postgres) implements `ParityQuery` as a homomorphism (using a single SQL query where appropriate, instead of N+1 `src.run` loops).
- **Unindexed `ParityResponse` requiring a 19×21 diagonal runtime matcher (`Service/Types/Parity.lean:511-629` vs `Protocol/JobsetGateway/Core.lean:105-122`):**
  - `Protocol/JobsetGateway/Core.lean:105-122` already uses a command-indexed dependent return family `Reply : Command → Type` — *except* for `.parityQuery`, where `ParityResponse` (`Parity.lean:560-582`) is an unindexed 21-constructor sum mirroring the 19-constructor `ParityQuery`, requiring `ParityQuery.matchesResponse` (`Parity.lean:596-629`) to do a 34-line diagonal runtime match!
  - Replacing `ParityResponse` with an indexed family `ParityReply : ParityQuery → Type` (returning `Result (ParityReply q)` with `.unsupported | .notFound | .ok (reply : ParityReply q)`) eliminates `ParityResponse` and cross-variant mismatches at compile time, leaving only key-equality refinements in `ParityReply q`.
- **Triplicated status types (`Core.lean:19-33` `Status` vs `Catalog.lean:22-24` `WorkStatus` vs `SQLite/AttemptLogs.lean:17-37` `TerminalStatus`):**
  - `Status` and `WorkStatus` have the **exact same 6 constructors** (`pending | running | succeeded | failed | unconfirmed | cancelled`), while `TerminalStatus` duplicates the 4 terminal constructors plus 28 lines of manual `toStatus`, `ofStatus?`, `ToJson`, and linear-scan `FromJson` (`AttemptLogs.lean:24-44`).
  - Factoring `inductive TerminalStatus | succeeded | failed | cancelled | unconfirmed` and `inductive Status | pending | running | terminal (t : TerminalStatus)` deletes `WorkStatus` and `TerminalStatus.{toStatus,ofStatus?}`, types `AttemptLogs.CommandResult.status : TerminalStatus` directly (eliminating `status != .pending && status != .running` in `AttemptLogs.lean:77`), and simplifies `Catalog.Work.valid`.
- **Duplicate `Selection` structure (`Service/Types/Core.lean:11-16` vs `HydraDirect/Scheduler.lean:17-21`):** two identical `{ name : List String, output : String }` definitions in the same package.

### 5.2 Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` Replacements
- **`Std.TreeMap` / `Std.TreeSet` replacing `O(n²)` array scans in `compareRunDetails` (`Service/Types/Parity.lean:169-219`):**
  - `compareRunDetails` performs `O(n²)` nested `Array.find?` / `Array.contains` scans across `builds`, `selections`, and `declaredInputPaths`. Indexing by `Std.TreeMap Selection Build` and `Std.TreeSet String` makes run diffing `O(n log n)` and turns `compareRunDetails_added_iff` (`Parity.lean:632-650`) into a 2-line map-difference lemma.
- **`Std.TreeSet` bijection check in `Catalog.checkRows` (`Service/Types/Catalog.lean:164-166`):** replaces `(proposals.map (·.position)).qsort (· < ·) == (Array.range proposals.size).map (· + 1)`.
- **Shared `List.uniqueFilter?` lemma (`ActivityObservation.lean:32-90`; `Service/Types/Activity.lean:248, 342`):** eliminates 5 repeated `match xs.filter p with | [x] => ... | _ => none` blocks and their duplicated `cases h : ... with | nil => ... | cons b bs => cases bs` proofs.

### 5.3 Lean 4 Metaprogramming (`deriving`, Macros, Elaborators)
- **Declarative `@[json_enum]` / `deriving StrictFromJson` codecs (`HydraJobsetApi/Service.lean:15-254`; `HydraJobsetApi/AttemptLogs.lean:13-51`; `Store/Realization/Activity.lean:12-21`):**
  - `Service.lean` and `Activity.lean` contain ~130 LOC of manual string-enum `ToJson`/`FromJson` instances (`Status`, `OperationMode`, `MachineRole`, `SubscriberState`, `ActivityKind`, `ActivityOutcome`, `BuildControlAction`, `TriggerResult`, `LoadMemory`, `LoadSample`) and omit-optional-key `ToJson` instances (`Build`, `RunDetail`, `Work`, decimal-UInt64 `GrantObservation`), while `AttemptLogs.lean:16-51` writes manual `SchemaObj` applicatives for `LogKey`, `LogAttempt`, `LogBinding`. A shared `@[json_enum]` / `deriving StrictFromJson` macro collapses ~155 LOC to single-line `deriving` clauses.

### 5.4 Dependent Types & Total Domains (Rule 11)
- **Total identifier & selection domain types (`EpochId`, `ScopeSegment`, `JobPath`, `OutputName`, `SubscriberToken`, `NixStoreHash`):**
  - `!epoch.trimAscii.isEmpty` is checked at runtime in **15+ places** across `ActivityObservation.lean`, `AttemptLogs.lean`, `Protocol/JobsetGateway/Core.lean`, `Service/Types/{Activity,Catalog,Parity}.lean`, and `Session/Protocol/JobsetGateway.lean`.
  - `ParityControl.valid` (`Parity.lean:662-699`) repeats `validScopeSegment p && validScopeSegment n && !e.trimAscii.isEmpty && validJob sel.name && validOutput sel.output` across 8 constructors.
  - Encoding `ScopeSegment`, `EpochId`, `Selection` (carrying `validJob` and `validOutput`), `SubscriberToken`, and `NixStoreHash` as subtypes makes invalid commands unconstructible and deletes `ParityControl.valid` and half of `checkReply`'s defensive branches.
- **Length-indexed `Vector` in `HydraDirect/JobsetDispatch.lean:66-160` and `Operations` (`Scheduled.lean:212-226`):**
  - `JobsetDispatch.Pool` keeps parallel arrays `workers : Array Worker` and `State.running : Array Nat`, requiring `running[index]?.getD 0` and runtime `workers[index]?` throws (lines 102, 118, 127, 150-152). Typing `workers : Vector Worker n` and `running : Vector Nat n` (indexed by `Fin n`) makes capacity indexing total.
  - `Operations` (`Scheduled.lean:212-226`) stores 4 separate `Option (Array ...)` fields (`realizationRoutes`, `realizationChecks`, `realizationHolds`, `realizationLoads`) that must align in route order; a single `Option (Array DisclosedRouteTelemetry)` or `Vector` indexed by `realizationRoutes.size` enforces alignment by type.

### 5.5 Proof-Surface Collapse
- Indexed `ParityReply : ParityQuery → Type` + total `EpochId`/`Selection` subtypes simplify `Protocol/JobsetGateway/Core.lean` (`checkReply`) and `HydraJobsetSession/Protocol/JobsetGateway.lean` (`RestartAcceptance.readChild_iff`, `checked_exchange`), removing repeated string-nonemptiness hypotheses from session theorems and downstream `HydraJobsetLaws`.

### 5.6 Quantified LOC Table — `packages/gateways/jobset`
| Sub-package | Files | Current LOC | Target Derived LOC | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---:|---|
| `api` | 12 | 3,097 | 2,190 | -907 | Indexed `ParityReply` (-65 LOC); unified `TerminalStatus`/`Status` (-35 LOC); total `EpochId`/`ScopeSegment`/`Selection` subtypes (-180 LOC); pure `JobsetWorld` projections replacing `ParityReadOverlay` N+1 loops (-220 LOC); `@[json_enum]` / `StrictFromJson` deriving (-155 LOC); `TreeMap`/`TreeSet` run diff & `uniqueFilter?` (-110 LOC); move web glue out (-142 LOC net simplification) |
| `implementations/direct` | 3 | 377 | 295 | -82 | Reuse `Hydra.Jobset.Selection`; `Vector Worker n` / `Fin n` in `JobsetDispatch.Pool` |
| `implementations/sqlite` | 1 | 186 | 135 | -51 | Reuse core `TerminalStatus`; typed SQLite row helper |
| `session` | 2 | 353 | 305 | -48 | Total `EpochId`/`Restart` subtypes simplifying `readChild_iff` & `admissible` |
| **Total `gateways/jobset`** | **18** | **4,013** | **2,925** | **-1,088** | **-27.1% honest net reduction** |

---
## 6. `packages/gateways/web` (35 files, 10,534 LOC)

### 6.1 Denotational Gaps (Conal Rules 3, 4, 5, 6, 7, 8, 9)
- **Three-layer redundant mode classification over an 18-field flat config (`HydraWeb/Jobsets/Remote/Config.lean:160-488`; `Remote/Destination.lean:105-257`; `Remote/Service.lean:33-160`; `NativeWorker.lean:60-156`):**
  - `RemoteConfig` (`Remote/Config.lean:314-354`) decodes an 18-field flat JSON bag, runs a 67-line `classifyMode` (`246-312`) into `ExecutionMode` (`EvaluatorTopology × DirectRealization`), then exposes **15 flat `Option`/`Bool`-returning projection functions** (`357-445`: `evaluator`, `retainedEvaluators`, `shards`, `notifications`, `triggerRegistry`, `independentRegistry`, `reservations`, `publication`, `evaluationAdmission`, `realizationWorker`, `namedQueue`, `headlessReconciliation`, `plannedRealization`), then defines a *second* sum `ExecutionTopology` (`451-487`), while `validateRuntimeModes` (`Remote/Service.lean:33-92`) and `openSQLiteStores`/`openPostgresStores` (`Remote/Destination.lean:105-245`) re-validate pairwise compatibility of those projected `Option`s imperatively!
  - Furthermore, `RemoteRegistry` (`sqlite | postgres`) is treated as an orthogonal product with `ExecutionMode` even though `scheduled`, `sharded`, `independentRegistry`, `shared`, `retained`, `reservedRetained`, and `movableEndpoint` are **SQLite-only** (`Service.lean:56-85`, `Destination.lean:183-192`).
  - **Denotational fix:** Replace the flat 18-key bag + dual classifiers + 15 projections with a single algebraic GADT `GatewayDeployment` whose constructors represent **only valid `(Backend, EvaluationMode, RealizationMode)` triples**, decoded directly via tagged/strict JSON. Downstream `openStores` and `openService` match once on `GatewayDeployment` with zero defensive `require` cross-checks (~460 LOC eliminated).
- **Hand-rolled 943-LOC imperative HTTP router & codec (`HydraWebLocal/Http.lean:1-943`):**
  - `Http.lean` manually pattern-matches `List String` path segments across `matchV2`, `matchV1Jobset`, and `matchV1Global` (`625-839`), re-matches raw path arrays in `routePortfolio` (`859-885`), hand-parses trigger/lookup JSON bodies field-by-field (`89-165`), manually checks URL-vs-body key agreement (`if cfg.project == p && cfg.name == n`, lines 682, 686, 796, 829), and writes a 21-arm `parityQueryPayload` wrapper (`511-533`).
  - **Denotational fix:** Model the HTTP boundary as a **bidirectional typed route table** (partial isomorphism `(Method × List String × ByteArray) ⇀ GatewayAction`). A declarative `route!` macro in Lean 4 derives segment parsing (`EpochId`, `RunId`, `Selection`), `Allow` headers, portfolio `(project, name)` scoping, and typed JSON body decoding from one specification, cutting `Http.lean` by >50% and making HTTP-to-`Command` fidelity proofs structural.
- **Split-brain multi-mutex state in `LocalService` (`HydraWebLocal/Jobsets.lean:251-259, 635-845`; `HydraWebLocal/Parity.lean:33-102, 243-444`):**
  - `LocalService` splits its state across **three separate `Std.Mutex`es** (`state : Std.Mutex State`, `parity : Std.Mutex ParityStore`, `buildTasks : Std.Mutex (HashMap String Task)`), storing duplicate jobset definitions in `State.entries` and `ParityStore.configs` and bridging them via a 13-closure `ParityHooks` record (`Parity.lean:87-101`). Mutations like `updateJobset`, `cloneJobset`, and `deleteProject` acquire and release `service.state` and `parity` in separate critical sections (allowing concurrent interleavings to observe inconsistent `State` vs `ParityStore`), and `.narInfo` (`Parity.lean:222-238`) scans a 4-level nested `IO` loop over all projects × history runs × run details × builds!
  - **Denotational fix:** Unify `State` and `ParityStore` into one pure `LocalWorld` value inside a single `Std.Mutex` (maintaining a `Std.TreeMap NixStoreHash StorePath` index on build completion), eliminating `ParityHooks`, split-lock races, and the 4-level `narInfo` scan.
- **Duplicated subscriber state machine across in-memory and SQLite adapters (`HydraWebLocal/Parity.lean:337-420` vs `HydraWeb/Jobsets/Remote/SubscribersSQLite.lean:1-201`):**
  - Both modules independently implement the exact same 3-command subscriber algebra (`registerSubscriber`, `withdrawSubscriberReason` with last-active-pending-build `.cancel` barrier, `acknowledgeSubscriberDelivery`), one in Lean over `ParityStore` and one in raw SQL (`CASE WHEN changes() = 1 ... CREATE TEMP TABLE withdraw_outcome ...`). Factoring one pure `BuildSubscriberState.step` transition and interpreting it over in-memory `Mutex` vs a 1-table SQLite transaction removes ~130 LOC and guarantees observational equivalence.

### 6.2 Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` Replacements
- **Eliminate verbatim cross-file helper duplicates:**
  - `mapParallel` duplicated verbatim in `Remote/Catalog.lean:163-169` and `Remote/Scheduled.lean:24-30` → move once to `HydraFoundationIo.Async`.
  - `utcMs` duplicated in `NamedQueue/Core.lean:177-180` and `HydraElasticity/WarmPool/Pressure/Observe.lean:11-14` → move once to `HydraFoundationIo.Time`.
  - `describeCommand` duplicated in `Remote/Catalog.lean:105-120` and `HydraJobsetApi/Protocol/JobsetGateway/Core.lean:299-315` (even though `Remote/Catalog.lean:105` opens `Hydra.Protocol.JobsetGateway`!).
  - `LocalService.directWork` (`HydraWebLocal/Jobsets.lean:325-333`) disappears once `Status` and `WorkStatus` are unified in `HydraJobsetApi`.
- **`Std.TreeSet` / `Std.TreeMap` replacements:**
  - `HydraWebLocal/Jobsets/Definition.lean:87-93` (`exactSelections`): sorts lists with custom `order`/`before` to test set equality on deduplicated selections; use `Std.TreeSet Selection` equality.
  - `HydraWebLocal/Parity.lean:109-147` (`computeTransitive`, `computeReverseLinks`): maintain forward & reverse `Std.TreeMap String (Std.TreeSet String)` adjacency indices instead of full-map linear scans on every dependency query.
- **Hex `ByteArray` JSON encoding in `ProducerBinding` (`Durable.lean:141-162`):** replace `[UInt8.toNat, ...]` integer-array JSON encoding of 32-byte tokens with `HydraFoundation.Hex` strings.

### 6.3 Lean 4 Metaprogramming (`deriving`, Macros, Elaborators)
- **Declarative `route!` HTTP router macro (`HydraWebLocal/Http.lean`, -500 LOC):** compiles declarative route patterns into segment decoders, method checks, `Allow` headers, portfolio scoping, and command dispatch.
- **`deriving StrictFromJson, ToJson` across gateway configs & wire records (~190 LOC saved):**
  - Replaces manual `decodeObj` / `rejectUnknownFields` / `FromJson` instances in `Notifications.lean:38-77`, `NamedQueue/Core.lean:212-265`, `NamedQueue/Core.lean:389-407` (11-field `headlessReport` applicative → `structure HeadlessReport deriving StrictFromJson, ToJson`), `Remote/Config.lean:34-45`, `Runtime/NamedPublication.lean:141-189`, `HydraWebLocal/Jobsets/Definition.lean:23-35`, and `HydraWebLocal/Jobsets.lean:109-121`.

### 6.4 Dependent Types & Total Domains (Rule 11)
- **`Runtime.NamedPublication.Config` (`Runtime/NamedPublication.lean:45-55, 84-126`):** `acknowledgements : Option _`, `archive : Option _`, `journal : Option _` with runtime `"choose exactly one named publication source"` → 3-constructor sum `PublicationSource`.
- **`NativeWorker.prepareEvidencePostgres` (`NativeWorker.lean:434-451`):** `(service : Option Service) (route : Option Routing.Target)` throwing unless exactly one is `some` → pass `Sum Service Routing.Target` (matching `PostgresRegistrySource`).
- **Pre-validated `Jobset` (`HydraWebLocal/Jobsets/Definition.lean:16-63`):** encode `ScopeSegment` (`project`, `name`), non-flag non-empty `source`, and non-empty distinct `Std.TreeSet Selection` directly in `Jobset` so `validateJobsets` becomes a pure distinct-key map construction `Std.TreeMap Scope Jobset`.

### 6.5 Parallel Implementations & Proof-Surface Collapse
- **SQLite vs Postgres mode-pinning & catalog queries:**
  - `SQLiteMode.lean` (107 LOC), `PostgresMode.lean` (171 LOC), and `EvaluationAdmission.lean:72-182` (110 LOC) all implement the same write-once singleton policy-pinning state machine (`ordinary` adoption vs fresh-only non-ordinary binding).
  - `NamedQueue/Catalog.lean` (250 LOC) and `PostgresCatalog.lean` (187 LOC) share descending `limit + 1` cursor pagination, `CatalogSql` grant correlation, and `Catalog.valid` construction; factoring the pure page-assembly & cursor state machine leaves only thin SQL query adapters (~140 LOC combined savings) and lets `HydraWebLaws` prove catalog cursor/grant invariants once on the pure assembler.

### 6.6 Quantified LOC Table — `packages/gateways/web`
| Sub-package | Files | Current LOC | Target Derived LOC | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---:|---|
| `implementations/gateway` (`HydraWeb`) | 30 | 8,062 | 5,740 | -2,322 | Algebraic `GatewayDeployment` replacing 18-key flat `RemoteConfig` + 15 projections + duplicate validators (-460 LOC); shared pure subscriber machine (-110 LOC); shared catalog assembler & policy-pinning algebra across SQLite/Postgres (-290 LOC); `StrictFromJson` deriving & typed `HeadlessReport` (-220 LOC); `PublicationSource` sum & `Sum Service Route` (-95 LOC); deduplicated `mapParallel`/`utcMs`/`describeCommand` & pure `Durable`/`Publication`/`NativeWorker` cleanup (-1,147 LOC across 30 files) |
| `implementations/local` (`HydraWebLocal`) | 5 | 2,472 | 1,460 | -1,012 | Declarative `route!` HTTP router macro + typed body codecs in `Http.lean` (-520 LOC); single-mutex `LocalWorld` merging `LocalService` + `ParityStore` + `NarInfo` hash index & deleting `ParityHooks` (-360 LOC); `TreeSet`/`TreeMap` selections & dependency graph (-132 LOC) |
| **Total `gateways/web`** | **35** | **10,534** | **7,200** | **-3,334** | **-31.6% honest net reduction** |

---
## 7. `services/` — All 22 Service Executables (22 files, 6,113 LOC)

### 7.1 Per-Executable Inventory & Structural Role
| # | Service Executable | LOC | Current CLI / Config / Architecture Profile |
|---:|---|---:|---|
| 1 | `services/build-ingress/HydraBuildIngressMain.lean` | 28 | Hand-rolled 2-arg `[file, bind]` parser; `127.0.0.1:PORT` check; `SQLite.closePool` |
| 2 | `services/direct-gateway/HydraDirectGatewayMain.lean` | 104 | Hand-rolled 8-variant `DirectCommand` CLI; `checkFields` config guard; `AttemptLogs` CLI modes |
| 3 | `services/evaluation-reconciler-postgres/HydraEvaluationReconcilerPostgresMain.lean` | 468 | 27-arm hand-rolled `parseArgs` (`dispatchWrappedUnitAt 1`); embeds `EvaluationRetry`, `reconcileGrouped` vs `reconcileSingle`, `inspectGroupBudget` |
| 4 | `services/lean-evaluator/HydraLeanEvaluatorMain.lean` | 448 | 11-variant hand-rolled CLI (`parseDrainFlags`, `parseArgs`); imperative SQLite-vs-Postgres `readConfig` branch; manual `listenerReportJson` & 17-code `statusCodeName` |
| 5 | `services/managed-admission-postgres/HydraManagedAdmissionPostgresMain.lean` | 71 | `parseWrappedHelpAt 1`; `decodeStrictObj` 10-field `Config`; duplicates `WarmPool.Postgres.Config` fields |
| 6 | `services/managed-build/HydraManagedBuildMain.lean` | 57 | Compile-time `run_tac` + `#guard` specialization of `ToJson CommandExit` (clean metaprogramming pattern!) |
| 7 | `services/managed-warm-executor/HydraManagedWarmExecutorMain.lean` | 45 | Hand-rolled 3-variant `ExecutorCommand`; overlaps `HydraManagedBuildMain` & `HydraWorkerMain` (`--init-managed-nix`, `--execute-managed-warm-nix`, `buildHelper?`) |
| 8 | `services/managed-warm-issuer-postgres/HydraManagedWarmIssuerPostgresMain.lean` | 480 | `dispatchWrappedUnitAt 3` (ignores 2 wrapper args `[psql, _, _, ...]` in 4 modes!); embeds 350+ LOC of single-vs-grouped `shared`, `issueGroup`, `readPublishedFor`, `recoverPublished` |
| 9 | `services/managed-warm-scaler-postgres/HydraManagedWarmScalerPostgresMain.lean` | 88 | `dispatchWrappedAt 1`; manual `decodeStrictObj` merging `Binding` + `Settings` + `electionQuietMs` |
| 10 | `services/managed-warm-setup-postgres/HydraManagedWarmSetupPostgresMain.lean` | 897 | `dispatchWrappedUnitAt 1`; embeds an entire **750+ LOC 3-database two-phase precommit & idempotent installation protocol** inside `Main.lean` (invisible to `*Laws`!) |
| 11 | `services/managed-warm-worker-postgres/HydraManagedWarmWorkerPostgresMain.lean` | 322 | Strips `--scoped`/`--pod` before `parseWrappedHelpAt 5`; manual `decodeStrictObj`; embeds Pod UID directory marker, supervisor lock, and gRPC server wiring |
| 12 | `services/phase-collect/HydraPhaseCollectMain.lean` | 152 | Hand-rolled 4-variant `CollectCommand`; manual `decodeStrictObj` + `decodePin` |
| 13 | `services/phase-forecast/HydraPhaseForecastMain.lean` | 30 | Single-arg CLI; untyped `json.getObj?.contains "recordings"` discriminator between two config types |
| 14 | `services/postgres-promote/HydraPostgresPromoteMain.lean` | 256 | `parseWrappedHelp` (2 wrapper args `psql sqlite`); 55-LOC recursive `parseFlagsAndPos`; embeds external fence-command runner & auto-promotion loop |
| 15 | `services/publication-archive/HydraPublicationArchiveMain.lean` | 47 | Single-arg CLI; duplicates `Runtime/NamedPublication.lean:94-102` canonical invocation + `AckPaths` building |
| 16 | `services/run/HydraRunMain.lean` | 269 | Hand-rolled 5-subcommand `RunCommand` (`schedule`, `agent`, `agent record-origin`, `agent from-replicas`, `controller ... -- ...`); manual `namedOutput` converting duplicate `Selection` types |
| 17 | `services/scheduler/HydraSchedulerMain.lean` | 221 | Hand-rolled 11-variant `SchedulerCommand` + `subcommands` guard; embeds `openRemotePlanner` windowing stateful closure |
| 18 | `services/scheduler-highs/HydraSchedulerHighsMain.lean` | 67 | `dispatchWrappedAt 2`; recursive `parseExtras` after `Envelope.Limits.parseOptions` |
| 19 | `services/scheduler-postgres/HydraSchedulerPostgresMain.lean` | 363 | `dispatchWrappedAt 3`; **164-LOC** hand-rolled 25-subcommand parser (`parseArgs`, `parseLostTail`, `parseUnusedTail`) |
| 20 | `services/trigger-registry/HydraTriggerRegistryMain.lean` | 135 | Hand-rolled 3-arm `parseArgs`; flat `Config` with `"sqlite"`/`"postgres"` string tag & manual `decodeStrictObj` |
| 21 | `services/web-gateway/HydraWebGatewayMain.lean` | 812 | Embeds **640 LOC** of `HydraWebGateway.ManagedWarm` library logic (`ledgerSettledEvaluationOf`, `groupedHistory`, `groupedQueue`, `Member.read`, `validPortfolioMembers`) + 110-LOC imperative `readConfig` |
| 22 | `services/worker/HydraWorkerMain.lean` | 753 | 20-arm hand-rolled `parseCommand`; 58-LOC manual `FromJson` instances for `HydraWorkerServer` types; embeds `serveNamedAuthority`, `remoteNamedResult`, `namedResult`, `serveJoint`, `runWorker` |

### 7.2 Denotational Gaps & Architectural Boundary Violations (Conal Rules 3, 6, 7 & `AGENTS.md`)
- **3,378 LOC (55% of `services/`) is core domain orchestration trapped inside `private` declarations in 5 `*Main.lean` executables:**
  - `AGENTS.md` mandates: *"Group libraries by responsibility under `packages/`, put concrete adapters under each responsibility’s `implementations/`, and keep executable entry points in `services/`."*
  - Yet `HydraManagedWarmSetupPostgresMain.lean` (897 LOC) implements a full 3-database distributed precommit/resume/receipt protocol (`hydra_installation_intent.precommitted`, `PlannedPins`, `preflightDb`, `applyInstall`, `verifyRecoveredReceiptRo`); `HydraWebGatewayMain.lean` (812 LOC) implements `ManagedWarm` evaluation-ledger fallback, successor observation, and portfolio composition (`lines 42-668`); `HydraWorkerMain.lean` (753 LOC) implements remote vs SQLite named retention, direct/scheduled issuance wiring, and joint worker bootstrap; `HydraManagedWarmIssuerPostgresMain.lean` (480 LOC) implements published-cache cold recovery (`readPublishedFor`, `recoverPublished`); and `HydraEvaluationReconcilerPostgresMain.lean` (468 LOC) implements dedicated retry quiescence and single/grouped reconciler dispatch.
  - Because this code lives in executable entrypoints as `private` functions, **none of its invariants (such as 3-DB precommit resumability in `SetupPostgresMain` or `ledgerSettledEvaluationOf` H8 safety in `WebGatewayMain:145-217`) can be attached to Blueprint claims or proved in `*Laws` packages!**
  - **Fix:** Extract the pure state machines and adapter logic into `HydraElasticitySchedulerPostgres`, `HydraWeb`, `HydraWorkerServer`, `HydraDeliveryPostgres`, and `HydraQueuePostgres`, reducing every executable in `services/` to a 25–80 LOC declarative CLI shell.

### 7.3 Concrete `Cli` (`lean4-cli`) / `Std` / `Batteries` Replacements
- **0 / 22 executables currently use `Cli` (`lean4-cli`), costing ~980 LOC of hand-rolled `List String` parsers:**
  - Every CLI executable writes bespoke recursive list matchers (`HydraSchedulerPostgresMain.lean:105-268` [164 LOC], `HydraWorkerMain.lean:108-127, 687-747` [80 LOC], `HydraEvaluationReconcilerPostgresMain.lean:105-190` [86 LOC], `HydraPostgresPromoteMain.lean:28-100` [73 LOC], `HydraLeanEvaluatorMain.lean:45-53, 381-421` [50 LOC], `HydraManagedWarmWorkerPostgresMain.lean:273-315` [43 LOC], `HydraManagedWarmSetupPostgresMain.lean:838-878` [41 LOC], `HydraRunMain.lean:206-254` [49 LOC], `HydraDirectGatewayMain.lean:16-58` [43 LOC], `HydraSchedulerMain.lean:94-95, 152-186` [37 LOC]).
  - Worse, 9 executables use `Hydra.Cli.dispatchWrappedAt N` (`N ∈ {1, 2, 3, 5}`) to peel positional Nix-wrapper tool paths (`[psql, _, _, "--provision-publication", file]` in `HydraManagedWarmIssuerPostgresMain.lean:425`, or stripping `--scoped`/`--pod` *before* 5 wrapped tool args in `HydraManagedWarmWorkerPostgresMain.lean:308-313`!).
  - **Replacement:** Use pinned `Cli` (`[Cli| ... ]` declarative subcommands, typed flags, auto-generated `--help`/usage) uniformly across all 22 services, passing Nix-pinned tool paths via standard `--psql`/`--nix`/`--nix-store` flags or `HYDRA_TOOL_*` env vars so positional wrapper-index fragility disappears completely.
- **Eliminate verbatim cross-service duplicates:**
  - **`validateSharedGroupCore` duplicated in `HydraWebGatewayMain.lean:613-655` (`sameDestination`, `disjointRanges`, `validPortfolioMembers`):** checks the exact same `allDistinct` histories/origins, shared destination equality, `O(n²)` `disjointRanges`, and `evaluationGroupBudget` `.equiv` as `HydraElasticitySchedulerPostgres/GroupFleet/Config.lean:161-218`!
  - **`statusCodeName` in `HydraLeanEvaluatorMain.lean:331-340`:** manually matches all 17 `_root_.Grpc.StatusCode` constructors to strings — belongs once on `Grpc.StatusCode` (`ToString` / `Repr`) in `HydraTransport.Grpc`.
  - **Termination-evidence CLI flags duplicated in `HydraEvaluationReconcilerPostgresMain.lean:154-171, 224-237` and `HydraSchedulerPostgresMain.lean:76-94, 151-162, 193-210`:** both parse `--host-termination PROVIDER INSTANCE PROOF` / `--termination-evidence RAW` into `Hydra.Agent.TerminationEvidence`.
  - ** overlapping executor entrypoints (`HydraManagedBuildMain.lean`, `HydraManagedWarmExecutorMain.lean`, `HydraWorkerMain.lean:696-705, 740-741`):** `HydraManagedBuildMain` uses a fast compile-time `ToJson CommandExit` template (`ManagedBuild.encode`), while `HydraManagedWarmExecutorMain:40` and `HydraWorkerMain:741` run the exact same `buildHelper? args` with generic `Lean.toJson`! Share `ManagedBuild.encode` in `HydraManagedBuild` and deduplicate the CLI subcommands.
  - **17 repeated `try ... finally Hydra.Sql.{Postgres,SQLite}.closePool` blocks + 7 host:port parsers + 6 tool-path resolvers:** factor into `HydraFoundation.Cli.withServiceRuntime`.

### 7.4 Lean 4 Metaprogramming & Dependent Types (Rule 11) in `services/`
- **`deriving StrictFromJson` + Sum-typed service configs (~310 LOC saved across 10 executables):**
  - `HydraLeanEvaluatorMain.lean:79-119`: untyped `if fields.contains "postgresJournal" ...` over a 12-field flat `Config` → sum-typed `JournalBackend` (`sqlite | postgres`) with `deriving StrictFromJson`.
  - `HydraTriggerRegistryMain.lean:14-23, 51-106`: `backend : String`, `database : Option FilePath`, `postgres : Option ServiceTarget` matched on `"sqlite", some db, none | "postgres", none, some pg` → sum-typed `RegistryBackend` (`colocatedSqlite | standaloneSqlite | postgres`).
  - `HydraPhaseForecastMain.lean:12-23`: `if (← json.getObj?).contains "recordings"` → sum-typed `ForecastInput` (`recordings | liveSqlite`).
  - `HydraWorkerMain.lean:32-89`: 58 LOC of manual `FromJson` instances for `LedgerOptions`, `ProfileSpec`, `ScopeSpec`, `ManagedOptions` → `deriving StrictFromJson` directly on the types in `HydraWorkerServer`.
  - `HydraWebGatewayMain.lean:687-765`: 79 LOC of manual `fields.contains` key policing (`readConfig`) → clean sum-typed `GatewayConfig` (`portfolio | managed | scheduled | direct`).
  - `HydraManagedWarmSetupPostgresMain.lean:280-340, 495-545`: replaces untyped `Json.setObjVal!` surgery (`setupResult`, `verifyRecoveredReceiptRo`) with a typed `InstallationReceipt` structure (`deriving StrictFromJson, ToJson, DecidableEq`).

### 7.5 Quantified LOC Table — `services/` (Net System-Wide LOC Reduction)
> *Honest accounting note:* Where domain logic in `*Main.lean` should move into a `packages/` library, moving code alone is **0 net LOC delta**; the deltas below count **only lines genuinely eliminated** by `Cli`, `deriving StrictFromJson`, sum types, and cross-package deduplication.

| Service Group | Files | Current LOC | Target Net LOC (incl. any extracted lib code) | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---:|---|
| Small single-purpose services (`build-ingress`, `managed-admission-postgres`, `managed-build`, `managed-warm-executor`, `managed-warm-scaler-postgres`, `phase-forecast`, `publication-archive`, `scheduler-highs`, `trigger-registry`) | 9 | 665 | 430 | -235 | `Cli` declarative flags/args; `StrictFromJson` + sum types (`TriggerRegistry`, `PhaseForecast`); reuse `AckPaths` & `ManagedBuild.encode` |
| Gateway & runner services (`direct-gateway`, `web-gateway`, `run`) | 3 | 1,185 | 780 | -405 | `Cli` subcommands; unify `GatewayConfig` with `HydraWeb.GatewayDeployment`; deduplicate `validPortfolioMembers` vs `validateSharedGroupCore`; unify `Selection` in `HydraRunMain` |
| Evaluator & telemetry services (`lean-evaluator`, `evaluation-reconciler-postgres`, `phase-collect`) | 3 | 1,068 | 740 | -328 | `Cli` subcommands (collapsing 27-arm reconciler parser & drain flags); sum-typed `JournalBackend`; unify single/grouped reconciler over `PlacementSet`; move `statusCodeName` to `HydraTransport` |
| Scheduler & promotion services (`scheduler`, `scheduler-postgres`, `postgres-promote`) | 3 | 840 | 530 | -310 | `Cli` subcommands collapsing 164-LOC `SchedulerPostgresMain` parser & 73-LOC `PostgresPromoteMain` parser; shared `TerminationEvidence` CLI parser |
| Warm worker, issuer & 3-DB setup services (`managed-warm-issuer-postgres`, `managed-warm-setup-postgres`, `managed-warm-worker-postgres`, `worker`) | 4 | 2,355 | 1,766 | -589 | `Cli` subcommands eliminating `dispatchWrappedAt 3/5` & 20-arm `WorkerMain` parser; `deriving StrictFromJson` (-110 LOC); typed `InstallationReceipt` replacing `setObjVal!` surgery (-140 LOC); unified single/grouped `ManagedSource` in `IssuerPostgresMain` (-135 LOC); deduplicated direct/remote retention wiring in `WorkerMain` (-94 LOC) |
| **Total `services/`** | **22** | **6,113** | **4,246** | **-1,867** | **-30.5% honest net system-wide reduction** |

---

## 8. Slice 4 Summary Table & Verified 161 / 161 Manifest Checklist

### 8.1 Slice 4 Roll-Up Table
| Package Group | Files | Current LOC | Target Derived LOC | Net Δ LOC | Net % |
|---|---:|---:|---:|---:|---:|
| `packages/control/delivery` | 39 | 4,084 | 2,714 | -1,370 | -33.5% |
| `packages/control/directory` | 10 | 896 | 682 | -214 | -23.9% |
| `packages/control/elasticity` | 33 | 6,475 | 4,440 | -2,035 | -31.4% |
| `packages/control/test-support` | 4 | 171 | 150 | -21 | -12.3% |
| `packages/gateways/jobset` | 18 | 4,013 | 2,925 | -1,088 | -27.1% |
| `packages/gateways/web` | 35 | 10,534 | 7,200 | -3,334 | -31.6% |
| `services/` (all 22 executables) | 22 | 6,113 | 4,246 | -1,867 | -30.5% |
| **Slice 4 Total** | **161** | **32,286** | **22,357** | **-9,929** | **-30.8%** |

### 8.2 Verified Full-Read Manifest Checklist (`161 / 161` files, `32,286 / 32,286` LOC, Zero Discrepancies)
Every single file in `manifest_slice4.txt` was read from line 1 to EOF (including all line-continuation windows > 800 lines and all byte-offset continuation windows > 46,080 bytes on `PostgresHostGroup.lean` [975 LOC], `Http.lean` [943 LOC], `Jobsets.lean` [882 LOC], `HydraManagedWarmSetupPostgresMain.lean` [897 LOC], `HydraWebGatewayMain.lean` [812 LOC], and `HydraWorkerMain.lean` [753 LOC]):

- [x] **1–39 `packages/control/delivery` (39/39 files, 4,084 LOC):**
  `Core.lean` (38), `ManagedPublication.lean` (97), `Direct.lean` (91), `Issuance.lean` (92), `Issue.lean` (183), `Publication.lean` (108), `NamedDelivery.lean` (262), `PublicationDispatch.lean` (84), `RetainedPublication.lean` (118), `Files/.../Acknowledgement.lean` (99), `Files/.../Command.lean` (326), `Files/.../Direct/Command.lean` (101), `Files/.../Files.lean` (44), `Files/.../Issuance.lean` (74), `Files/.../Publication/Subscriber.lean` (73), `Files/.../Publication.lean` (18), `Grpc/.../Archive.lean` (101), `Grpc/.../Generated.lean` (111), `Grpc/.../Grpc.lean` (134), `Nix/ManagedPublication.lean` (66), `Nix/.../Publication/Managed.lean` (46), `Nix/NamedRetention.lean` (232), `Nix/NativePublication.lean` (251), `Nix/RetainedPublication/Nix.lean` (41), `Nix/Store/NamedReceipt/Receiver.lean` (289), `Postgres/.../Journal/Group.lean` (129), `Postgres/.../Journal/Handoff.lean` (44), `Postgres/.../Journal/Read.lean` (104), `Postgres/.../Journal.lean` (102), `Postgres/.../Managed/GroupIssue.lean` (126), `Postgres/.../Managed/PlacementQuery.lean` (32), `Postgres/.../Managed/PlacementSet.lean` (63), `Postgres/.../Managed.lean` (132), `Postgres/NativePublication.lean` (34), `SQLite/.../Direct.lean` (22), `SQLite/.../Registration.lean` (24), `SQLite/.../Worker.lean` (51), `SQLite/NativePublication.lean` (77), `Session/Protocol/NamedDelivery.lean` (65).
- [x] **40–49 `packages/control/directory` (10/10 files, 896 LOC):**
  `Observation.lean` (68), `ExecutorDirectory.lean` (175), `Memory.lean` (17), `Postgres/.../Refresh.lean` (51), `Postgres/ExecutorDirectory.lean` (188), `Scheduler/.../Admission/Config.lean` (70), `Scheduler/.../Admission.lean` (24), `Scheduler/.../Command.lean` (101), `Scheduler/.../Kubernetes/Command.lean` (49), `Session/Protocol/ExecutorRegistration.lean` (153).
- [x] **50–82 `packages/control/elasticity` (33/33 files, 6,475 LOC):**
  `Relay/Core.lean` (61), `BlockingReason.lean` (229), `Fleet.lean` (66), `Host.lean` (140), `Inspection.lean` (33), `Lifecycle.lean` (50), `Pressure/Observe.lean` (33), `Pressure.lean` (63), `Storage.lean` (34), `WarmPool.lean` (156), `Files/.../Relay.lean` (104), `Files/WarmPool/Pressure.lean` (48), `Grpc/.../Generated.lean` (77), `Grpc/.../Grpc.lean` (129), `Grpc/.../Relay.lean` (55), `Kubernetes/Directory/ExecutorDirectory.lean` (53), `Kubernetes/WarmPool.lean` (398), `Postgres/Managed/Intake.lean` (312), `Postgres/Managed.lean` (583), `Postgres/WarmPool.lean` (298), `Runtime/WarmPool/Command.lean` (148), `Scheduler/WarmPool/Command.lean` (43), `Scheduler/WarmPool/Config.lean` (60), `Scheduler/WarmPool/Settings.lean` (103), `SchedulerPostgres/GroupFleet/Config.lean` (276), `SchedulerPostgres/GroupFleet/Runtime.lean` (519), `SchedulerPostgres/WarmPool/HostGroupActivation.lean` (549), `SchedulerPostgres/WarmPool/PostgresHost.lean` (357), `SchedulerPostgres/WarmPool/PostgresHostGroup.lean` (975), `SQLite/WarmPool/Inspection.lean` (57), `SQLite/WarmPool.lean` (58), `Systemd/WarmPool.lean` (244), `Session/Protocol/WarmPool.lean` (164).
- [x] **83–86 `packages/control/test-support` (4/4 files, 171 LOC):**
  `Assertions.lean` (65), `Grpc.lean` (43), `Net.lean` (32), `Temp.lean` (31).
- [x] **87–104 `packages/gateways/jobset` (18/18 files, 4,013 LOC):**
  `ActivityObservation.lean` (97), `AttemptLogs.lean` (204), `Protocol/JobsetGateway/Core.lean` (326), `Service/Types/Activity.lean` (352), `Service/Types/Catalog.lean` (200), `Service/Types/Core.lean` (306), `Service/Types/Parity.lean` (714), `Service/Types/Port.lean` (373), `Service/Types/Scheduled.lean` (228), `Service/Types.lean` (10), `Service.lean` (258), `Store/Realization/Activity.lean` (29), `HydraDirect/Controller.lean` (117), `HydraDirect/JobsetDispatch.lean` (212), `HydraDirect/Scheduler.lean` (48), `HydraJobsetSQLite/AttemptLogs.lean` (186), `Session/Protocol/JobsetGateway/Service.lean` (47), `Session/Protocol/JobsetGateway.lean` (306).
- [x] **105–139 `packages/gateways/web` (35/35 files, 10,534 LOC):**
  `CatalogSql.lean` (69), `Durable.lean` (718), `DurableEvaluator.lean` (264), `EvaluationAdmission.lean` (273), `IetsDurableEvaluator.lean` (170), `NamedPublication.lean` (140), `NamedQueue/Catalog.lean` (250), `NamedQueue/Core.lean` (699), `NamedQueue.lean` (7), `NativeAdmission.lean` (190), `NativeWorker.lean` (655), `NotificationBinding.lean` (41), `NotificationSource.lean` (58), `Notifications.lean` (309), `PostgresCatalog.lean` (187), `PostgresMode.lean` (171), `Publication.lean` (554), `Remote/Catalog.lean` (189), `Remote/Config.lean` (589), `Remote/Destination.lean` (259), `Remote/Journal.lean` (450), `Remote/Parity.lean` (96), `Remote/Scheduled.lean` (390), `Remote/Service.lean` (409), `Remote/SubscribersSQLite.lean` (201), `Remote.lean` (13), `SQLiteMode.lean` (107), `Sharded.lean` (375), `Runtime/NamedPublication.lean` (191), `Runtime/Notifications.lean` (38), `HydraWebLocal/Command.lean` (86), `HydraWebLocal/Http.lean` (943), `HydraWebLocal/Jobsets/Definition.lean` (116), `HydraWebLocal/Jobsets.lean` (882), `HydraWebLocal/Parity.lean` (445).
- [x] **140–161 `services/` (22/22 files, 6,113 LOC):**
  `HydraBuildIngressMain.lean` (28), `HydraDirectGatewayMain.lean` (104), `HydraEvaluationReconcilerPostgresMain.lean` (468), `HydraLeanEvaluatorMain.lean` (448), `HydraManagedAdmissionPostgresMain.lean` (71), `HydraManagedBuildMain.lean` (57), `HydraManagedWarmExecutorMain.lean` (45), `HydraManagedWarmIssuerPostgresMain.lean` (480), `HydraManagedWarmScalerPostgresMain.lean` (88), `HydraManagedWarmSetupPostgresMain.lean` (897), `HydraManagedWarmWorkerPostgresMain.lean` (322), `HydraPhaseCollectMain.lean` (152), `HydraPhaseForecastMain.lean` (30), `HydraPostgresPromoteMain.lean` (256), `HydraPublicationArchiveMain.lean` (47), `HydraRunMain.lean` (269), `HydraSchedulerMain.lean` (221), `HydraSchedulerHighsMain.lean` (67), `HydraSchedulerPostgresMain.lean` (363), `HydraTriggerRegistryMain.lean` (135), `HydraWebGatewayMain.lean` (812), `HydraWorkerMain.lean` (753).

---

## 9. Top 10 Highest-LOC Structural Collapses in Slice 4 (Ordered by Honest Net Impact, Disjoint Scopes)

1. **`deriving StrictFromJson, ToJson` & `@[json_enum]` Compile-Time Codec Derivation (`~-1,120 LOC` net):**
   - **Where:** `HydraJobsetApi/{Service,AttemptLogs}.lean`, `HydraElasticity*/{BlockingReason,Settings,Relay,GroupFleet/Config,HostGroupActivation,PostgresHostGroup}.lean`, `HydraElasticityKubernetes/WarmPool.lean` (typed K8s resource structs), `HydraWeb/Jobsets/{Notifications,NamedQueue/Core,Remote/Config}.lean`, and 10 `services/*Main.lean` executables.
   - **Mechanism:** One Lean 4 `deriving StrictFromJson` handler in `HydraFoundation.Config` (rejecting unknown JSON object keys automatically from reflected structure field names + `@[json_enum]` for lowercase string enums) deletes hundreds of lines of manual `SchemaObj`, `decodeStrictObj`, `onlyFieldsJson`, 4-level nested field whitelists, and `Json.mkObj` serializers.

2. **`Cli` (`lean4-cli`) Declarative Subcommand/Flag Adoption + `ServiceBootstrap` Across All 22 `services/` & `HydraDirectoryScheduler` (`~-710 LOC` net):**
   - **Where:** All 21 CLI-parsing `services/*Main.lean` executables (led by `HydraSchedulerPostgresMain.lean:105-268` [164 LOC], `HydraEvaluationReconcilerPostgresMain.lean:105-190` [86 LOC], `HydraWorkerMain.lean:687-747` [80 LOC], `HydraPostgresPromoteMain.lean:28-100` [73 LOC]) + `HydraDirectoryScheduler/ExecutorDirectory/Command.lean`.
   - **Mechanism:** Replace 0/22 `Cli` usage and brittle `dispatchWrappedAt 1/2/3/5` positional wrapper args with declarative `[Cli| ... ]` specs + one shared `withServiceRuntime` helper (SQL pool teardown, tool resolution, bind-address validation, and `--host-termination` flag parsing).

3. **Algebraic `GatewayDeployment` GADT + Unified Single/Grouped Portfolio Assembly (`~-685 LOC` net):**
   - **Where:** `HydraWeb/Jobsets/Remote/{Config,Destination,Service}.lean`, `HydraWeb/Jobsets/NativeWorker.lean`, `services/web-gateway/HydraWebGatewayMain.lean`, `HydraElasticitySchedulerPostgres/GroupFleet/Config.lean`.
   - **Mechanism:** Replace `RemoteConfig`'s 18-key flat JSON bag, dual classifiers (`classifyMode` + `ExecutionTopology`), 15 `Option`/`Bool`-returning legacy projections, imperative `validateRuntimeModes` re-checks, and `HydraWebGatewayMain`'s duplicate `validPortfolioMembers` validator with one GADT `GatewayDeployment` encoding only valid `(Backend, EvaluationMode, RealizationMode)` triples and sharing `validateSharedGroupCore`.

4. **Pure Lean State Transitions Replacing Embedded PL/pgSQL Procedures + Unified Host-Group Reconciler (`~-640 LOC` net):**
   - **Where:** `HydraElasticityPostgres/Managed.lean:375-445`, `HydraElasticitySchedulerPostgres/WarmPool/{HostGroupActivation,PostgresHostGroup,PostgresHost}.lean`, `HydraElasticitySchedulerPostgres/GroupFleet/Runtime.lean`, `HydraElasticity/WarmPool/BlockingReason.lean`.
   - **Mechanism:** Execute `ActivationState` and `PrejoinRecovery` as pure, proved Lean transitions over `FOR UPDATE` snapshots instead of 310 LOC of embedded PL/pgSQL (`$activate$`, `$prejoin_atomic$` + `set_config` JSON smuggling); structure `MemberView` as a typed product (collapsing 14-arg `diagnoseHostMember` and its 96-line proof); use `ExceptT HostGroupError IO` instead of string-prefix parsing; and unify `advertiseGroupM`, `reconcileGroupWithProbes`, and `registerGroupMemberWithHook`.

5. **Declarative Bidirectional `route!` HTTP Router Macro + Command-Indexed `ParityReply` (`~-585 LOC` net):**
   - **Where:** `HydraWebLocal/Http.lean:1-943`, `HydraJobsetApi/Service/Types/Parity.lean:511-629`.
   - **Mechanism:** Compile declarative route specs into segment parsers, `Allow` headers, `(project, name)` portfolio routing, and typed JSON body decoders; replace unindexed 21-constructor `ParityResponse` + 19×21 `matchesResponse` + `parityQueryPayload` with an indexed family `ParityReply : ParityQuery → Type`.

6. **Total Domain Subtypes (`EpochId`, `ScopeSegment`, `Selection`, `Address`, `HexDigest`, `CanonicalRoster`) + Typed Core `Order` Prism (`~-560 LOC` net):**
   - **Where:** `HydraDelivery/NamedDelivery*.lean`, `HydraDirectoryApi/ExecutorDirectory.lean`, `HydraDirectoryPostgres/ExecutorDirectory.lean`, `HydraElasticityPostgres/WarmPool.lean`, `HydraJobsetApi/Service/Types/*.lean`.
   - **Mechanism:** Keep `Order` typed at the core (pushing decimal strings to `OrderWire` and collapsing 69 LOC of `Issue.attributed` parser-inversion tactics), store validated `HexDigest`/`CanonicalRoster` in `WarmPool.Postgres.Config` (making `bind` pure across 15+ call sites), merge `Address` and `Postgres.ServiceAddress`, and eliminate 15+ `!epoch.trimAscii.isEmpty` checks and `ParityControl.valid` repetition.

7. **Single-Mutex Pure `LocalWorld` + Pure `JobsetWorld` Query Homomorphisms + Unified `BuildSubscriberState` (`~-550 LOC` net):**
   - **Where:** `HydraWebLocal/{Jobsets,Parity}.lean`, `HydraJobsetApi/Service/Types/Port.lean`, `HydraWeb/Jobsets/Remote/SubscribersSQLite.lean`.
   - **Mechanism:** Merge `LocalService`'s 3 mutexes into one atomic `LocalWorld` (eliminating split-lock races, the 13-closure `ParityHooks` record, and the 4-level `narInfo` loop), specify `ParityQuery` as pure functions on `JobsetWorld` (replacing `IO` N+1 loops), and share one pure 3-command subscriber state machine across in-memory and SQLite backends.

8. **Unified `MonotoneFilePair` & `PublicationJournal` + Parameterized `ProtectedIssuance` & `ManagedSource` (`~-510 LOC` net):**
   - **Where:** `HydraDelivery/NamedDelivery/{Direct,Issuance,Publication}.lean`, `HydraDeliveryFiles/NamedDelivery/*.lean`, `HydraDeliveryNix/Store/NamedReceipt/Receiver.lean`, `HydraDeliveryPostgres/NamedDelivery/**`, `services/managed-warm-issuer-postgres/HydraManagedWarmIssuerPostgresMain.lean`.
   - **Mechanism:** Factor one POSIX `.lock`/`.new` write-once monotone pair interpreter across scheduled issuance, direct issuance, sender ACK, and receiver `.delivery.json`; unify the 3 divergent 9-conjunct issuance agreement checks (`bindEntry`, `validateEvent`, `Journal.agrees`); and replace `Bool → Type` raw 7-tuples (`ScheduledSource`, `IssueSource`, `readPublishedFor`) with a single `ManagedSource` GADT.

9. **`deriving ProtoMessage` + Generic `CanonicalEchoRpc` Unary gRPC Combinator (`~-360 LOC` net):**
   - **Where:** `HydraDeliveryRpc/NamedDelivery/{Generated,Grpc,Archive}.lean`, `HydraElasticityRpc/Planning/Baseline/{Generated,Grpc}.lean`.
   - **Mechanism:** Derive `ProtoSchema` and `MessageIso` at compile time (eliminating manual 11- and 12-tuple `v.2.2.2...` projections) and extract one `CanonicalEchoRpc` combinator in `HydraTransport.Grpc` for canonical-reencoding echo-authenticated unary RPCs.

10. **Shared SQLite/Postgres `PolicyPin` & Descending `CatalogPageAssembler` + Typed 3-DB Precommit Algebra (`~-430 LOC` net):**
    - **Where:** `HydraWeb/Jobsets/{SQLiteMode,PostgresMode,EvaluationAdmission,PostgresCatalog,NamedQueue/Catalog}.lean`, `services/managed-warm-setup-postgres/HydraManagedWarmSetupPostgresMain.lean`.
    - **Mechanism:** Unify the 4 singleton write-once mode-pinning SQL adapters, share pure descending `limit + 1` cursor pagination + grant correlation across SQLite and Postgres catalogs, and extract a typed `InstallationReceipt` / 3-DB precommit algebra out of `HydraManagedWarmSetupPostgresMain.lean`.
