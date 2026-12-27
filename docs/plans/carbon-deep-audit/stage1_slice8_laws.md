# Stage 1 Deep Denotational & Proof-Surface Audit — Slice 8 (Laws: Delivery, Directory, Elasticity, Gateways, Storage, Nix)

- **Auditor:** Stage 1 Auditor — Slice 8
- **Scope:** 98 law files (`22,043` manifest LOC, `1.19 MB`) spanning Control (`delivery`, `directory`, `elasticity`), Gateways (`jobset`, `web`), Storage (`authority`, `completion`, `notifications`, `store`), and Substrates (`nix/implementations/cli-laws`).
- **Methodology:** Full 1-to-EOF read of every file in `manifest_slice8_laws.txt`, cross-referenced against `laws_exposure_index.txt` and Conal Elliott's denotational design rules (`reasoning-and-design-guidance.md`), with full availability of pinned `Mathlib`, `Batteries`, `Cslib`, `Std` (`TreeMap`, `TreeSet`, `DTreeMap`, `Do`/`WP`), `Qq`, `Aesop`, `Plausible`, and Lean 4.37.1 dependent types / `deriving` / macros.

---
## 1. `packages/control/delivery` (6 Law Packages, 7 Files, 518 LOC)

### Files Audited (100% Read, Line 1 to EOF)
1. `packages/control/delivery/implementations/files-laws/HydraDeliveryFilesLaws/NamedDelivery/Command.lean` (27 LOC)
2. `packages/control/delivery/implementations/grpc-laws/HydraDeliveryRpcLaws/NamedDelivery/Grpc.lean` (30 LOC)
3. `packages/control/delivery/implementations/nix-laws/HydraDeliveryNixLaws/NamedDelivery/Listener.lean` (62 LOC)
4. `packages/control/delivery/implementations/postgres-laws/HydraDeliveryPostgresLaws/NamedDelivery/Journal.lean` (55 LOC)
5. `packages/control/delivery/implementations/postgres-laws/HydraDeliveryPostgresLaws/NamedDelivery/Managed.lean` (88 LOC)
6. `packages/control/delivery/implementations/sqlite-laws/HydraDeliverySQLiteLaws/NamedDelivery/Worker.lean` (82 LOC)
7. `packages/control/delivery/laws/HydraDeliveryLaws/Protocol/NamedDelivery.lean` (174 LOC)

### 1.1 Incorrectly Exposed / Dead Public Proof Surface & Empty Scaffolding
- **`HydraDeliverySQLiteLaws/NamedDelivery/Worker.lean:20` (`read_winner`, 82 LOC total file):** Flagged `NO_BP, NO_EXT_PKG, NO_OTHER_FILE | ext=0` in `laws_exposure_index.txt`. The **entire `hydra-lib-delivery-sqlite-laws` package has zero Blueprint references and zero callers anywhere in the repository**. Worse, `read_winner` (L20–80) leaks operational implementation internals into a `public theorem` signature, including `IO.getRandomBytes 16 s₃ = .ok bytes s₄` and `(Lean.toJson (bytes.data.map UInt8.toNat)).compress` (L33–35).
- **`HydraDeliveryPostgresLaws/NamedDelivery/Managed.lean:52` (`issueGroup_checked`, 88 LOC total file):** Flagged `NO_EXT_PKG, NO_OTHER_FILE | ext=0`. Exposes an 11-existential operational call transcript (`Reconcile.groupTrigger`, `Successor.Observation.inspectAnyGroup`, `readRetiredPlacement`, `placementQuery`, `NamedRetention.retainOriginal`) with zero cross-package consumers.
- **`HydraDeliveryFilesLaws/NamedDelivery/Command.lean:16-25` (`retry_saved`, 27 LOC total file):** Flagged `NO_EXT_PKG, NO_OTHER_FILE | ext=0`. Entire Lake package exists for a 2-line `simp only [retry, valid]` branch-unfolding lemma plus a **completely empty `section set_option experimental.vcgen true end` block** (L22–25) and unused `HydraFoundationProof.WP` / `Files` imports.
- **`HydraDeliveryNixLaws/NamedDelivery/Listener.lean:17-38` & `57` (62 LOC total file):** Lines 17–26 (`namespace Hydra.Controller.NamedDelivery.Command`) and lines 28–37 (`namespace Hydra.Store.NamedReceipt.Receiver`) are **two completely empty namespaces with empty `set_option experimental.vcgen true` sections and unused variables/imports** (22 dead lines + 10 unused imports). Only two 4-line lemmas exist: `permits_iff` (L42–45) and `Current.exactRoot` (L57–60, `NO_BP | ext=2`), the latter merely projecting `.exactRoot` out of `(box (Checked destination result)).unwrap`.
- **`HydraDeliveryPostgresLaws/NamedDelivery/Journal.lean:34-51` (`State.bound`, 55 LOC total file):** Unpacks `state.checked` (an 11-way `Bool` `&&` conjunction) into an 11-way `Prop` conjunction (leaving 4 `==` terms un-rewritten as `(x == y) = true`), followed by a **dangling unused `variable` declaration** at L50–51 and 12 unused imports.
- **`HydraDeliveryLaws/Protocol/NamedDelivery.lean:76,85,137`:** `Conversation` (L76, `NO_BP | ext=3`), `perform_iff` (L85, `NO_EXT_PKG, NO_OTHER_FILE | ext=0`), and `send_origin` (L137, `NO_BP | ext=3`) expose raw `World`-indexed `IO` operational plumbing; `Exchange` (L56–57) ceremonially wraps `action s = .ok answer t` inside `AuthorityCall.Delivered (fun request reply => request = q ∧ ...)` with a dummy `request = q` equality, only to immediately erase it via `exchange_iff` (L60–63).

### 1.2 Conal Rule 9 Violations ("Prove Meaning, Not Properties") & Dependent-Type Collapses
- **Operational transcript inversion instead of homomorphic specification:** `Worker.read_winner` (L46–80, 35 lines of manual `EIO.bind_ok` / `EIO.throw_ok_absurd` / `split`) and `Managed.issueGroup_checked` (L77–84, `vcgen` transcript) invert sequential imperative glue code line-by-line (Rule 3: *"It should not be the code itself"*). Neither proves homomorphism to a backend-agnostic delivery denotation.
- **Unindexed `Session` and stringly/boolean validation (`NamedDelivery.lean:18-39`, `Journal.lean:34-48`, `Grpc.lean:12-28`):**
  - Indexing `Session (order : Order) (expected : Option String)` and `Claim` as dependent carriers eliminates `s.order = order ∧ s.expected = expected` proof unpacking in `confirmed` (L18–39) and `delivered` (L160–172) by `rfl`.
  - Typing `Archive.decodeReply` and `Grpc.decodeReply` (`Grpc.lean:12-28`) to return `Option { r : Reply // r.request = q ∧ (q.accept r).isOk }` (or deriving via `CanonicalCodec`) internalizes `decodeReply_exact` into the decoder's dependent return type, eliminating `hydra-lib-delivery-grpc-laws` (30 LOC) completely.
  - Storing `Journal.State.checked` (`Journal.lean:34`) as a `Prop` structure with `deriving DecidableEq` / decidable constructor rather than an 11-way `&&` `Bool` expression eliminates `State.bound` and `Journal.lean` (55 LOC).

### 1.3 Monomorphized / Parallel Proof Clones & `HydraSystemLaws` Overlap
- **SQLite vs Postgres delivery source split:** `HydraDeliverySQLiteLaws/NamedDelivery/Worker.lean` (`read_winner`) and `HydraDeliveryPostgresLaws/NamedDelivery/Managed.lean` (`issueGroup_checked`) verify the two concrete database adapters via incompatible ad-hoc existential transcripts rather than proving both refine a single `DeliveryWinnerSource` interface. Meanwhile, `HydraSystemLaws/Delivery/NamedDelivery/{Grpc,Publication,DeploymentRefinement}.lean` re-proves the actual end-to-end delivery properties, leaving `Worker.lean` (`ext=0`), `Command.lean` (`ext=0`), and `Managed.lean` (`ext=0`) orphaned.

### 1.4 Quantified LOC Table — `packages/control/delivery`

| Package / Module | Current LOC | Target LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `HydraDeliveryFilesLaws` (`Command.lean`) | 27 | 0 | -27 | Fold `SavedReport` subtype into `Command.retry` (`rfl`); delete empty `vcgen` section & single-lemma package |
| `HydraDeliveryRpcLaws` (`Grpc.lean`) | 30 | 0 | -30 | Return `{ r : Reply // ... }` subtype from `decodeReply` (or `CanonicalCodec`); delete separate law package |
| `HydraDeliveryNixLaws` (`Listener.lean`) | 62 | 12 | -50 | Delete 2 empty `vcgen` namespaces + 10 dead imports; fold `permits_iff` into `HydraDeliveryLaws` |
| `HydraDeliveryPostgresLaws` (`Journal` + `Managed`) | 143 | 35 | -108 | Replace 11-way `Bool` `agrees` with typed `Prop` witness (`-55` LOC); replace `issueGroup_checked` transcript with `DeliverySource` adapter refinement (`-53` LOC) |
| `HydraDeliverySQLiteLaws` (`Worker.lean`) | 82 | 0 | -82 | Delete dead `read_winner` operational transcript (`NO_BP, ext=0`) or unify with 15-line `DeliverySource` refinement |
| `HydraDeliveryLaws` (`Protocol/NamedDelivery.lean`) | 174 | 85 | -89 | Index `Session` by `(order, expected)`; drop dummy `Exchange`/`AuthorityCall` wrapper; interpret 3-step `Phase` free monad |
| **Subtotal (`control/delivery` laws)** | **518** | **132** | **-386 (-74.5%)** | Consolidate 6 micro-packages into 1 protocol law module + 1 Postgres adapter refinement |

---

## 2. `packages/control/directory` (2 Law Packages, 2 Files, 139 LOC)

### Files Audited (100% Read, Line 1 to EOF)
8. `packages/control/directory/implementations/postgres-laws/HydraDirectoryPostgresLaws/ExecutorDirectory/Refresh.lean` (29 LOC)
9. `packages/control/directory/laws/HydraDirectoryLaws/ExecutorDirectory.lean` (110 LOC)

### 2.1 Incorrectly Exposed / Dead Public Proof Surface
- **`HydraDirectoryLaws/ExecutorDirectory.lean:43` (`submit_projected`):** Flagged `NO_BP, NO_EXT_PKG, NO_OTHER_FILE | ext=0`. Zero Blueprint or code callers; takes an unused `old : Value (Request Route) Bool` argument solely to fit `AuthorityCall.Projected`.
- **`HydraDirectoryLaws/ExecutorDirectory.lean:61,80,98` (`AtomicAt`, `submit_effect`, `readback_iff`):** All three are `NO_BP` (`ext=1..2`).
- **`HydraDirectoryPostgresLaws/ExecutorDirectory/Refresh.lean:19` (`refreshed`, 29 LOC total file):** Entire Lake package (`hydra-lib-directory-postgres-laws`) exists for a single 6-line `vcgen` theorem proving only that `refresh` called `refreshStatement` and `execute sql false` returned `"t"` (`parseBoolIO`). **Abstraction leak (Conal Rule 2 & Rule 4):** It never proves `AtomicAt` (that the SQL statement actually implements `Snapshot.update`), instead enshrining raw `"t"` wire parsing as a public theorem!

### 2.2 Mathlib / Dependent-Type Replacements & Denotational Simplification
- **`Snapshot Route` as a `Pi` preorder over `Role` (`ExecutorDirectory.lean:14-110`):** `Snapshot Route` is semantically `(identity : Identity) × ((r : Role) → Lex (Nat × Option Route))` where accepted updates apply `Function.update` at `q.role` incrementing `revision` by 1. Reusing Mathlib's `Function.update_same`, `Function.update_of_ne`, and pointwise product `Preorder` (`Pi.preorder` + `Prod.Lex`) collapses manual per-role frame conditions (`∀ r, q.role ≠ r → t.lookup r = s.lookup r ∧ t.revision r = s.revision r` in `Snapshot.advances` L14–29 and `submit_effect` L80–93) into standard `Monotone` / `Preorder` laws.

### 2.3 Quantified LOC Table — `packages/control/directory`

| Package / Module | Current LOC | Target LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `HydraDirectoryPostgresLaws` (`Refresh.lean`) | 29 | 0 | -29 | `parseBool` correctness belongs in `HydraSql`; fold any genuine `AtomicAt` adapter spec into Postgres adapter laws |
| `HydraDirectoryLaws` (`ExecutorDirectory.lean`) | 110 | 55 | -55 | Delete dead `submit_projected` (`ext=0`); denote `Snapshot` via `Function.update` + Mathlib `Pi.preorder` |
| **Subtotal (`control/directory` laws)** | **139** | **55** | **-84 (-60.4%)** | Eliminate single-lemma SQL string wrapper package + frame-condition boilerplate |

---
## 3. `packages/control/elasticity` (6 Law Packages, 17 Files, 3,149 LOC)

### Files Audited (100% Read, Line 1 to EOF)
10. `packages/control/elasticity/implementations/files-laws/HydraElasticityFilesLaws/Elasticity/Planning/Baseline/Relay/Publication.lean` (94 LOC)
11. `packages/control/elasticity/implementations/kubernetes-laws/HydraElasticityKubernetesLaws/Directory/ExecutorDirectory.lean` (142 LOC)
12. `packages/control/elasticity/implementations/kubernetes-laws/HydraElasticityKubernetesLaws/WarmPool/Readiness.lean` (344 LOC)
13. `packages/control/elasticity/implementations/postgres-laws/HydraElasticityPostgresLaws/Elasticity/WarmPool/Postgres/Supervisor.lean` (151 LOC)
14. `packages/control/elasticity/implementations/postgres-laws/HydraElasticityPostgresLaws/Managed/Registration.lean` (98 LOC)
15. `packages/control/elasticity/implementations/postgres-laws/HydraElasticityPostgresLaws/Managed/RosterExpansion.lean` (84 LOC)
16. `packages/control/elasticity/implementations/scheduler-postgres-laws/HydraElasticitySchedulerPostgresLaws/WarmPool/PostgresHostGroup.lean` (594 LOC)
17. `packages/control/elasticity/implementations/systemd-laws/HydraElasticitySystemdLaws/WarmPool.lean` (53 LOC)
18. `packages/control/elasticity/laws/HydraElasticityLaws/HostCapacity.lean` (144 LOC)
19. `packages/control/elasticity/laws/HydraElasticityLaws/Protocol/WarmPool/Fleet.lean` (92 LOC)
20. `packages/control/elasticity/laws/HydraElasticityLaws/Protocol/WarmPool/Inspection.lean` (135 LOC)
21. `packages/control/elasticity/laws/HydraElasticityLaws/Protocol/WarmPool.lean` (265 LOC)
22. `packages/control/elasticity/laws/HydraElasticityLaws/WarmPool/Contraction.lean` (270 LOC)
23. `packages/control/elasticity/laws/HydraElasticityLaws/WarmPool/Correspondence.lean` (54 LOC)
24. `packages/control/elasticity/laws/HydraElasticityLaws/WarmPool/History.lean` (301 LOC)
25. `packages/control/elasticity/laws/HydraElasticityLaws/WarmPool/Host.lean` (187 LOC)
26. `packages/control/elasticity/laws/HydraElasticityLaws/WarmPool/Pressure.lean` (141 LOC)

### 3.1 Major Defect Spotlight: `PostgresHostGroup.lean` (594 LOC — 85%+ Eliminable)
`HydraElasticitySchedulerPostgresLaws/WarmPool/PostgresHostGroup.lean` combines four severe anti-patterns in a single 594-line file where **every single public declaration (18/18) has `NO_EXT_PKG, NO_OTHER_FILE | ext=0`**, and **14 of 18 also have `NO_BP`** (zero references anywhere in Blueprint or code!):
1. **Detached law-file-only mock model (L100–254, 155 LOC, all `NO_BP, ext=0`):** Defines `LegacyRecoveryRow`, `PrejoinIncidentRow`, `PrejoinGuardState`, `PrejoinGuardResult`, and `evalPrejoinReplayGuard` **inside the law file** rather than importing production code, with zero refinement theorem linking `evalPrejoinReplayGuard` to `recoverPrejoinHost`, and zero Blueprint citations (`legacy_replay_migrates_and_preserves_gate_and_grants`, `legacy_conflicting_mode_refused`, `legacy_distinct_evidence_proceeds`).
2. **Embedded `#guard` JSON tests inside a law module (L256–274, 19 LOC):** Compile-time `#guard` tests checking JSON field parsing error substrings (`"members[0]: drainRequested"`).
3. **157-line manual reinvention of base-10 `Nat.toString` injectivity (L276–432):** Proves `digitChar_inj`, `toDigitsCore_append_eq`, `toDigitsCore_eq_nil_iff`, `toDigitsCore_10_fuel_irrel`, `toDigits_10_inj_aux`, `nat_repr_inj`, `toDigitsCore_no_dash`, `nat_toString_no_dash`, `takeWhile_ne_dash_append`, and `mintActivationToken_seq_inj` from scratch over `Nat.toDigitsCore 10`!
   - **Upstream duplication:** Decimal string injectivity is already proved in `HydraTransportLaws/Proto/Strict.lean` (`canonicalNat_roundtrip`), `HydraWorkerRpcLaws/Grpc/Roundtrip.lean` (`canonicalNat_toString`), and `Mathlib.Data.Nat.Digits` (`Nat.digits_inj`) / `Std` (`String.toNat?_toString`).
   - **Conal Rule 2 violation ("Strings are not meanings"):** `mintActivationToken` formats `"act-" ++ toString claimant ++ "-" ++ toString seq ++ "-" ++ sha256...` as a flat `String` in core domain state (`ActivationState`), forcing 157 lines of `-`-delimited decimal parser proofs just to recover `n₁ = n₂`! Representing `ActivationToken` as a typed structure `{ claimant : UInt64, seq : Nat, digest : String } deriving DecidableEq` (rendered to text only at the SQL/JSON adapter boundary) reduces `mintActivationToken_seq_inj` to **1-line `ActivationToken.mk.inj`** (`-156` LOC).
4. **Dead unreferenced activation theorems (L437–593, 157 LOC, all `NO_BP, ext=0`):** `close_reopen_advances_seq_and_invalidates_token`, `activateFresh_isSome_iff`, `replayActivated_after_generation_advance`, `replayActivated_false_after_close_reopen`, `activateGroupMemberOutcome_refines` (a 24-conjunct boolean guard unpacker), and `activateGroupMemberCore_refines` have zero callers in code or Blueprint.

### 3.2 Abandoned / Empty Sections, Spec Islands & Dead Public Declarations
- **Five empty `section`/`namespace` stubs left in committed law modules:**
  1. `HydraElasticityFilesLaws/.../Publication.lean:88-93`: Module docstring promises *"and connect publication to standby pressure"*, but ends with unused imports (`WarmPool.Pressure`) and a dangling 9-variable `variable` block!
  2. `HydraElasticityKubernetesLaws/WarmPool/Readiness.lean:169-178`: `section Incarnation end Incarnation` and `section Launch ... end Launch` are **both completely empty** (contradicting the module docstring L15). Furthermore, `provider_ok` (L234–269) literally copy-pastes the entire 25-line imperative `p.set` closure verbatim into a theorem conclusion!
  3. `HydraElasticityPostgresLaws/.../Supervisor.lean:141-150`: `section Completion ... end Completion` is **completely empty** (contradicting L18 docstring). Also `ScopedPool.Backs` (L43), `RetiredRelease` (L55), and `InstalledGuard` (L62) are `NO_BP, ext=0`.
  4. `HydraElasticityLaws/WarmPool/History.lean:296-300`: `namespace Hydra.Controller.WarmPool.Lifecycle` is **completely empty**.
  5. `HydraElasticityLaws/WarmPool/Pressure.lean:130-140`: `namespace Hydra.Controller.WarmPool` with `set_option experimental.vcgen true` is **completely empty**.
- **Spec-only island inside a `-laws` package (`HydraElasticityLaws/HostCapacity.lean`, 144 LOC):** Imports *only* `Mathlib.Logic.Relation` — zero imports from `HydraElasticity`! Defines its own standalone `Intent`, `Status`, `State`, `Member` (`NO_BP`), `replace`, `acknowledge`, `verify`, `Step` inside the law library, completely unintegrated with any production warm-pool controller. (Note: `State.verify` at L87–91 actually uses a nice dependent subtype `{member : Member Pool Host // ...}`, showing how production code *should* have been written if this lived in `HydraElasticity`!).
- **Dead conjunctive wrapper module (`HydraElasticityLaws/WarmPool/Correspondence.lean`, 54 LOC):** `contraction_fences_delayed_zero` (`NO_EXT_PKG, NO_OTHER_FILE | ext=0`) is a 3-line tuple constructor `⟨inspected.symm.trans matched, quiet ..., turn.fenced ...⟩` restating theorems from `Contraction.lean`.
- **Unused definitions in `Protocol/WarmPool/Fleet.lean` (92 LOC):** `inLane` (L20, `NO_BP, ext=0`) and `Alone` (L85, `NO_BP, ext=0`) are never referenced anywhere — not even inside `Fleet.lean`!
- **Raw `Array UInt64` re-wrapping (`HydraElasticityPostgresLaws/Managed/RosterExpansion.lean`, 84 LOC):** All 5 theorems (`ext=0`, 3 also `NO_BP`) merely transport `CanonicalRoster` invariants across `expandClaimants : Array UInt64 → Array UInt64 → Except String (Array UInt64)`. Using `CanonicalRoster` (or `Finset UInt64` / `OrderedSet`) directly in callers deletes `expandClaimants` and all 84 LOC of `RosterExpansion.lean`.
- **SQL string concatenation "laws" (`HydraElasticityPostgresLaws/Managed/Registration.lean`, 98 LOC):** Like `HydraDirectoryPostgresLaws/Refresh.lean`, `refreshed` (L50) and `Authorized` (L70) only assert `tx (guard ++ sql) false v = .ok "t" t` and `tx (authorizationSQL b t) false v = .ok "authorized" u`, proving string concatenation rather than denotational refinement.

### 3.3 Conal Rule 9 Violations & Mathlib Replacements
- **Nine-way redundant `vcgen` unfolding of `WarmPool.reconcile`:** Across `Protocol/WarmPool.lean` (`contracted`, `scaledDown`, `activated`, `running`, `Carries.origin`), `Protocol/WarmPool/Inspection.lean` (`running_iff`), `WarmPool/History.lean` (`reopen_suffix`, `rebind`, `replaced`), `WarmPool/Contraction.lean` (`charged_retry`, `activation`, `Closing.result`), and `WarmPool/Pressure.lean` (`warm`), the monadic `IO` function `reconcile` is repeatedly unfolded and inverted with `vcgen` / `EIO.bind_of_ok`. Extracting the pure decision kernel `decideTurn : Worker → Nat → Option Idle → Demand → Nat → View → TurnPlan` from the 5-call effectful runner collapses ~450 LOC of `World`-token `vcgen` proofs to ~80 LOC of pure algebraic equations + one 15-line runner adequacy lemma.
- **Same operational `World`-chain bloat in `Host.lean` (187 LOC), `Readiness.lean` (344 LOC), and `Publication.lean` (94 LOC):** `Published` (`Publication.lean:44-57`) quantifies over **12 intermediate `World` tokens** (`a b e f g h i` plus `s c d t`), `IO.getRandomBytes 16`, `IO.FS.rename`, and `IO.FS.removeFile` just to extract two pure `accepts` calls in `Published.checks` (L78–86)! Factoring `Relay.planPublish` purely shrinks `Publication.lean` from 94 LOC to ~25 LOC.
- **Mathlib replacements:** `History.NoABA` (`History.lean:27`) is fiber order-convexity (`∀ y, OrdConnected (version ⁻¹' {y})` from `Mathlib.Order.Interval.Set.OrdConnected`); `WarmPool.continuous` (`Protocol/WarmPool.lean:206-213`) already uses `Finset.eq_of_subset_of_card_le` cleanly (a good example to emulate elsewhere).

### 3.4 Quantified LOC Table — `packages/control/elasticity`

| Package / Module | Current LOC | Target LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `HydraElasticitySchedulerPostgresLaws` (`PostgresHostGroup.lean`) | 594 | 90 | -504 | Typed `ActivationToken` struct kills 157-LOC `toDigits` proof; delete 155-LOC detached law-only mock + 19-LOC `#guard` + dead `NO_BP` wrappers; move config validation into dependent `ValidGroupHostConfig` |
| `HydraElasticityKubernetesLaws` (`ExecutorDirectory` + `Readiness`) | 486 | 190 | -296 | Delete empty `Incarnation`/`Launch` stubs; factor pure `Kubernetes.planPatch`/`decode` from `kubectl` `IO.Ref` plumbing (avoiding 25-line closure copy-paste in `provider_ok`) |
| `HydraElasticityPostgresLaws` (`Supervisor` + `Registration` + `RosterExpansion`) | 333 | 95 | -238 | Use `CanonicalRoster` directly (`-84` LOC); delete empty `Completion` section & dead `NO_BP` defs; replace SQL string-concatenation theorems with `FencedCell` refinement |
| `HydraElasticityFilesLaws` (`Publication.lean`) | 94 | 25 | -69 | Delete dangling `WarmPool` imports/variables; separate pure `accepts` window check from 12-`World` temp-file rename plumbing |
| `HydraElasticitySystemdLaws` (`WarmPool.lean`) | 53 | 25 | -28 | Use `CanonicalCodec` / typed `Version` carrier in `decode`/`readStable` |
| `HydraElasticityLaws` (9 core modules) | 1,589 | 620 | -969 | Factor pure `reconcile` kernel (eliminating 9x `vcgen` re-inversions); delete `Correspondence.lean` tuple wrapper (`-54`), dead `Fleet.{inLane,Alone}`, empty `Lifecycle`/`Pressure` stubs; move or delete unintegrated `HostCapacity.lean` island |
| **Subtotal (`control/elasticity` laws)** | **3,149** | **1,045** | **-2,104 (-66.8%)** | Pure controller kernel + typed `ActivationToken`/`CanonicalRoster` + dead-surface pruning |

---
## 4. `packages/gateways` (`jobset` + `web`: 4 Law Packages, 27 Files, 6,113 LOC)

### Files Audited (100% Read, Line 1 to EOF)
- **`packages/gateways/jobset` (2 packages, 2 files, 183 LOC):**
  27. `packages/gateways/jobset/implementations/direct-laws/HydraDirectLaws/Controller.lean` (67 LOC)
  28. `packages/gateways/jobset/laws/HydraJobsetLaws/Protocol/JobsetGateway/Handler.lean` (116 LOC)
- **`packages/gateways/web` (2 packages, 25 files, 5,930 LOC):**
  29. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Http/AsyncBridge.lean` (87 LOC)
  30. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Http/Endpoint.lean` (342 LOC)
  31. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Http/Historical.lean` (210 LOC)
  32. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Http/Pipeline.lean` (498 LOC)
  33. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Http/StdHttpBridge.lean` (128 LOC)
  34. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Http/TransportRefinement.lean` (131 LOC)
  35. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/IOBridge.lean` (43 LOC)
  36. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/InvocationAllocation.lean` (161 LOC)
  37. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/InvocationAllocationRefinement.lean` (115 LOC)
  38. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/NamedPublication.lean` (106 LOC)
  39. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/NamedQueue.lean` (128 LOC)
  40. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/NativeAttribution/Browser.lean` (159 LOC)
  41. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/NativeAttribution.lean` (439 LOC)
  42. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/NotificationRecovery/Core.lean` (656 LOC)
  43. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/NotificationRecovery.lean` (150 LOC)
  44. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/Notifications.lean` (589 LOC)
  45. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/ReadObservation.lean` (338 LOC)
  46. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/Remote.lean` (90 LOC)
  47. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/SQLiteLoopback.lean` (152 LOC)
  48. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/ScheduledRead.lean` (294 LOC)
  49. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/ScopedRegistration.lean` (289 LOC)
  50. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/ShardReattachment.lean` (193 LOC)
  51. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/SharedResult.lean` (219 LOC)
  52. `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/SuccessorEvaluation.lean` (223 LOC)
  53. `packages/gateways/web/implementations/local-laws/HydraWebLocalLaws/Jobsets.lean` (190 LOC)

### 4.1 Critical Abstraction Violations, Zero-Content Wrapper Modules & Abandoned Stubs
1. **`StdHttpBridge.lean` (128 LOC) + `Pipeline.installed` (`Pipeline.lean:406-441`) + `TransportRefinement.lean` (131 LOC) — Cracking Open Private `Std.Http` Internals for a `rfl` Copy-Paste Theorem:**
   - `StdHttpBridge.lean` uses `import all Std.Http.Server.Connection` to re-export **30 `public noncomputable def` wrappers around Lean `Std.Http`'s private internal types and functions** (`Connection.Timer`, `ConnectionState`, `HandlerState`, `PollSources`, `Recv`, `processH1Events`, `dispatchPendingRequest`, `Connection.handle`, etc., plus 4 unused private wrappers at L111–126).
   - The sole consumer of almost all of `StdHttpBridge` is `Pipeline.installed` (`Pipeline.lean:406-441`) and its conjunctive duplicate `connection_pipeline_safe_and_buffered` (`TransportRefinement.lean:71-114`), which **copy-paste 30 lines of `Std.Http.Server.Connection.handle`'s private `forIn Lean.Loop.mk` loop verbatim into a `public theorem` statement and prove it by `with_reducible exact ⟨_, _, rfl⟩`**!
   - **Conal Rule 2 & Rule 3 violation:** Copy-pasting a standard-library module's private implementation into a theorem statement and discharging it by `rfl` verifies zero semantic behavior while coupling Hydra's public proof ABI to private `Std.Http` internals (~240 LOC wasted across `StdHttpBridge.lean`, `Pipeline.lean:363-456`, and `TransportRefinement.lean`).
2. **Two 100% Zero-Content Alias / Conjunctive Wrapper Modules (`246` LOC total):**
   - **`Http/TransportRefinement.lean` (131 LOC, all 4 theorems `NO_EXT_PKG, NO_OTHER_FILE | ext=0`):**
     - `detail_captured_refines` (L19–40): 2-line re-tupling of `Serial.checked` + `Serial.detail`.
     - `attempt_bindings_captured_refines` (L44–67): drops one conjunct from `Serial.attemptBindings`.
     - `connection_pipeline_safe_and_buffered` (L71–114): 4-tuple of `Pipeline.{installed,safe,pair}` with 35 lines of re-pasted `StdHttpBridge` signature.
     - `attempt_capability_refines` (L118–129): literally `:= Attempt.capability service reader ctx s target method parts`!
   - **`Jobsets/InvocationAllocationRefinement.lean` (115 LOC, namespace anomalously named `Hydra.SystemLaws.Web.Jobsets.InvocationAllocation` inside `HydraWebGatewayLaws`):**
     - `forRun_and_open_journal_bind_grant` (L25–42, `ext=0`): 2-line `And.intro` of `forRun_exact` and `journal_grant`.
     - `independent_reopen_preserves_allocation` (L47–89): **43 lines of copy-pasted signature** whose entire proof is `:= independent_reopen ...`!
     - `authorized_provision_replays_invocation` (L94–113, `ext=0`): **20 lines of copy-pasted signature** whose entire proof is `:= authorized_retry ...`!
3. **150-Line Theorem-Free Abandoned Skeleton (`Jobsets/NotificationRecovery.lean`, 150 LOC):**
   - Defines `Interleaving.{Operation,Call,Answer,Route,Returned,Trace,Swap}` (L38–107) and `Retry.{Hidden,Stop}` (L123–140), ends with **three dangling `variable` declarations** (L142–147), and contains **ZERO theorems**!
4. **Twelve Empty `namespace` / `section` Stubs Left Across 8 Gateway Law Files:**
   - `Http/Historical.lean:160-163`: empty `section Logs`.
   - `Jobsets/InvocationAllocation.lean:15-24`: empty `namespace Hydra.Web.Jobsets.Sharded`.
   - `Jobsets/NamedPublication.lean:100-105`: empty `namespace Hydra.Web.Jobsets.NamedCatalog` and empty `namespace Hydra.Web.Jobsets.CatalogSql`.
   - `Jobsets/NamedQueue.lean:119-127`: empty `namespace Hydra.Web.Jobsets.NamedQueue` + empty `vcgen` section.
   - `Jobsets/Notifications.lean:40-44`: empty `namespace Source` (+ unused `NotificationSource` imports).
   - `Jobsets/ShardReattachment.lean:146-149,184-193`: **four** empty blocks (`section History`, `NativeWorker`, `NativeAdmission`, and a duplicate second `NativeWorker`).
   - `Jobsets/SharedResult.lean:25-43,218-219`: **three** empty blocks (`SharedRealization.Interrupt`, **`Hydra.Web.Jobsets.SharedResult` itself**, and `Hydra.Web.Jobsets.Scoped`). Also `noteUnconfirmed` (L139) and `recordRefusal` (L144) are `NO_BP, ext=0`.
   - `HydraWebLocalLaws/Jobsets.lean:64-67`: empty `vcgen` section (+ 8 unused imports: `AttemptLogs`, `HydraNix.Direct`, `HydraDirect.Controller`, `JobsetDispatch`, `RemotePlanner`, `HydraNix.Nix.Log`, `Std.Sync.Mutex`, `HydraFoundationProof.WP`).
5. **Misplaced Foundation Lemmas (`AsyncBridge.lean` 87 LOC + `IOBridge.lean` 43 LOC):**
   - All 10 public theorems across `AsyncBridge.lean` and `IOBridge.lean` are `NO_BP, NO_EXT_PKG | ext=0` generic `Std.Async` / `EIO.tryFinally` WP helpers that belong in `HydraFoundationProof/WP` (where `EIO.tryFinally_*` already lives!) rather than in `HydraWebGatewayLaws`.

### 4.2 Monomorphized / Parallel Proof Clones & `HydraSystemLaws` Overlap
- **Near-verbatim clone pair: `ScheduledRead.lean` (294 LOC) vs `SuccessorEvaluation.lean` (223 LOC):**
  - `session_pull` (`ScheduledRead.lean:97`) vs `sessionAt_pull` (`SuccessorEvaluation.lean:80`), `unique` (L122) vs `unique_openAt` (L105), `Served` (L140) vs `ServedSuccessor` (L125, `NO_BP, ext=0`), `served` (L153) vs `servedAt_successor` (L142), and `observer_available`/`observer_connected` (`ShardReattachment.lean:159,169`) vs `observerAt_available_successor`/`observerAt_connected_successor` (`SuccessorEvaluation.lean:42,58`) duplicate ~185 LOC almost token-for-token because `ScheduledRead` specialized `attempt := run.attempt` before proving the general `sessionAt`/`observerAt` theorems.
- **SQLite vs Postgres sum-dispatch boilerplate (`NotificationRecovery/Core.lean:341-444`, ~105 LOC):**
  - Explicitly defines `inductive Client | sqlite ... | postgres ...` plus 5 sum-dispatch predicates (`Pending`, `Lookup`, `Record`, `Acknowledge`, `Lost`) and 7 `cases client <;> [exact SQLite...; exact Postgres...]` lemmas because `HydraNotificationsSQLiteLaws` and `HydraNotificationsPostgresLaws` lack a shared `TwoStageLedger.StoreRefinement` interface.
- **Four-layer redundant notification delivery proofs (`Notifications.lean` 589 LOC + `NotificationRecovery/Core.lean` 656 LOC = 1,245 LOC):**
  - Proves `recurring` four times (`Visit.recurring`, `Writer.recurring`, `Recovery.recurring`, `Backend.recurring`) and `replacement`/`retry` four times (`Writer.replacement`, `Recovery.replacement`, `Backend.replacement`, `Backend.retry`). Factoring `Backend` via a single `StoreRefinement` homomorphism into `HydraNotificationsLaws` collapses >700 LOC of repeated two-journal induction.
- **Overlap with `HydraSystemLaws/Web/Jobsets/*`:**
  - `HydraSystemLaws/Web/Jobsets/{NamedPublication/History, NativeAttribution/Destination, PublicationReads, WorkflowRefinement}.lean` re-composes `NamedPublication.lean`, `NativeAttribution.lean`, `NativeAttribution/Browser.lean`, and `ReadObservation.lean`, while `HydraDirectLaws/Controller.lean:19` (`sealed_reports`, `ext=0`) proves a generic `Evaluation.ReportTable` fold property that belongs in `HydraEvaluationLaws`.

### 4.3 Conal Rule 9 Violations & Dependent-Type Opportunities
- **HTTP route & JSON field roundtrip proofs by manual string/JSON destructuring (`Endpoint.lean:288-338`, `Historical.lean:77-158`, `Pipeline.lean:46-184`):**
  - `Endpoint.registered_reply` (L288–316) manually applies `congrArg (fun x => x.2.getObjVal? "runId")` across 4 `Option String` cases to prove `Trigger.reply` is injective, and `Historical.lean`/`Pipeline.lean` repeatedly `delta route; rw [target]; dsimp only; rw [parts, method]; simp only [matchRoute, ...]` for each endpoint. Defining routes as a reversible typed router / bidirectional codec (`RouteIso : Path × Method ⇌ EndpointCommand`) gives routing and response injectivity once for all endpoints.
- **Dependent `Result` / `DurableReceipt` carriers (`NamedQueue.lean:26-44`, `ReadObservation.lean:139-203`, `NamedPublication.lean:20-62`):**
  - `NamedPublication.read_confirmed` (L20–62) manually unpacks 5 `OptionT.guard_some` boolean `&&`/`==` checks; `NamedResult.Result.supported` (`NamedQueue.lean:26-44`) manually unpacks a 9-way `Bool` `agrees` check. Using a `Prop`-valued `VerifiedWinner` structure with `Decidable` instance eliminates both unpackers.

### 4.4 Quantified LOC Table — `packages/gateways` (`jobset` + `web`)

| Package / Module Group | Current LOC | Target LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `HydraDirectLaws` (`Controller.lean`) | 67 | 35 | -32 | Move generic `ReportTable.sealed_reports` to `HydraEvaluationLaws`; keep 2 direct scheduler admission laws |
| `HydraJobsetLaws` (`Handler.lean`) | 116 | 85 | -31 | Deduplicate `handle_outcome`/`replies_eq` with `Endpoint.lean` |
| `HydraWebGatewayLaws/Http/*` (6 files) | 1,396 | 480 | -916 | Delete `TransportRefinement.lean` (`-131`), private-`Std.Http` `StdHttpBridge.lean` + `Pipeline.installed` copy-paste (`-235`), move `AsyncBridge.lean` (`-87`), unify typed route table & `AuthorityCall` exchange helper (`-463`) |
| `HydraWebGatewayLaws/Jobsets/Notification*` (3 files) | 1,395 | 490 | -905 | Delete theorem-free `NotificationRecovery.lean` (`-150`); replace `Client` SQLite/Postgres sum-dispatch with `StoreRefinement` (`-110`); unify 4x `recurring`/`replacement` layers (`-645`) |
| `HydraWebGatewayLaws/Jobsets/{ScheduledRead,SuccessorEvaluation,ShardReattachment}` | 710 | 340 | -370 | Parameterize `ScheduledRead` over `observerAt`/`sessionAt` (eliminating `SuccessorEvaluation` clone `-185`); delete 4 empty namespaces in `ShardReattachment` (`-185` w/ pure `pollFresh` kernel) |
| `HydraWebGatewayLaws/Jobsets/{InvocationAllocation*,ScopedRegistration}` | 565 | 260 | -305 | Delete zero-content `InvocationAllocationRefinement.lean` (`-115`) & empty `Sharded` namespace; compose `ScopedRegistration` directly via `BackendSubstitution` (`-190`) |
| `HydraWebGatewayLaws/Jobsets/{ReadObservation,NativeAttribution*,Named*,Remote,SharedResult,SQLiteLoopback,IOBridge}` | 1,680 | 790 | -890 | Delete 7 empty namespaces (`NamedCatalog`, `CatalogSql`, `NamedQueue`, `SharedRealization`, `SharedResult`, `Scoped`), move `IOBridge` (`-43`), factor pure `RemoteService.readRun` projection from `World` chains |
| `HydraWebLocalLaws` (`Jobsets.lean`) | 190 | 120 | -70 | Delete empty `vcgen` section & 8 unused imports; reuse `Std.TreeMap` lookup lemmas in `LocalHistory` |
| **Subtotal (`gateways/jobset` + `gateways/web` laws)** | **6,113** | **2,600** | **-3,513 (-57.5%)** | Eliminate `Std.Http` private mirror, 2 wrapper files, 150-LOC empty skeleton, 12 empty stubs, `SuccessorEvaluation` clone, & 4x notification proofs |

---
## 5. `packages/storage/authority` (1 Law Package, 11 Files, 4,118 LOC)

### Files Audited (100% Read, Line 1 to EOF)
54. `packages/storage/authority/laws/HydraAuthorityLaws/Execution/BackendSubstitution.lean` (337 LOC)
55. `packages/storage/authority/laws/HydraAuthorityLaws/Execution/ConcurrentGrants.lean` (361 LOC)
56. `packages/storage/authority/laws/HydraAuthorityLaws/Execution/ExecutionAuthority.lean` (554 LOC)
57. `packages/storage/authority/laws/HydraAuthorityLaws/Execution/GrantAuthorization.lean` (863 LOC)
58. `packages/storage/authority/laws/HydraAuthorityLaws/Execution/GrantRecovery.lean` (562 LOC)
59. `packages/storage/authority/laws/HydraAuthorityLaws/Execution/Release.lean` (218 LOC)
60. `packages/storage/authority/laws/HydraAuthorityLaws/Execution/RequestResolution.lean` (392 LOC)
61. `packages/storage/authority/laws/HydraAuthorityLaws/Execution/SchedulerProgress.lean` (260 LOC)
62. `packages/storage/authority/laws/HydraAuthorityLaws/Execution/Service.lean` (151 LOC)
63. `packages/storage/authority/laws/HydraAuthorityLaws/Execution/StandingObligation.lean` (214 LOC)
64. `packages/storage/authority/laws/HydraAuthorityLaws/ExecutionAdmission.lean` (206 LOC)

### 5.1 Assessment Note: Strong Denotational Core Polluted by Law-Only Domain Models, Parallel Pool Clones & Abandoned Stubs
Unlike the `World`-token `vcgen` transcripts in `delivery`, `elasticity`, and `web`, `HydraAuthorityLaws` is predominantly pure set/order/LTS mathematics (`ReflTransGen`, `Finset`, `Cslib.LTS`, `Filter.atTop`). However, full-file auditing reveals significant structural duplication, unreferenced bridges, and domain models misplaced inside the `-laws` package:

### 5.2 Incorrectly Exposed / Dead Public Proof Surface & Abandoned Sections
- **Entire `ReservedGrantBridge` section (`GrantAuthorization.lean:762-861`, 100 LOC, 10/10 public declarations `NO_BP, NO_EXT_PKG, NO_OTHER_FILE | ext=0`):** `UnitReservedState`, `unitLimit`, `unitCharge`, `unitAllowed`, `liftRequest`, `Pool.toUnitReservedState`, `Pool.toReservedGrant`, `held_card_le_slots`, `toReservedGrant_withinCapacity_iff`, and `reserveGrant_step_preserves_capacity` have **zero references in Blueprint or anywhere in the repository**.
- **Five empty / theorem-free sections & namespaces:**
  1. `GrantAuthorization.lean:181-187`: empty `section Replay ... end Replay`.
  2. `GrantAuthorization.lean:314-346` (`section History`, 33 LOC): defines `Matches`, `effect`, `covered`, and `local notation "execute"` / `"Trace"`, then closes `end History` with **zero theorems proved about any of them**!
  3. `Service.lean:128-132`: empty `namespace Hydra.BackendSubstitution`.
  4. `StandingObligation.lean:138-145`: empty `section Discovery`. Also `KnownReceipts` (L207, `NO_BP, ext=0`) is defined at EOF with zero theorems proved about it.
  5. `ExecutionAdmission.lean:202-206`: empty `namespace Hydra.WorkerRecovery`.
- **Textbook 3-node toy example in public proof API (`ExecutionAdmission.lean:117-150`, `Hydra.Demand.Shared`, 34 LOC):** Defines `inductive Input | compiler | library` and `inductive Package | a | b | c` (`ext=0`) inside a storage authority law library solely to illustrate Blueprint prose on `HydraFoundation.Demand` (which already has `HydraFoundationProof/Demand.lean`!).
- **Other `NO_BP, ext=0` dead public surface:** `BackendSubstitution.received_does_not_mean_applied` (L88), `GrantAuthorization.Step.epoch_change_requires_publish` (L122), `RequestResolution.NoExtra` (L273 — proved equivalent to `Restricts` via private `noExtra_iff` at L339, so exposing both `NoExtra` and `Restricts` is redundant).

### 5.3 Monomorphized / Parallel Clones & Spec-in-Laws Misplacement
- **Parallel unit-slot `Recovery.Pool` duplicating `ReservedGrant.State` (`GrantAuthorization.lean:444-861`, 418 LOC):**
  - `GrantAuthorization` proves capacity/live-dispatch laws over `ReservedGrant.State` (L190–442), then defines a *second* concrete unit-slot state machine `Recovery.Pool` (`Command`, `Answer`, `available`, `dispatch`, `submit`, `step`, `run`, L444–760), and finally writes the unused 100-line `ReservedGrantBridge` (L762–861) embedding `Pool` back into `ReservedGrant.State`! Defining unit-slot pools directly as an `abbrev` specialization of `ReservedGrant.State` eliminates ~240 LOC of duplicated state machine + bridge code.
- **Duplicate `Step` and `receiptsHom` in `GrantRecovery.lean` (L222–275 vs L482–534):**
  - Defines `GrantRecovery.State.Step` and `GrantRecovery.State.receiptsHom` fixed to `Completion.Outcome`, and then at the bottom of the same file defines polymorphic `GrantProposal.Recorded.Step` and `GrantProposal.Recorded.receiptsHom` on `GrantRecovery.StateOf ... Outcome` plus `Step.ofStateStep` (L498). Defining `StateOf.Step` and `StateOf.receiptsHom` polymorphically once saves ~55 LOC.
- **Domain specifications living exclusively in `HydraAuthorityLaws` (`Release.lean` 218 LOC, `RequestResolution.lean` 392 LOC, `ExecutionAuthority.lean:27-303`):**
  - `Release.lean` imports zero modules from `HydraAuthority` or `HydraCompletionApi`; `Hydra.JobsetObservation` and `Hydra.Release` exist only in the law library (`ext=0` on all theorems except `View.SupportedBy.eligible_iff` with `ext=1`). Any specification meant to govern production code should live in `HydraSemantics` / `HydraAuthority` with homomorphic production implementations, rather than as disconnected law-package islands.

### 5.4 Mathlib / Std Replacements
- `ExecutionAdmission.lean:77-92` (`Configuration.step`, `apply`, `apply_append`): `apply` is `List.foldlM` in the `Option` monad; `apply_append` is `List.foldlM_append` from `Init`.
- `Release.lean:155-182` (`View.merge`, `View.SupportedBy`, `View.merge_supportedBy_iff`): `View Answer` is a product `Order.Frame` / `SemilatticeSup` (`Prop × Prop × Set Name × ((n : Name) → Set (Answer n))`); `merge` is `⊔`, `SupportedBy` is `≤`, and `merge_supportedBy_iff` is `sup_le_iff`.
- `ExecutionAuthority.lean:134-138` (`fits_subset`): 1-line `Finset.sum_le_sum_of_subset` (`Mathlib.Algebra.Order.BigOperators.Group.Finset`).
- `RequestResolution.lean:71-99` (`StandingPolicy.reasons`, `work_removed_iff`): standard `Set.image` / `Rel.preimage` lattice identities.

### 5.5 Quantified LOC Table — `packages/storage/authority`

| Module | Current LOC | Target LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `Execution/GrantAuthorization.lean` | 863 | 520 | -343 | Define unit-slot `Pool` as `ReservedGrant.State` specialization (`-240`); delete dead `ReservedGrantBridge` (`-100` already counted in `-240`), empty `Replay` & theorem-free `History` (`-45`), shorten via Mathlib `Finset` |
| `Execution/GrantRecovery.lean` | 562 | 440 | -122 | Unify monomorphic `State.Step`/`receiptsHom` with polymorphic `StateOf.Step`/`receiptsHom` (`-55`); deduplicate `Linked`/`Recoverable` |
| `Execution/ExecutionAuthority.lean` | 554 | 430 | -124 | Replace manual `fits_subset`/`first_exit` with Mathlib `Finset.sum_le_sum_of_subset` + `List.IsChain` helpers; simplify `settleJoined` |
| `Execution/RequestResolution.lean` | 392 | 290 | -102 | Drop redundant `NoExtra` wrapper around `Restricts`; use `Rel`/`Set` lattice lemmas for `StandingPolicy` |
| `Execution/ConcurrentGrants.lean` | 361 | 295 | -66 | Reuse Mathlib `List.Perm` / `Subperm` lemmas (`perm_two`) |
| `Execution/BackendSubstitution.lean` | 337 | 275 | -62 | Prune `NO_BP, ext=0` counterexample / unused wrappers; reuse `Cslib` product LTS |
| `Execution/SchedulerProgress.lean` | 260 | 220 | -40 | Express readiness/response window via `Filter`/bounded `Nat.find` |
| `Execution/Release.lean` | 218 | 145 | -73 | Derive `SemilatticeSup` on `View Answer` (`sup_le_iff`); relocate spec types to `HydraSemantics` |
| `Execution/StandingObligation.lean` | 214 | 165 | -49 | Delete empty `Discovery` section & dead `KnownReceipts` |
| `ExecutionAdmission.lean` | 206 | 135 | -71 | Replace `Configuration.apply` with `List.foldlM` (`foldlM_append`); move 34-LOC `Demand.Shared` toy example to `HydraFoundationProof/Demand.lean`; delete empty `WorkerRecovery` stub |
| `Execution/Service.lean` | 151 | 125 | -26 | Delete empty `BackendSubstitution` namespace; reuse `Stream'.Seq` take lemmas |
| **Subtotal (`storage/authority` laws)** | **4,118** | **3,040** | **-1,078 (-26.2%)** | Unify `Recovery.Pool` with `ReservedGrant.State`, deduplicate `StateOf.Step`, prune 5 empty stubs & `NO_BP` bridge |

---
## 6. `packages/storage/completion` (4 Law Packages, 12 Files, 3,287 LOC)

### Files Audited (100% Read, Line 1 to EOF)
65. `packages/storage/completion/implementations/postgres-laws/HydraCompletionPostgresLaws/Promotion.lean` (197 LOC)
66. `packages/storage/completion/implementations/postgres-laws/HydraCompletionPostgresLaws/Store.lean` (366 LOC)
67. `packages/storage/completion/implementations/sql-laws/HydraCompletionSqlLaws/Codec.lean` (84 LOC)
68. `packages/storage/completion/implementations/sqlite-laws/HydraCompletionSQLiteLaws/Runtime/ManagedRetention.lean` (292 LOC)
69. `packages/storage/completion/implementations/sqlite-laws/HydraCompletionSQLiteLaws/Store.lean` (72 LOC)
70. `packages/storage/completion/laws/HydraCompletionLaws/Capacity.lean` (61 LOC)
71. `packages/storage/completion/laws/HydraCompletionLaws/Execution/BackendSubstitution/Refinement.lean` (156 LOC)
72. `packages/storage/completion/laws/HydraCompletionLaws/Execution/CompletionContext.lean` (444 LOC)
73. `packages/storage/completion/laws/HydraCompletionLaws/Execution/Persistence.lean` (485 LOC)
74. `packages/storage/completion/laws/HydraCompletionLaws/Execution/ReservedEvidence.lean` (73 LOC)
75. `packages/storage/completion/laws/HydraCompletionLaws/PromotionRoute.lean` (700 LOC)
76. `packages/storage/completion/laws/HydraCompletionLaws/RecoverableRows.lean` (357 LOC)

### 6.1 Critical Packaging & Boundary Defect: 255-Line Production SQLite Engine Inside a `-laws` Package!
- **`HydraCompletionSQLiteLaws/Runtime/ManagedRetention.lean` (292 LOC):**
  - Lines 18–256 implement an **entire concrete SQLite runtime store** (`schema` with `CREATE TABLE` + `CREATE TRIGGER`, `stage`, `confirm`, `acquire`, `endUse`, `retire`, `public def commands`, `Identity`, `executeAt` [`NO_BP, ext=0`], `reopenStore` [`NO_BP`], `openPinned` [`NO_BP`], `openStore`, `ReleasePlan`, `ReleasePlan.reclaim`) **inside `hydra-lib-completion-sqlite-laws` instead of `hydra-lib-completion-sqlite`**!
  - Contains an **empty `section set_option experimental.vcgen true end`** at L172–175.
  - Proves **zero theorems about any of its SQL DDL, triggers, or DML transactions** (`stage`, `confirm`, `acquire`, `endUse`, `retire`), offering only a 6-line `reclaim_after_reopen` (`NO_EXT_PKG, NO_OTHER_FILE | ext=0`, L281–286) unfolding `reopenMembers` list recursion.

### 6.2 Incorrectly Exposed / Dead Public Proof Surface & Raw SQL String "Theorems"
- **10/10 dead public theorems in `HydraCompletionPostgresLaws/Promotion.lean:128-196` (69 LOC, ALL `NO_BP, NO_EXT_PKG, NO_OTHER_FILE | ext=0`):**
  - `fenced_rejects_partial_wal_tail`, `fenced_rejects_missing_fence`, `fenced_rejects_empty_fence`, `fenced_rejects_paused`, `fenced_rejects_not_in_recovery`, `walTailComplete_eq`, and `fenced_admits_complete_wal_and_fence` are **6 separate unit-test-style case lemmas** (Conal Rule 9: *"picking away at the surface"*) instead of a single 4-line `fencedPromotionAdmissible_iff` equivalence — and none has any caller in Blueprint or code!
  - `FenceAttestation.{systemId_eq, expected_route_eq, operation_eq}` (L176–196, all `NO_BP, ext=0`) project `h.1.1.1.1.1.1.1` out of a 7-deep `Bool` `&&` chain instead of carrying a typed `Prop` validity structure.
- **89-line manual reinvention of `Lex` `Ord` in `HydraCompletionPostgresLaws/Store.lean:241-329` (ALL 6 public declarations `NO_BP, NO_EXT_PKG, NO_OTHER_FILE | ext=0`):**
  - Manually defines `Position.lexKey` and `Position.compareKey` and proves `Ordering.then` orientation, irreflexivity, asymmetry, and 9-branch transitivity from scratch (`Position.{compareKey_swap, before_iff_lex, before_irrefl, before_asymm, before_trans}`), when Lean 4 `Std` already provides `Lex` lexicographic `OrientedOrd` / `TransOrd` / `LawfulEqOrd` instances (and only `before_irrefl` is even used once locally at L337!).
- **Hardcoded multiline raw SQL strings in `public def` "laws" (`HydraCompletionPostgresLaws/Store.lean:84-188`, 105 LOC):**
  - `ClaimReply` (L92), `ReplayReply` (L153), and `SettlementReply` (L170) embed literal multiline `SELECT ... claim_launch(...)` and `WITH settled AS (UPDATE ... slot_grants ...)` SQL text in `public def` propositions, proving only string interpolation + `"acquired"`/`"already-committed"`/`"1"` response parsing rather than denotational refinement to `GrantRecovery`/`ExecutionAuthority`.
- **Empty `section Succession` stub (`HydraCompletionLaws/Execution/ReservedEvidence.lean:54-71`):**
  - 18 lines of unused typeclass/variable boilerplate inside an empty `section Succession ... end Succession`; the entire 73-line file only proves a single `⟨rfl, rfl, rfl⟩` lemma `settle_resolve_commute` (`ext=0`).

### 6.3 Monomorphized / Parallel Proof Clones & Law-Only Executable Models
- **Postgres vs SQLite store/promotion wrapper clones (`PostgresLaws/Promotion.lean:107` & `PostgresLaws/Store.lean:31` vs `SQLiteLaws/Store.lean:32,61`):**
  - Both `PromotionRoute.Postgres.completed_retry` and `PromotionRoute.SQLite.completed_retry` are identical 6-line forwarders to `SqlObservation.completed_transaction` (`Codec.lean:74`); both `Postgres.basic_queries` and `SQLite.basic_queries` forward to `Sql.mkBasicStore_queries` (`Codec.lean:40`). One shared `Sql.RouteStore` constructor eliminates `SQLiteLaws/Store.lean` (72 LOC) and the Postgres duplicate wrappers.
- **700-line executable route state machine defined inside `HydraCompletionLaws/PromotionRoute.lean` (almost all theorems `ext=0`):**
  - Defines `PromotionRoute.State` (`begin`, `install`, `replay`) AND `PromotionRoute.Decoded.Rows` (`ledger`, `transaction`, `run`) inside the `-laws` package rather than using `PromotionRoute.State` as the pure kernel of `HydraCompletionPromotion`.
- **Duplicate `StateM` `List.mapM` runner (`Refinement.lean:20-48`):** `Refinement.execute` and `execute_iff` (`ext=0`) prove `StateM` homomorphism over `List.mapM` (re-invented again in `HydraNotificationsLaws/Batch.lean`), and `take` at L75–76 duplicates `Service.lean:116`.

### 6.4 Quantified LOC Table — `packages/storage/completion`

| Package / Module | Current LOC | Target LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `HydraCompletionSQLiteLaws` (`ManagedRetention` + `Store`) | 364 | 30 | -334 | Move 255-LOC production `SQLiteManagedRetention` runtime code out of `-laws` into `HydraCompletionSQLite`; unify `Store.lean` (`-72`) into `HydraCompletionSqlLaws` |
| `HydraCompletionPostgresLaws` (`Promotion` + `Store`) | 563 | 175 | -388 | Delete 69-LOC dead `NO_BP` `fenced_rejects_*` unit lemmas (replace with 1 `iff`) + 89-LOC manual `Lex` `Ord` reinvention (`Std.Lex`) + raw SQL string literal predicates (`-230`) |
| `HydraCompletionSqlLaws` (`Codec.lean`) | 84 | 70 | -14 | Subsume generic `basic_queries` + `completed_retry` once for all SQL backends |
| `HydraCompletionLaws` (7 core modules) | 2,276 | 1,580 | -696 | Delete empty `ReservedEvidence.Succession` (`-25`); relocate pure `PromotionRoute.State` kernel to production & simplify `Decoded` (`-380`); deduplicate `StateM` `mapM` / `Stream'.Seq.take` / `PeerRestart` (`-291`) |
| **Subtotal (`storage/completion` laws)** | **3,287** | **1,855** | **-1,432 (-43.6%)** | Evict 255-LOC misplaced runtime code, kill `Std.Lex` reinvention & dead `NO_BP` surface, unify SQL store laws |

---

## 7. `packages/storage/notifications` (4 Law Packages, 6 Files, 1,620 LOC)

### Files Audited (100% Read, Line 1 to EOF)
77. `packages/storage/notifications/implementations/json-laws/HydraNotificationsJsonLaws/Recovery.lean` (345 LOC)
78. `packages/storage/notifications/implementations/postgres-laws/HydraNotificationsPostgresLaws/Refinement.lean` (203 LOC)
79. `packages/storage/notifications/implementations/sqlite-laws/HydraNotificationsSQLiteLaws/Recovery.lean` (195 LOC)
80. `packages/storage/notifications/laws/HydraNotificationsLaws/Batch.lean` (74 LOC)
81. `packages/storage/notifications/laws/HydraNotificationsLaws/Notifications/Subscribers.lean` (447 LOC)
82. `packages/storage/notifications/laws/HydraNotificationsLaws/Notifications.lean` (356 LOC)

### 7.1 Monomorphized / Parallel Proof Clones: 25 Identical Declarations Cloned Between Postgres and SQLite
- **`HydraNotificationsPostgresLaws/Refinement.lean:75-183` (~110 LOC) vs `HydraNotificationsSQLiteLaws/Recovery.lean:46-169` (~124 LOC):**
  - Even though `HydraNotificationsJsonLaws/Recovery.lean:219-343` already extracted `RawSql`, **both** `PostgresLaws` and `SQLiteLaws` copy-paste 25 parallel definitions and wrapper theorems (`literal_ok`, `decodeWriteResult_eq`, `decodeTag_ok`, `Record`, `Acknowledge`, `LostRecord`, `LostAcknowledge`, `Lookup`, `Pending`, `record_sql`/`record_eq`, `acknowledge_sql`/`acknowledge_eq`, `Lookup.result`, `Pending.inventory`, `{Record,LostRecord,Acknowledge,LostAcknowledge}.{effect,result,committed}`)!
  - Defining **one** parameterized `RawSql.AdapterRefinement` record in `HydraNotificationsJsonLaws` eliminates ~110 LOC in `PostgresLaws`, ~115 LOC in `SQLiteLaws`, **and** the ~110-LOC `Client` sum-dispatch boilerplate in `HydraWebGatewayLaws/Jobsets/NotificationRecovery/Core.lean`!

### 7.2 Empty Stubs, Dead Declarations & Std/Mathlib Replacements
- **Empty sections & dead private lemmas:**
  - `Notifications.lean:333-336`: empty `section Order variable [LawfulBEq Id] end Order`, followed by unused `private theorem Walk.reports` (L343–351).
  - `Notifications/Subscribers.lean:328-333`: empty `section Publishers ... end Publishers`.
- **`Batch.lean` (74 LOC, both theorems `NO_EXT_PKG, NO_OTHER_FILE | ext=0`):**
  - `recordBatch` and `acknowledgeBatch` manually re-implement `(rows.mapM (m := StateM ...) ...).run st`, and `recordBatch_append` / `acknowledgeBatch_append` re-prove `List.mapM_append` in `StateM` twice!
- **Custom `List.mapM` operational inductive (`Notifications.lean:114-166`, `Runtime.Walk` + `loop`):**
  - Manually unfolds `List.mapM.loop` accumulator reversal (`acc.reverse ++ results`) over `BaseIO` instead of using generic `Spec.list_mapM` (`HydraFoundationProof/WP/Core.lean:201`) / `List.Forall₂`.
- **Duplicate sweep-acknowledgement inversion (`Subscribers.acknowledged` L209–236 vs `BuildDecisions.acknowledged` L393–417):**
  - Expressing `BuildDecisions.receiver` via a generic key-predicate combinator `Receiver.guardPred` collapses `BuildDecisions.{acknowledgement_iff, acknowledged, retained_iff}` to 3-line corollaries of `Inbox` / `Subscribers`.

### 7.3 Quantified LOC Table — `packages/storage/notifications`

| Package / Module | Current LOC | Target LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `HydraNotificationsJsonLaws` (`Recovery.lean`) | 345 | 275 | -70 | Promote `RawSql` into a single `SqlStoreRefinement` bundle; reuse `List.mapM` WP spec instead of manual `List.mapM.loop` in `decode_lines` |
| `HydraNotificationsPostgresLaws` (`Refinement.lean`) | 203 | 85 | -118 | Instantiate `RawSql.SqlStoreRefinement` once (keeping only `Locked.stable`, `Mutation.refines`, `stale_snapshot`, `LostAcknowledge.retry`) |
| `HydraNotificationsSQLiteLaws` (`Recovery.lean`) | 195 | 55 | -140 | Instantiate `RawSql.SqlStoreRefinement` once (keeping only `effect_record`, `effect_acknowledge`, `Route.opened`) |
| `HydraNotificationsLaws` (`Batch` + `Notifications` + `Subscribers`) | 877 | 510 | -367 | Replace `Batch.lean` with `StateM` `List.mapM_append` (`-55`); replace `Runtime.Walk`/`loop` with `List.Forall₂` WP lemma (`-70`); factor `Receiver.guardPred` (`-130`); delete empty `Order`/`Publishers` sections & dead `Walk.reports` (`-112`) |
| **Subtotal (`storage/notifications` laws)** | **1,620** | **925** | **-695 (-42.9%)** | Unify Postgres/SQLite `TwoStageLedger` SQL refinement + eliminate `StateM`/`BaseIO` `List.mapM` reinventions |

---
## 8. `packages/storage/store` (2 Law Packages, 13 Files, 2,905 LOC)

### Files Audited (100% Read, Line 1 to EOF)
83. `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/ArtifactTransfer.lean` (396 LOC)
84. `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/DerivationFootprint.lean` (172 LOC)
85. `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/DerivationReplica.lean` (171 LOC)
86. `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/DurablePublication.lean` (66 LOC)
87. `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/NamedReceipt.lean` (218 LOC)
88. `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/PublicationEvidence.lean` (158 LOC)
89. `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/RealizationRefinement/Invocation.lean` (517 LOC)
90. `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/RealizationRefinement.lean` (293 LOC)
91. `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/Retention.lean` (44 LOC)
92. `packages/storage/store/laws/HydraStoreLaws/Capabilities.lean` (189 LOC)
93. `packages/storage/store/laws/HydraStoreLaws/Execution/JointExecution.lean` (161 LOC)
94. `packages/storage/store/laws/HydraStoreLaws/Execution/RetentionRelease.lean` (281 LOC)
95. `packages/storage/store/laws/HydraStoreLaws/Realization.lean` (239 LOC)

### 8.1 Abandoned Theorem-Free Sections, Empty Stubs & Dead Public Declarations
1. **52-line theorem-free `LastSlot` setup (`HydraStoreLaws/Execution/JointExecution.lean:108-159`):** Defines 12 public declarations (`Artifact`, `Bundle`, `State`, `refers`, `initial`, `start`, `publish`, `settle`, `job`, `publication`, `lose`, `restore`) at EOF and **proves zero theorems about any of them**!
2. **55-line theorem-free `ManagedRetention.Ledger` + empty `RetentionRelease` tail (`HydraStoreLaws/Execution/RetentionRelease.lean:227-281`):** Defines `ManagedRetention.Ledger`, `Ledger.Step`, unused `variable {a b : Ledger}` (L267), and `Ledger.retire` with **zero theorems**, followed by an **empty `namespace Hydra.RetentionRelease`** (L277–281)!
3. **Empty `vcgen` section & dangling variables/definitions:**
   - `ArtifactTransfer.lean:77-80`: empty `section set_option experimental.vcgen true end`.
   - `Realization.lean:105`: dangling unused `variable {Id Key Provenance JobName Job Diagnostic Answer : Type*}`.
   - `Retention.lean:16-20`: `tableClosureOp` and `tableClosureOp_apply` are both `NO_BP, NO_EXT_PKG, NO_OTHER_FILE | ext=0` (completely unused anywhere!).
   - `PublicationEvidence.lean:138-156`: `Reported` and `Decoded` defined at EOF with zero theorems proved about them.
   - `PublicationEvidence.lean:15-17`: `public theorem except_bind_ok` (`NO_BP, NO_EXT_PKG | ext=0`) duplicates `HydraFoundationProof/WP/Tactic.lean:20` (`Except.bind_ok_iff`).

### 8.2 Conal Rule 3 & Rule 9 Violations ("A Meaning Reconstructed from Code Is Not a Specification")
- **517-line CLI flag & error-formatting transcript (`RealizationRefinement/Invocation.lean`):**
  - Lines 174–269 (`QueryFailed` [`NO_BP, ext=0`], `Rejected` [`NO_BP`], `queryFailed`, `rejectedBuild`, `rejected`) spend ~100 lines inverting every failure branch of `realizeFrom` via `Triple.of_error` + `vcgen`, literally codifying an implementation bug in double-wrapped error strings at L218:
    `err = IO.userError (toString (IO.userError why))`!
  - Lines 414–471 (`Generated.nested`, 58 LOC) manually unfold derived `FromJson.fromJson` (`instFromJsonGeneratedReport.fromJson`, `instFromJsonGeneratedDrvPath.fromJson`, `Json.getObjValAs?`) to recover raw JSON fields — **directly violating `AGENTS.md`: *"Trust Lean's JSON codec for derivation JSON"*!**
- **Misplaced `OptionT (ReaderT ρ IO)` / `EarlyReturnT` WP plumbing (`DerivationFootprint.lean:38-115`):**
  - Locally proves `spec_guard_OptionT`, `spec_monadLift_OptReader`, `Triple.of_OptReader_some`, and `EarlyReturnT` `caught` (~60 LOC) instead of placing reusable transformer `@[spec]` rules in `HydraFoundationProof/WP.lean`.

### 8.3 Monomorphized / Parallel Proof Clones & Overlap with `HydraSystemLaws`
- **Nine-carrier receipt metadata/usability multiplication across 5 files:**
  - `ArtifactsReceipt.{metadata_eq,usable}`, `SelectionReceipt.{metadata_eq,confirms}`, `VerifiedTransfer.Receipt.{metadata_eq,confirms}` (`ArtifactTransfer.lean:25-75`), `DerivationReplica.Receipt.{metadata_eq,confirmsRoots,confirms}`, `AdvertisedReceipt.metadata_eq` (`DerivationReplica.lean:21-69`), `PublishedReceipt.{closureSha256_eq,usable}` (`DurablePublication.lean:18-33`), `ConfirmedRoots.metadata_eq`, `Confirmed.metadata_eq` (`NamedReceipt.lean:25-33`), and `Retained.{metadata_eq,usable}` (`Retention.lean:30-42`) all re-prove the exact same `sameMetadata_lookup` + `AddressedClosure.usable` projection over 9 slightly different receipt wrappers! One `VerifiedReceipt` class/projection collapses all 9.
- **`ClaimRoots` vs singleton `Claim` duplication (`NamedReceipt.lean:79-174`):**
  - `requestRoots` (`NO_BP, ext=0`) vs `request`, `answerRoots` vs `answer`, `checkedRoots_ok` vs `checked_ok`, and `receiveRoots_returns` (`NO_BP, ext=0`) vs `receive_returns` (`ext=0`) duplicate the handoff proof for arrays vs singletons instead of treating singleton `Claim` as `ClaimRoots` of size 1 (`Vector Artifact 1` / `#[root]`).
- **Duplicate `nix store verify --stdin` `vcgen` proofs (`PublicationEvidence.lean:87-127` vs `DerivationReplica.lean:94-133`):**
  - `DerivationReplica.{advertised,captured}` re-unfolds `capture`/`verifyCaptured`/`verifyTrust` with `vcgen` instead of reusing `PublicationEvidence.capture_calls`.
- **Overlap with `HydraSystemLaws/Store/PublicationRefinement*`:** `HydraSystemLaws/Store/{PublicationRefinement, PublicationRefinement/Joint, PublicationRefinement/Joint/Core}.lean` (~1,800 LOC in Slice 7) re-wraps many of these exact transfer/retention properties (`ArtifactTransfer`, `NamedReceipt`, `Retention`, `RetentionRelease`).

### 8.4 Quantified LOC Table — `packages/storage/store`

| Package / Module Group | Current LOC | Target LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `HydraStoreNixLaws/RealizationRefinement*` (2 files) | 810 | 410 | -400 | Drop 100-LOC `QueryFailed`/`Rejected` error-string transcript & 58-LOC `FromJson` manual unfolding (`Generated.nested`, per `AGENTS.md`); factor pure `NixInvocation` plan from `IO.Process` runner |
| `HydraStoreNixLaws/{ArtifactTransfer,DerivationReplica,DurablePublication,NamedReceipt,PublicationEvidence,Retention,DerivationFootprint}` (7 files) | 1,225 | 630 | -595 | Unify 9 receipt types under 1 `VerifiedReceipt` class (`-140`); unify `Claim`/`ClaimRoots` (`-75`); reuse `capture_calls` in `DerivationReplica` (`-45`); move `OptReader`/`EarlyReturnT` WP rules to `HydraFoundationProof` (`-60`); delete unused `tableClosureOp`, `Reported`/`Decoded`, empty `vcgen` section (`-275` w/ `Query` deduplication) |
| `HydraStoreLaws` (`Capabilities`, `JointExecution`, `RetentionRelease`, `Realization`) | 870 | 640 | -230 | Delete 52-LOC theorem-free `LastSlot`, 55-LOC theorem-free `ManagedRetention.Ledger` + empty `RetentionRelease` stub, dangling `Realization` variable; reuse Mathlib `ClosureOperator` / `Rel` lemmas |
| **Subtotal (`storage/store` laws)** | **2,905** | **1,680** | **-1,225 (-42.2%)** | Unify 9 receipt projections, trust `FromJson` codec, prune 110+ LOC of theorem-free stubs & error-string transcripts |

---
## 9. `packages/substrates/nix` (`cli-laws`: 1 Law Package, 3 Files, 194 LOC)

### Files Audited (100% Read, Line 1 to EOF)
96. `packages/substrates/nix/implementations/cli-laws/HydraNixLaws/Direct.lean` (72 LOC)
97. `packages/substrates/nix/implementations/cli-laws/HydraNixLaws/Iets.lean` (23 LOC)
98. `packages/substrates/nix/implementations/cli-laws/HydraNixLaws/Realization.lean` (99 LOC)

### 9.1 Incorrectly Exposed / Dead Public Proof Surface & Empty Stubs
- **`HydraNixLaws/Iets.lean` (23 LOC):**
  - Contains a single 5-tuple `⟨rfl, rfl, rfl, rfl, rfl⟩` struct-field projection lemma `controlled_spawn` (L12–17), followed by a **completely empty `namespace Hydra.Evaluator.IetsContext end Hydra.Evaluator.IetsContext`** (L21–23, contradicting the L6 docstring *"and verified raw Iets contexts"*).
- **`HydraNixLaws/Realization.lean` (99 LOC — ALL 7/7 public theorems are `NO_BP`):**
  - `observeBuild_scope` (L42, `NO_BP, NO_EXT_PKG | ext=0`), `observeBuild_outputs` (L49, `NO_BP | ext=1`), `Bundle.selectOutput_report` (L56, `NO_BP | ext=1`), `Bundle.selectOutput_sound` (L64, `NO_BP, NO_EXT_PKG | ext=0`), `Bundle.output_mem` (L73, `NO_BP | ext=1`), `Bundle.generatedDerivation_output` (L80, `NO_BP | ext=2`), and `observeGeneratedBuild_sound` (L87, `NO_BP | ext=2`) exist solely as internal helper plumbing for `HydraStoreNixLaws` (`RealizationRefinement` / `Invocation`).
  - Both `Direct.lean:27` and `Realization.lean:12-16` re-prove private copies of `except_bind_iff` / `except_map_iff` (already in `HydraFoundationProof/WP/Tactic.lean:20,30`).
- **`HydraNixLaws/Direct.lean:63` (`Transcript.read_iff`):** `NO_EXT_PKG, NO_OTHER_FILE | ext=0` 1-line `simp [read?, and_assoc]` boolean conjunction unpacker.

### 9.2 Dependent-Type Collapse (`Bundle` Indexed by Store Scope & Derivation)
- Indexing `Realization.Bundle (client : Nix.Client) (storeDir : System.FilePath) (derivationPath : String)` (or carrying a `Scope` index) turns `observeOutputs_scope`, `observeBuild_scope`, `selectOutput_sound`'s 3 scope equalities, `observeGeneratedBuild_sound`'s 2 scope equalities, and `interpretRealization_sound`'s 3 scope equalities into **type-level `rfl`**, collapsing `HydraNixLaws` from 194 LOC to ~55 LOC (and allowing `hydra-lib-nix-cli-laws` to merge into `HydraStoreNixLaws` or sit beside `HydraNix`).

### 9.3 Quantified LOC Table — `packages/substrates/nix`

| Package / Module | Current LOC | Target LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `HydraNixLaws/Iets.lean` | 23 | 0 | -23 | Delete empty `IetsContext` stub; `spawnArgs` literal fields are `rfl` |
| `HydraNixLaws/Realization.lean` | 99 | 30 | -69 | Index `Realization.Bundle` by `(client, storeDir, derivationPath)`; reuse `Except.bind_ok_iff` |
| `HydraNixLaws/Direct.lean` | 72 | 25 | -47 | Inherit indexed `Bundle` scope automatically; type `Transcript.read?` via subtype |
| **Subtotal (`substrates/nix` laws)** | **194** | **55** | **-139 (-71.6%)** | Dependent `Bundle` indexing + empty stub & `rfl`-wrapper elimination |

---

## 10. Slice 8 Grand Roll-Up Table (All 30 Law Packages, 98 Files, 22,043 LOC)

| # | Responsibility / Domain | Law Packages | Files | Current LOC | Target Derived LOC | Net Δ LOC | % Reduction | Primary Collapse Mechanism |
|---|---|---:|---:|---:|---:|---:|---:|---|
| 1 | `control/delivery` | 6 | 7 | 518 | 132 | -386 | -74.5% | Delete dead `SQLiteLaws` (`NO_BP, ext=0`), empty `vcgen` stubs, single-lemma micro-packages; index `Session` & `decodeReply` subtype |
| 2 | `control/directory` | 2 | 2 | 139 | 55 | -84 | -60.4% | Delete 1-lemma SQL `"t"` wrapper package & dead `submit_projected`; `Pi.preorder` + `Function.update` |
| 3 | `control/elasticity` | 6 | 17 | 3,149 | 1,045 | -2,104 | -66.8% | Pure `reconcile` kernel (kills 9x `vcgen`); typed `ActivationToken` (kills 157-LOC `toDigits` proof) & `CanonicalRoster`; delete detached law mock & 5 empty stubs |
| 4 | `gateways/{jobset,web}` | 4 | 27 | 6,113 | 2,600 | -3,513 | -57.5% | Delete private-`Std.Http` mirror, `TransportRefinement` & `InvocationAllocationRefinement` wrappers, 150-LOC theorem-free `NotificationRecovery`, 12 empty stubs, `SuccessorEvaluation` clone, 4x notification proofs |
| 5 | `storage/authority` | 1 | 11 | 4,118 | 3,040 | -1,078 | -26.2% | Specialize `Recovery.Pool` from `ReservedGrant.State` (kills 100-LOC dead `NO_BP` bridge & clone); unify `StateOf.Step`; delete 5 empty stubs |
| 6 | `storage/completion` | 4 | 12 | 3,287 | 1,855 | -1,432 | -43.6% | Evict 255-LOC production `SQLiteManagedRetention` runtime code from `-laws`; replace 89-LOC `Position` `Ord` with `Std.Lex`; delete 10 dead `NO_BP` `fenced_rejects_*` lemmas; unify SQLite/Postgres store laws |
| 7 | `storage/notifications` | 4 | 6 | 1,620 | 925 | -695 | -42.9% | Unify 25 cloned Postgres/SQLite definitions via 1 `RawSql.SqlStoreRefinement`; replace `Batch.lean` & `Runtime.Walk` with `StateM`/`BaseIO` `List.mapM` |
| 8 | `storage/store` | 2 | 13 | 2,905 | 1,680 | -1,225 | -42.2% | Unify 9 receipt types under `VerifiedReceipt`; trust `FromJson` codec; drop 100-LOC error-string transcript & 107 LOC of theorem-free `LastSlot`/`ManagedRetention` stubs |
| 9 | `substrates/nix` | 1 | 3 | 194 | 55 | -139 | -71.6% | Index `Realization.Bundle` by `(client, storeDir, derivationPath)`; delete empty `IetsContext` & `rfl` wrapper |
| **TOTAL** | **Slice 8 (All Assigned Laws)** | **30** | **98** | **22,043** | **11,387** | **-10,656** | **-48.3%** | **30 fragmented law packages → ~11 cohesive homomorphic law modules** |

---

## 11. Top 10 Highest-LOC Proof-Surface / Exposure Collapses in Slice 8 (Non-Overlapping)

1. **[-1,210 LOC] Warm-Pool Pure Decision Kernel vs 9-Way `World`-Token `vcgen` Re-Inversion**
   - **Where:** `HydraElasticityLaws/{Protocol/WarmPool.lean, Protocol/WarmPool/Inspection.lean, WarmPool/History.lean, WarmPool/Contraction.lean, WarmPool/Pressure.lean, WarmPool/Host.lean, WarmPool/Correspondence.lean}`, `HydraElasticityKubernetesLaws/WarmPool/Readiness.lean`, `HydraElasticityFilesLaws/.../Publication.lean`.
   - **Evidence & Mechanism:** `WarmPool.reconcile` is unfolded and inverted via `vcgen` / `EIO.bind_of_ok` nine separate times; `Publication.Published` (L44–57) threads 12 intermediate `World` tokens; `Readiness.provider_ok` (L234–269) copy-pastes a 25-line imperative `p.set` closure verbatim; `Correspondence.lean` (54 LOC, `ext=0`) is a 3-line tuple wrapper; 5 empty `section`/`namespace` stubs remain. Extracting pure decision kernels (`decideTurn`, `Host.decidePure`, `Kubernetes.planPatch`, `Relay.planStage`) + 1 runner adequacy lemma per boundary collapses ~1,210 LOC.

2. **[-1,163 LOC] Unified Two-Stage Notification `SqlStoreRefinement` + 4-Layer `recurring`/`replacement` Collapse & Theorem-Free `NotificationRecovery.lean` Removal**
   - **Where:** `HydraWebGatewayLaws/Jobsets/{Notifications.lean, NotificationRecovery/Core.lean, NotificationRecovery.lean}`, `HydraNotificationsPostgresLaws/Refinement.lean:75-183`, `HydraNotificationsSQLiteLaws/Recovery.lean:46-169`, `HydraNotificationsJsonLaws/Recovery.lean:219-343`.
   - **Evidence & Mechanism:** `NotificationRecovery.lean` (150 LOC) defines 9 types/predicates and **zero theorems** (`-150`); `PostgresLaws` and `SQLiteLaws` copy-paste 25 identical `RawSql` wrapper declarations while `NotificationRecovery/Core.lean:341-444` writes 105 lines of `inductive Client | sqlite | postgres` sum-dispatch (`-368` via one `SqlStoreRefinement` record); `Notifications.lean` + `NotificationRecovery/Core.lean` prove `recurring` 4 times and `replacement`/`retry` 4 times (`-645`).

3. **[-1,145 LOC] Web Jobsets Pure Read/Attribution Projection, `SuccessorEvaluation` Clone Unification, Zero-Content `InvocationAllocationRefinement` Removal & 11 Empty Namespace Deletions**
   - **Where:** `HydraWebGatewayLaws/Jobsets/{SuccessorEvaluation.lean, ScheduledRead.lean, ShardReattachment.lean, InvocationAllocationRefinement.lean, InvocationAllocation.lean, ScopedRegistration.lean, ReadObservation.lean, NativeAttribution.lean, NativeAttribution/Browser.lean, NamedPublication.lean, NamedQueue.lean, Remote.lean, SharedResult.lean}`.
   - **Evidence & Mechanism:** `InvocationAllocationRefinement.lean` (115 LOC) consists of 1 `And.intro` wrapper and 2 verbatim 43-line/20-line identity aliases (`:= independent_reopen ...`, `:= authorized_retry ...`, `-115`); `SuccessorEvaluation.lean` (223 LOC) clones `ScheduledRead.lean` (`session_pull`/`unique`/`Served`/`served`, `-185` by parameterizing over `observerAt`/`sessionAt`); 11 empty `namespace`/`section` blocks (including the completely empty `SharedResult` namespace in `SharedResult.lean:35-43`!) and repetitive `RemoteService.readRun` `World`-chain inversions collapse by `-845` LOC.

4. **[-1,067 LOC] Nix Store 9-Carrier `VerifiedReceipt` Unification, `FromJson` Codec Trust, Error-String Transcript Deletion & 107-LOC Theorem-Free Stub Removal**
   - **Where:** `HydraStoreNixLaws/{RealizationRefinement/Invocation.lean, ArtifactTransfer.lean, DerivationReplica.lean, DurablePublication.lean, NamedReceipt.lean, PublicationEvidence.lean, Retention.lean, DerivationFootprint.lean}`, `HydraStoreLaws/Execution/{JointExecution.lean, RetentionRelease.lean}`.
   - **Evidence & Mechanism:** `Invocation.lean:174-269` spends ~100 LOC tracing error branches (codifying double-wrapped `IO.userError (toString (IO.userError why))` at L218), and `Generated.nested` (L414–471, 58 LOC) manually unfolds `FromJson` instances contrary to `AGENTS.md`; 9 receipt wrappers re-prove `metadata_eq`/`usable` and `NamedReceipt.lean` duplicates `ClaimRoots` vs `Claim` (`-215`); `JointExecution.lean:108-159` (`LastSlot`, 52 LOC) and `RetentionRelease.lean:227-281` (`ManagedRetention.Ledger`, 55 LOC) contain **zero theorems**; `Retention.tableClosureOp` (`NO_BP, ext=0`) is unused.

5. **[-916 LOC] HTTP Gateway Private-`Std.Http` Mirror Removal (`StdHttpBridge`), `TransportRefinement` Deletion & Typed Bidirectional Router**
   - **Where:** `HydraWebGatewayLaws/Http/{StdHttpBridge.lean, Pipeline.lean, TransportRefinement.lean, Endpoint.lean, Historical.lean, AsyncBridge.lean}`.
   - **Evidence & Mechanism:** `StdHttpBridge.lean` (128 LOC) uses `import all Std.Http.Server.Connection` to expose 30 private `Std.Http` internals solely so `Pipeline.installed` (`Pipeline.lean:406-441`) and `TransportRefinement.connection_pipeline_safe_and_buffered` (`TransportRefinement.lean:71-114`, `ext=0`) can copy-paste 30 lines of `Std.Http`'s private loop twice and prove equality by `rfl` (`-366` across `StdHttpBridge`, `TransportRefinement`, and `Pipeline.Response`); moving `AsyncBridge.lean` (`NO_BP, ext=0`, `-87`) to `HydraFoundationProof` and replacing manual per-endpoint `matchRoute`/`Json.getObjVal?` proofs with a typed `RouteIso` table saves `-463` LOC.

6. **[-786 LOC] Relocating Law-Only Executable `PromotionRoute.State` Kernel to Production & Replacing `StateM`/`BaseIO` `List.mapM` Reinventions**
   - **Where:** `HydraCompletionLaws/{PromotionRoute.lean, Execution/BackendSubstitution/Refinement.lean, Execution/ReservedEvidence.lean}`, `HydraNotificationsLaws/{Batch.lean, Notifications.lean, Notifications/Subscribers.lean}`.
   - **Evidence & Mechanism:** `PromotionRoute.lean` (700 LOC, nearly all theorems `ext=0`) implements two complete executable route state machines inside `-laws` (`-380` when `PromotionRoute.State` is the production kernel); `ReservedEvidence.lean:54-71` has an empty `Succession` section (`-25`); `Batch.lean` (74 LOC, `ext=0`), `Refinement.execute` (L20–48), and `Notifications.Runtime.Walk`/`loop` (L114–166) reinvent `StateM` `List.mapM_append` and `HydraFoundationProof`'s `Spec.list_mapM` (`-381` combined with `Receiver.guardPred` and empty `Order`/`Publishers` sections).

7. **[-722 LOC] Completion SQL Adapter Overhaul: Evicting 255-LOC Production `SQLiteManagedRetention` Engine from `-laws`, `Std.Lex` Replacement & Dead `NO_BP` Pruning**
   - **Where:** `HydraCompletionSQLiteLaws/{Runtime/ManagedRetention.lean, Store.lean}`, `HydraCompletionPostgresLaws/{Promotion.lean, Store.lean}`.
   - **Evidence & Mechanism:** `HydraCompletionSQLiteLaws/Runtime/ManagedRetention.lean:18-256` embeds 255 LOC of concrete SQLite runtime DDL/triggers/DML inside a `-laws` package with zero SQL proofs (`-262` incl. empty `vcgen` block); `PostgresLaws/Store.lean:241-329` (89 LOC, 6/6 `NO_BP, ext=0`) manually re-proves lexicographic `Ordering.then` orientation/asymmetry/transitivity already in `Std.Lex`; `PostgresLaws/Promotion.lean:128-196` (69 LOC, 10/10 `NO_BP, ext=0`) proves 6 special-case `fenced_rejects_*` unit lemmas and 7-deep `&&` unpackers; `PostgresLaws/Store.lean:84-188` embeds raw multiline SQL text in `public def` predicates; `SQLiteLaws/Store.lean` (72 LOC) duplicates `PostgresLaws` delegations to `HydraCompletionSqlLaws/Codec.lean`.

8. **[-504 LOC] `PostgresHostGroup.lean` Overhaul: Typed `ActivationToken` (Killing 157-LOC Base-10 `Nat.toDigits` Proof) & Detached Law-Only Mock Deletion**
   - **Where:** `HydraElasticitySchedulerPostgresLaws/WarmPool/PostgresHostGroup.lean` (594 LOC; 18/18 public declarations `ext=0`, 14/18 `NO_BP`).
   - **Evidence & Mechanism:** Lines 276–432 (157 LOC) reinvent `Nat.toDigitsCore 10` injectivity from scratch solely to parse `seq` back out of `"act-" ++ toString claimant ++ "-" ++ toString seq ++ ...` (reduces to 1-line `ActivationToken.mk.inj` with a typed struct); lines 100–254 (155 LOC, all `NO_BP, ext=0`) define a detached `evalPrejoinReplayGuard` mock inside the law file with zero refinement link to production; lines 256–274 embed `#guard` JSON tests; lines 437–593 (`NO_BP, ext=0`) unpack 24-conjunct boolean validation guards.

9. **[-470 LOC] Consolidating 6 `control/delivery` + 2 `control/directory` Micro-Law Packages via Indexed `Session`, Dependent Decoders & Dead Transcript Removal**
   - **Where:** `HydraDelivery{SQLiteLaws/NamedDelivery/Worker.lean, PostgresLaws/NamedDelivery/Journal.lean, PostgresLaws/NamedDelivery/Managed.lean, NixLaws/NamedDelivery/Listener.lean, RpcLaws/NamedDelivery/Grpc.lean, FilesLaws/NamedDelivery/Command.lean, Laws/Protocol/NamedDelivery.lean}`, `HydraDirectory{PostgresLaws/ExecutorDirectory/Refresh.lean, Laws/ExecutorDirectory.lean}`.
   - **Evidence & Mechanism:** `HydraDeliverySQLiteLaws/NamedDelivery/Worker.lean` (82 LOC, `read_winner` is `NO_BP, NO_EXT_PKG, NO_OTHER_FILE | ext=0` and leaks `IO.getRandomBytes 16` in its public signature); `FilesLaws` (27 LOC, 2-line `simp` + empty `vcgen` block), `RpcLaws` (30 LOC, subtype return kills package), `DirectoryPostgresLaws` (29 LOC, raw `"t"` wrapper), `NixLaws` (62 LOC, 2 empty `vcgen` namespaces + 10 dead imports), `PostgresLaws/Journal.lean` (55 LOC, 11-way `Bool` `&&` unpacker + dangling `variable`), `Managed.issueGroup_checked` (`ext=0` 11-existential transcript), and `DirectoryLaws.submit_projected` (`NO_BP, ext=0`).

10. **[-465 LOC] `GrantAuthorization.lean` + `GrantRecovery.lean` Unit-Slot Pool Specialization & Polymorphic `StateOf.Step` Deduplication**
    - **Where:** `HydraAuthorityLaws/Execution/{GrantAuthorization.lean:181-187,314-346,444-861, GrantRecovery.lean:222-275,482-534}`.
    - **Evidence & Mechanism:** `GrantAuthorization.lean` builds a parallel 316-LOC unit-slot `Recovery.Pool` state machine alongside `ReservedGrant.State` and then adds a 100-LOC `ReservedGrantBridge` (`L762-861`, 10/10 public declarations `NO_BP, NO_EXT_PKG, NO_OTHER_FILE | ext=0`) plus empty `Replay` and theorem-free `History` sections (`-343` by defining `Pool` directly as a `ReservedGrant.State` specialization); `GrantRecovery.lean` defines `Step` and `receiptsHom` twice (monomorphic `State` at L222–275 and polymorphic `StateOf` at L482–534, `-122`).

---

## 12. Verified 98 / 98 Manifest Read Checklist (`22,043 / 22,043` LOC)

Every single file in `/home/connorbaker/.gemini/antigravity-cli/brain/926763d3-3f9e-4726-ba76-2f7e4966d1d2/scratch/carbon_deep_audit/manifest_slice8_laws.txt` was read in full from line 1 to EOF (including byte-offset continuations for `NotificationRecovery/Core.lean` and `GrantAuthorization.lean`, and line 801–863 continuation for `GrantAuthorization.lean`).

- **Manifest files read in full (1 to EOF):** `98 / 98` (`100.0%`)
- **Total logical lines verified across all 98 files:** `22,043 / 22,043` LOC (**exact match, 0 LOC discrepancy**; note 3 files — `#9`, `#81`, `#82` — lack a trailing newline at EOF so `wc -l` raw `\n` count is `22,040` while logical line count is `22,043`).

| # | File Path (relative to `/home/connorbaker/Packages/hydra/`) | Lines Read | Status |
|---:|---|---:|---|
| 1 | `packages/control/delivery/implementations/files-laws/HydraDeliveryFilesLaws/NamedDelivery/Command.lean` | 1–27 (27) | Read in full |
| 2 | `packages/control/delivery/implementations/grpc-laws/HydraDeliveryRpcLaws/NamedDelivery/Grpc.lean` | 1–30 (30) | Read in full |
| 3 | `packages/control/delivery/implementations/nix-laws/HydraDeliveryNixLaws/NamedDelivery/Listener.lean` | 1–62 (62) | Read in full |
| 4 | `packages/control/delivery/implementations/postgres-laws/HydraDeliveryPostgresLaws/NamedDelivery/Journal.lean` | 1–55 (55) | Read in full |
| 5 | `packages/control/delivery/implementations/postgres-laws/HydraDeliveryPostgresLaws/NamedDelivery/Managed.lean` | 1–88 (88) | Read in full |
| 6 | `packages/control/delivery/implementations/sqlite-laws/HydraDeliverySQLiteLaws/NamedDelivery/Worker.lean` | 1–82 (82) | Read in full |
| 7 | `packages/control/delivery/laws/HydraDeliveryLaws/Protocol/NamedDelivery.lean` | 1–174 (174) | Read in full |
| 8 | `packages/control/directory/implementations/postgres-laws/HydraDirectoryPostgresLaws/ExecutorDirectory/Refresh.lean` | 1–29 (29) | Read in full |
| 9 | `packages/control/directory/laws/HydraDirectoryLaws/ExecutorDirectory.lean` | 1–110 (110, no EOF `\n`) | Read in full |
| 10 | `packages/control/elasticity/implementations/files-laws/HydraElasticityFilesLaws/Elasticity/Planning/Baseline/Relay/Publication.lean` | 1–94 (94) | Read in full |
| 11 | `packages/control/elasticity/implementations/kubernetes-laws/HydraElasticityKubernetesLaws/Directory/ExecutorDirectory.lean` | 1–142 (142) | Read in full |
| 12 | `packages/control/elasticity/implementations/kubernetes-laws/HydraElasticityKubernetesLaws/WarmPool/Readiness.lean` | 1–344 (344) | Read in full |
| 13 | `packages/control/elasticity/implementations/postgres-laws/HydraElasticityPostgresLaws/Elasticity/WarmPool/Postgres/Supervisor.lean` | 1–151 (151) | Read in full |
| 14 | `packages/control/elasticity/implementations/postgres-laws/HydraElasticityPostgresLaws/Managed/Registration.lean` | 1–98 (98) | Read in full |
| 15 | `packages/control/elasticity/implementations/postgres-laws/HydraElasticityPostgresLaws/Managed/RosterExpansion.lean` | 1–84 (84) | Read in full |
| 16 | `packages/control/elasticity/implementations/scheduler-postgres-laws/HydraElasticitySchedulerPostgresLaws/WarmPool/PostgresHostGroup.lean` | 1–594 (594) | Read in full |
| 17 | `packages/control/elasticity/implementations/systemd-laws/HydraElasticitySystemdLaws/WarmPool.lean` | 1–53 (53) | Read in full |
| 18 | `packages/control/elasticity/laws/HydraElasticityLaws/HostCapacity.lean` | 1–144 (144) | Read in full |
| 19 | `packages/control/elasticity/laws/HydraElasticityLaws/Protocol/WarmPool/Fleet.lean` | 1–92 (92) | Read in full |
| 20 | `packages/control/elasticity/laws/HydraElasticityLaws/Protocol/WarmPool/Inspection.lean` | 1–135 (135) | Read in full |
| 21 | `packages/control/elasticity/laws/HydraElasticityLaws/Protocol/WarmPool.lean` | 1–265 (265) | Read in full |
| 22 | `packages/control/elasticity/laws/HydraElasticityLaws/WarmPool/Contraction.lean` | 1–270 (270) | Read in full |
| 23 | `packages/control/elasticity/laws/HydraElasticityLaws/WarmPool/Correspondence.lean` | 1–54 (54) | Read in full |
| 24 | `packages/control/elasticity/laws/HydraElasticityLaws/WarmPool/History.lean` | 1–301 (301) | Read in full |
| 25 | `packages/control/elasticity/laws/HydraElasticityLaws/WarmPool/Host.lean` | 1–187 (187) | Read in full |
| 26 | `packages/control/elasticity/laws/HydraElasticityLaws/WarmPool/Pressure.lean` | 1–141 (141) | Read in full |
| 27 | `packages/gateways/jobset/implementations/direct-laws/HydraDirectLaws/Controller.lean` | 1–67 (67) | Read in full |
| 28 | `packages/gateways/jobset/laws/HydraJobsetLaws/Protocol/JobsetGateway/Handler.lean` | 1–116 (116) | Read in full |
| 29 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Http/AsyncBridge.lean` | 1–87 (87) | Read in full |
| 30 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Http/Endpoint.lean` | 1–342 (342) | Read in full |
| 31 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Http/Historical.lean` | 1–210 (210) | Read in full |
| 32 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Http/Pipeline.lean` | 1–498 (498) | Read in full |
| 33 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Http/StdHttpBridge.lean` | 1–128 (128) | Read in full |
| 34 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Http/TransportRefinement.lean` | 1–131 (131) | Read in full |
| 35 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/IOBridge.lean` | 1–43 (43) | Read in full |
| 36 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/InvocationAllocation.lean` | 1–161 (161) | Read in full |
| 37 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/InvocationAllocationRefinement.lean` | 1–115 (115) | Read in full |
| 38 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/NamedPublication.lean` | 1–106 (106) | Read in full |
| 39 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/NamedQueue.lean` | 1–128 (128) | Read in full |
| 40 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/NativeAttribution/Browser.lean` | 1–159 (159) | Read in full |
| 41 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/NativeAttribution.lean` | 1–439 (439) | Read in full |
| 42 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/NotificationRecovery/Core.lean` | 1–656 (656, 2 byte slices) | Read in full |
| 43 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/NotificationRecovery.lean` | 1–150 (150) | Read in full |
| 44 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/Notifications.lean` | 1–589 (589) | Read in full |
| 45 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/ReadObservation.lean` | 1–338 (338) | Read in full |
| 46 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/Remote.lean` | 1–90 (90) | Read in full |
| 47 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/SQLiteLoopback.lean` | 1–152 (152) | Read in full |
| 48 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/ScheduledRead.lean` | 1–294 (294) | Read in full |
| 49 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/ScopedRegistration.lean` | 1–289 (289) | Read in full |
| 50 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/ShardReattachment.lean` | 1–193 (193) | Read in full |
| 51 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/SharedResult.lean` | 1–219 (219) | Read in full |
| 52 | `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/SuccessorEvaluation.lean` | 1–223 (223) | Read in full |
| 53 | `packages/gateways/web/implementations/local-laws/HydraWebLocalLaws/Jobsets.lean` | 1–190 (190) | Read in full |
| 54 | `packages/storage/authority/laws/HydraAuthorityLaws/Execution/BackendSubstitution.lean` | 1–337 (337) | Read in full |
| 55 | `packages/storage/authority/laws/HydraAuthorityLaws/Execution/ConcurrentGrants.lean` | 1–361 (361) | Read in full |
| 56 | `packages/storage/authority/laws/HydraAuthorityLaws/Execution/ExecutionAuthority.lean` | 1–554 (554) | Read in full |
| 57 | `packages/storage/authority/laws/HydraAuthorityLaws/Execution/GrantAuthorization.lean` | 1–863 (863, 3 reads) | Read in full |
| 58 | `packages/storage/authority/laws/HydraAuthorityLaws/Execution/GrantRecovery.lean` | 1–562 (562) | Read in full |
| 59 | `packages/storage/authority/laws/HydraAuthorityLaws/Execution/Release.lean` | 1–218 (218) | Read in full |
| 60 | `packages/storage/authority/laws/HydraAuthorityLaws/Execution/RequestResolution.lean` | 1–392 (392) | Read in full |
| 61 | `packages/storage/authority/laws/HydraAuthorityLaws/Execution/SchedulerProgress.lean` | 1–260 (260) | Read in full |
| 62 | `packages/storage/authority/laws/HydraAuthorityLaws/Execution/Service.lean` | 1–151 (151) | Read in full |
| 63 | `packages/storage/authority/laws/HydraAuthorityLaws/Execution/StandingObligation.lean` | 1–214 (214) | Read in full |
| 64 | `packages/storage/authority/laws/HydraAuthorityLaws/ExecutionAdmission.lean` | 1–206 (206) | Read in full |
| 65 | `packages/storage/completion/implementations/postgres-laws/HydraCompletionPostgresLaws/Promotion.lean` | 1–197 (197) | Read in full |
| 66 | `packages/storage/completion/implementations/postgres-laws/HydraCompletionPostgresLaws/Store.lean` | 1–366 (366) | Read in full |
| 67 | `packages/storage/completion/implementations/sql-laws/HydraCompletionSqlLaws/Codec.lean` | 1–84 (84) | Read in full |
| 68 | `packages/storage/completion/implementations/sqlite-laws/HydraCompletionSQLiteLaws/Runtime/ManagedRetention.lean` | 1–292 (292) | Read in full |
| 69 | `packages/storage/completion/implementations/sqlite-laws/HydraCompletionSQLiteLaws/Store.lean` | 1–72 (72) | Read in full |
| 70 | `packages/storage/completion/laws/HydraCompletionLaws/Capacity.lean` | 1–61 (61) | Read in full |
| 71 | `packages/storage/completion/laws/HydraCompletionLaws/Execution/BackendSubstitution/Refinement.lean` | 1–156 (156) | Read in full |
| 72 | `packages/storage/completion/laws/HydraCompletionLaws/Execution/CompletionContext.lean` | 1–444 (444) | Read in full |
| 73 | `packages/storage/completion/laws/HydraCompletionLaws/Execution/Persistence.lean` | 1–485 (485) | Read in full |
| 74 | `packages/storage/completion/laws/HydraCompletionLaws/Execution/ReservedEvidence.lean` | 1–73 (73) | Read in full |
| 75 | `packages/storage/completion/laws/HydraCompletionLaws/PromotionRoute.lean` | 1–700 (700) | Read in full |
| 76 | `packages/storage/completion/laws/HydraCompletionLaws/RecoverableRows.lean` | 1–357 (357) | Read in full |
| 77 | `packages/storage/notifications/implementations/json-laws/HydraNotificationsJsonLaws/Recovery.lean` | 1–345 (345) | Read in full |
| 78 | `packages/storage/notifications/implementations/postgres-laws/HydraNotificationsPostgresLaws/Refinement.lean` | 1–203 (203) | Read in full |
| 79 | `packages/storage/notifications/implementations/sqlite-laws/HydraNotificationsSQLiteLaws/Recovery.lean` | 1–195 (195) | Read in full |
| 80 | `packages/storage/notifications/laws/HydraNotificationsLaws/Batch.lean` | 1–74 (74) | Read in full |
| 81 | `packages/storage/notifications/laws/HydraNotificationsLaws/Notifications/Subscribers.lean` | 1–447 (447, no EOF `\n`) | Read in full |
| 82 | `packages/storage/notifications/laws/HydraNotificationsLaws/Notifications.lean` | 1–356 (356, no EOF `\n`) | Read in full |
| 83 | `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/ArtifactTransfer.lean` | 1–396 (396) | Read in full |
| 84 | `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/DerivationFootprint.lean` | 1–172 (172) | Read in full |
| 85 | `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/DerivationReplica.lean` | 1–171 (171) | Read in full |
| 86 | `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/DurablePublication.lean` | 1–66 (66) | Read in full |
| 87 | `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/NamedReceipt.lean` | 1–218 (218) | Read in full |
| 88 | `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/PublicationEvidence.lean` | 1–158 (158) | Read in full |
| 89 | `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/RealizationRefinement/Invocation.lean` | 1–517 (517) | Read in full |
| 90 | `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/RealizationRefinement.lean` | 1–293 (293) | Read in full |
| 91 | `packages/storage/store/implementations/nix-laws/HydraStoreNixLaws/Retention.lean` | 1–44 (44) | Read in full |
| 92 | `packages/storage/store/laws/HydraStoreLaws/Capabilities.lean` | 1–189 (189) | Read in full |
| 93 | `packages/storage/store/laws/HydraStoreLaws/Execution/JointExecution.lean` | 1–161 (161) | Read in full |
| 94 | `packages/storage/store/laws/HydraStoreLaws/Execution/RetentionRelease.lean` | 1–281 (281) | Read in full |
| 95 | `packages/storage/store/laws/HydraStoreLaws/Realization.lean` | 1–239 (239) | Read in full |
| 96 | `packages/substrates/nix/implementations/cli-laws/HydraNixLaws/Direct.lean` | 1–72 (72) | Read in full |
| 97 | `packages/substrates/nix/implementations/cli-laws/HydraNixLaws/Iets.lean` | 1–23 (23) | Read in full |
| 98 | `packages/substrates/nix/implementations/cli-laws/HydraNixLaws/Realization.lean` | 1–99 (99) | Read in full |
| **SUM** | **All 98 Manifest Files** | **22,043 LOC** | **98 / 98 Complete** |
