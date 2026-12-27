# Stage 1 Deep Denotational & Derivation Audit — Slice 6: Control Laws (Admission, Queue, Registry)

- **Scope:** 80 files across 10 law packages (`23,837` target LOC):
  1. `packages/control/admission/laws` (`HydraAdmissionLaws`, 2 files)
  2. `packages/control/queue/implementations/grpc-laws` (`HydraQueueRpcLaws`, 5 files)
  3. `packages/control/queue/implementations/nix-laws` (`HydraQueueNixLaws`, 8 files)
  4. `packages/control/queue/implementations/postgres-laws` (`HydraQueuePostgresLaws`, 9 files)
  5. `packages/control/queue/implementations/sqlite-laws` (`HydraQueueSQLiteLaws`, 11 manifest files)
  6. `packages/control/queue/laws` (`HydraQueueLaws`, 20 files)
  7. `packages/control/registry/implementations/grpc-laws` (`HydraRegistryRpcLaws`, 6 files)
  8. `packages/control/registry/implementations/shard-sqlite-laws` (`HydraRegistryShardSQLiteLaws`, 5 files)
  9. `packages/control/registry/implementations/storage-laws` (`HydraRegistryStorageLaws`, 1 file)
  10. `packages/control/registry/laws` (`HydraRegistryLaws`, 13 manifest files)
- **Method:** Full line-1-to-EOF read of all 80 manifest files, cross-referenced against `laws_exposure_index.txt` and evaluated against Conal Elliott's denotational design rules (`reasoning-and-design-guidance.md`) and pinned Lean 4.37.1 ecosystem libraries (`Mathlib`, `Batteries`, `Cslib`, `Std`, `Qq`, `Aesop`, `Plausible`, `deriving`).

---
## Package 1: `packages/control/admission/laws` (`HydraAdmissionLaws`)

**Files read in full (2 / 2 — 1,018 LOC):**
- `HydraAdmissionLaws/LiveAdmission.lean` (297 LOC)
- `HydraAdmissionLaws/Registry/DecisionRecovery.lean` (721 LOC)

### 1. Incorrectly Exposed / Dead Public Proof Surface
- **`LiveAdmission.lean`:**
  - `PreparedGrant.recoverReceipt_recorded` (`L44–57`, `NO_EXT_PKG,NO_OTHER_FILE | ext=0`): Operational `RealWorld`-state equation matching `journal.settle` outcomes; zero external or Blueprint callers.
  - `AdmissionLoop.recoverPending_covers` (`L63–101`, `NO_EXT_PKG,NO_OTHER_FILE | ext=0`): 39-line `BaseIO.bind_eq` / `IO.checkCanceled` loop unwinding with zero callers outside this file.
  - `AdmissionLoop.after_authorization_error` (`L121–158`, `NO_EXT_PKG,NO_OTHER_FILE | ext=0`): Takes **13 explicit `World` tokens** (`{s a b c d e f g h i j k u : World}`) and 14 concrete step hypotheses to execute a 2-element scenario test on `reconcilePass`. Zero external callers; this is a concrete trace unit test encoded as a `public theorem` over `IO.RealWorld`.
  - `LiveAdmission.Routes.guard_run` (`L164–179`): Internal stepping helper for `Routes.guard_some_iff` (`L180`, `NO_BP | ext=7`); need not be `public`.
  - Dead scaffolding (`L269–277`, `L294`): Empty `section set_option experimental.vcgen true end` and unused `variable (policy : Policy Credential Receipt) (scope : Scope)` / `variable {Evidence : Type}` around `SharedSubscribers.Handoff`.
- **`Registry/DecisionRecovery.lean`:**
  - `Guarded.FromRunner` (`L330–347`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`): 7-existential, 7-conjunct operational wrapper tying `World` entry/exit tokens (`Occurrence.entry`, `Occurrence.exit`) to prefix recovery and classifier callbacks; zero external or Blueprint callers.
  - `Guarded.Report` (`L300–305`), `Guarded.Occurrence` (`L311–323`), `Guarded.Attributed` (`L423–427`): Public carrier wrappers carrying raw `World` tokens (`entry : World`, `exit : World`) solely to state `FromRunner` and `Guarded.terminal`.
  - `Guarded.interruptAfterCommit` (`L520–527`, `NO_BP | ext=1`): **Executable fault-injection mock (`Execution Op Worker Work`) exported from a public law module** (`if let .committed := reply then if let .recorded .rejected ← peer.grant ... then throw cause`). Test/fault-injection adapters belong in test fixtures or local proof witnesses, not public law APIs.
  - `EvidencedHistory.Call` / `Reply` / `Rows` / `execute` / `answer` (`L588–639`, `Rows` `NO_BP`): **Abstraction inversion** — `HydraAdmissionLaws` imports `HydraCompletionLaws.Execution.Persistence` and branches explicitly on `match engine with | .sqlite => rows.authority.sqliteResolve | .postgres => rows.authority.postgresResolve` (`L625`) inside an abstract admission-control law package!
  - Dead trailing code (`L710–720`): Unused `local notation "Dispatch64"` and 7 unused `variable` declarations at EOF.

### 2. Conal Rule 9 Violations ("Prove meaning, not properties")
- **Operational `World`-token loop unrolling instead of pure pass denotation (`LiveAdmission.lean:63–158`):** `recoverPending` and `reconcilePass` interleave pure state transitions (accumulating uncertain `(request, generation)` pairs in a `Std.HashSet` and appending `Observation`s) with `IO.checkCanceled` and `.toBaseIO`. Factoring the pure step function (`stepPass : Set (UInt64 × UInt64) → Call → AuthResult → Set (UInt64 × UInt64) × List Observation`) and proving a single `forIn` lifting homomorphism collapses 96 lines of `BaseIO.bind_eq` + `HashSet.containsThenInsert` tactics to ~15 lines of pure set/list algebra.
- **Unfactored cross-key / cross-map invariants (`DecisionRecovery.lean:38–175, 379–415`):** `GrantRecovery.State` stores three separate flat functions (`authority : Key → Entry`, `latest : Key → Option Op`, `records : Key × Op → Option Record`) instead of a pointwise dependent per-key carrier `Key → KeyAuthority Op Worker Work` where `.terminal (op : Op) (req : Request Worker Work) (n : Nat) (d : Outcome)` carries its winning grant witness by construction. Because the representation separates `authority k`, `latest k`, and `records (k, op)`:
  - `evolve` (`L46–75`), `origin_step` (`L83–118`), `attributed` (`L164–174`), `same_latest` (`L379–399`), `same_dispatch` (`L401–415`), and `won_at` (`L510–516`) spend **178 LOC** repeatedly case-splitting `by_cases eq : k = key` and re-establishing coherence across the three maps. With a per-key inductive/dependent sum, `Winner` is a constructor projection, `attributed` / `same_latest` / `same_dispatch` vanish by constructor injectivity, and per-key monotonicity is ~20 LOC.
- **Conjunctive 12-to-15-part existential grab-bag theorems (`DecisionRecovery.lean:241–270, 358–375, 435–474, 533–577`):** `recovery`, `Guarded.proposed`, `Guarded.terminal`, and `Guarded.evidenced` re-prove `ExceptT`/`OptionT` runner plumbing (`step_bind`, `lift_pure`, `runner`, `L203–295`) and repackage 10+ conjuncts at raw `World` boundaries instead of stating one monadic homomorphism for `Recoverable.runDecision`.

### 3. Monomorphized / Parallel Proof Clones
- **Status-only (`Outcome`) vs Evidenced (`Evidenced.Decision Reference`) duplication (`DecisionRecovery.lean:435–577`):** `Outcome` is isomorphic to `Evidenced.Decision Unit`, and status-only resolution is the `Decision.map (fun _ => ())` quotient of evidenced resolution. Proving `Guarded.evidenced` once over arbitrary `Reference` (with `Unit` specialization) eliminates `Guarded.terminal`, `FromRunner`, and `Attributed` (~165 LOC saved).
- **SQLite vs Postgres branching inside `EvidencedHistory` (`DecisionRecovery.lean:586–706`):** `EvidencedHistory.execute` duplicates `Sql.Engine` branching (`sqliteResolve` vs `postgresResolve`) above the storage-adapter boundary, while `ordered` (`L657–667`) and `position` (`L678–689`) re-prove generic `InvocationHistory.Agrees` list-fold decomposition already present in `HydraAuthorityLaws.Execution.ConcurrentGrants`.

### 4. Mathlib / CSLib / Batteries / Std / Aesop Replacements
- `EvidencedHistory.still_held` (`L671–676`): Reinvented `List.foldl` over `Finset.erase`; directly `s \ (order.filterMap ...).toFinset` (`Finset.mem_sdiff`).
- `step_bind` & `lift_pure` (`L203–220`): Standard `ExceptT` / `OptionT` monadic `simp` normal forms (`Batteries` / `Std.Do`).
- `ReservationGrantTrace` (`LiveAdmission.lean:200–243`) already uses `Cslib` (`LTS.MTr`) cleanly (43 LOC) — a good model for the rest of the package.

### 5. Package 1 Quantified LOC Table

| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `LiveAdmission.lean` | 297 | 125 | -172 | Pure admission-pass transducer + drop dead `World`-scenario theorem `after_authorization_error` & dead `vcgen` stubs |
| `Registry/DecisionRecovery.lean` | 721 | 235 | -486 | Per-key indexed authority carrier; unify status-only (`Reference = Unit`) with `Evidenced`; move SQL engine branching out of admission laws; drop `FromRunner`/`interruptAfterCommit` |
| **Package 1 Total** | **1,018** | **360** | **-658 (-64.6%)** | |

---

## Package 2: `packages/control/queue/implementations/grpc-laws` (`HydraQueueRpcLaws`)

**Files read in full (5 / 5 — 1,206 LOC):**
- `HydraQueueRpcLaws/BuildIngress/Default.lean` (311 LOC)
- `HydraQueueRpcLaws/BuildIngress/Grpc.lean` (420 LOC)
- `HydraQueueRpcLaws/BuildIngress/Served.lean` (196 LOC)
- `HydraQueueRpcLaws/BuildIngress.lean` (202 LOC)
- `HydraQueueRpcLaws/WorkerDispatch/Retirement.lean` (77 LOC)

### 1. Incorrectly Exposed / Dead Public Proof Surface
- **Zero Blueprint references across `Default.lean`, `Grpc.lean`, and `Served.lean`:** Every flagged symbol in these three files carries `NO_BP` in `laws_exposure_index.txt`.
- **Internal HTTP/2 & wire plumbing leaked as `public`:**
  - `Served.lean`: `successResponse` (`L46`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`, completely dead); `streamReply` (`L69`, `NO_BP,NO_EXT_PKG | ext=0`), `parseHeaderStep` (`L76`, `NO_BP,NO_EXT_PKG | ext=0`), `dispatch_clientStream` (`L84`, `NO_BP,NO_EXT_PKG | ext=0`) — internal gRPC server frame helpers exposed publicly in a queue adapter package.
  - `Grpc.lean`: `handle_status` (`L129`, `NO_BP,NO_EXT_PKG | ext=0`), `handle_answered` (`L143`, `NO_BP,NO_EXT_PKG | ext=0`), `submit_route` (`L148`, `NO_BP,NO_EXT_PKG | ext=0`), `observe_route` (`L154`, `NO_BP,NO_EXT_PKG | ext=0`) — internal lemmas with zero external package callers.
  - `BuildIngress.lean`: **Misplaced pure session module** — imports zero gRPC/transport modules (`L1–10`), yet lives in `grpc-laws`! Exports `submit_retry` (`L105`), `observe_retry` (`L111`), `retry_recovers_iff` (`L137`), `missing_path` (`L166`), all `NO_EXT_PKG,NO_OTHER_FILE | ext=0`.
  - `WorkerDispatch/Retirement.lean`: `retire_paired` (`L53`, `NO_EXT_PKG,NO_OTHER_FILE | ext=0`), plus empty dead `section Managed ... end Managed` at `L69–76`.

### 2. Conal Rule 9 Violations ("Prove meaning, not properties")
- **265 LOC of hand-rolled byte-list Protobuf roundtrip proofs (`BuildIngress/Grpc.lean:40–78, 190–395`):** Because `HydraQueueRpc.BuildIngress.Wire` uses bespoke `List UInt8` parsers (`takeBlob`, `takeScalar`, `takeText`, `key?`, `build?`, `grant?`, `registration?`, `parseReceipt`) instead of `HydraTransport.Proto.ProtoSchema` + `MessageIso`, `Grpc.lean` manually proves varint tag arithmetic, `2^64` byte-length `omega` chains (`b1..b7`), and list-append drop lemmas for every message field. Expressing `Submission`, `Receipt`, `Query`, and `Observation` as `ProtoSchema` records with `MessageIso` (already proved once in `HydraTransportLaws/Proto/ProtoSchema/MessageIso.lean`) derives `decodeReceipt_iff` and `Observe.roundtrip` automatically in ~25 LOC.
- **Tactical string-splitting & HTTP/2 header-loop unrolling (`Default.lean:70–97, 224–249`, `Served.lean:50–152`):**
  - `Default.lean:70–77` uses `iterate 13 rw [String.splitOnAux, ...]` to prove `"identity,gzip".splitOn "," = ["identity", "gzip"]`, and `Served.lean:50–55` uses `iterate 8 rw [String.splitOnAux, ...]` to prove `"identity".splitOn "," = ["identity"]`!
  - `Default.lean:224–249` (`accepted_gzip`) manually unfolds `Grpc.Message.decodeOneIO`, `Bytes.Slice`, and 5-byte big-endian frame headers that belong in `HydraTransportLaws.Grpc.Gzip` / `Unary`.
- **Manual 4-step CSLib LTS trace inversion (`BuildIngress.lean:68–93`):** `retried_iff` spends 26 lines doing 4 nested `cases t with | stepL ...` on `[.call q, .cut q, .call q, .response q r]`, which is a generic 4-line property of `AuthorityCall.caller` that belongs in `HydraSessions.AuthorityCall`.

### 3. Monomorphized / Parallel Proof Clones
- **Identity (`Served.lean`, 196 LOC) vs Gzip (`Default.lean`, 311 LOC) unary server dispatch:** Both files prove the exact same `Grpc.Server.handlerFor` → `findHandler` → `oneRequest (handle ...)` → `streamReply` theorem, differing only in `respAlg = .identity` vs `respAlg = .gzip`! A single algorithm-polymorphic `UnaryEndpoint.served_iff` theorem in `HydraTransportLaws.Grpc.Unary` eliminates `Served.lean` completely and reduces `Default.lean` to a thin instantiation (~60 LOC).
- **Overlap with `HydraSystemLaws/Queue/BuildIngress/Acknowledgment.lean`:** `Default.lean` exists purely to feed `Acknowledgment.lean`, duplicating callback-correlation definitions (`Received.FromCallback` vs `Received.Tagged`).

### 4. Mathlib / CSLib / Batteries / Std / Aesop Replacements
- Replace `iterate 13 rw [String.splitOnAux ...]` with `decide` / kernel reduction or transport-level `negotiate` lemmas.
- Reuse `HydraTransportLaws.Proto.ProtoSchema.MessageIso` (or a `deriving MessageIso` macro) instead of custom `blob`/`scalar` byte-list algebra.

### 5. Package 2 Quantified LOC Table

| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `BuildIngress/Default.lean` | 311 | 65 | -246 | Factor algorithm-polymorphic unary HTTP/2 server/client framing to `HydraTransportLaws.Grpc.Unary` |
| `BuildIngress/Grpc.lean` | 420 | 95 | -325 | Use `ProtoSchema` / `MessageIso` for `Receipt` & `Observation` wire codecs instead of manual `takeBlob`/`takeScalar` proofs |
| `BuildIngress/Served.lean` | 196 | 0 | -196 | Subsumed completely by algorithm-polymorphic `Unary` server dispatch (`respAlg = .identity`) |
| `BuildIngress.lean` | 202 | 75 | -127 | Move pure session laws to `HydraQueueLaws/BuildIngress.lean`; factor `AuthorityCall.retried_iff` to `HydraSessions` |
| `WorkerDispatch/Retirement.lean` | 77 | 40 | -37 | Remove empty `Managed` section (`L69–76`); use generic `Function.Injective` map inversion lemma |
| **Package 2 Total** | **1,206** | **275** | **-931 (-77.2%)** | |

---

## Package 3: `packages/control/queue/implementations/nix-laws` (`HydraQueueNixLaws`)

**Files read in full (8 / 8 — 1,166 LOC):**
- `HydraQueueNixLaws/DurableQueue/RealizationEligibility.lean` (98 LOC)
- `HydraQueueNixLaws/NamedRealizationConsumer/Replay.lean` (109 LOC)
- `HydraQueueNixLaws/Planning/WorkerLocality/Grouped.lean` (309 LOC)
- `HydraQueueNixLaws/Planning/WorkerLocality/Roster/Selection.lean` (180 LOC)
- `HydraQueueNixLaws/Planning/WorkerLocality/Roster.lean` (167 LOC)
- `HydraQueueNixLaws/Planning/WorkerLocality.lean` (251 LOC)
- `HydraQueueNixLaws/ReportMaterialization/Derivation/Query.lean` (26 LOC)
- `HydraQueueNixLaws/ReportMaterialization/Derivation.lean` (26 LOC)

### 1. Incorrectly Exposed / Dead Public Proof Surface
- **120 LOC of abandoned proof scaffolding & dead private theorems in `Planning/WorkerLocality/Roster/Selection.lean:60–179`:**
  - `Agrees` (`L60`), `paths` (`L66`), `size` (`L71`), `paths_eq` (`L86`), `size_eq` (`L94`), and `cost` (`L103–132`) are all `private` declarations whose culmination (`private theorem cost`) has **zero callers anywhere in the file**!
  - Lines `134–179` consist of 8 orphaned prose comments (`-- The product orders can differ...`, `-- Keep the loop connected...`, `-- Track the set and sum together...`), unused `private abbrev Batch`, unused `private def alternatives`, an empty `section Price ... end Price` containing only `variable`s and comments, and `public def selectPlan` (`L160`, `NO_BP,NO_EXT_PKG | ext=0`).
- **Executable code with zero theorems inside law modules:**
  - `ReportMaterialization/Derivation.lean` (26 LOC) and `ReportMaterialization/Derivation/Query.lean` (26 LOC) contain **zero theorems** — only two 6-line executable wrappers (`Citation.observeDerivation`, `NO_BP | ext=9`; `Citation.queryDerivation`, `NO_BP | ext=1`).
- **Orphaned empty stub sections:**
  - `DurableQueue/RealizationEligibility.lean:93–96`: Empty `section set_option experimental.vcgen true end`; `Policy.allows_iff` (`L59`, `NO_EXT_PKG,NO_OTHER_FILE | ext=0`).
  - `NamedRealizationConsumer/Replay.lean:45–51`: Unused `local notation "Accepted"` / `"Issued"` and 5 unused `variable`s at the end of `namespace Replay`; `matchesOutput` (`L36`, `NO_BP | ext=3`) is a 1-line alias for `agrees`.
  - `WorkerLocality.lean`: `Improvement` (`L98`, `NO_BP,NO_EXT_PKG | ext=0`), `refine_changed` (`L204`, `NO_EXT_PKG | ext=0`), `candidates_trace` (`L231`, `NO_EXT_PKG | ext=0`).
  - `Grouped.lean`: `refine_changed` (`L221`, `NO_EXT_PKG | ext=0`), `destination_target` (`L268`, `NO_BP,NO_EXT_PKG | ext=0`), `moved_cost` (`L279`, `NO_EXT_PKG,NO_OTHER_FILE | ext=0`).
  - `Roster.lean`: `candidates_trace` (`L144`, `NO_EXT_PKG | ext=0`).

### 2. Conal Rule 9 Violations ("Prove meaning, not properties")
- **101-line imperative `List.forIn` + `EIO.bind_ok` loop proof (`Grouped.lean:89–189`, `costs_groups`):** `costs` iterates imperatively over `((old ++ new).toList.map (·.route.claimant)).distinct`, filtering arrays repeatedly and mutating an early-exit tuple `(exit, acc, time)`. Expressing `costs` denotationally as grouping roots into `Std.TreeMap UInt64 (Array Target)` and running `OptionT IO` `List.mapM` over changed stores turns `costs_groups` into a 15-line `List.mapM` membership lemma.
- **`vcgen` unpacking of monotonic clock + lineage brackets (`WorkerLocality.lean:165–222`, `Grouped.lean:197–256`, `Roster.lean:34–141`):** Over 300 LOC of `vcgen` proofs repeatedly unpack `clock s = .ok start a`, `authority.verify a = .ok () b`, ..., `authority.verify x = .ok () y`, `clock y = .ok final t`, and `start ≤ before ≤ after < deadline` instead of proving ONE polymorphic `TimedLineageBracket` combinator law.

### 3. Monomorphized / Parallel Proof Clones
- **Three parallel `WorkerLocality` law stacks (`WorkerLocality.lean` 251 LOC vs `Grouped.lean` 309 LOC vs `Roster.lean` 167 LOC + `Selection.lean` 180 LOC = 907 LOC):**
  - Additive per-offer locality (`WorkerLocality.lean`), grouped per-store locality (`Grouped.lean`), and roster-window locality (`Roster.lean`) all clone the `Compared` / `refine_changed` / `candidates_trace` proof pattern.
  - Additive locality is mathematically a specialization of `Inventory.cost` (disjoint singleton path sets per offer), and both `Grouped` and `Roster` are instances of a single `PlanPricer (Snapshot.Plan → OptionT TimedLineageM Nat)` homomorphism! Unifying them around one `TimedLineageM` refinement combinator + `Inventory.cost` comparison eliminates two of the three parallel stacks.

### 4. Mathlib / CSLib / Batteries / Std / Aesop Replacements
- `Grouped.map_result` (`L24–29`): `List.Forall₂` / `List.mapM_eq_some_iff_forall₂` boilerplate — direct consequence of `Option.mapM` functoriality (`Mathlib.Data.List.Monad`).
- Replace `List.distinct` + manual `Array.filter (·.route.claimant == store)` scans in `Grouped.lean` with `Std.TreeMap` / `Finset.fibers` (`Mathlib.Data.Finset.Image`).

### 5. Package 3 Quantified LOC Table

| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `DurableQueue/RealizationEligibility.lean` | 98 | 55 | -43 | Remove empty `vcgen` section; express `Policy.allows` in `OptionT IO` |
| `NamedRealizationConsumer/Replay.lean` | 109 | 65 | -44 | Remove dead `Replay` notation/variables stub (`L45–51`) and trivial `matchesOutput` alias |
| `Planning/WorkerLocality.lean` | 251 | 95 | -156 | Factor generic `TimedLineageBracket` + `PlanPricer` refinement theorem |
| `Planning/WorkerLocality/Grouped.lean` | 309 | 90 | -219 | Reuse `TimedLineageBracket`; replace 101-line `forIn` proof `costs_groups` with `TreeMap` + `OptionT` `mapM` |
| `Planning/WorkerLocality/Roster/Selection.lean` | 180 | 45 | -135 | Delete 120 LOC of unreferenced `private theorem cost` + abandoned `section Price` comment stubs (`L60–179`) |
| `Planning/WorkerLocality/Roster.lean` | 167 | 60 | -107 | Instantiate generic `TimedLineageBracket` (with `tryFinally` resource release) |
| `ReportMaterialization/Derivation.lean` + `Query.lean` | 52 | 20 | -32 | Merge two 26-line theorem-free wrapper files (or move executable helpers to `HydraQueueNix`) |
| **Package 3 Total** | **1,166** | **430** | **-736 (-63.1%)** | |

---
## Package 4: `packages/control/queue/implementations/postgres-laws` (`HydraQueuePostgresLaws`)

**Files read in full (9 / 9 — 3,486 LOC):**
- `HydraQueuePostgresLaws/Cursor.lean` (54 LOC)
- `HydraQueuePostgresLaws/Enrollment.lean` (182 LOC)
- `HydraQueuePostgresLaws/JointRealizationConsumer.lean` (302 LOC)
- `HydraQueuePostgresLaws/NamedEvaluationConsumer.lean` (351 LOC)
- `HydraQueuePostgresLaws/NamedEvaluationMaterialization/GroupExpansion.lean` (73 LOC)
- `HydraQueuePostgresLaws/NamedEvaluationMaterialization/Successor.lean` (658 LOC)
- `HydraQueuePostgresLaws/NamedEvaluationMaterialization.lean` (671 LOC)
- `HydraQueuePostgresLaws/NamedRealizationConsumer.lean` (688 LOC)
- `HydraQueuePostgresLaws/RegistrationAdmission.lean` (507 LOC)

### 1. Incorrectly Exposed / Dead Public Proof Surface
- **Misplaced pure transport-independent module (`JointRealizationConsumer.lean:1–236`, 236 of 302 LOC):**
  - `namespace Hydra.Controller.JointRealizationConsumer.Projection` (`L33–236`) references **zero Postgres, SQL, or database declarations**! It proves pure `AuthorityCall` / `JointObservation` session projections on `JointRealizationConsumer.Client` and `Grpc.Joint.Installed`, yet lives in `HydraQueuePostgresLaws`. The remaining 64 lines (`HeldRound.Postgres.Cursor`, `L238–302`) include three 1-line aliases (`observed`, `advanced`, `interrupted`, `L251–273`) forwarding to `PostgresCursor`.
- **Completely unreferenced public modules & dead scaffolding:**
  - `NamedEvaluationMaterialization/GroupExpansion.lean` (`73 LOC`): All three public theorems (`reindexChargeVector_size` `L11`, `reindexChargeVector_new_is_none` `L40`, `reindexChargeVector_preserves_old` `L54`) are `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`, and contain zero Postgres logic (pure association-list reindexing).
  - `NamedEvaluationMaterialization/Successor.lean`: `Identified` (`L234`), `GroupAssociatedFetched` (`L488`), `GroupAssociated` (`L528`), `AnyGroupAssociated` (`L554`), and `inspectedAnyGroup_observed` (`L594`) all have `ext=0` (`NO_EXT_PKG,NO_OTHER_FILE`); `Associated` (`L427`) is `NO_BP,NO_EXT_PKG`.
  - `NamedEvaluationMaterialization.lean`: `Roster.Visited` (`L663`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`, dead `public def` at EOF); `ScheduledObservation.Granted` (`L350`, `ext=0`), `Reconcile.visit_success` (`L432`, `ext=0`), `Reconcile.RepairedGroup` (`L447`, `ext=0`), `Reconcile.repairedGroup` (`L463`, `ext=0`), `Scheduled.proposedAt` (`L278`, `NO_BP,NO_EXT_PKG`), `ScheduledObservation.Associated` (`L374`, `NO_BP,NO_EXT_PKG`), `ScheduledObservation.inspectedGroup` (`L556`, `NO_BP,NO_EXT_PKG`).
  - `NamedRealizationConsumer.lean`: `Execution.Watching` (`L396`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`), `Execution.ObservedActive` (`L406`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`), `ManagedWarm.Owner.command_checked` (`L181`, `NO_EXT_PKG | ext=0`), `ManagedObservation.observedGroup` (`L667`, `NO_BP,NO_EXT_PKG | ext=0`), plus empty dead `section Result ... end Result` (`L679–686`).
  - `RegistrationAdmission.lean`: Dead `private theorem command_checked` (`L463–474`, zero callers anywhere in the file!), empty dead `namespace Replan ... end Replan` (`L365–370`), `Enrollment.RetainedGroup` / `retainedGroup` (`L291, 303`, `NO_BP,NO_EXT_PKG`).
  - `Cursor.lean`: `ofExcept_ok` (`L42`, `NO_BP`) re-exports `Hydra.WP.IO.ofExcept_ok_iff` in a Postgres cursor namespace.

### 2. Conal Rule 9 Violations ("Prove meaning, not properties")
- **Industrial-scale `do`-block operational transliteration ("specification = code with `World` existentials"):**
  - Across `Successor.lean`, `NamedEvaluationMaterialization.lean`, `NamedRealizationConsumer.lean`, `NamedEvaluationConsumer.lean`, and `RegistrationAdmission.lean`, Conal Rule 3 (*"It should not be the code itself"*) is systematically violated by defining 12-to-17-existential `public def` predicates that mirror every line of an imperative `IO` `do`-block with intermediate `World` tokens (`a b c d e f h j k m n o u v w x y z : World`) and even **literal SQL query text**:
    - `Successor.Selection.Repaired` (`Successor.lean:340–362`) embeds `l.tx s!"SELECT encode(ticket, 'hex') FROM hydra_resource_reserved.successor_selection WHERE request_id = ..."` directly inside a public law definition!
    - `RegistrationAdmission.Identity.authorized` (`L215–221`) and `Identity.granted` (`L252–262`) embed `read source c "SELECT 'verified'" w = .ok "verified" x` and `"SELECT 'authorized'"` in public theorem statements!
    - `ScheduledObservation.GroupSelection` (`NamedEvaluationMaterialization.lean:526–552`) packs **45 existential witnesses and conjuncts**, forcing downstream `Successor.lean:604` (`inspectedAnyGroup_observed`) to write `rcases gs with ⟨_, _, link', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, config', route', rule', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, observed⟩` (45 positional fields!).
  - **Fix via Denotational Homomorphism:** Define an abstract relational/algebraic Postgres Transaction Algebra `PostgresTxM` (or interpret `Port` / `CheckpointJournal` / `EnrollmentStore` directly into pure state transitions via `HydraQueueLaws`'s abstract port structures `CheckpointJournal`, `VerifiedClient`, `RegistrationAdmission.Port`!). An adapter law package should prove **one refinement instance** (`postgresPort_refines : Refines postgresPort abstractPort`), NOT 50 separate 15-existential `World`-token `vcgen` inversion theorems for every composition of controller steps!

### 3. Monomorphized / Parallel Proof Clones
- **Singleton (`Link` / `Target`) vs Grouped (`GroupLink` / `Group` / `PlacementSet`) duplication (~850 LOC across 4 files):**
  - `Successor.lean` (`Ordinary` `L387–482` vs `Group` `L484–610`), `NamedEvaluationMaterialization.lean` (`ScheduledObservation` `L345–402` vs `GroupObservation` `L476–616`; `Reconcile` `L405–440` vs `Reconcile.Group` `L442–472`), `NamedRealizationConsumer.lean` (`ManagedObservation.Base` `L535–601` vs `PlacementSet` `L603–677`), and `RegistrationAdmission.lean` (`Enrollment` `L104–198` vs `Enrollment.PlacementSet` `L283–315`; `ManagedWarm.Target` `L323–347` vs `ManagedWarm.Group` `L353–505`).
  - A singleton placement is literally a 1-element placement group (`placements : Vector Placement 1`, `Fin 1`). Unifying `Link` into `GroupLink` (`n = 1`) deletes every `Ordinary` / `Base` / `Target` branch and halves all four files.
- **Parallel SQLite vs Postgres adapter law suites:** Compare `HydraQueuePostgresLaws` (3,486 LOC) with `HydraQueueSQLiteLaws` (Package 5 below) — instead of sharing a SQL-dialect-parametric `HydraQueueSqlLaws` refinement over `SqlTransaction`, both packages prove separate end-to-end controller `World`-trace theorems.

### 4. Mathlib / CSLib / Batteries / Std / Aesop Replacements
- `GroupExpansion.lean:16–37` (`lookupOldCharge_not_mem`, `lookupOldCharge_mem_nodup`): Reinvents `List.lookup` (`List.lookup_eq_none_iff` and `List.NodupKeys.lookup_eq_some` in `Batteries`/`Mathlib.Data.List.AList`), or better yet represent resource charges as `Std.TreeMap String Nat` so dimension expansion is a no-op!
- `NamedEvaluationConsumer.lean:282–302` (`map_some_ok`, `prelaunch_seal_ok`) and `NamedRealizationConsumer.lean:280–293` (`failedStep`, `call_error`): Reinvented `OptionT` / `ExceptT` bind/map inversion lemmas belonging in `Std.Do` / `Batteries`.

### 5. Package 4 Quantified LOC Table

| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `Cursor.lean` | 54 | 35 | -19 | Remove duplicate `ofExcept_ok`; refine abstract `WindowCursor` directly |
| `Enrollment.lean` | 182 | 95 | -87 | Refine abstract `RegistrationAdmission.Port` + `WindowCursor` instead of raw `World` chains |
| `JointRealizationConsumer.lean` | 302 | 40 | -262 | Move 236-LOC pure `JointRealizationConsumer.Projection` to `HydraQueueLaws`; deduplicate `HeldRound.Postgres.Cursor` aliases |
| `NamedEvaluationConsumer.lean` | 351 | 135 | -216 | Prove Postgres `Port`/`Turnover` adapter refinement once; run controller laws generically in `HydraQueueLaws` |
| `NamedEvaluationMaterialization/GroupExpansion.lean` | 73 | 20 | -53 | Replace custom `lookupOldCharge` with `Std.TreeMap` or `List.AList` (`List.lookup`) |
| `NamedEvaluationMaterialization/Successor.lean` | 658 | 190 | -468 | Unify Singleton (`Link`) as `Fin 1` `GroupLink`; eliminate literal-SQL `World`-existential predicates (`Repaired`, `AnyGroupAssociated`) |
| `NamedEvaluationMaterialization.lean` | 671 | 195 | -476 | Unify Singleton/Group (`GroupSelection` 45-tuple eliminated); refine `NamedEvaluationMaterialization.Port` (`CheckpointJournal`) |
| `NamedRealizationConsumer.lean` | 688 | 210 | -478 | Refine `NamedRealizationConsumer.Port` (`VerifiedClient`); unify `Base`/`PlacementSet`; drop dead `Watching`/`ObservedActive`/`Result` |
| `RegistrationAdmission.lean` | 507 | 150 | -357 | Unify `Target`/`Group`; remove literal `"SELECT 'verified'"` SQL leaks, dead `command_checked`, and empty `Replan` |
| **Package 4 Total** | **3,486** | **1,070** | **-2,416 (-69.3%)** | |

---
## Package 5: `packages/control/queue/implementations/sqlite-laws` (`HydraQueueSQLiteLaws`)

**Files read in full (11 / 11 manifest files — 4,113 LOC):**
- `HydraQueueSQLiteLaws/BuildIngress.lean` (314 LOC)
- `HydraQueueSQLiteLaws/DurableQueue/RegistrationService.lean` (472 LOC)
- `HydraQueueSQLiteLaws/NamedEvaluationConsumer/Service.lean` (340 LOC)
- `HydraQueueSQLiteLaws/NamedEvaluationMaterialization/History.lean` (863 LOC)
- `HydraQueueSQLiteLaws/NamedEvaluationMaterialization/OpenPrefix.lean` (6 LOC)
- `HydraQueueSQLiteLaws/NamedEvaluationMaterialization/Recovery.lean` (639 LOC)
- `HydraQueueSQLiteLaws/NamedEvaluationMaterialization/Visit/Core.lean` (464 LOC)
- `HydraQueueSQLiteLaws/NamedEvaluationMaterialization/Visit.lean` (678 LOC)
- `HydraQueueSQLiteLaws/NamedRealizationConsumer.lean` (201 LOC)
- `HydraQueueSQLiteLaws/ReportMaterialization/Streaming.lean` (6 LOC)
- `HydraQueueSQLiteLaws/ReportMaterializationRuntime.lean` (130 LOC)

### 1. Incorrectly Exposed / Dead Public Proof Surface
- **320+ LOC of unfinished / abandoned proof scaffolding with ZERO public theorems in `DurableQueue/RegistrationService.lean:1–356`:**
  - `RegistrationService` (`L43–224`, 182 LOC): Defines `Frame`, `Wins`, and 9 `private` lemmas culminating in `private theorem Wins.step` (`L196`), `private theorem Wins.callback` (`L206`), and `private theorem Frame.selected` (`L219`) — **none of which have any callers, and the section exports zero public theorems**!
  - `RegistrationService.Retry` (`L225–348`, 124 LOC): Defines `Ready`, `Turn` (`L252`, `NO_BP | ext=1`), unreferenced `private theorem sent` (`L261`), 19-field `public structure Visit` (`L279–329`), an **empty** `namespace Visit ... end Visit` (`L331–335`), `public abbrev one`, and unreferenced `private def reserving` (`L342`) — **zero public theorems**!
  - `namespace Hydra.Controller.DurableQueue.Pins` (`L351–355`): **Completely empty namespace**!
  - `ReportGrant.opened` (`L375–379`): Unreferenced `private theorem`.
- **More dead private proofs, empty namespaces, and compatibility shims:**
  - `NamedRealizationConsumer.lean`: Empty `namespace Hydra.Controller.DurableQueue.HeldRound.SQLite` (`L27–35`), plus unreferenced `private def Answers` and `private theorem checked` (`L44–60`).
  - `NamedEvaluationMaterialization/Visit.lean:579–629`: 51-line `private theorem Registered.retry` has **zero callers** across the entire codebase!
  - `NamedEvaluationMaterialization/History.lean:65–69`: Empty `section Delivery variable {u v : World} end Delivery`.
  - `NamedEvaluationMaterialization/OpenPrefix.lean` (6 LOC) & `ReportMaterialization/Streaming.lean` (6 LOC): Compatibility re-export shims (`/-! Compatibility re-export ... -/`) — delete outright since breaking changes are allowed.
  - `ReportMaterializationRuntime.lean` (130 LOC): All 4 public theorems (`open_run_selected_and_frontier` `L35`, `history_drained_replays_all` `L67`, `pass_readback_common_continuation` `L81`, `ready_acknowledged_advances` `L112`) are 1-line alias forwarders (`ext=0`, `NO_EXT_PKG,NO_OTHER_FILE`) placed in `HydraQueueSQLiteLaws` under `namespace Hydra.SystemLaws.Queue.ReportMaterializationRuntime`.
- **Dead `Port` conformance instances & leaked raw SQL strings (`laws_exposure_index.txt`):**
  - `BuildIngress.sqliteStorage` (`BuildIngress.lean:261`), `Visit.sqliteCheckpointJournal` (`Recovery.lean:581`), `Visit.sqlitePort` (`Recovery.lean:595`), and `Projected.sqliteVerifiedClient` (`NamedRealizationConsumer.lean:191`) are all `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0` — defined at EOF and never consumed anywhere!
  - `History.positionQuery` (`L433`, `ext=0`), `History.PositionCell` (`L440`, `ext=0`), `History.ReceiptReplay` (`L652`, `ext=0`), `Recovery.PollAdmission` (`L265`, `ext=0`), `Recovery.OpenVisit` (`L426`, `ext=0`), `Visit/Core.SelectionRead` (`L211`, `ext=0`), and `Visit.priorQuery` (`L78`, `ext=0`) leak raw SQL query templates (`SELECT next_ordinal || ':' || ... FROM hydra_queue_report_cursor`) and `:`-split cell parsers into the public law API with zero external callers.

### 2. Conal Rule 9 Violations ("Prove meaning, not properties")
- **2,774 LOC proving one pure first-occurrence stream transducer across 6 overlapping inductive trace types (`Visit/Core.lean`, `Visit.lean`, `History.lean`, `Recovery.lean`, `ReportMaterializationRuntime.lean`):**
  - Denotationally, report materialization is a **monoid homomorphism** from a stream of evaluation reports `List Row` into `(Finset JobName × List SelectedIntent)` (taking the first report per `JobName` and emitting selected `(name, output)` intents).
  - Instead of implementing the page processor as a pure state transducer lifted via a generic idempotent checkpoint-cursor fold (`foldCheckpoint : CursorState → Page → M CursorState`), `HydraQueueSQLiteLaws` constructs **six overlapping operational trace relations** (`Confirmed`, `Replay`, `Pass`, 17-parameter `History`, 10-parameter `ReceiptReplay`, and 15-parameter `OpenVisit`/`OpenRun`), each re-proving ordinal contiguity (`List.range'_append`), prefix preservation (`due_append`, `due_congr`), and error-branch recovery (`Interrupted`, `Rejected`, `Hidden`).
- **Ad-hoc colon/newline SQL stdout parsing (`BuildIngress.lean:97–155, 207–223`, `Visit.lean:86–128`, `History.lean:433–478`):**
  - Repeatedly proves manual `forIn` inductions over `reply.splitOn "\n"` and `line.splitOn ":"` (`singleton_page`, `read_operations`, `lines_exact`, `PositionCell`) instead of using a single verified `SqlRowCodec` / typed SQLite row decoder in the SQL substrate.

### 3. Monomorphized / Parallel Proof Clones
- **SQLite (`HydraQueueSQLiteLaws`, 4,113 LOC) vs Postgres (`HydraQueuePostgresLaws`, 3,486 LOC) queue law split:**
  - Notice that `HydraQueueLaws` already defines `BuildIngress.Session.Storage`, `NamedEvaluationMaterialization.Port`, and `NamedRealizationConsumer.Port`, and `HydraQueueSQLiteLaws` defines `sqliteStorage`, `sqlitePort`, and `sqliteVerifiedClient` (`ext=0`), while `HydraQueuePostgresLaws` ignores those ports completely and proves bespoke Postgres traces! Completing the backend-neutral `Port` homomorphism in `HydraQueueLaws` once and reducing both `HydraQueueSQLiteLaws` and `HydraQueuePostgresLaws` to pure storage-port conformance proofs eliminates thousands of lines of parallel consumer/materialization proofs.
- **Evaluation `Sweep` (`NamedEvaluationConsumer/Service.lean:199–338`) wrapping `HeldScan` (`SQLiteHeldProgress.lean`):**
  - `Sweep` (`L199–234`) copies 15 fields verbatim from `HeldScan` just to fix `lo := 0` in `Sweep.toHeldScan` (`L238–253`) instead of parameterizing or embedding `scan : HeldScan K ...` directly!

### 4. Mathlib / CSLib / Batteries / Std / Aesop Replacements
- `Visit/Core.lean:227–244` (`selections_match`): Manual proof that `entries.size == rules.size && rules.all (entries.contains ...)` implies `List.Perm` under `Nodup` — directly `Finset.eq_of_subset_of_card_le` (or `List.Perm` equivalence in `Mathlib.Data.List.Perm` / `Finset`).
- `Visit.lean:337–356` (`eventually_complete`): Uses `Nat.findGreatest_spec` on bounded monotone `Nat → Nat`; directly `Filter.eventually_atTop` stabilization of a bounded `Monotone` sequence `Nat → Fin (N + 1)` (`Mathlib.Order.Monotone.Basic` / `WellFounded`).
- `NamedRealizationConsumer.lean:62–105` (`client_keys`, `selected`): Re-proves `List.foldlM` insertion into `Std.HashMap` under `Nodup`; direct `Std.TreeMap.ofList` / `Finset` bijection when keyed by distinct claimants.

### 5. Package 5 Quantified LOC Table

| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `BuildIngress.lean` | 314 | 115 | -199 | Factor SQLite `:`/`\n` batch-row decoding to `HydraSqlSQLiteLaws`; prove `Storage` port conformance directly |
| `DurableQueue/RegistrationService.lean` | 472 | 95 | -377 | Delete 320+ LOC of theorem-free dead `Frame`/`Wins`/`Retry`/`Visit`/`Pins` scaffolding (`L1–356`) |
| `NamedEvaluationConsumer/Service.lean` | 340 | 145 | -195 | Embed `HeldScan` instead of copying 15 fields into `Sweep`; reuse generic `ExceptT` `NamedCapacity.begin` spec |
| `NamedEvaluationMaterialization/OpenPrefix.lean` | 6 | 0 | -6 | Delete compatibility re-export shim |
| `NamedEvaluationMaterialization/Visit/Core.lean` | 464 | 140 | -324 | Pure first-occurrence stream monoid homomorphism + `Finset` selection comparison |
| `NamedEvaluationMaterialization/Visit.lean` | 678 | 165 | -513 | Collapse `Replay`/`Confirmed`/`Interrupted`/`Rejected` into generic checkpointed stream transducer; delete dead `Registered.retry` |
| `NamedEvaluationMaterialization/History.lean` | 863 | 190 | -673 | Unify `History` & dead `ReceiptReplay` (`ext=0`) in `HydraQueueLaws`; hide SQL `positionQuery`/`PositionCell` behind `CheckpointJournal` |
| `NamedEvaluationMaterialization/Recovery.lean` | 639 | 160 | -479 | Move generic prefix/open-run recovery above `CheckpointJournal` port into `HydraQueueLaws`; SQLite proves only `sqlitePort` |
| `NamedRealizationConsumer.lean` | 201 | 85 | -116 | Delete empty `HeldRound.SQLite` & dead `Answers`/`checked`; use `Std.TreeMap` for route map |
| `ReportMaterialization/Streaming.lean` | 6 | 0 | -6 | Delete compatibility re-export shim |
| `ReportMaterializationRuntime.lean` | 130 | 0 | -130 | Delete 4 zero-caller 1-line alias theorems (`ext=0`); point Blueprint directly to backend-neutral `HydraQueueLaws` |
| **Package 5 Total** | **4,113** | **1,095** | **-3,018 (-73.4%)** | |

---
## Package 6: `packages/control/queue/laws` (`HydraQueueLaws`)

**Files read in full (20 / 20 — 4,543 LOC):**
- `HydraQueueLaws/BuildIngress/Storage.lean` (134 LOC)
- `HydraQueueLaws/BuildIngress.lean` (27 LOC)
- `HydraQueueLaws/Directory/ExecutorDirectory.lean` (43 LOC)
- `HydraQueueLaws/DurableQueue/HeldDecision.lean` (277 LOC)
- `HydraQueueLaws/DurableQueue/RealizationEnrollment.lean` (62 LOC)
- `HydraQueueLaws/DurableQueue/RegistrationAdmission.lean` (216 LOC)
- `HydraQueueLaws/GroupEvaluationBudget.lean` (414 LOC)
- `HydraQueueLaws/JointRealizationConsumer.lean` (141 LOC)
- `HydraQueueLaws/NamedEvaluationConsumer/JoinedRetry.lean` (143 LOC)
- `HydraQueueLaws/NamedEvaluationMaterialization/OpenPrefix.lean` (213 LOC)
- `HydraQueueLaws/NamedEvaluationMaterialization/Port.lean` (121 LOC)
- `HydraQueueLaws/NamedEvaluationMaterialization/Successor/Reconciliation.lean` (165 LOC)
- `HydraQueueLaws/NamedRealizationConsumer/Port.lean` (131 LOC)
- `HydraQueueLaws/Registry/PositiveDiscovery.lean` (89 LOC)
- `HydraQueueLaws/Registry/RealizationInventory.lean` (236 LOC)
- `HydraQueueLaws/Registry/RemoteJobset.lean` (102 LOC)
- `HydraQueueLaws/Registry/ReportMaterialization/Runtime/Core.lean` (641 LOC)
- `HydraQueueLaws/Registry/ReportMaterialization/Runtime.lean` (477 LOC)
- `HydraQueueLaws/ReportMaterialization/Streaming.lean` (715 LOC)
- `HydraQueueLaws/WorkerDispatch/Projected.lean` (196 LOC)

### 1. Incorrectly Exposed / Dead Public Proof Surface
- **`GroupEvaluationBudget.lean` (414 LOC — 100% unreferenced externally and absent from Blueprint!):**
  - Every single one of the **15 public theorems** in `GroupEvaluationBudget.lean` (`enrollLane_preserves_policy` `L76` through `bracket_bounds_local_count` `L360`) is flagged `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0` in `laws_exposure_index.txt`.
- **`Registry/RemoteJobset.lean` (102 LOC — ZERO theorems!):**
  - Contains **zero theorems** — 100% executable `IO`/`BaseIO` adapter wrappers (`Endpoint`, `Endpoint.configured`, `StartError` `ext=0`, `Endpoint.begin`, `Endpoint.step`, `Endpoint.consume`) misplaced inside `HydraQueueLaws`.
- **Dead private theorems & empty stub sections across 6 files:**
  - `WorkerDispatch/Projected.lean:160–195`: `namespace Hydra.Controller.WorkerDispatch` defines `private theorem issued` (`L169`) and `private theorem interval` (`L179`) with **zero callers and zero public theorems**! `NamedClient` (`L46`) and `advance_projection` (`L143`) also have `ext=0`.
  - `DurableQueue/HeldDecision.lean:105–119`: Three unused `private def` fixtures (`pair`, `remaining`, `exhausted : Sweep Nat`) with zero callers.
  - `NamedEvaluationConsumer/JoinedRetry.lean`: Empty `section Direct ... end Direct` (`L24–27`) and unused `public inductive TraceEvent` / `Trace` (`L133–140`, `NO_BP,NO_EXT_PKG | ext=0`).
  - `NamedEvaluationMaterialization/OpenPrefix.lean:195–213`: Empty `namespace Hydra.Controller.ReportMaterialization.Runtime` at EOF; `ReportBatch` (`L50`) and `AcceptedPrefix` (`L52`) are `ext=0`; `offered_iff_required` (`L180`) is `ext=0`.
  - `NamedEvaluationMaterialization/Successor/Reconciliation.lean:111–118`: Unused `public inductive TraceEvent` / `Trace` (`NO_BP,NO_EXT_PKG | ext=0`).
  - `Registry/RealizationInventory.lean:118–145`: `namespace Hydra.Protocol.JobsetRegistration.Realization` defines `Receipt` followed by unused `variable` declarations (`L139–144`) and zero theorems.

### 2. Conal Rule 9 Violations ("Prove meaning, not properties")
- **Property-by-property surface patches on raw `Array` state in `GroupEvaluationBudget.lean` (`414 LOC`):**
  - Directly violates Conal Rule 9 (*"If you ever need to prove an algebraic property, it's a symptom that you are picking away at the surface"*): proves 15 separate preservation lemmas (`enrollLane_preserves_policy`, `release_preserves_policy`, `completeSwap_preserves_policy`, `cancelSwap_preserves_policy`, `acquire_preserves_fitsPolicy`, `beginSwap_preserves_fitsPolicy`, `cancelSwap_preserves_other_caller`, `cancelSwap_last_caller_releases`, ...) over linear-scanned `Array HoldEntry` and `Array String`.
  - **Fix:** Separate immutable configuration `(policy, lanes)` from mutable holds `grants : Std.TreeMap GrantId HoldState` (eliminating all 4 `*_preserves_policy` theorems by type!), store `stageTokens : Finset String` (collapsing `cancelSwap_*` to 2-line `Finset.erase` facts), and carry `FitsPolicy` in a dependent `Subtype` `{ g : TreeMap GrantId HoldState // FitsPolicy cfg g }`.
- **"Code-shaped" 20-field `Port` records (`BuildIngress/Storage.lean`, `NamedEvaluationMaterialization/Port.lean`, `NamedRealizationConsumer/Port.lean` — 386 LOC):**
  - Instead of specifying a 3-field denotational homomorphism (`interp : Backend → World → Model`), `Storage` (19 fields), `Port` (13 fields), and `PreparedRowVisit` (21 fields) bake in SQLite's exact operational control-flow branches (`RunDecisionPage`, `WinnerRow`, `OpenRun`, `savedCalls`), preventing Postgres from inhabiting them.
- **2,046 LOC of operational error-branch / callback-interruption permutations in `Runtime/Core.lean` (641 LOC), `Runtime.lean` (477 LOC), and `Streaming.lean` (715 LOC):**
  - `registerRows_triple` (`Core.lean:483–565`) manually maintains two nested loop invariants over mutable early-return option tuples `(ret, table, pairs)` across 6 `Exit` modes (`interrupted`, `refused`, `lost`, `callbackFailed`, `pageFailed`, `complete`), and `Runtime.lean` + `Streaming.lean` re-prove prefix replay across every failure cut (`model_retry`, `interrupted`, `step_lost`, `Unanswered.ordered`, `Unanswered.retry`, `Unanswered.resumed`, `replay_hidden`, `Streaming.recover`, `Run.replay_receipt`, `Run.replay_membership`).
  - Factoring `registerRows` into (1) the pure list transducer `classifyPage : Table → List Row → Except Error (Table × List Item)` composed with (2) generic monadic `List.mapM` over an idempotent `ensure` monad (`StateT Registry (ExceptT IO.Error IO)`) makes idempotent prefix recovery a single 25-line generic theorem on `List.mapM` over idempotent state morphisms!

### 3. Monomorphized / Parallel Proof Clones
- **Triple definition of first-occurrence report selection:** `OpenPrefix.Offers` (`OpenPrefix.lean:94`), `Streaming.firstRow`/`intents` (`Streaming.lean:230–243`), and `Visit.demand`/`due` (`HydraQueueSQLiteLaws/Visit/Core.lean:352–367`) all specify the same first-occurrence report filter with three incompatible representations (`ReportTable`, `zipIdx`+`take`, and `seen : List (List String)`), requiring hundreds of lines of bridge lemmas (`first_row`, `folded_due`, `offers_after_prefix_iff`).
- **Duplicate `GrantRecovery.State` terminal-stability proof:** `HeldDecision.terminal_batch` (`HeldDecision.lean:143–173`) is a direct duplicate of `DecisionRecovery.evolve` (`HydraAdmissionLaws/Registry/DecisionRecovery.lean:46–75`).

### 4. Mathlib / CSLib / Batteries / Std / Aesop Replacements
- `GroupEvaluationBudget.lean:26–72` (`foldl_count_shift`, `foldl_count_eq_filter_length`, `list_nodup_length_le_of_subset`): 47 lines reinventing `List.countP_eq_length_filter` (`Init`/`Batteries`) and `List.Nodup.length_le_of_subset` / `Finset.card_le_card` (`Mathlib.Data.List.Nodup`).
- `RealizationInventory.lean:77–92` (`mapped`): Manually reproves `Array.mapM` `List.Forall₂` correspondence via `Spec.array_mapM`, duplicating `HydraFoundationProof/WP.lean:308` (`Array.mapM_EIO_ok`).
- `JoinedRetry.lean` & `Successor/Reconciliation.lean` both use `deriving DecidableEq, Repr` on dead `TraceEvent` inductives that have zero theorems attached.

### 5. Package 6 Quantified LOC Table

| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `BuildIngress/Storage.lean` + `BuildIngress.lean` | 161 | 85 | -76 | Replace 19-field operational `Storage` record with 4-field denotational homomorphism + absorb pure session laws from `HydraQueueRpcLaws/BuildIngress.lean` |
| `Directory/ExecutorDirectory.lean` | 43 | 35 | -8 | Clean; minor `Option.bind` simp cleanup |
| `DurableQueue/HeldDecision.lean` | 277 | 175 | -102 | Reuse shared `GrantRecovery` terminal persistence lemma (drop `terminal_batch` clone) + delete 3 dead `Sweep Nat` defs (`L105–119`) |
| `DurableQueue/RealizationEnrollment.lean` | 62 | 40 | -22 | Use declarative `HydraFoundationProof.Config` JSON decoder lemmas instead of 40-line nested `cases` |
| `DurableQueue/RegistrationAdmission.lean` | 216 | 135 | -81 | Express `guardGrant`/`WindowCursor` in `OptionT`/`ExceptT` normal form |
| `GroupEvaluationBudget.lean` | 414 | 110 | -304 | Dependent `Subtype` over `Std.TreeMap GrantId HoldState` + `Finset String` tokens + `Mathlib` `Finset.card_le_card` |
| `JointRealizationConsumer.lean` | 141 | 95 | -46 | Factor `Client.call` as an `OptionT IO` Kleisli morphism |
| `NamedEvaluationConsumer/JoinedRetry.lean` | 143 | 80 | -63 | Delete empty `Direct` section & dead `TraceEvent`; prove on pure/monadic `inspectM` directly |
| `NamedEvaluationMaterialization/OpenPrefix.lean` | 213 | 95 | -118 | Canonicalize ONE first-occurrence stream transducer (`FirstOccurrences`); delete empty `Runtime` tail |
| `NamedEvaluationMaterialization/Port.lean` | 121 | 45 | -76 | Shrink 13-field SQLite-shaped `Port` to minimal `CheckpointJournal` state homomorphism |
| `NamedEvaluationMaterialization/Successor/Reconciliation.lean` | 165 | 105 | -60 | Delete dead `TraceEvent`; prove `visitM`/`pollM` monadically over `Monad` once |
| `NamedRealizationConsumer/Port.lean` | 131 | 50 | -81 | Shrink 21-field `PreparedRowVisit` to `KeysetScan` + `VerifiedClient` composition |
| `Registry/PositiveDiscovery.lean` | 89 | 65 | -24 | Clean dependent `Citation` witness; minor `Decidable` derivation cleanup |
| `Registry/RealizationInventory.lean` | 236 | 135 | -101 | Reuse `Array.mapM_EIO_ok` instead of `mapped`; delete theorem-free `JobsetRegistration.Realization` stub |
| `Registry/RemoteJobset.lean` | 102 | 0 | -102 | Zero theorems — move executable `Endpoint` adapter wrappers out of `HydraQueueLaws` into `HydraQueue` |
| `Registry/ReportMaterialization/Runtime/Core.lean` | 641 | 210 | -431 | Factor pure `classifyPage` from generic idempotent `List.mapM` effect runner |
| `Registry/ReportMaterialization/Runtime.lean` | 477 | 160 | -317 | Derive `interrupted`/`resumed`/`replay_hidden` from single idempotent-`mapM` prefix replay theorem |
| `ReportMaterialization/Streaming.lean` | 715 | 220 | -495 | Unify `firstRow`/`intents`/`rebuild` with `OpenPrefix` transducer; compose `OpenPull` with `Core.step` homomorphism |
| `WorkerDispatch/Projected.lean` | 196 | 115 | -81 | Delete dead `WorkerDispatch` `issued`/`interval` private theorems (`L160–195`) |
| **Package 6 Total** | **4,543** | **1,955** | **-2,588 (-57.0%)** | |

---

## Package 7: `packages/control/registry/implementations/grpc-laws` (`HydraRegistryRpcLaws`)

**Files read in full (6 / 6 — 1,477 LOC):**
- `HydraRegistryRpcLaws/JobsetRunRegistry/Grpc.lean` (262 LOC)
- `HydraRegistryRpcLaws/JobsetRunRegistry/History.lean` (406 LOC)
- `HydraRegistryRpcLaws/JobsetRunRegistry/Inventory.lean` (197 LOC)
- `HydraRegistryRpcLaws/JobsetRunRegistry/Observation.lean` (311 LOC)
- `HydraRegistryRpcLaws/JobsetRunRegistry/Page.lean` (228 LOC)
- `HydraRegistryRpcLaws/SeparateAuthority.lean` (73 LOC)

### 1. Incorrectly Exposed / Dead Public Proof Surface
- **`JobsetRunRegistry/Grpc.lean` (262 LOC):** Every single one of the **17 flagged public declarations** (`methodCallback`, `listener_unique`, `listener_lookup`, `AdmittedCommand`, `handle_admitted`, `callback_ok_iff`, `callback_read_ok`, `registerHandler_eq`, `distinct_iff`, `PageBody`, `ObservedRows`, `observed_of_receive`, `single_of_receive`, `client_page`, `RegisterBody`, `registration_of_client`, `client_registration`) is `NO_BP,NO_EXT_PKG | ext=0` (internal transport helpers exported publicly with zero external package or Blueprint consumers).
- **`JobsetRunRegistry/Observation.lean`:** `admitted_policy` (`L69`), `ensure_outcome` (`L87`), `snapshot_distinct` (`L167`), `ReadExchange` (`L271`), and `ReadExchange.single_client` (`L299`) are all `NO_BP,NO_EXT_PKG | ext=0`.
- **`JobsetRunRegistry/Page.lean`:**
  - `wrongAuthority` (`L162`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`).
  - `private def history` (`L215–224`): **10-line dead `private def` fixture at EOF with zero callers**!
- **`SeparateAuthority.lean` (73 LOC):**
  - All 3 public theorems (`scope_owner_delegation_or_refusal` `L22`, `scoped_register_delegates_exact_call` `L41`, `authorized_owner_replay_across_promotion` `L54`) are 1-line alias wrappers (`NO_EXT_PKG,NO_OTHER_FILE | ext=0`), and `authorized_owner_replay_across_promotion` doesn't even mention gRPC (forwards directly to `HydraRegistryLaws.Protocol.JobsetRegistration.authorized_retry`).

### 2. Conal Rule 9 Violations ("Prove meaning, not properties")
- **Per-method manual transport plumbing instead of an indexed GADT unary service isomorphism:**
  - `JobsetRunRegistry` has 5 unary RPCs (`Register`, `Lookup`, `Latest`, `Inventory`, `Page`) sharing `handle` and `call`. Instead of indexing `Method : Type` with `Req : Method → Type`, `Resp : Method → Type`, and proving **one** natural isomorphism `Grpc.client m ≅ ByteRegistry.exec m` over `HydraTransportLaws.Grpc.Unary.TypedUnaryRpc`, the package manually repeats `callback`, `installed`, `request`, `Admitted`, `invoked`, `Exchange`, `Exchange.client`, `History.Cut.<method>`, and `Scoped.<method>` five times across 5 files!
- **Method-by-method repetition of `restrictScopes` (`History.lean:314–405`, 92 LOC):**
  - `Grpc.restrictScopes plan.allows` applies the exact same Kleisli guard `guardScope plan.allows scope` to all 5 record fields of `ByteRegistry`. Yet `History.Scoped` proves 5 separate theorems (`Scoped.register`, `Scoped.lookup`, `Scoped.latest`, `Scoped.inventory`, `Scoped.page`) plus `delegated` and `refused`.

### 3. Monomorphized / Parallel Proof Clones
- **5-way RPC method cloning (`Register`, `Inventory`, `Latest`, `Lookup`, `Page`):** Collapsing into a GADT-indexed `JobsetRunMethod : Type` + `HydraTransportLaws.Grpc.Unary` eliminates `Inventory.lean`, `Page.lean` (except the 15-line `min limit maxPageSize` cap check), and `SeparateAuthority.lean`.

### 4. Mathlib / CSLib / Batteries / Std / Aesop Replacements
- `Grpc.lean:126–134` (`uniqueBy_iff`): Reinvents `List.Nodup` checking via `Std.HashSet` accumulation (`HydraFoundationProof.Distinct` / `List.Nodup`).

### 5. Package 7 Quantified LOC Table

| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `JobsetRunRegistry/Grpc.lean` | 262 | 105 | -157 | Index `Method` by request/reply types; instantiate `HydraTransportLaws.Grpc.Unary` once; reuse `Distinct` |
| `JobsetRunRegistry/Observation.lean` | 311 | 110 | -201 | Unify `RegisterExchange` and `ReadExchange` into one method-indexed `UnaryExchange m` |
| `JobsetRunRegistry/Inventory.lean` | 197 | 45 | -152 | Collapse 3 cloned read namespaces (`Inventory`, `Latest`, `Lookup`) into `UnaryExchange` projections |
| `JobsetRunRegistry/Page.lean` | 228 | 60 | -168 | Keep only `maxPageSize` cap & `Refusal` specialization; delete dead `private def history` (`L215–224`) |
| `JobsetRunRegistry/History.lean` | 406 | 150 | -256 | Prove `Cut.read m` and `Scoped.guarded m` uniformly over `m : Method` |
| `SeparateAuthority.lean` | 73 | 0 | -73 | Delete 3 zero-caller 1-line alias forwarders (`ext=0`); point Blueprint to `History.Scoped` & `JobsetRegistration` |
| **Package 7 Total** | **1,477** | **470** | **-1,007 (-68.2%)** | |

---

## Package 8: `packages/control/registry/implementations/shard-sqlite-laws` (`HydraRegistryShardSQLiteLaws`)

**Files read in full (5 / 5 — 2,036 LOC):**
- `HydraRegistryShardSQLiteLaws/DistributedRefinement.lean` (163 LOC)
- `HydraRegistryShardSQLiteLaws/ShardAuthority/Recovery.lean` (715 LOC)
- `HydraRegistryShardSQLiteLaws/ShardAuthority/Refinement/Core.lean` (437 LOC)
- `HydraRegistryShardSQLiteLaws/ShardAuthority/Refinement.lean` (463 LOC)
- `HydraRegistryShardSQLiteLaws/ShardAuthority/SQLite.lean` (258 LOC)

### 1. Incorrectly Exposed / Dead Public Proof Surface
- **`DistributedRefinement.lean` (163 LOC):**
  - `admitted_common` (`L32–38`, `NO_EXT_PKG,NO_OTHER_FILE | ext=0`): 6-line conjunctive wrapper combining `Refinement.completed` and `Refinement.open_refinement`.
  - `guardedVerdict` (`L65–82`, `private noncomputable def`) & `verdict_iff` (`L92–161`, `ext=0`): `guardedVerdict` is a local `noncomputable def` defined *inside this law file itself* (not in any runtime package!), and `verdict_iff` spends **70 lines** doing 4 nested `cases` splits over that local definition.
- **`ShardAuthority/Recovery.lean` (715 LOC):**
  - **100% SQLite-free file misplaced in `shard-sqlite-laws`:** Imports zero SQLite or storage modules (`L1–15`); it is pure transition algebra over `ShardAuthority.State × ShardReportIdentity.State` + `AuthorityPromotion.State`, belonging in `HydraRegistryLaws` or `HydraEvaluationLaws`.
  - **Dead `private` theorems with zero callers anywhere:** `exchange_trace` (`L72–87`, 16 LOC) and `Progress.retry` (`L339–349`, 11 LOC).
  - **Internal / zero-caller public exposure (`laws_exposure_index.txt`):** `peerFrontier` (`L428`, `NO_BP,NO_EXT_PKG`), `peer_permutation` (`L432`, `NO_BP,NO_EXT_PKG`), `peer_accounted` (`L440`, `NO_BP,NO_EXT_PKG`), `ScopeCheck` (`L475`, `NO_BP,NO_EXT_PKG`), `CheckedFrom` (`L505`, `NO_BP,NO_EXT_PKG`), plus zero-code-caller Blueprint monoliths `replacement_across_cut` (`L96`, `ext=0`), `State.compatible_reuses_registration` (`L143`, `ext=0`), `protected_recovery` (`L573`, `ext=0`), and `runtime_discovery_refinement` (`L677`, `ext=0`).
- **`ShardAuthority/Refinement/Core.lean` (437 LOC):**
  - Empty dead `namespace Hydra.Controller.ShardAuthority.IetsRun ... end` (`L163–167`).
  - `ReplayPages` (`L272`), `CursorLoaded` (`L290`), and `WitnessReturned` (`L295`) are `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0` (completely unreferenced outside `Core.lean`).
  - `JournalView` (`L188`), `Emits` (`L205`), `ReportChecked` (`L218`), `CheckpointLoad` (`L238`), `PageAdvance` (`L265`), and `VerifiedSuffix` (`L300`) are all `NO_BP,NO_EXT_PKG | ext=0` (internal plumbing between `Core.lean` and `Refinement.lean` leaked as `public`).
- **`ShardAuthority/Refinement.lean` (463 LOC):**
  - **150+ LOC of completely dead public & private proof subsystems:**
    - `ByteSuffix` (`L96–119`, `ext=0`): **24-line `public inductive` with ZERO references anywhere — not even inside `Refinement.lean` itself!**
    - `CheckpointCall` (`L159`, `ext=0`), `FrontierCalls` (`L179`, `ext=0`), `private theorem FrontierCalls.length` (`L190–195`), and `private theorem CheckpointCall.observed` (`L197–236`): **78 lines of trace predicates and `private` theorems with zero callers!**
    - `ReportCall` (`L305`), `Lookup` (`L311`), `ScopeCheck` (`L317`), `Decision` (`L323`), and `private theorem ReportCall.recorded` (`L329–351`): **48 more lines of dead definitions culminating in an unreferenced `private theorem`!**
  - Also `DecodedRow` (`L42`, `ext=0`), `checked_citation` (`L250`, `ext=0`), and `open_refinement` (`L433`, `NO_EXT_PKG | ext=0`) have zero external package callers.
- **`ShardAuthority/SQLite.lean` (258 LOC):**
  - `static_recovery` (`L94`, `ext=0`), `Attempted` (`L200`, `ext=0`), and `protected_reconcile` (`L237`, `ext=0`) have zero external code callers.

### 2. Conal Rule 9 Violations ("Prove meaning, not properties")
- **114-line manual `Lean.Loop.forIn_eq_of_monadTail` strong induction over raw `IO` (`Refinement/Core.lean:320–433`):**
  - `checkpoint_probe` manually unfolds Lean's imperative `for index in [start:stop]` `Std.Range` loop encoding (`Lean.Loop.forIn_eq_of_monadTail`), performing strong induction on `remaining = stop - start` and threading raw `World` tokens (`s, u, v, t`) through `MProd` accumulator states (`⟨none, ()⟩` vs `⟨some (.some hit), ()⟩`). Expressing `probeCheckpoints` via a pure/monadic bounded list search (`(List.range' start (stop - start)).findSomeM?`) reduces `checkpoint_probe` to a 15-line `List.findSomeM?` specification lemma.
- **3-layer inductive log-checking ladder (`Recovery.lean:475–713`, 239 LOC):**
  - Defines `ScopeCheck` (`L475`), `CheckedFrom` (`L505`), and `Checked` (`L530`), then unpacks and repacks the same product-state invariants (`accounted = denote scope` and `ShardReportIdentity.State.Valid`) through `protected_recovery` (`L573`) and `runtime_discovery_refinement` (`L677`). Since `restore c log = log.foldl c.step c.initial`, both invariants follow directly from a single generic `List.foldl` invariant-preservation theorem over the product transition `c.step`.

### 3. Monomorphized / Parallel Proof Clones
- **Copy-pasted `Array.mapM ensure` fallback proof (`ShardAuthority/SQLite.lean:156–164` vs `L185–193`):** `Materialize.selected` (`L137–194`) proves the `none` and `error` fallback branches of `ensureBatch?` by pasting the exact same 9-line `Array.mapM_EIO_ok` block twice instead of factoring `let batch ← ...` before the fallback `Array.mapM`.
- **Duplicate delimited row wire roundtrip (`Refinement.lean:42–92`):** Hand-proves newline/field framing roundtrips for `decodeJournalRow` parallel to `HydraRegistryStorageLaws/JobsetTransfer.lean` and `HydraQueueSQLiteLaws`.

### 4. Mathlib / CSLib / Batteries / Std / Aesop Replacements
- `Recovery.lean:428–470` (`peerFrontier`, `peer_permutation`, `peer_accounted`): Reinvents `Finset.biUnion` / `Finset.sup` order-independence via manual `List.Perm` induction on `(peers.erase shard).foldl`. Over `Finset ShardId`, `(peers.erase shard).biUnion frontierAt` is permutation-invariant by definition!

### 5. Package 8 Quantified LOC Table

| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `DistributedRefinement.lean` | 163 | 60 | -103 | Delete `admitted_common` (`ext=0`) & local `guardedVerdict` 70-line 4x nested case-split |
| `ShardAuthority/Recovery.lean` | 715 | 290 | -425 | Delete dead `exchange_trace`/`Progress.retry`; replace `List.Perm` fold with `Finset.biUnion`; single `List.foldl` product invariant lift |
| `ShardAuthority/Refinement/Core.lean` | 437 | 175 | -262 | Delete empty `IetsRun` & dead `ReplayPages`/`CursorLoaded`/`WitnessReturned`; replace 114-LOC `Lean.Loop.forIn` induction with `List.findSomeM?` |
| `ShardAuthority/Refinement.lean` | 463 | 165 | -298 | Delete 150 LOC of completely dead definitions/private theorems (`ByteSuffix`, `FrontierCalls`, `CheckpointCall.observed`, `ReportCall.recorded`) |
| `ShardAuthority/SQLite.lean` | 258 | 125 | -133 | Deduplicate `Array.mapM ensure` fallback; collapse zero-caller conjunctive wrappers into one SQLite conformance theorem |
| **Package 8 Total** | **2,036** | **815** | **-1,221 (-60.0%)** | |

---

## Package 9: `packages/control/registry/implementations/storage-laws` (`HydraRegistryStorageLaws`)

**Files read in full (1 / 1 — 282 LOC):**
- `HydraRegistryStorageLaws/JobsetTransfer.lean` (282 LOC)

### 1. Incorrectly Exposed / Dead Public Proof Surface
- **`JobsetTransfer.lean` (282 LOC):**
  - Exposes raw PostgreSQL SQL templates as `public def`s in a law module: `write` (`L30`, `s!"SELECT hydra_jobset_run_registry.register_run(...)"`), `read` (`L37`), and `pageQuery` (`L196`, `NO_BP | ext=3`), along with `PageFields` (`L208`, `NO_BP | ext=2`) and `page_applied` (`L252`, `NO_BP | ext=2`). SQL query strings belong in the concrete storage adapter (`HydraRegistryPostgres` / `HydraRegistryStorage`), not defined inside a `*Laws` package.

### 2. Conal Rule 9 Violations ("Prove meaning, not properties")
- **Bespoke `String.splitOn ":"` / `String.splitOn "\n"` case-split proofs (`L57–191, 208–250`, ~165 LOC):**
  - `Decision.roundtrip`, `Point.roundtrip`, `EntryFields.roundtrip`, and `PageFields.roundtrip` manually split `String.splitOn ":"` and `String.splitOn "\n"` lists element-by-element (`match parts with | [a, b, c, d] => ...`) and re-prove `Nat.toDigits`/`String.toNat?` injection plumbing instead of composing a single length-indexed `DelimitedTuple n` `Prism`/`Codec` combinator (or typed driver row tuple rather than colon-concatenated SQL text!).

### 3. Monomorphized / Parallel Proof Clones
- Overlaps directly with colon/newline text-row codecs in `HydraRegistryShardSQLiteLaws/ShardAuthority/Refinement.lean` and `HydraQueuePostgresLaws/Cursor.lean` (`KeysetScan.page` lifting).

### 4. Mathlib / CSLib / Batteries / Std / Aesop Replacements
- `Vector String n` / `Prism String (α × β)` composition for fixed-arity delimited row codecs (with separator-free field preconditions discharged by `@[simp]`).

### 5. Package 9 Quantified LOC Table

| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `JobsetTransfer.lean` | 282 | 135 | -147 | Generic `DelimitedTuple` codec isomorphism + compose directly with `AllocationHistory.recover` & `KeysetScan.page` |
| **Package 9 Total** | **282** | **135** | **-147 (-52.1%)** | |

---

## Package 10: `packages/control/registry/laws` (`HydraRegistryLaws`)

**Files read in full (13 / 13 — 4,510 LOC):**
- `HydraRegistryLaws/BatchEnsure.lean` (135 LOC)
- `HydraRegistryLaws/Execution/RealizationRegistration.lean` (196 LOC)
- `HydraRegistryLaws/Execution/ReleasePolicy.lean` (325 LOC)
- `HydraRegistryLaws/Execution/ReleaseValidator.lean` (401 LOC)
- `HydraRegistryLaws/GrantRecoveryTrace.lean` (287 LOC)
- `HydraRegistryLaws/Protocol/EvaluationRecovery.lean` (238 LOC)
- `HydraRegistryLaws/Protocol/JobsetRegistration.lean` (486 LOC)
- `HydraRegistryLaws/Protocol/JobsetRegistryRead.lean` (267 LOC)
- `HydraRegistryLaws/Protocol/ReportMaterialization.lean` (588 LOC)
- `HydraRegistryLaws/ReconciliationTrace.lean` (254 LOC)
- `HydraRegistryLaws/RemoteEvaluationWork/NamedCapacity/Settlement.lean` (418 LOC)
- `HydraRegistryLaws/StandingEvaluation/Release.lean` (710 LOC)
- `HydraRegistryLaws/StandingEvaluation.lean` (205 LOC)

### 1. Incorrectly Exposed / Dead Public Proof Surface & Misplaced Runtime Code
- **`BatchEnsure.lean` (135 LOC — 100% obsolete compatibility shim):**
  - Self-documented in its module header (`L6–9`) as *"Thin compatibility aliases over `Hydra.Realization.Registration.State.{ensure,ensureBatch,ensureBatch_append}`"*.
  - `AllocState` (`L18`), `rangeBound` (`L22`), `AllocState.ofLegacy` (`L26`), `toRegState` (`L32`), `ofRegState` (`L36`), and `ensureOne` (`L42`) are all `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`; `ensureBatch_append` (`L117`) is `NO_EXT_PKG | ext=0`. Since breaking changes are permitted, pointing Blueprint's `"batched-sql-equivalence"` claim directly to `Realization.Registration.State.ensureBatch_append` (already proved in 5 lines in `RealizationRegistration.lean:107`!) eliminates **100% of `BatchEnsure.lean` (135 LOC → 0 LOC)**.
- **Four files embedding substantial executable runtime implementations inside `HydraRegistryLaws` (`laws` package!):**
  1. `Execution/ReleaseValidator.lean` (`401` LOC): Defines executable `choose`, `eligible`, `current`, `validate`, `Joint.candidates`, `Joint.validate` inside `HydraRegistryLaws`; both `mem_validate` (`L286`) and `Joint.mem_validate` (`L368`) have `NO_EXT_PKG | ext=0`.
  2. `ReconciliationTrace.lean` (`254` LOC): Defines an executable bounded-concurrency sweep controller `Hydra.Controller.Reconcile.{SweepError, runWith, run}` (`L26–68`, using `Hydra.Concurrency.mapBounded`; `SweepError` is `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`!) and a `Std.Mutex`-instrumented recorder `ReconciliationTrace.run` (`L113–133`) + trace normalizers `normalizeScope`/`normalize` (`L215–252`, `NO_BP`) inside a law package — with **zero theorems** proving `Reconcile.run` or `ReconciliationTrace.run` actually satisfies `normalize`!
  3. `StandingEvaluation.lean` (`205` LOC): Contains **173 LOC of executable definitions** and only **32 LOC of theorems** (`matchesInventory_iff` `NO_BP,NO_EXT_PKG | ext=0`, `Snapshot.outstanding_refines` `NO_EXT_PKG | ext=0`, `mem_plan` `NO_EXT_PKG | ext=0`). Worse, `RegistrationResult` (`L149`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`), `Registration` (`L165`), and `RegistrationResult.descriptor` (`L174`) — **31 LOC** — are **abandoned dead code with zero callers anywhere in the repository or Blueprint** (superseded by `JobsetRunRegistry` + `registerPinned` at `L182–203`).
  4. `StandingEvaluation/Release.lean` (`710` LOC): Defines executable `Replay.{pull, readSeal, readFull, readAccepted}` (`L463–515, L618–626`, all `NO_BP`), `project` (`L432`), `Assembly.validate` (`L232`), 1-line redundant field alias `Assembly.contributions` (`L191`, `NO_BP | ext=1`), unused `mergeBatchViews` (`L167`, `ext=0`), and `readAccepted` (`L618`, **zero theorems proved about it!**).
- **Additional dead / zero-caller items across remaining `HydraRegistryLaws` files:**
  - `Execution/RealizationRegistration.lean`: `distinct_jobs_and_selections` (`L183–194`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`) is a concrete 3-element `rfl` unit test exported as a `public theorem`.
  - `Execution/ReleasePolicy.lean`: `Constituent` (`L23`, `NO_BP,NO_EXT_PKG`), `mergedBatches` (`L106`, `ext=0`), `mergedBatches_eq` (`L126`, `NO_BP,NO_EXT_PKG`), `mergedBatches_eligible_eq` (`L132`, `ext=0`), `exact_scan` (`L175`, `NO_BP,NO_EXT_PKG`).
  - `Protocol/EvaluationRecovery.lean`: `wrong_authority` (`L222`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`), `submission_requires_grant` (`L192`, `ext=0`), `confirmed_successor` (`L206`, `ext=0`).
  - `Protocol/JobsetRegistration.lean`: `retry_after_cut` (`L176`, `ext=0`), `pinProjection` (`L450`, `ext=0`), `Provision.toConstrained` (`L458`, `NO_BP,NO_EXT_PKG`).
  - `Protocol/JobsetRegistryRead.lean`: Empty dead `section ... end` (`L164–170`); `lookup_retained` (`L156`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`), `perform_rows` (`L202`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`), `wrong_query` (`L101`, `ext=0`), `represents_iff` (`L192`, `ext=0`), `protected_registration_read` (`L242`, `ext=0`).
  - `Protocol/ReportMaterialization.lean`: **Dead `private def testIntent` and `private def batch` at `L573–586` (14 lines at EOF with zero callers!)**, plus `no_checkpoint_of_unrecoverable` (`L136`, `NO_BP,ext=0`) and `duplicate_loss` (`L499`, `NO_BP,ext=0`).
  - `RemoteEvaluationWork/NamedCapacity/Settlement.lean`: `PairedRetirement` (`L304`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`) and redundant `public abbrev CommandFailure` (`L179`, `NO_BP | ext=1`).

### 2. Conal Rule 9 Violations ("Prove meaning, not properties")
- **Association lists (`List (K × V)`) + `List.Perm` + `Nodup` + `lookup_member` instead of `Std.TreeMap` (`StandingEvaluation.lean:20–51`, `ReleaseValidator.lean:45–118`, `StandingEvaluation/Release.lean:199–228, 320–369, 660–672`):**
  - Representing finite key-value maps (`Manifest.selection`, `Manifest.candidates`, `Destination.objects`, `Preview.jobs`, `Copy.origin`/`received`) as raw `List (K × V)` forces ~160 LOC of `List.Perm`, `(xs.map Prod.fst).Nodup`, and hand-proved `lookup_member` (`Release.lean:320–329`) plumbing. Worse, `Assembly.contains` (`Release.lean:199–202`) defines `∃ x ∈ xs, x.key = r.key ∧ x.job = r.job ∧ x.artifact = r.artifact` only to immediately prove `contains_iff : contains xs r ↔ r ∈ xs`, then threads `(contains_iff ..).mp` everywhere! Using `Std.TreeMap` turns permutation-invariant map agreement (`matchesInventory`, `Agrees`) into extensional equality `m₁ = m₂`.
- **Repeated 12-to-14-conjunct theorem walls (`StandingEvaluation/Release.lean:569–707`, 139 LOC):**
  - `Replay.checked`, `Replay.complete`, `Replay.winner`, and `Replay.delivered` each copy-paste a 10-to-14-conjunct wall of equalities (`cut = (id.val, epoch) ∧ epoch = state.writer.epoch ∧ attempt = ... ∧ encode ... = run.binding ∧ snap.source = run.binding ∧ snap.outcome = some success ∧ ...`) instead of defining **one** `VerifiedSeal` record/predicate and composing it cleanly.
- **8-branch `vcgen` explosion, raw `Lean.Json` AST surgery, and 4x nested `all_goals` duplication (`Settlement.lean:51–88, 221–248, 320–396`):**
  - `beginUsing_sent` (`L51–88`) splits `by_cases auth <;> by_cases claim` × `cases result` into **8 `vcgen` subproofs** instead of one `ExceptT` bind equivalence (whose forward half `checkedReceipt` is *already* proved at `L114–125`!).
  - `managed` (`L221–248`, 28 LOC) destructs raw `Lean.Json.obj` maps because `ManagedIets.enabled` and `Seal.quiescent` parse the exact same `"bindingDescriptor"` field via two different JSON helpers (`Json.getObjVal?` vs `Config.decodeObj`).
  - `retired` (`L320–396`, 77 LOC) nests `all_goals` inside `all_goals` over `rcases probe` × `rcases win`, elaborating the tail `ExceptT.bind_ok` inversion **four times**.

### 3. Monomorphized / Parallel Proof Clones
- **Plain `Release.Validator` vs `Release.Validator.Joint` (`ReleaseValidator.lean:120–298` vs `L300–400`):** Plain `Validator` is literally `Validator.Joint` specialized to `check := fun _ _ => true`! Defining `Validator` as `Joint (fun _ _ => true)` deletes ~180 LOC immediately.
- **Triple-layered map-with-allocator wrappers across `BatchEnsure.lean`, `RealizationRegistration.lean`, and `JobsetRegistration.lean`:**
  - `JobsetRegistration.lean` stacks **three** state machines for the exact same idempotent key-to-run allocator: `Authority.perform` (`L43`), `Service.perform` (`L119`), and `AllocationHistory.register` (`L235`) wrapping `BoundedAllocator.State` via `toBA`/`ofBA` (`L255–333`).
  - `RealizationRegistration.lean` (`L53–115`) wraps `BoundedAllocator.State` in *another* `toBA`/`ofBA` bridge, and `BatchEnsure.lean` (`L18–134`) wraps `RealizationRegistration.State` in a *third* `toRegState`/`ofRegState` bridge! Instantiating `BoundedAllocator.State` directly as an `abbrev` collapses ~380 LOC across these three files.
- **7th report-page materialization machine (`Protocol/ReportMaterialization.lean:276–527`):** `Ordered` duplicates the first-occurrence + bounded-allocator page fold already modeled 6 other times across `HydraQueueLaws`, `HydraQueueSQLiteLaws`, and `HydraQueuePostgresLaws`.
- **Duplicate `begin_sent` wrappers (`Settlement.lean:91–112`):** `RemoteEvaluationWork.begin_sent` and `NamedCapacity.begin_sent` are both 1-line specializations of `private theorem beginUsing_sent`.
- **Duplicate trace/lookup lemmas (`GrantRecoveryTrace.lean:35, 119`):** `reserving` is cloned in `HydraQueueSQLiteLaws/DurableQueue/RegistrationService.lean:342`, and `looked_up` duplicates `HydraAdmissionLaws/LiveAdmission.lean:44`.

### 4. Mathlib / CSLib / Batteries / Std / Aesop Replacements
- Replace `List (K × V)` + `List.lookup` + `lookup_member` (`Release.lean:320–329`) + `List.Perm` across `StandingEvaluation`, `StandingEvaluation/Release`, and `ReleaseValidator` with `Std.TreeMap` (`Std.TreeMap.ext`).
- Replace `Recorded` + `Witness` (`ReconciliationTrace.lean:145–194`) by indexing `Protocol.Reconciliation.Path` by `List Payload` (or a `Path.payloads` catamorphism) directly over `Cslib` `LTS.MTr`.
- Replace `mergeBatchViews` (`Release.lean:167–171`) with `List.foldr` over a `Monoid` instance on `Hydra.Release.View`.

### 5. Package 10 Quantified LOC Table

| File | Current LOC | Target Derived LOC | Δ LOC | Mechanism |
|---|---:|---:|---:|---|
| `BatchEnsure.lean` | 135 | 0 | -135 | Delete 100%-obsolete `Unit × Unit` / `ord = 0` compatibility alias over `RealizationRegistration.State.ensureBatch_append` |
| `Execution/RealizationRegistration.lean` | 196 | 95 | -101 | `abbrev` `BoundedAllocator.State` directly (drop `toBA`/`ofBA`); delete 3-item `rfl` test `distinct_jobs_and_selections` |
| `Execution/ReleasePolicy.lean` | 325 | 210 | -115 | `Monoid` homomorphism on `View.merge`; prune `ext=0` intermediate aliases |
| `Execution/ReleaseValidator.lean` | 401 | 140 | -261 | Relocate runtime validator to `HydraRegistry`; derive plain `Validator := Joint (fun _ _ => true)`; use `Std.TreeMap` |
| `GrantRecoveryTrace.lean` | 287 | 175 | -112 | Deduplicate `reserving` & `looked_up`; compose `InvocationHistory` directly |
| `Protocol/EvaluationRecovery.lean` | 238 | 160 | -78 | Generic `LTS.sum` projection lifting; drop dead `wrong_authority` (`NO_BP,ext=0`) |
| `Protocol/JobsetRegistration.lean` | 486 | 195 | -291 | Collapse 3 stacked allocator machines (`Authority`/`Service`/`AllocationHistory`) into one `BoundedAllocator` carrier |
| `Protocol/JobsetRegistryRead.lean` | 267 | 140 | -127 | Delete empty `section` & `ext=0` helpers; derive page projection from `KeysetScan.page` over `Std.TreeMap` |
| `Protocol/ReportMaterialization.lean` | 588 | 220 | -368 | Delete dead `testIntent`/`batch` (`L573–586`); unify `Ordered` with canonical `FirstOccurrences` + `BoundedAllocator` |
| `ReconciliationTrace.lean` | 254 | 95 | -159 | Relocate `Std.Mutex` / `mapBounded` runtime controller out of `laws`; fold `payloads` directly over `Protocol.Reconciliation.Path` |
| `RemoteEvaluationWork/NamedCapacity/Settlement.lean` | 418 | 195 | -223 | Expose polymorphic `beginUsing_sent` (10-line `iff`); share `"bindingDescriptor"` decoder; eliminate 4x `all_goals` in `retired` |
| `StandingEvaluation/Release.lean` | 710 | 310 | -400 | Relocate runtime `Replay`/`validate` to `HydraRegistry`; replace `List.Perm`/`lookup_member`/`contains` with `Std.TreeMap`; factor `VerifiedSeal` |
| `StandingEvaluation.lean` | 205 | 65 | -140 | Delete dead `RegistrationResult`/`Registration` (`L149–179`, `ext=0`); relocate runtime functions to `HydraRegistry`; use `Std.TreeMap` |
| **Package 10 Total** | **4,510** | **2,000** | **-2,510 (-55.7%)** | *(Includes ~420 LOC net relocated runtime code; -2,090 LOC pure net deletion)* |

---
## Slice 6 Grand Aggregate LOC Rollup

| # | Package Directory | Lake Library | Files | Current LOC | Target `*Laws` LOC | `*Laws` Δ LOC | Relocated Runtime LOC | Net Repo Δ LOC |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| 1 | `packages/control/admission/laws` | `HydraAdmissionLaws` | 2 | 1,018 | 360 | -658 (-64.6%) | 0 | -658 |
| 2 | `packages/control/queue/implementations/grpc-laws` | `HydraQueueRpcLaws` | 5 | 1,206 | 275 | -931 (-77.2%) | 0 | -931 |
| 3 | `packages/control/queue/implementations/nix-laws` | `HydraQueueNixLaws` | 8 | 1,166 | 430 | -736 (-63.1%) | 0 | -736 |
| 4 | `packages/control/queue/implementations/postgres-laws` | `HydraQueuePostgresLaws` | 9 | 3,486 | 1,070 | -2,416 (-69.3%) | 0 | -2,416 |
| 5 | `packages/control/queue/implementations/sqlite-laws` | `HydraQueueSQLiteLaws` | 11 | 4,113 | 1,095 | -3,018 (-73.4%) | 0 | -3,018 |
| 6 | `packages/control/queue/laws` | `HydraQueueLaws` | 20 | 4,543 | 1,955 | -2,588 (-57.0%) | +60 | -2,528 |
| 7 | `packages/control/registry/implementations/grpc-laws` | `HydraRegistryRpcLaws` | 6 | 1,477 | 470 | -1,007 (-68.2%) | 0 | -1,007 |
| 8 | `packages/control/registry/implementations/shard-sqlite-laws` | `HydraRegistryShardSQLiteLaws` | 5 | 2,036 | 815 | -1,221 (-60.0%) | 0 | -1,221 |
| 9 | `packages/control/registry/implementations/storage-laws` | `HydraRegistryStorageLaws` | 1 | 282 | 135 | -147 (-52.1%) | 0 | -147 |
| 10 | `packages/control/registry/laws` | `HydraRegistryLaws` | 13 | 4,510 | 2,000 | -2,510 (-55.7%) | +420 | -2,090 |
| **Total** | **Slice 6 (Control Laws: Admission, Queue, Registry)** | **10 Law Libraries** | **80** | **23,837** | **8,605** | **-15,232 (-63.9%)** | **+480** | **-14,752 (-61.9%)** |

> **Accounting note:** Five `*Laws` files currently house executable runtime controllers/validators (`HydraQueueLaws/Registry/RemoteJobset.lean`, `HydraRegistryLaws/Execution/ReleaseValidator.lean`, `HydraRegistryLaws/ReconciliationTrace.lean`, `HydraRegistryLaws/StandingEvaluation.lean`, `HydraRegistryLaws/StandingEvaluation/Release.lean`). After deduplicating plain `Validator := Joint (fun _ _ => true)` and deleting dead `RegistrationResult`/`SweepError` declarations, ~`480` LOC of executable code moves cleanly into `HydraQueue` / `HydraAdmission` / `HydraRegistry`, leaving a **net repository-wide deletion of `-14,752` LOC (`-61.9%`)** from Slice 6.

---

## Verified Full-Read Manifest Checklist (`80 / 80` Files — `23,837 / 23,837` LOC)

Every single file in `manifest_slice6_laws.txt` was read in full from line 1 to EOF (including byte-offset / line-range continuation reads on all files > 46,080 bytes: `History.lean`, `Visit.lean`, `ReportMaterialization/Streaming.lean`, `ShardAuthority/Recovery.lean`, and `StandingEvaluation/Release.lean`). Zero discrepancies exist between the manifest target (`80` files, `23,837` LOC) and actual lines read:

- **[x] Package 1 — `HydraAdmissionLaws` (2 / 2 files, `1,018` LOC):**
  - [x] [01] `LiveAdmission.lean` (`297` LOC, L1–297)
  - [x] [02] `Registry/DecisionRecovery.lean` (`721` LOC, L1–721)
- **[x] Package 2 — `HydraQueueRpcLaws` (5 / 5 files, `1,206` LOC):**
  - [x] [03] `BuildIngress/Default.lean` (`311` LOC, L1–311)
  - [x] [04] `BuildIngress/Grpc.lean` (`420` LOC, L1–420)
  - [x] [05] `BuildIngress/Served.lean` (`196` LOC, L1–196)
  - [x] [06] `BuildIngress.lean` (`202` LOC, L1–202)
  - [x] [07] `WorkerDispatch/Retirement.lean` (`77` LOC, L1–77)
- **[x] Package 3 — `HydraQueueNixLaws` (8 / 8 files, `1,166` LOC):**
  - [x] [08] `DurableQueue/RealizationEligibility.lean` (`98` LOC, L1–98)
  - [x] [09] `NamedRealizationConsumer/Replay.lean` (`109` LOC, L1–109)
  - [x] [10] `Planning/WorkerLocality/Grouped.lean` (`309` LOC, L1–309)
  - [x] [11] `Planning/WorkerLocality/Roster/Selection.lean` (`180` LOC, L1–180)
  - [x] [12] `Planning/WorkerLocality/Roster.lean` (`167` LOC, L1–167)
  - [x] [13] `Planning/WorkerLocality.lean` (`251` LOC, L1–251)
  - [x] [14] `ReportMaterialization/Derivation/Query.lean` (`26` LOC, L1–26)
  - [x] [15] `ReportMaterialization/Derivation.lean` (`26` LOC, L1–26)
- **[x] Package 4 — `HydraQueuePostgresLaws` (9 / 9 files, `3,486` LOC):**
  - [x] [16] `Cursor.lean` (`54` LOC, L1–54)
  - [x] [17] `Enrollment.lean` (`182` LOC, L1–182)
  - [x] [18] `JointRealizationConsumer.lean` (`302` LOC, L1–302)
  - [x] [19] `NamedEvaluationConsumer.lean` (`351` LOC, L1–351)
  - [x] [20] `NamedEvaluationMaterialization/GroupExpansion.lean` (`73` LOC, L1–73)
  - [x] [21] `NamedEvaluationMaterialization/Successor.lean` (`658` LOC, L1–658)
  - [x] [22] `NamedEvaluationMaterialization.lean` (`671` LOC, L1–671)
  - [x] [23] `NamedRealizationConsumer.lean` (`688` LOC, L1–688)
  - [x] [24] `RegistrationAdmission.lean` (`507` LOC, L1–507)
- **[x] Package 5 — `HydraQueueSQLiteLaws` (11 / 11 manifest files, `4,113` LOC):**
  - [x] [25] `BuildIngress.lean` (`314` LOC, L1–314)
  - [x] [26] `DurableQueue/RegistrationService.lean` (`472` LOC, L1–472)
  - [x] [27] `NamedEvaluationConsumer/Service.lean` (`340` LOC, L1–340)
  - [x] [28] `NamedEvaluationMaterialization/History.lean` (`863` LOC, L1–863)
  - [x] [29] `NamedEvaluationMaterialization/OpenPrefix.lean` (`6` LOC, L1–6)
  - [x] [30] `NamedEvaluationMaterialization/Recovery.lean` (`639` LOC, L1–639)
  - [x] [31] `NamedEvaluationMaterialization/Visit/Core.lean` (`464` LOC, L1–464)
  - [x] [32] `NamedEvaluationMaterialization/Visit.lean` (`678` LOC, L1–678)
  - [x] [33] `NamedRealizationConsumer.lean` (`201` LOC, L1–201)
  - [x] [34] `ReportMaterialization/Streaming.lean` (`6` LOC, L1–6)
  - [x] [35] `ReportMaterializationRuntime.lean` (`130` LOC, L1–130)
- **[x] Package 6 — `HydraQueueLaws` (20 / 20 files, `4,543` LOC):**
  - [x] [36] `BuildIngress/Storage.lean` (`134` LOC, L1–134)
  - [x] [37] `BuildIngress.lean` (`27` LOC, L1–27)
  - [x] [38] `Directory/ExecutorDirectory.lean` (`43` LOC, L1–43)
  - [x] [39] `DurableQueue/HeldDecision.lean` (`277` LOC, L1–277)
  - [x] [40] `DurableQueue/RealizationEnrollment.lean` (`62` LOC, L1–62)
  - [x] [41] `DurableQueue/RegistrationAdmission.lean` (`216` LOC, L1–216)
  - [x] [42] `GroupEvaluationBudget.lean` (`414` LOC, L1–414)
  - [x] [43] `JointRealizationConsumer.lean` (`141` LOC, L1–141)
  - [x] [44] `NamedEvaluationConsumer/JoinedRetry.lean` (`143` LOC, L1–143)
  - [x] [45] `NamedEvaluationMaterialization/OpenPrefix.lean` (`213` LOC, L1–213)
  - [x] [46] `NamedEvaluationMaterialization/Port.lean` (`121` LOC, L1–121)
  - [x] [47] `NamedEvaluationMaterialization/Successor/Reconciliation.lean` (`165` LOC, L1–165)
  - [x] [48] `NamedRealizationConsumer/Port.lean` (`131` LOC, L1–131)
  - [x] [49] `Registry/PositiveDiscovery.lean` (`89` LOC, L1–89)
  - [x] [50] `Registry/RealizationInventory.lean` (`236` LOC, L1–236)
  - [x] [51] `Registry/RemoteJobset.lean` (`102` LOC, L1–102)
  - [x] [52] `Registry/ReportMaterialization/Runtime/Core.lean` (`641` LOC, L1–641)
  - [x] [53] `Registry/ReportMaterialization/Runtime.lean` (`477` LOC, L1–477)
  - [x] [54] `ReportMaterialization/Streaming.lean` (`715` LOC, L1–715)
  - [x] [55] `WorkerDispatch/Projected.lean` (`196` LOC, L1–196)
- **[x] Package 7 — `HydraRegistryRpcLaws` (6 / 6 files, `1,477` LOC):**
  - [x] [56] `JobsetRunRegistry/Grpc.lean` (`262` LOC, L1–262)
  - [x] [57] `JobsetRunRegistry/History.lean` (`406` LOC, L1–406)
  - [x] [58] `JobsetRunRegistry/Inventory.lean` (`197` LOC, L1–197)
  - [x] [59] `JobsetRunRegistry/Observation.lean` (`311` LOC, L1–311)
  - [x] [60] `JobsetRunRegistry/Page.lean` (`228` LOC, L1–228)
  - [x] [61] `SeparateAuthority.lean` (`73` LOC, L1–73)
- **[x] Package 8 — `HydraRegistryShardSQLiteLaws` (5 / 5 files, `2,036` LOC):**
  - [x] [62] `DistributedRefinement.lean` (`163` LOC, L1–163)
  - [x] [63] `ShardAuthority/Recovery.lean` (`715` LOC, L1–715)
  - [x] [64] `ShardAuthority/Refinement/Core.lean` (`437` LOC, L1–437)
  - [x] [65] `ShardAuthority/Refinement.lean` (`463` LOC, L1–463)
  - [x] [66] `ShardAuthority/SQLite.lean` (`258` LOC, L1–258)
- **[x] Package 9 — `HydraRegistryStorageLaws` (1 / 1 file, `282` LOC):**
  - [x] [67] `JobsetTransfer.lean` (`282` LOC, L1–282)
- **[x] Package 10 — `HydraRegistryLaws` (13 / 13 manifest files, `4,510` LOC):**
  - [x] [68] `BatchEnsure.lean` (`135` LOC, L1–135)
  - [x] [69] `Execution/RealizationRegistration.lean` (`196` LOC, L1–196)
  - [x] [70] `Execution/ReleasePolicy.lean` (`325` LOC, L1–325)
  - [x] [71] `Execution/ReleaseValidator.lean` (`401` LOC, L1–401)
  - [x] [72] `GrantRecoveryTrace.lean` (`287` LOC, L1–287)
  - [x] [73] `Protocol/EvaluationRecovery.lean` (`238` LOC, L1–238)
  - [x] [74] `Protocol/JobsetRegistration.lean` (`486` LOC, L1–486)
  - [x] [75] `Protocol/JobsetRegistryRead.lean` (`267` LOC, L1–267)
  - [x] [76] `Protocol/ReportMaterialization.lean` (`588` LOC, L1–588)
  - [x] [77] `ReconciliationTrace.lean` (`254` LOC, L1–254)
  - [x] [78] `RemoteEvaluationWork/NamedCapacity/Settlement.lean` (`418` LOC, L1–418)
  - [x] [79] `StandingEvaluation/Release.lean` (`710` LOC, L1–710)
  - [x] [80] `StandingEvaluation.lean` (`205` LOC, L1–205)

*(Forensic note: `laws_exposure_index.txt` also reveals two tiny files in these directories outside the 80-file manifest — `HydraQueueSQLiteLaws/NamedEvaluationMaterialization/Successor/Reconciliation.lean` and `HydraRegistryLaws/Protocol/JobsetRegistration/Promotion.lean` — while all 80/80 manifest files sum to exactly `23,837` LOC.)*

---

## Top 10 Highest-LOC Proof-Surface & Exposure Collapses in Slice 6 (Disjoint Partition)

All 10 items below are **strictly disjoint** (each file's LOC delta is counted in at most one item; their sum `-14,941` LOC accounts for `98.1%` of the `-15,232` LOC `*Laws` delta, with the remaining `-291` LOC coming from `JobsetTransfer.lean` `-147`, `GrantRecoveryTrace.lean` `-112`, `PositiveDiscovery.lean` `-24`, and `ExecutorDirectory.lean` `-8`):

1. **7-Way Report & Named-Evaluation Materialization Operational Trace Collapse (`6,937 → 2,004` LOC, `-4,933` LOC across 16 files)**
   - **Scope:** `HydraQueueSQLiteLaws/{Visit/Core, Visit, History, Recovery, OpenPrefix, ReportMaterialization/Streaming, ReportMaterializationRuntime}.lean` (`-2,131` LOC), `HydraQueueLaws/{Registry/ReportMaterialization/Runtime/Core, Runtime, ReportMaterialization/Streaming, NamedEvaluationMaterialization/OpenPrefix, Port}.lean` (`-1,437` LOC), `HydraQueuePostgresLaws/{NamedEvaluationMaterialization, NamedEvaluationMaterialization/Successor, GroupExpansion}.lean` (`-997` LOC), and `HydraRegistryLaws/Protocol/ReportMaterialization.lean` (`-368` LOC).
   - **Mechanism:** Report materialization is a pure monoid homomorphism `List Row → Finset JobName × List Intent` composed with `BoundedAllocator.ensureBatch`. Replace 7 overlapping operational state/trace encodings (`OpenPrefix.Offers`, `Streaming.firstRow`/`intents`, `Runtime/Core.registerRows_triple`, `Protocol/ReportMaterialization.Ordered`, SQLite `Confirmed`/`Replay`/`History`/`ReceiptReplay`/`OpenVisit`, and Postgres 45-existential `GroupSelection` + Singleton `Link` vs `GroupLink` clones) with **one** pure stream transducer + **one** idempotent `List.mapM` prefix-recovery theorem + **one** 3-field `CheckpointJournal` storage homomorphism (with Singleton `Link := GroupLink (Fin 1)`).

2. **gRPC Queue & Registry Per-Method / Hand-Rolled Wire Proof Collapse (`2,683 → 745` LOC, `-1,938` LOC across all 11 RPC law files)**
   - **Scope:** `HydraQueueRpcLaws` (5 files, `-931` LOC) and `HydraRegistryRpcLaws` (6 files, `-1,007` LOC).
   - **Mechanism:** Replace 265 LOC of manual `List UInt8` varint/tag roundtrips (`BuildIngress/Grpc.lean`) with `HydraTransport.Proto.ProtoSchema` + `MessageIso`; generalize `HydraTransportLaws.Grpc.Unary` over compression negotiation (`respAlg ∈ [.identity, .gzip]`) to delete `BuildIngress/Served.lean` (`196` LOC); index `JobsetRunRegistry`'s 5 unary RPCs (`Register`, `Lookup`, `Latest`, `Inventory`, `Page`) by a single GADT `Method : Type` over `TypedUnaryRpc` instead of 5 cloned callback/exchange/cut/scope suites; delete `SeparateAuthority.lean` (`73` LOC of `ext=0` 1-line aliases).

3. **SQLite & Postgres Queue Consumer, Enrollment, Admission & Ingress SQL Proof Collapse (`2,939 → 1,010` LOC, `-1,929` LOC across 9 files)**
   - **Scope:** `HydraQueuePostgresLaws/{Cursor, Enrollment, JointRealizationConsumer, NamedEvaluationConsumer, NamedRealizationConsumer, RegistrationAdmission}.lean` (`-1,419` LOC) and `HydraQueueSQLiteLaws/{BuildIngress, NamedEvaluationConsumer/Service, NamedRealizationConsumer}.lean` (`-510` LOC).
   - **Mechanism:** Stop encoding imperative `IO` `do`-blocks and literal SQL strings (`"SELECT 'verified'"`, `SELECT encode(ticket, 'hex') ...`) as 15-to-28-existential `World`-token public predicates; unify `Base`/`PlacementSet` and `Target`/`Group` via `Vector Placement n` (`n = 1` for singletons); relocate 236-LOC pure `JointRealizationConsumer.Projection` out of `postgres-laws`; prove consumer/admission loops once in `HydraQueueLaws` over abstract port homomorphisms (`KeysetScan`, `VerifiedClient`, `RegistrationAdmission.Port`).

4. **Shard-Authority Joint Recovery, `forIn` Range-Probe & Dead Subsystem Collapse (`2,036 → 815` LOC, `-1,221` LOC across all 5 files in `HydraRegistryShardSQLiteLaws`)**
   - **Scope:** `DistributedRefinement.lean` (`-103`), `ShardAuthority/Recovery.lean` (`-425`), `Refinement/Core.lean` (`-262`), `Refinement.lean` (`-298`), `SQLite.lean` (`-133`).
   - **Mechanism:** Delete 150+ LOC of completely dead declarations/private theorems in `Refinement.lean` (`ByteSuffix`, `FrontierCalls`, `CheckpointCall.observed`, `ReportCall.recorded`) and local `guardedVerdict` (`DistributedRefinement.lean`); replace 114-LOC `Lean.Loop.forIn_eq_of_monadTail` strong induction (`checkpoint_probe`) with `List.findSomeM?` over `List.range'`; replace `List.Perm` frontier folds with `Finset.biUnion` (`Mathlib`) and 3-layer inductive log checks (`ScopeCheck`/`CheckedFrom`/`Checked`) with one `List.foldl` product-invariant lift.

5. **Triple-Stacked Allocator Wrappers & Registry Session / Settlement Factoring (`1,860 → 881` LOC, `-979` LOC across 6 files in `HydraRegistryLaws`)**
   - **Scope:** `Protocol/JobsetRegistration.lean` (`-291`), `RemoteEvaluationWork/NamedCapacity/Settlement.lean` (`-223`), `ReconciliationTrace.lean` (`-159`), `Protocol/JobsetRegistryRead.lean` (`-127`), `Execution/RealizationRegistration.lean` (`-101`), `Protocol/EvaluationRecovery.lean` (`-78`).
   - **Mechanism:** Collapse 3 stacked duplicate map-with-allocator machines in `JobsetRegistration.lean` (`Authority.perform`, `Service.perform`, `AllocationHistory.register`) and `RealizationRegistration.lean`'s `toBA`/`ofBA` wrapper into direct `BoundedAllocator.State` instantiations; unify `beginUsing_sent` (10-line `iff` replacing 8 `vcgen` branches), share `"bindingDescriptor"` JSON decoding (replacing 28-line raw `Lean.Json` surgery), and factor `retired`'s 4x nested `all_goals` in `Settlement.lean`; relocate `ReconciliationTrace.lean`'s `Std.Mutex` sweep runner out of `laws` and fold payloads directly over `Protocol.Reconciliation.Path`.

6. **Dead / Unreferenced Proof Subsystems, Theorem-Free Law Modules & Obsolete Shims (`1,373 → 410` LOC, `-963` LOC across 8 files)**
   - **Scope:** `HydraQueueSQLiteLaws/DurableQueue/RegistrationService.lean` (`-377`), `HydraQueueNixLaws/Planning/WorkerLocality/Roster/Selection.lean` (`-135`), `HydraRegistryLaws/BatchEnsure.lean` (`-135`), `HydraQueueLaws/Registry/RemoteJobset.lean` (`-102`), `HydraQueueLaws/Registry/RealizationInventory.lean` (`-101`), `HydraQueueLaws/WorkerDispatch/Projected.lean` (`-81`), `HydraQueueNixLaws/ReportMaterialization/Derivation{,/Query}.lean` (`-32`).
   - **Mechanism:** Delete 320+ LOC of theorem-free `Frame`/`Wins`/`Retry`/`Visit`/`Pins` scaffolding in `RegistrationService.lean:1–356`; delete 120 LOC of unreferenced `private theorem cost` + abandoned `section Price` stubs in `Roster/Selection.lean:60–179`; delete 100%-obsolete `BatchEnsure.lean` (`Unit × Unit`/`ord = 0` legacy wrapper); relocate zero-theorem `RemoteJobset.lean` and `Derivation{,/Query}.lean` out of `*Laws`; delete dead `WorkerDispatch` `issued`/`interval` private theorems and empty `JobsetRegistration.Realization` stub.

7. **Standing Evaluation, Release Validator & Replay `TreeMap` + `VerifiedSeal` Refactor (`1,641 → 725` LOC, `-916` LOC across 4 files in `HydraRegistryLaws`)**
   - **Scope:** `StandingEvaluation/Release.lean` (`-400`), `Execution/ReleaseValidator.lean` (`-261`), `StandingEvaluation.lean` (`-140`), `Execution/ReleasePolicy.lean` (`-115`).
   - **Mechanism:** Delete abandoned `RegistrationResult`/`Registration` (`StandingEvaluation.lean:149–179`, `NO_BP,NO_EXT_PKG,NO_OTHER_FILE | ext=0`); derive plain `Release.Validator := Validator.Joint (fun _ _ => true)` (`-180` LOC clone); replace unsorted `List (K × V)` + `List.Perm` + `Nodup` + `lookup_member` + `Assembly.contains` across `Manifest`, `Destination`, `Preview`, and `Copy` with `Std.TreeMap`; collapse 4 repeated 12-to-14-conjunct theorem walls (`Replay.{checked,complete,winner,delivered}`) into one `VerifiedSeal` structure; relocate executable runtime code to `HydraRegistry`.

8. **Budget Dependent `Subtype` Carrier & Abstract Queue Capability Cleanup (`1,683 → 848` LOC, `-835` LOC across 10 files in `HydraQueueLaws`)**
   - **Scope:** `GroupEvaluationBudget.lean` (`-304`, all 15 public theorems `NO_BP,ext=0`), `DurableQueue/{HeldDecision, RegistrationAdmission, RealizationEnrollment}.lean` (`-205`), `NamedRealizationConsumer/Port.lean` (`-81`), `BuildIngress{,/Storage}.lean` (`-76`), `NamedEvaluationConsumer/JoinedRetry.lean` (`-63`), `NamedEvaluationMaterialization/Successor/Reconciliation.lean` (`-60`), `JointRealizationConsumer.lean` (`-46`).
   - **Mechanism:** Replace 15 surface preservation lemmas over linear-scanned `Array HoldEntry` in `GroupEvaluationBudget.lean` with an immutable config + dependent `Subtype` `{ g : Std.TreeMap GrantId HoldState // FitsPolicy cfg g }` and `Finset String` stage tokens (`Finset.card_le_card`); replace 19-to-21-field SQLite-shaped `Port` records with minimal state-homomorphism interfaces; delete duplicate `HeldDecision.terminal_batch` and dead `Sweep Nat` / `TraceEvent` stubs.

9. **Admission Control Per-Key Dependent Authority Carrier & `Evidenced` Unification (`1,018 → 360` LOC, `-658` LOC across both files in `HydraAdmissionLaws`)**
   - **Scope:** `Registry/DecisionRecovery.lean` (`-486`) and `LiveAdmission.lean` (`-172`).
   - **Mechanism:** Re-index `GrantRecovery.State` as a pointwise dependent per-key carrier `Key → KeyAuthority Op Worker Work` (eliminating 178 LOC of cross-map `authority`/`latest`/`records` coherence case-splits); derive status-only resolution (`Outcome`) as `Evidenced.Decision Unit` (`-165` LOC); remove `Sql.Engine` (`sqliteResolve` vs `postgresResolve`) abstraction-inversion branching and fault-injection mock `interruptAfterCommit` from public admission laws; factor `AdmissionLoop` into a pure pass transducer and delete 13-`World`-token unit test `after_authorization_error`.

10. **Nix 3-Way `TimedLineageBracket` & `PlanPricer` Worker-Locality Unification (`934 → 365` LOC, `-569` LOC across 5 files in `HydraQueueNixLaws`)**
    - **Scope:** `Planning/WorkerLocality/Grouped.lean` (`-219`), `Planning/WorkerLocality.lean` (`-156`), `Planning/WorkerLocality/Roster.lean` (`-107`), `NamedRealizationConsumer/Replay.lean` (`-44`), `DurableQueue/RealizationEligibility.lean` (`-43`).
    - **Mechanism:** Unify 3 cloned `WorkerLocality` stacks (additive per-offer, grouped per-store, and roster-window) around a single polymorphic `TimedLineageBracket` (`clock`/`authority.verify` bracket combinator) and `PlanPricer` (`Inventory.cost` specialization); replace 101-line imperative `List.forIn` loop proof `Grouped.costs_groups` with `Std.TreeMap` fiber grouping + `OptionT IO` `List.mapM`.
