# Stage 1 Deep Denotational & Lean 4.37.1 Derivation Audit — Slice 2 (Control Core: Admission, Queue, Registry)

- **Scope:** `packages/control/admission`, `packages/control/queue`, `packages/control/registry` (excluding `*Laws` packages)
- **Manifest:** `manifest_slice2.txt` (148 files, 26,090 target LOC)
- **Methodology:** 100% full-file line-1-to-EOF audit against Conal Elliott's denotational design rules (`reasoning-and-design-guidance.md`) and pinned Lean 4.37.1 / `Mathlib` / `Batteries` / `Cslib` / `Std` / `Qq` / `deriving` capabilities.

---

## 1. Package Audit: `packages/control/admission` (`core` + `implementations/{grpc,postgres,sqlite}`)

- **Files audited (1–29 of 148):** 29 files, **3,704 LOC** (`core`: 22 files / 2,844 LOC; `implementations`: 7 files / 860 LOC). All 29 files read line 1 to EOF.

### 1.1 Denotational Gaps (Conal Rules 3, 4, 6, 8, 9)

1. **Hidden mutable `IO.Ref` side-channel masquerading as compositional homomorphism (`RetiringAdmission.lean:143–178`):**
   - `RetiringAdmission.runOf` allocates `current : IO.Ref (Option (Projection Op Claimant Descriptor))` (L144) and threads it implicitly through five separate callbacks passed to `LiveAdmission.run`: a monkey-patched `{ journal with pending := ... }` (L145–156), `grantView ledger current` (L157), `inventory` filter (L158–161), `authorize` wrapper (L163–168), `waitNext` clearing `current.set none` (L170–172), and `observe` reading `current.get` (L174–175).
   - **Rule 4 & 5 violation:** Correctness relies on the operational execution order inside `AdmissionLoop.runPass` (`journal.pending` running first to populate `current`, then `inventory`, then `authorize`, then `observe`, then `waitNext` resetting it).
   - **Denotation:** Retirement is a monotone lattice quotient of the two-stage proposal ledger (`TwoStageLedger` extended with a `.retired` absorbing top/tombstone element: `unprepared ≤ pending ≤ {settled r, retired}`). Factoring the pure sweep state transition `reconcileStep : LedgerView → PlanningFrame → (SweepDecision × LedgerDelta)` eliminates `current : IO.Ref` completely.

2. **Operational `HashSet`-mutation loop vs pure set/map transition (`AdmissionLoop.lean:128–186`, `LiveAdmission.lean:124–153`):**
   - `AdmissionLoop.reconcilePass` manually maintains three overlapping `Std.HashSet (UInt64 × UInt64)` sets (`blocked`, `attempted`, `considered`) plus `denied : Array Call` and `observations : Array Observation` across doubly-nested imperative `for` loops interleaved with 5 `IO.checkCanceled` checks.
   - Four files duplicate `Key → UInt64 × UInt64` projection helpers (`AdmissionLoop.lean:82`, `LiveAdmission.lean:72`, `RetiringAdmission.lean:64–66`, `HydraAdmissionSQLite/Subscribers.lean:25–26`) solely because `Hydra.Completion.Key` is not used directly as a map/set key with `Hashable`/`Ord`/`ToJson`/`FromJson`.
   - **Denotation:** A planning pass is an inflationary step (`OrderHom` / `Cslib.LTS`) over `(occupied : Finset Key, denied : Finset Call)` executed by a thin cancelable effect interpreter.

3. **Order-dependent `List`-backed set representation in SQLite CAS (`HydraAdmissionSQLite/Subscribers.lean:33–49, 114–121, 150–162`):**
   - `Snapshot` represents sets of withdrawn subscribers and paid receipts as raw `List IdPair` and `List (IdPair × String)`, using O(n) `List.insert` (`L160`) and byte-exact SQLite CAS `WHERE snapshot = X'{before.encode}'` (`L117`). Two semantically equal subscriber sets with different insertion histories produce distinct `Snapshot` encodings (violating Rule 4: *"Things are equal exactly when their meanings are equal"*).
   - **Denotation:** `Snapshot` is a product in a finite join-semilattice: `(withdrawn : Std.TreeSet Key) × (paid : Std.TreeSet (Key × String)) × (phase : IssuancePhase)`. Canonical `TreeSet` ordering makes representation equality coincide with semantic set equality!

4. **Imperative `IO.Ref` event buffering & hand-assembled stringly JSON telemetry (`AdmissionReport.lean:20–196`):**
   - Uses `planning : IO.Ref (Array Json)` (`L127, 178, 190`) to smuggle planning diagnostics from `Session.observePlanning` to `Session.finish`, and builds JSON via 15 ad-hoc `List (String × Json)` string-concatenation functions (`L26–160`).
   - **Denotation:** A sweep's observation is a pure algebraic value `SweepTelemetry`; JSON rendering is a single `ToJson` homomorphism applied at output time.

### 1.2 Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` Replacements

- **`EvaluationEnrollment/Selection.lean:45–115` & `RemoteEvaluationWork/Descriptor.lean:87–91`:** Hand-rolls `private theorem bind_ok` (`Except` monadic bind inversion, already in `Batteries.Data.Except`) and custom single-element filter characterization (`Unassigned`, `blank`, `select_ok`, `selectGrant_none`, `selectGrant_some`, ~70 LOC), replaceable by `List.filterMap` + `Subsingleton` / unique-witness lemmas from `Batteries.Data.List.Lemmas` / `Mathlib.Data.List.Basic`.
- **`HydraAdmissionSQLite/Subscribers.lean:133–146`:** `appliedEdit` wraps `repeat` with `MonadAttach.attach` to build `{ reply : α // ∃ s t, group.tryEdit change s = .ok (some reply) t }`, and the sole caller `edit` (`L145`) immediately projects `.val`, discarding the proof! Replace with a 4-line `partial`/`repeat` loop (or move any pure invariant onto `change : Snapshot → Snapshot × α`).
- **`ReservationGrantTrace.lean:32–42`:** Uses `private opaque representation : Σ carrier : Type, RunData proposal ≃ carrier := ⟨_, Equiv.refl _⟩` (`Equiv` existential) just to prevent structure literal construction; Lean 4's `module` system already seals `private structure` fields across module boundaries.
- **`Std.TreeSet` / `Std.TreeMap`:** Replace `List IdPair` / `List (Key × String)` in `Subscribers.lean` and `SharedSubscribers.lean:18` (`members : List (Subscriber String String)`), and derive `Hashable, Ord, ToJson, FromJson` on `Completion.Key` to delete all 4 `(UInt64 × UInt64)` adapter projections.

### 1.3 Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)

- **Tagged JSON `deriving` / macro for `AdmissionReport.lean` (`L21–160`):** Defining a typed `ReportEvent` ADT with a uniform tagged-union `ToJson` macro/deriver replaces ~125 LOC of manual `Fields := List (String × Json)` plumbing.
- **Shared `ByteArray` & strict-object JSON codecs (`EvaluationEnrollment.lean:34–45, 81–107` & `RemoteEvaluationWork/Descriptor.lean:133–160`):** Both modules hand-roll `Array Nat` (`< 256`) ↔ `ByteArray` JSON codecs and strict field-whitelist decoders (`["worker", "operation", ...].contains k`). A single `@[strict_json]` deriving handler / `Config` combinator + `ByteArray` JSON newtype eliminates ~75 LOC here (and recurs across `queue`).
- **Unified SQL Journal Row/Query Algebra (`HydraAdmissionPostgres/GrantProposalJournal.lean` + `HydraAdmissionSQLite/GrantProposalJournal.lean`):** Replaces ad-hoc `':'`-concatenated row parsing in Postgres (`L49–69`) and `json_array` parsing in SQLite (`L41–68`) with a single typed schema/codec.

### 1.4 Dependent Types & Total Domains (Conal Rule 11)

- **Untyped `Json → Except String Json` in core enrollment (`EvaluationEnrollment.lean:109–140`):** `expand` accepts raw `Json`, inspects untyped keys (`"evaluationPlacement"`, `"producer"`, `"selections"`), and emits raw `Json.mkObj`. Pushing JSON decoding to the edge and typing `EnrollmentSpec` (using `NonEmptyArray Alternative` and `JournalAuthority.Id`) turns `expand` into a total pure function `EnrollmentSpec → Journal.Attempt → Array OfferedPlacement`.
- **Redundant `requiresAuthority : Bool` + string prefix checks (`RemoteEvaluationWork/Descriptor.lean:20–85`, `RemoteEvaluationWork.lean:45–107`):** `Descriptor` stores `authority : String` alongside `requiresAuthority : Bool` and re-validates `JournalAuthority.valid` and `startsWith JournalAuthority.marker` on every construction/decode, while `Endpoint` and `Checked` already split `.legacy` vs `.bound {id : JournalAuthority.Id}`! Typing `Descriptor.authority` as `AuthorityTarget := .ordinary OrdinaryLabel | .protected JournalAuthority.Id` eliminates `requiresAuthority : Bool`, deletes runtime `if requiresAuthority && !JournalAuthority.valid` branches, and collapses `Checked.bound_of_protected`, `Descriptor.created`, and `roster_created`.
- **Coupled `issued : Bool` + `handoff? : Option Handoff` (`Subscribers.lean:36–38`, `SubscriberController.lean:115–158`):** Replace with a 5-constructor inductive `Issuance := .unissued | .leased | .offered | .begun | .prevented`, making illegal states (`issued = false ∧ handoff? = some .begun`) unrepresentable and removing repeated `unless state.issued` + `let some original := state.handoff?` checks.
- **`Bool` mode tag in `HydraAdmissionSQLite/SharedRealization.lean:21–37`:** `evidencePool ... (subscribers : Bool)` maps a boolean to `"subscribers"` / `"direct"` SQL text; replace with a 2-constructor `PoolMode` index.

### 1.5 Parallel / Monomorphized Implementations

| Parallel / Duplicated Group | Exact Paths & Lines | Duplicated / Boilerplate LOC | Collapse Mechanism |
|---|---|---|---|
| Postgres vs SQLite `GrantProposalJournal` | `HydraAdmissionPostgres/GrantProposalJournal.lean:1–176` (176 LOC) vs `HydraAdmissionSQLite/GrantProposalJournal.lean:1–146` (146 LOC) | ~192 LOC (of 322 LOC) | Shared `SqlGrantProposalJournal` parameterized over a 4-op `SqlDialect` (`execTx`, `blobLit`, `rowSelect`, `scopeFilter`) |
| `RemoteEvaluationWork` vs `NamedCapacity` wrappers & settlement | `RemoteEvaluationWork.lean:151–315` vs `RemoteEvaluationWork/NamedCapacity.lean:18–118` | ~65 LOC | Parameterize `Endpoint`/`Store` runner once by `DescriptorCodec` + optional prelaunch/failure policy hook instead of duplicating `confirm`/`begin`/`settleWith`/`settle` + `observeSeal`/`settleSeal` flow |
| Polymorphic `*Of` vs monomorphic wrappers | `RetiringAdmission.lean:23–45, 131–196` (`EventOf`/`Event`, `SweepOf`/`Sweep`, `runOf`/`run`); `Recoverable.lean:81–116` (`runDecision`/`runClassified`/`runEvidenced`/`runWith`/`runOne`) | ~45 LOC | Default type parameters `(Op : Type := UInt64)` and single `Execution.run` combinator |

### 1.6 Proof-Surface Collapse

- **Pure `AdmissionLoop` + `RetiringLedger` algebra:** Extracting the pure reconciliation step over `TwoStageLedger` + tombstone lattice removes `IO.Ref`, `Std.HashSet`, and `IO.checkCanceled` from the semantic core, collapsing `HydraAdmissionLaws` proofs from imperative monadic loop invariants to pure finite-map/lattice homomorphisms.
- **Dependent `AuthorityTarget` in `Descriptor`:** Eliminates string-prefix boolean reasoning (`Bool.and_eq_true_iff`, `startsWith`) across `Descriptor.lean` (`L92–175`) and `EvaluationEnrollment/Selection.lean` (`L118–226`).

### 1.7 Quantified LOC Table: `packages/control/admission`

| Module / File Group | Current LOC | Target Derived LOC | Net Δ LOC | Primary Derivation / Collapse Mechanism |
|---|---:|---:|---:|---|
| `core/HydraAdmission/AdmissionLoop.lean` | 235 | 145 | -90 | Pure `Finset Key` reconciliation transition + thin cancelable `IO` driver; `Hashable Key` |
| `core/HydraAdmission/AdmissionReport.lean` | 197 | 85 | -112 | Pure `SweepTelemetry` ADT + derived tagged `ToJson` (eliminates `IO.Ref` & manual `Fields`) |
| `core/HydraAdmission/EvaluationEnrollment/{Selection.lean, .lean}` | 381 | 210 | -171 | Typed `EnrollmentSpec` (`NonEmptyArray`, `AuthorityTarget`), `Batteries` list/except lemmas, shared `ByteArray` JSON codec |
| `core/HydraAdmission/{GrantProposalJournal, PreparedGrant, ProposalBatch, Recoverable, ReservationGrantTrace, SweepWake}.lean` | 601 | 430 | -171 | Drop dead `Equiv.refl` opaque wrapper, unify 5 `Recoverable.run*` wrappers, pure 2-state Mealy `SweepWake` |
| `core/HydraAdmission/{LiveAdmission.lean, LiveAdmission/Placement.lean, RetiringAdmission.lean}` | 432 | 270 | -162 | Replace `IO.Ref` side-channel in `RetiringAdmission` with pure tombstone-projected `TwoStageLedger`; drop `*Of` wrappers |
| `core/HydraAdmission/RemoteEvaluationWork/{.lean, Descriptor.lean, FailurePolicy.lean, Quiescence.lean, NamedCapacity/*.lean, NamedCapacity.lean}` | 746 | 483 | -263 | Sum-typed `AuthorityTarget` (drops `requiresAuthority : Bool`), unify `NamedCapacity` wrappers & `settleSuperseded` |
| `core/HydraAdmission/{SharedRealization, SharedSubscribers}.lean` + `implementations/sqlite/{SharedRealization, Subscribers, SubscriberController}.lean` | 720 | 465 | -255 | `Std.TreeSet` canonical `Snapshot` + 5-state `Issuance` inductive + drop dead `MonadAttach` wrapper |
| `implementations/grpc/HydraAdmissionRpc/{RemoteEvaluationWork/Grpc, Shard/Calls}.lean` | 70 | 55 | -15 | Direct `AuthorityTarget` constructor dispatch |
| `implementations/{postgres,sqlite}/.../GrantProposalJournal.lean` | 322 | 130 | -192 | Unified `SqlGrantProposalJournal` over thin `SqlDialect` |
| **Total `packages/control/admission` (29 files)** | **3,704** | **2,273** | **-1,431 (-38.6%)** | |

---

## 2. Package Audit: `packages/control/queue/core` (`HydraQueue`)

- **Files audited (30–68 of 148):** 39 files, **3,938 LOC**. All 39 files read line 1 to EOF.

### 2.1 Denotational Gaps (Conal Rules 3, 4, 6, 8, 9)

1. **O(|Limits| · |Grants|²) flat-array simulation of a lattice-ordered resource monoid (`GroupEvaluationBudget.lean:67–410`):**
   - **Denotation:** Resource demands live in the finitely-supported commutative lattice-ordered monoid `Resource →₀ ℕ` (`Finsupp String Nat` or `Std.TreeMap String Nat`), where independent holds combine by `+` and an atomic takeover pair `(pred, succ)` combines by join `⊔` (`pointwise max`). Active holds form a finite map `Std.TreeMap GrantId HoldState` (where `HoldState := .single Hold | .swapping (pred : Hold) (succ : Hold) (leases : Std.TreeSet String)`), and enrolled lanes form a finite map with pairwise-disjoint closed intervals `Finset.Icc first last`.
   - **Current operational encoding:** Stores `lanes : Array LaneSpec` and `grants : Array HoldEntry` (`L121–127`), keeping released tombstones (`held = false`, `L404–408`) forever in the array. `effectiveDemand` (`L224`) folds over `grants` calling `effectiveEntryDemand` (`L213`), which calls `isEffectiveHold` → `isSupersededBySwap` (`grants.any`, `L199`) and `grants.find?` (`L217`) and `chargeFor` (`demand.foldl`, `L180`) — **quadratic in all historical grants on every `fitsPolicy` check** (`L244–247`, which itself calls `effectiveLaneHeldCount` inside `s.grants.all` — another O(|Grants|²) loop!).
   - Replacing `Array HoldEntry` + `held : Bool` + `swappingFrom : Option UInt64` + `stageTokens : Array String` with `Std.TreeMap` / `Std.TreeSet` and first-class swap states makes `held = false` tombstones unnecessary, eliminates impossible swap chains (`pred.swappingFrom.isSome`) by type structure, and drops 72 LOC of manual `ToJson`/`FromJson` boilerplate (`L88–118, 138–165`).

2. **Second hidden `IO.Ref` side-channel & string-split exception control flow (`DurableQueue/RegistrationAdmission.lean:74–115, 169–184`):**
   - `RegistrationAdmission.runUsing` (`L170–183`) repeats the `RetiringAdmission` anti-pattern: mutating `current : IO.Ref (Option RegistrationPage)` inside `inventory` (`L173`) so `finish : OfferedRefinement` (`L176–179`) can read the side-channeled page and call `advancePage`.
   - Even worse, `guardGrant` (`L99, 108`) signals optimistic contention by throwing `IO.userError "registration authorization changed after reservation"`, and `classifyContention` (`L87–90`) recovers a typed `ContentionReason` by **substring-splitting `err.toString.splitOn optimisticContentionMessage`**! Violates Rules 2, 4, and 11: control-flow domain outcomes must be values in an explicit `Except ContentionReason` sum, never string-matched exception messages.

3. **String-prefix encoding of algebraic output selectors (`DurableQueue/EnrollmentPlacements.lean:18–47`, `NamedEvaluationMaterialization/Joint.lean:45`):**
   - Encodes `OutputSelector` (`.scalar String | .joint (List String)`) into a magic string `"^joint:" ++ (toJson outputs).compress` and reparses it via `startsWith "^joint:"` + `Json.parse` + `Pairwise (· < ·)` inside core enrollment logic. Selection algebra belongs as a typed sum `OutputSelector := .scalar String | .joint { s : Std.TreeSet String // !s.isEmpty }`, confining `"^joint:"` serialization strictly to the wire/SQL boundary.

4. **Ad-hoc record-of-callbacks proliferation (`Ops m` + `Ops.map`) across 7 files:**
   - Nine separate monadic callback records (`WindowCursorM`, `RegistrationSourceM`, `RegistrationReaderM`, `JoinedRetry.Ops`, `JoinedRetry.Apply.Ops`, `Delivery.Ops`, `Delivery.Repair.Ops`, `Successor.Reconciliation.Ops`, `Successor.VisitOps`, `Successor.PollOps`) manually define `Ops.map` natural-transformation lifters (~130 LOC) and duplicate `*M` vs `IO` entry points.
   - `Successor/Reconciliation.lean` (`Ops`, `L9–49`) and `Successor/VisitM.lean` (`PollOps`, `L82–125`) model the **exact same 5-branch successor poll state machine**, explicitly bridged by `PollOps.toReconciliationOps` (`L117–125`).

### 2.2 Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` Replacements

- **`GroupEvaluationBudget.lean`:** `Std.TreeMap GrantId HoldState`, `Std.TreeMap String Nat` (or `Finsupp String Nat` with `Pointwise` `+` and `⊔` from `Mathlib.Data.Finsupp.Order`), `Std.TreeSet String` for `stageTokens`, and `Disjoint (Finset.Icc a.first a.last) (Finset.Icc b.first b.last)` for `rangesDisjoint` (`L255`).
- **`DurableQueue/RegistrationAdmission.lean:141–145`:** `canonicalSystems` (`(systems.qsort (· < ·)).distinct`) → `Std.TreeSet String`.
- **`NamedEvaluationMaterialization/Joint.lean:55–70` & `ReportMaterialization.lean:42–45`:** Manual `Array.qsort` + `List.Nodup` + uniqueness proofs over `outputs : Array (String × Option String)` → `Std.TreeMap String (Option String)` restricted to `Std.TreeSet String`.
- **`Planning/WorkerLocality/Roster.lean:72–135` (`compatible`, `Request.valid`, `consistent`):** 65 LOC of imperative `Id.run` loops with mutable `Std.HashMap`s checking downward-closure of missing store paths and functional consistency of `(claimant ↦ (store, profile))` and `(path ↦ bytes)` → declarative `Std.TreeMap` / `Std.TreeSet` subset & partial-function compatibility predicates (~20 LOC).

### 2.3 Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)

- **Typed `ReportCitation` `deriving ToJson, FromJson` (`RealizationEnrollment.lean:48–88`, `NamedEvaluationMaterialization/Codec.lean:51–67`, `Joint.lean:74–88`, `Successor/Selection.lean:76–93`):** Four modules construct, mutate (`.setObjVal!`), and re-parse untyped JSON citation blobs (`"headlessReport"`, `"jointReport"`, `"firstEvaluation"`, `"managedEvaluation"`, `"predecessorEvaluation"`). One shared typed `CitationEnvelope` struct with `deriving ToJson, FromJson` collapses ~90 LOC of manual JSON manipulation and turns `RealizationEnrollment.Attributed` (`L77–88`) into a direct struct projection.
- **Monadic interface lifter `@[derive_ops_map]` (or `FunctorK` deriving macro):** Automatically derives `.map (f : ∀ {α}, m α → n α)` for all monadic algebra structures (`Delivery.Ops`, `VisitOps`, `PollOps`, `JoinedRetry.Ops`, `WindowCursorM`), deleting ~95 LOC of mechanical field-forwarding boilerplate.
- **Default-omitting `ToJson`/`FromJson` deriving:** Deletes 72 LOC of manual JSON codecs in `GroupEvaluationBudget.lean:88–165`.

### 2.4 Dependent Types & Total Domains (Conal Rule 11)

- **Disjoint evaluation/realization key space (`DurableQueue/RequestRange.lean:15–28`, `ExecutorDirectory.lean:24`, `PlacementSet.lean:152`, `RegistrationPage.lean:133, 150, 158`):** Partitioning `UInt64` at `2^63 - 1` via boolean `isEvaluationRequest` forces repeated runtime range guards (`firstRealization ≤ key.request`). A dependent sum `RequestDomainId := .evaluation { n : UInt64 // 1 ≤ n ∧ n ≤ lastEvaluation } | .realization { n : UInt64 // firstRealization ≤ n }` (`≃ { n : UInt64 // n ≠ 0 }`) makes role confusion unrepresentable.
- **Length-indexed `PagePosition` (`DurableQueue/RegistrationPage.lean:18–26, 98–112`):** Replaces parallel `after : Array UInt64`, `through : Option (Array UInt64)`, and `nextSource : Nat` (plus runtime length/bounds checks at `L103–104`) with `Fin n × Vector SourceCut n` (`n = sources.size`).
- **Redundant parallel array in `ReportMaterialization/Core.lean:202–221, 247–248`:** `scanRows` builds `ordinalByIntent : Array Nat` in lockstep with `validIntents : Array Intent`, even though `Intent.ordinal` already carries the exact `row.ordinal` (`AcceptedReport.intent`, `L114`)!
- **Nonzero port subtype (`NamedRealizationConsumer/Route.lean:14, 19`):** `port : { p : UInt16 // p ≠ 0 }` eliminates repeated `0 < r.port && r.port < UInt16.size` checks across core and gRPC adapters.

### 2.5 Parallel / Monomorphized Implementations

| Parallel / Duplicated Group | Exact Paths & Lines | Duplicated LOC | Collapse Mechanism |
|---|---|---|---|
| Sequential `registerRows`/`step` vs batch `registerRowsBatch`/`stepBatch` | `ReportMaterialization/Core.lean:121–191` vs `195–286` | ~70 LOC | Unify on `stepBatch` (`Registry.ensure` is `ensureBatch #[intent]`), delete `ordinalByIntent` parallel array |
| 6 `HeldRound` wrapper variants (`*Of`, `*WithLog`, plain) | `DurableQueue/HeldRound.lean:33–113` (note `run` `L105–112` copy-pastes `runWithLogOf`!) | ~42 LOC | Single `Grant`, `Source`, `consider`, `run` with default type/logger parameters |
| Copy-pasted `*Of` vs monomorphic `authorizeUsing` & `guardGrant` | `DurableQueue/RegistrationAdmission.lean:51–67, 94–110` | ~25 LOC | Default type parameters `(Op : Type := UInt64)` |
| Duplicate successor polling algebras (`Reconciliation.Ops` vs `PollOps`) | `Successor/Reconciliation.lean:9–50` vs `Successor/VisitM.lean:82–125` | ~38 LOC | Merge into one `Successor.PollOps` + `pollM` |

### 2.6 Proof-Surface Collapse

- **Typed `CitationEnvelope` + `Std.TreeMap` job outputs:** Collapses manual `split at ok` JSON-parsing proofs in `JoinedRetry/Eligibility.lean:35–68` (`verified`), `RealizationEnrollment.lean:119–149` (`exact_offer_iff`), `PlacementSet.lean:118–190`, and `Successor/Selection.lean:114–219` (`proposed`, `registered_iff`, `attributed`, `continued`) by replacing untyped `Json.parse`/`Except.bind` cascades with algebraic constructor equalities.
- **`Finsupp` / `Std.TreeMap` resource algebra in `GroupEvaluationBudget.lean`:** Turns `HydraQueueLaws` resource conservation & swap-saturation proofs (`pred ⊔ succ ≤ limit`) into 2-line `Finset.sum` / lattice inequalities instead of double-`Array.foldl` inductions.

### 2.7 Quantified LOC Table: `packages/control/queue/core`

| Module / File Group | Current LOC | Target Derived LOC | Net Δ LOC | Primary Derivation / Collapse Mechanism |
|---|---:|---:|---:|---|
| `BuildIngress.lean` + `Directory/ExecutorDirectory.lean` | 139 | 115 | -24 | `RequestDomainId` sum dispatch |
| `DurableQueue/Capacity/{Descriptor, Observation, Placements}.lean` + `PinnedRoutes.lean` + `RequestRange.lean` | 153 | 115 | -38 | Typed `RequestDomainId`, shared strict JSON combinators |
| `DurableQueue/{Cursor, HeldRound, EnrollmentPlacements, RealizationEnrollment, RegistrationAdmission, RegistrationBinding, RegistrationPage}.lean` | 820 | 535 | -285 | Collapse 6 `HeldRound` & 4 `RegistrationAdmission` wrappers, typed `Except ContentionReason` (no string-split), eliminate `IO.Ref` page channel, `Vector`/`Fin` `PagePosition`, typed `OutputSelector` & `CitationEnvelope` |
| `GroupEvaluationBudget.lean` | 410 | 215 | -195 | `Std.TreeMap GrantId HoldState` + `Std.TreeMap String Nat` lattice-monoid demand + derived JSON (drops 72 LOC manual JSON & O(N²) scans) |
| `JointRealizationConsumer.lean` + `NamedRealizationConsumer/{.lean, Route.lean}` + `NamedPlacement/{.lean, Codec.lean}` | 327 | 265 | -62 | Nonzero `UInt16` port subtype, shared `ReservationIdentity` lineage check |
| `NamedEvaluationConsumer/{.lean, Route.lean, JoinedRetry.lean, JoinedRetry/Apply.lean, JoinedRetry/Eligibility.lean}` | 448 | 310 | -138 | `@[derive_ops_map]` callback lifter, typed enrollment config (replaces raw JSON proof in `Eligibility.verified`), unify replacement descriptor builder (`Intent.successor` vs `prepareReplacement`) |
| `NamedEvaluationMaterialization/{Checkpoint, Codec, Delivery, Joint, PlacementSet, Selection, Successor/*}.lean` | 1,056 | 730 | -326 | Merge `Reconciliation.Ops` & `PollOps`, `@[derive_ops_map]`, typed `CitationEnvelope`, `Std.TreeMap` outputs in `Joint.project` |
| `Planning/WorkerLocality/{Config, Observation, Roster}.lean` | 196 | 135 | -61 | Declarative `Std.TreeMap`/`Std.TreeSet` closure & consistency predicates in `Roster.lean` |
| `ReportMaterialization/{Core.lean, .lean}` | 389 | 275 | -114 | Delete duplicate `registerRows`/`step` in favor of `stepBatch`, drop redundant `ordinalByIntent` parallel array, `Std.TreeMap` `observeJob` |
| **Total `packages/control/queue/core` (39 files)** | **3,938** | **2,695** | **-1,243 (-31.6%)** | |

---

## 3. Package Audit: `packages/control/queue/implementations/{grpc,nix}` (`HydraQueueRpc`, `HydraQueueNix`)

- **Files audited (69–82 of 148):** 14 files, **1,390 LOC** (`grpc`: 5 files / 549 LOC; `nix`: 9 files / 841 LOC). All 14 files read line 1 to EOF.

### 3.1 Denotational Gaps (Conal Rules 3, 4, 6, 8, 9)

1. **Three-way manual Protobuf bit-twiddling with raw decimal wire tags (`HydraQueueRpc/BuildIngress/{Wire.lean, Receive.lean, .lean}`):**
   - `Wire.lean:18–37` hand-encodes varint tags; `BuildIngress.lean:24–95` hand-decodes server requests and hand-encodes `Observation` replies; and `Receive.lean:20–134` implements a **second, completely independent raw `List UInt8` parser** matching magic wire tag integers (`[26, 0]`, `[34, 0]`, `[42, 0]`, `18 :: _ :: 8 :: rest`, `takeScalar 8`, `takeScalar 16`, `takeScalar 24`, `[18, 0]`, `[50, 0]`)!
   - **Rule 4 & 8 violation:** Wire format is a bijective partial isomorphism (`Equiv` / `Prism` between domain types `Identity`, `Build`, `Result`, `Observation` and canonical protobuf bytes). Writing three separate untyped encoders/decoders invites silent tag/field drift instead of deriving both directions from one schema.

2. **Linked-list closure accumulation for finite maps & repeated monotonic-clock plumbing (`HydraQueueNix/Planning/WorkerLocality{.lean, /Grouped.lean, /Roster/Refine.lean}`):**
   - `WorkerLocality.probe` (`WorkerLocality.lean:90–103`) builds `Locality.Estimate` by nesting closures `fun choice => if choice = key then some bytes else tail choice` — turning map lookup into O(N) closure chain traversal (and O(N²) inside `Grouped.consistent`, `Grouped.lean:41–50`). Replace with `Std.TreeMap Snapshot.Selection Nat`.
   - All three locality refiners (`WorkerLocality.lean:122–138`, `Grouped.lean:64–114`, `Roster/Refine.lean:85–120`, plus `Roster.lean:150–159` in core) repeat manual `let t ← clock; unless prev ≤ t && t < deadline do return none/.unavailable` guards (~65 LOC). A 10-line `DeadlineT` monad transformer (`StateT Nat (ReaderT Nat (OptionT IO))`) enforces monotone clock progression and deadline bounds compositionally in one place.

3. **`IO`-polluted pure unary frame decoding forcing `MonadAttach` `RealWorld` existentials (`HydraQueueRpc/BuildIngress/Receive.lean:208–247`):**
   - `Received.checked` carries `∃ u v reply, unaryResult limit response u = .ok reply v ∧ ...` via `MonadAttach.attach` solely because `HydraTransport.Grpc.unaryResult` runs in `IO` instead of `Except String`. A pure `unaryDecode : Nat → H2.Response → Except String Grpc.CallResult` eliminates `MonadAttach` and `IO.RealWorld` witnesses completely.

### 3.2 Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` Replacements

- **`Std.TreeMap` / `Std.TreeSet`:** Replace nested closure `Locality.Estimate` (`WorkerLocality.lean:102`), linear `rows.val.find?` inside `Roster/Refine.lean:54–65` (`price`), and mutable `Std.HashMap`/`Std.HashSet` validation loops in `RealizationEligibility/Config.lean:67–97` and `Grouped.lean:41–50`.

### 3.3 Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)

- **Compile-time `ProtoCodec` / `MessageIso` derivation (`Qq` / `deriving`):** Deriving canonical protobuf encode/decode for `Scope`, `Identity`, `Build`, `Grant`, `Result`, and `Observation` collapses `BuildIngress/Wire.lean`, `BuildIngress.lean:24–100`, and `BuildIngress/Receive.lean:20–134` from **229 LOC → ~45 LOC** (-184 LOC) while generating roundtrip theorems automatically.
- **Strict JSON field-whitelist `deriving`:** Replaces manual `for (key, _) in object.toList do unless key == ...` loops in `RealizationEligibility/Registration.lean:29–31` and `RealizationEligibility.lean:38–40`.

### 3.4 Dependent Types & Total Domains (Conal Rule 11)

- **Divergent duplicate `StoreUri` string predicates (`RealizationEligibility/Config.lean:58–60` vs `NamedPlacement/Offer.lean:18–20`):** `supportedStore` checks `!store.contains '\x00'` while `validStore` omits the NUL-byte check! Extract one `ProvisionedStoreUri` subtype in `HydraNixApi`.
- **Fake `"selection.drv"` dry-run validation (`NamedPlacement/Offer.lean:49–55`):** `NamedPlacement.validate` fabricates a dummy `Iets.Job` (`storeDir / "selection.drv"`) just to call `encodeOffer` for validation. Typing `NamedPlacement` with `ProfileKey`, `ProvisionedStoreUri`, and `ResourceDemand` validates statically without dummy data.

### 3.5 Parallel / Monomorphized Implementations

| Parallel / Duplicated Group | Exact Paths & Lines | Duplicated LOC | Collapse Mechanism |
|---|---|---|---|
| Server vs Client Protobuf codecs for `BuildIngress` | `HydraQueueRpc/BuildIngress.lean:24–100` vs `BuildIngress/Receive.lean:20–134` + `Wire.lean:1–38` | ~184 LOC | Single `deriving ProtoCodec` / declarative `MessageIso` schema |
| Copy-pasted `Policy.allows` vs `Policy.allowsWithLog` | `HydraQueueNix/DurableQueue/RealizationEligibility.lean:83–114` | ~15 LOC | Default parameter `(log : String → IO Unit := IO.eprintln)` |
| Repeated monotonic clock/deadline guards across 3 locality refiners | `WorkerLocality.lean:90–138`, `Grouped.lean:64–114`, `Roster/Refine.lean:85–120` | ~55 LOC | Shared `DeadlineT` monad transformer |

### 3.6 Proof-Surface Collapse

- Pure `unaryDecode` + derived `ProtoCodec` makes `BuildIngress.Native.Received` witnesses pure data equalities (`decode payload = .ok reply`) with zero `IO.RealWorld` tokens.

### 3.7 Quantified LOC Table: `packages/control/queue/implementations/{grpc,nix}`

| Module / File Group | Current LOC | Target Derived LOC | Net Δ LOC | Primary Derivation / Collapse Mechanism |
|---|---:|---:|---:|---|
| `implementations/grpc/HydraQueueRpc/BuildIngress/{Wire, Correlation, Receive, .lean}` | 521 | 295 | -226 | Declarative/derived `ProtoCodec` (-184 LOC) + pure `unaryDecode` (no `MonadAttach`) |
| `implementations/grpc/HydraQueueRpc/Planning/WorkerLocality.lean` | 28 | 20 | -8 | Nonzero `UInt16` port subtype on `Route` |
| `implementations/nix/HydraQueueNix/DurableQueue/RealizationEligibility/{Config, Registration, .lean}` | 277 | 205 | -72 | Shared `ProvisionedStoreUri` subtype, strict JSON deriving, collapse `allows`/`allowsWithLog` |
| `implementations/nix/HydraQueueNix/NamedPlacement/{Joint, Offer}.lean` | 116 | 85 | -31 | Typed `ProvisionedStoreUri` & `ProfileKey` (drops dummy `"selection.drv"` dry-run) |
| `implementations/nix/HydraQueueNix/Planning/WorkerLocality/{.lean, Grouped.lean, Roster.lean, Roster/Refine.lean}` | 448 | 315 | -133 | `DeadlineT` clock/deadline monad + `Std.TreeMap` `Locality.Estimate` & indexed roster pricing |
| **Total `queue/implementations/{grpc,nix}` (14 files)** | **1,390** | **920** | **-470 (-33.8%)** | |

---

## 4. Package Audit: `packages/control/queue/implementations/postgres` (`HydraQueuePostgres`)

- **Files audited (83–108 of 148):** 26 files, **9,937 LOC** (38.1% of all LOC in Slice 2!). Every file read line 1 to EOF (including continuation windows `801–918` of `GroupEvaluationBudget.lean` and `801–805` of `Successor/Settlement.lean`).

### 4.1 Denotational Gaps (Conal Rules 2, 3, 4, 6, 7, 8, 9)

1. **550+ LOC unverified PL/pgSQL re-implementation of an already-pure Lean state machine under a global singleton `FOR UPDATE` lock (`HydraQueuePostgres/GroupEvaluationBudget.lean:133–815`):**
   - `HydraQueue/GroupEvaluationBudget.lean` already defines the pure transition algebra (`State.enrollLane`, `State.acquire`, `State.beginSwap`, `State.completeSwap`, `State.cancelSwap`, `State.release`, `effectiveDemand`, `State.fitsPolicy`).
   - Instead of interpreting that pure state machine against PostgreSQL, `HydraQueuePostgres/GroupEvaluationBudget.lean` **rewrites the entire algorithm in raw string-interpolated PL/pgSQL**: a 50-line nested JSONB subquery `effectiveDemandViolationSql` (`L143–192`), PL/pgSQL `RAISE EXCEPTION 'hydra_group_budget_saturated'` caught by `WHEN OTHERS THEN IF SQLERRM = ...` (`L461–475`, `L529–533`) + `set_config('hydra.gep_acq_result', ...)` session-GUC return channels, and two overlapping swap-finalizers (`completeTakeoverSwap` `L546–569` and `completeTakeoverSwapWith` `L576–626`).
   - **Crucial architectural fact:** Every single write transaction in `GroupEvaluationBudget.Postgres` *already* serializes on `PERFORM 1 FROM {table}.group_evaluation_pool WHERE singleton FOR UPDATE;` (`L134`)! Under that singleton lock, loading the active pool/grant state, running the pure verified Lean transition function, and writing the resulting row mutation in one transaction has identical concurrency/locking behavior while deleting ~550 LOC of unverified PL/pgSQL and closing the semantic gap between `HydraQueueLaws` and SQL execution!

2. **English-prose substring matching on `IO.Error.toString` driving automatic failover & contention decisions:**
   - `NamedEvaluationMaterialization/Successor/Poll.lean:123–133, 155–160, 181–215` (`isOriginalUnreachable` + `sawUnreachable : IO.Ref Bool`): lowercases `err.toString` and tests `!lower.contains "postgresql" && (lower.contains "unavailable" || lower.contains "eof" || lower.contains "failed managed report lookup" || ...)` to decide whether to trigger automatic failover (`AutoRoute.reserveInFlight`)!
   - `Reconciler/Runtime.lean:36–39` (`isCheckpointContention`): splits `cause.toString` on `"stale or unauthorized checkpoint"` and `"changed pending selection"`.
   - `NamedEvaluationMaterialization/Successor.lean:472`: `catch e => if e.toString == "missing successor transfer" then pure false else throw e`.
   - **Rule 2, 4, 11 violation:** Distributed failover and concurrency classification must branch on a typed error algebra (`Except (ReconcileError ε)` separating `.sql`, `.evaluatorUnreachable`, `.checkpointContention`, `.invariantViolation`), never substring matching on human-facing strings or hidden `IO.Ref Bool` flags.

3. **Recursive untyped JSON string search-and-replace on serialized cursor keys (`NamedEvaluationMaterialization/GroupExpansion.lean:288–322, 495–520`):**
   - `replaceJsonStr` and `containsJsonStr` parse `trigger_cursor.scope` as untyped `Json`, recursively walk arrays/strings replacing `oldPolicyHex` with `newPolicyHex`, and fail if replacement count ≠ 1. This exists only because `Roster.lean:44–49, 190` serializes cursor scopes as anonymous JSON tuples `("scheduled-trigger-group-v1", ...)`. A typed `TriggerCursorScope` structure (`deriving FromJson, ToJson`) reduces migration to `{ key with policy := newHex }` (1 line, total).

4. **Multi-read READ COMMITTED retry loops instead of atomic snapshot transactions (`NamedEvaluationMaterialization/Scheduled.lean:345–399`):**
   - `observeLiveTransfer` re-queries `loadRows`, `selectionStatus`, and `pendingSelection` up to three times to work around READ COMMITTED skew across separate statements. Executing the read in a single `REPEATABLE READ READ ONLY` transaction (or single SQL CTE) observes a consistent cut in one query (-40 LOC).

### 4.2 Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` Replacements

- **`GroupExpansion.lean:94–153`:** `sortLimits`, association-list `lookupOldCharge`, `reindexChargeVector`, and the two duplicate `if !allowNewResourceNames` / `else` branches of `validateLimitsExpansionWith` (`L117–146`) are simply finite-map inclusion and monotone pointwise inequality `oldMap ≤ newMap` over `Std.TreeMap String Nat` (with `oldMap.keys = newMap.keys` when `!allowNewResourceNames`), collapsing 60 LOC → 18 LOC.
- **`RegistrationAdmission/ManagedWarm.lean:307–356`:** Uses `Std.HashMap (UInt64 × UInt64) (Task ...)` with manual `keyPair := (call.key.request, call.key.generation)`; deriving `Hashable, Ord` on `Completion.Key` removes tuple unpacking.

### 4.3 Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)

- **`deriving FromJson` instead of manual field decoders:** `ManagedObservation.lean:245–274` writes `ObservationDiagnostic` (12 fields) and a 15-line manual `decodeDiagnostic` instead of `deriving FromJson`; `GroupExpansion.lean:61–66` writes a manual `FromJson Config` just for default `allowNewResourceNames : Bool := false`.
- **Typed `PgRow` / JSON-row query combinator:** Across 11 files (`Cursor.lean:155`, `HeldRound.lean:56`, `Retry.lean:43`, `Observation.lean:152`, `Settlement.lean:229, 405, 590, 631`, `Successor.lean:415, 513`), queries format results via `concat(a, ':', b, ':', encode(c, 'hex'))` and parse via `reply.splitOn ":"`. Using `json_build_array` + typed `FromJson` tuple/struct decoding uniformly eliminates ~140 LOC of custom `splitOn ":"` parsers.
- **Delete trivial pass-through alias blocks:** `Cursor.lean:11–44` (14 1-line aliases to `Hydra.Sql.*`), `HeldRound.lean:77–94` (6 pass-throughs to `PostgresCursor.*`), and `Roster.lean:87–91, 134–138, 169, 193–202` (11 pass-throughs to `Traversal.*`).

### 4.4 Dependent Types & Total Domains (Conal Rule 11)

- **Replace `grouped : Bool` with a sum + typeclass (`ManagedWarm.lean:41–63`):** `Transfer (grouped : Bool)` branches on raw `Bool` at runtime (`if grouped then ...`, `match grouped, l with`). An explicit mode index `TransferCardinality` (`single | grouped`) with a typeclass `TransferSemantics mode` makes mode-specific evidence/enrollment handling compositional and eliminates parallel `*` vs `*Group` functions.
- **`Token32` & nonzero `Port` subtypes (`Reconciler/Config.lean:24–35, 58, 81, 131, 172`):** Replaces repeated `nextToken : Array Nat` + `size == 32 && all (· < 256)` and `0 < port && port < UInt16.size` runtime checks.

### 4.5 Parallel / Monomorphized Implementations

| Parallel / Duplicated Group | Exact Paths & Lines | Duplicated LOC | Collapse Mechanism |
|---|---|---|---|
| Pure `GroupEvaluationBudget.State` vs Postgres PL/pgSQL re-implementation | `HydraQueue/GroupEvaluationBudget.lean:178–410` vs `HydraQueuePostgres/GroupEvaluationBudget.lean:143–675` | ~550 LOC | Run verified pure `GroupEvaluationBudget.State` transitions in Lean inside the existing `FOR UPDATE` singleton pool transaction |
| Singleton (`Link`) vs Grouped (`GroupLink`) materialization, reconciliation, roster, observation & selection | `ManagedWarm.lean:135–409`, `Reconcile.lean:82–699`, `Roster.lean:29–203`, `Scheduled.lean:151–435`, `Successor/Selection.lean:100–344`, `Successor/Observation.lean:39–257`, `Successor/Poll.lean:48–208`, `RegistrationAdmission/ManagedWarm.lean:33–454` | ~1,350 LOC | Unify via `TransferSemantics` over `Transfer mode` (treating singleton as 1-placement roster + v1 wire-tag dictionary) |
| 3× Predecessor fence/quiescence & retirement/abandonment + 2× deterministic `"auto-successor-v1"` derivation | `NamedEvaluationConsumer/Retry.lean:240–308` vs `Successor/Settlement.lean:245–526` (`confirmGrantJournalEvidence`, `retirePredecessorGroup`, `disposeAbandonedPredecessor`); `Successor.lean:497–523` vs `Settlement.lean:585–599` | ~380 LOC | Extract single `confirmPredecessorQuiescence`, single `deriveDeterministicSuccessor`, and unified `retireOrDisposePredecessor` |
| 3× Managed realization replanning flows (`retireTarget`, `retireAndReplanConditional`, `replanQuiesced`) | `RegistrationAdmission/ManagedWarm.lean:500–747` | ~140 LOC | Single parameterized `atomicTurnoverAndReplan` helper |
| Duplicate recursive `group_migrations` CTE walks (`resolveRuleForItem?` vs `historicalChain`) | `NamedEvaluationMaterialization/GroupExpansion.lean:580–658` | ~45 LOC | Single ` verifiedMigrationChain` query helper |

### 4.6 Proof-Surface Collapse

- Executing pure `GroupEvaluationBudget.State` transitions under the PostgreSQL `FOR UPDATE` singleton lock directly connects `HydraQueueLaws`'s budget theorems to production PostgreSQL mutations with **zero unverified PL/pgSQL translation gap**.
- Unifying `Link` and `GroupLink` halves the number of reconciliation, repair, and observation entrypoints requiring separate law/integration coverage.

### 4.7 Quantified LOC Table: `packages/control/queue/implementations/postgres`

| Module / File Group | Current LOC | Target Derived LOC | Net Δ LOC | Primary Derivation / Collapse Mechanism |
|---|---:|---:|---:|---|
| `Cursor.lean` + `HeldRound.lean` + `RegistrationPage.lean` + `Enrollment.lean` | 553 | 355 | -198 | Delete `PostgresSql`/`HeldRound` pass-through aliases, typed JSON cursor framing |
| `GroupEvaluationBudget.lean` | 918 | 340 | -578 | Interpret pure `GroupEvaluationBudget.State` under `FOR UPDATE` pool lock; merge `completeTakeoverSwap*` |
| `NamedEvaluationConsumer{.lean, /Retry.lean}` | 439 | 285 | -154 | Share journal fence/quiescence verifier, typed JSON row queries |
| `NamedEvaluationMaterialization{.lean, /Early.lean, /ManagedWarm.lean, /Scheduled.lean, /Reconcile.lean, /Roster.lean}` | 2,341 | 1,390 | -951 | Unify `Link` & `GroupLink` via `TransferSemantics`, `REPEATABLE READ` snapshot in `observeLiveTransfer`, drop `Roster` pass-throughs |
| `NamedEvaluationMaterialization/GroupExpansion.lean` | 782 | 470 | -312 | Typed `TriggerCursorScope` (drops `replaceJsonStr`), `Std.TreeMap` limit expansion, single recursive CTE helper |
| `NamedEvaluationMaterialization/Successor{.lean, /Selection.lean, /Observation.lean, /Poll.lean, /Settlement.lean}` | 2,153 | 1,260 | -893 | Unify `Link`/`GroupLink` selection/observation/poll, deduplicate `"auto-successor-v1"` & predecessor retirement/disposal, typed `ReconcileError` (drops string-matched `isOriginalUnreachable` + `IO.Ref`) |
| `NamedRealizationConsumer{.lean, /ManagedWarm.lean, /ManagedObservation.lean}` | 920 | 645 | -275 | `deriving FromJson` on `ObservationDiagnostic`, shared `WorkerDispatch` advance/retire combinators |
| `RegistrationAdmission{.lean, /ManagedWarm.lean}` | 1,292 | 820 | -472 | Unify single `Target` & `Group`, collapse 3 `Replan` workflows, `Hashable Key` |
| `Reconciler/{Config, Runtime}.lean` | 539 | 365 | -174 | `Token32` & nonzero `UInt16` subtypes, typed contention error sum |
| **Total `queue/implementations/postgres` (26 files)** | **9,937** | **5,930** | **-4,007 (-40.3%)** | |

---

## 5. Package Audit: `packages/control/queue/implementations/sqlite` (`HydraQueueSQLite`) & Cross-Backend `queue` Synthesis

- **Files audited (109–126 of 148):** 18 files, **2,899 LOC**. All 18 files read line 1 to EOF.
- **Cumulative `packages/control/queue` total (Files 30–126):** **97 files, 18,164 LOC**.

### 5.1 Denotational Gaps (Conal Rules 3, 4, 6, 8, 9)

1. **Eight coordinated mutable `IO.Ref` cells smuggling per-sweep state in `DurableQueue.run` (`HydraQueueSQLite/DurableQueue.lean:328–425`):**
   - `DurableQueue.run` allocates **eight** mutable `IO.Ref` cells (`page`, `pageAdvanced`, `reportedEnd`, `tick`, `pending` inside `recorder`, `failed`, `observed`, `sweepPlanner` at `L328–329, 344, 350`) shared implicitly across `inventory`, `planner`, `refine`, `observePlanning`, `observe`, and `waitNext` (which manually resets five of them on every wake at `L392`)!
   - **Root cause & denotation:** `AdmissionLoop.runPass` lacks an explicit per-sweep state type parameter `SweepCtx` (`beginSweep : Nat → IO (SweepCtx × PlanningPass)` → `endSweep : SweepCtx → Array Observation → IO Next`). Threading `SweepCtx` explicitly as a value eliminates all 8 `IO.Ref`s in `DurableQueue.lean` (as well as the hidden `IO.Ref`s in `RegistrationAdmission.lean`, `RetiringAdmission.lean`, and `AdmissionReport.lean`).

2. **Backend-agnostic forecast refinement & planner combinators buried inside the SQLite adapter (`HydraQueueSQLite/DurableQueue.lean:50–170`):**
   - `ForecastResource`, `ForecastCharge`, `ForecastInput`, `readForecast`, `compareForecast`, `refineForecastAt`, `withForecast`, `planLocal`, and `OpenRemotePlanner` (120 LOC) contain zero SQLite logic and belong in `HydraPlanning` / `HydraQueue`.

3. **Ununified SQLite vs PostgreSQL checkpoint journal & cursor interfaces (`NamedEvaluationMaterialization/Journal.lean` vs `HydraQueuePostgres/NamedEvaluationMaterialization.lean`):**
   - Both backends implement the exact same report checkpoint state machine (pinned `report_policy`, `report_cursor` frontier + optional terminal seal, accepted pending page/ticket, consecutive `report_rows` with name index, `accept` → child registration → `append`/`finish` → `readback`), yet `SQLite.Journal` (`Journal.lean:72–103`) is private to `HydraQueueSQLite` while `HydraQueuePostgres` exposes free functions over `Scope`. Extracting one pure `ReportCheckpoint` transition model + backend-neutral `CheckpointStore` algebra eliminates duplicated validation/range-checking code (`Journal.lean:288–337` vs `HydraQueuePostgres/NamedEvaluationMaterialization.lean:94–107`, `Checkpoint.lean:88–142`).

### 5.2 Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` Replacements

- **`DurableQueue.lean:384`:** Fair alternation `(first.toList.zipWithAll (·.toList ++ ·.toList) second.toList).flatten.toArray` converting `Array → List → List (Option _ → List _) → List → Array` on every sweep; direct `Std`/Batteries array interleave avoids 4 intermediate list allocations.
- **`DurableQueue/ProposalFile.lean:37–41` & `DurableQueue.lean:190–200`:** Manual `(UInt64 × UInt64)` and `(UInt64 × UInt64 × UInt64)` tuple projections into `Std.HashSet` / `Std.HashMap` → derive `Hashable, Ord` on `Key` and `(Key × UInt64)`.

### 5.3 Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)

- **Strict-field `FromJson` deriving vs fragile `obj.size == N` checks (`BuildIngress/Read.lean:71–80`, `BuildIngress.lean:46`, `DurableQueue/Config.lean:20–31, 47–57, 108–129`):**
  - `BuildIngress/Read.lean:71–80` parses `Target` with `fromJson?` and then manually counts JSON object keys (`rootFields.size == 3`, `fields.size == (if ... then 7 else 6)`, `pObj.size == 7`, `(← d.getObj?).size == 2`)! Using a strict-schema `@[strict_json]` deriver (or `Hydra.Config.SchemaObj`) deletes ~75 LOC of manual key-counting and custom `FromJson` instances across `BuildIngress` and `DurableQueue/Config.lean`.

### 5.4 Dependent Types & Total Domains (Conal Rule 11)

- **Illegal-state `Option` product explosion in `DurableQueue.Config` (`DurableQueue/Config.lean:60–106`, `DurableQueue.lean:226–295`):**
  1. `slots : Nat := 0` vs `resourceLimits : Option (Array Limit)` + unit-only `withdrawals` vs named-only `realizationEligibility`, `proposalDirectory`, `executorDirectory`: currently guarded by 6 runtime `ensure` checks (`DurableQueue.lean:272–285, 342`). Typing `CapacityConfig := .unit Slots (Option Withdrawals) | .named (NonEmptyArray Limit) NamedOptions` makes every cross-mode misconfiguration statically unrepresentable!
  2. `forecast`, `recordingForecast`, `localityForecast`, `workerLocality`: 4 mutually-exclusive `Option` fields guarded by 4 runtime `ensure` checks in `selectLiveComparison` (`L226–248`) → single 5-constructor sum `PlacementComparison`.
- **Mutually-exclusive `nextAttempt` vs `nextAt` in `Replacement` (`NamedEvaluationConsumer.lean:177–197`):** Replace dual `Option` fields + runtime `throw "provide exactly one of nextAttempt or nextAt"` with `ReplacementTarget := .sameJournal UInt64 | .transfer String UInt64`.

### 5.5 Parallel / Monomorphized Implementations (Within `HydraQueueSQLite` & Across SQLite/Postgres)

| Parallel / Duplicated Group | Exact Paths & Lines | Duplicated LOC | Collapse Mechanism |
|---|---|---|---|
| Dead `advance` duplicate of `advanceBatch` | `HydraQueueSQLite/NamedEvaluationMaterialization.lean:231–235` | 5 LOC (100% dead) | Delete unused `advance` and `register` callback parameter on `advanceUsing` (`L202`) |
| SQLite vs Postgres Joined-Retry CLI command & collision check | `HydraQueueSQLite/NamedEvaluationConsumer.lean:169–308` vs `HydraQueuePostgres/NamedEvaluationConsumer/Retry.lean:35–55` + `Reconciler/Config.lean:48–97` | ~95 LOC | Share `JoinedRetry.Command` JSON schema, `matchesSeal`, and `Token32` validation in `HydraQueue/NamedEvaluationConsumer/JoinedRetry` |
| SQLite vs Postgres `WindowCursor`, `HeldRound`, & `RegistrationIdentity` | `HydraQueueSQLite/DurableQueue/{Cursor, HeldRound, Identity, Pins/Core}.lean` (355 LOC) vs `HydraQueuePostgres/{Cursor, HeldRound}.lean` + `RegistrationAdmission.lean:328–475` (458 LOC) | ~240 LOC | Shared `SqlCursor`, `SqlHeldRound`, and `SqlRegistrationIdentity` over thin SQL dialect |
| SQLite vs Postgres Report Checkpoint validation & range readback | `HydraQueueSQLite/NamedEvaluationMaterialization/Journal.lean:245–338` vs `HydraQueuePostgres/NamedEvaluationMaterialization.lean:94–107, 250–334` | ~130 LOC | Reuse `HydraQueue.NamedEvaluationMaterialization.Checkpoint` (`Position`, `Range.valid`, `Range.matchesAt`) in SQLite instead of redefining `SQLite.Position` (`Journal.lean:23`) and `checkRange` (`Journal.lean:274`)! |

### 5.6 Proof-Surface Collapse

- Reusing `NamedEvaluationMaterialization.Checkpoint` (`Position`, `Range.valid`, `Range.matchesAt`, which *already* carries proved theorems `Range.markerOnly` and `Range.retained` in `HydraQueue`!) inside `HydraQueueSQLite/NamedEvaluationMaterialization/Journal.lean` immediately transfers `Checkpoint`'s theorems to SQLite and deletes duplicate `SQLite.Position`, `checkRange`, `validateMarker`, and `validatePage`.
- Replacing the 8 `IO.Ref` cells in `DurableQueue.run` with an explicit `SweepCtx` parameter in `AdmissionLoop` turns sweep lifecycle properties into pure state-passing invariants.

### 5.7 Quantified LOC Table: `packages/control/queue/implementations/sqlite` & Full `queue` Summary

| Module / File Group | Current LOC | Target Derived LOC | Net Δ LOC | Primary Derivation / Collapse Mechanism |
|---|---:|---:|---:|---|
| `BuildIngress/{Read.lean, .lean}` | 259 | 185 | -74 | Strict JSON `deriving` (drops manual `.size == N` checks) |
| `DurableQueue/{Capacity, Config, Cursor, HeldRound, Identity, Pins/Core, Pins, ProposalFile, Selection}.lean` | 741 | 510 | -231 | Sum-typed `CapacityConfig` & `PlacementComparison`, strict JSON `deriving`, shared `SqlCursor`/`SqlRegistrationIdentity`, `Hashable Key` |
| `DurableQueue.lean` | 437 | 280 | -157 | Explicit `SweepCtx` in `AdmissionLoop` (eliminates 8 `IO.Ref`s), sum-typed config (eliminates cross-field runtime `ensure`s) |
| `JointRealizationConsumer.lean` + `NamedRealizationConsumer.lean` | 260 | 215 | -45 | Nonzero `UInt16` port subtype, shared lineage guard |
| `NamedEvaluationConsumer.lean` | 309 | 215 | -94 | Share `JoinedRetry.Command` & `ReplacementTarget` sum with Postgres |
| `NamedEvaluationMaterialization/{Journal.lean, Joint.lean, .lean}` | 893 | 620 | -273 | Reuse `Checkpoint.Position`/`Range` from `HydraQueue` (drops duplicate `SQLite.Position`/`checkRange`/`validatePage`), delete dead `advance` |
| **Subtotal `queue/implementations/sqlite` (18 files)** | **2,899** | **2,025** | **-874 (-30.1%)** | |
| **Cumulative `packages/control/queue` (97 files)** | **18,164** | **11,570** | **-6,594 (-36.3%)** | |

---

## 6. Package Audit: `packages/control/registry` (`api-*`, `core`, `core-shards`, `implementations/*`)

- **Files audited (127–148 of 148):** 22 files, **4,222 LOC** (`api-*`: 3 files / 170 LOC; `core` + `core-shards`: 5 files / 719 LOC; `implementations`: 14 files / 3,333 LOC). All 22 files read line 1 to EOF.

### 6.1 Denotational Gaps (Conal Rules 3, 4, 6, 8, 9)

1. **Flat-array simulation of finite maps & O(N³) nested array verification (`core/HydraRegistry/JobsetRunRegistry/Allocation.lean:152–245`, `implementations/shard-sqlite/HydraRegistryShardSQLite/{IetsCoverage.lean:28–113, Sealing.lean:280–308}`):**
   - `ScopeOwners` (`Allocation.lean:160–175`) stores `plan : Array ScopeOwner`, a cached projection `routes : Array (ByteArray × String)`, and an equality proof `exactRoutes : routes = plan.map ScopeOwner.route`, performing linear `routes.find?` on every `allows` check and 45 LOC of manual proofs (`bound`, `unique`, `exclusive`) that a single-valued mapping assigns at most one authority per `(project, jobset)`! Denotationally, `ScopeOwners` *is* a finite map `Std.TreeMap (String × String) String`; single-valuedness (`unique` / `exclusive`) is the definition of a function (`1` line).
   - `IetsCoverage.Manifest` (`IetsCoverage.lean:28–46`) stores a finite map `JobName →FIN Option Fact` as a sorted `Array Expected` via `Std.HashSet` loop + `Array.mergeSort`, then checks `Manifest.certify` (`L88–103`) via nested linear scans (`manifest.required.all` × `observation.canonical.find?` × `observation.physical.any` × `observation.frontier.entries.any`). Indexing `Manifest`, `canonical`, and `frontier` as `Std.TreeMap`s collapses construction, canonical JSON ordering, and O(N³) verification together.

2. **Temporal `IO.Ref` coupling between `openJournal` and `reader` (`HydraRegistryShardSQLite/IetsRun.lean:328–341`):**
   - `Config.streamingShard` allocates `opened ← IO.mkRef (none : Option (ParallelEvaluation.Calls StartFailure))` so `openJournal` can stash `calls` and `reader` can throw `"Iets report reader has not been opened"` if called first.
   - **Denotation (Rule 3 & 11):** Opening a journal produces the reader capability (`openJournal : Request → Binding → IO (Except StartFailure (Admission × Journal.Reader ...))`), eliminating `opened : IO.Ref` and making pre-open reads unrepresentable.

3. **Magic non-UTF8 byte-splicing envelope (`core/HydraRegistry/JobsetRunRegistry/Allocation.lean:260–303`):**
   - `AdmissionPolicy.encode` prepends raw byte `#[254]` when `"scopeOwners"` is present (`L272`), and `Assignment.binding` prepends `#[255]` before concatenating two unframed JSON byte arrays (`L283`), requiring manual list-conversion injectivity proof `Assignment.policy_eq` (`L296–303`). A single versioned algebraic sum with canonical `ToJson`/`FromJson` (or `ProtoCodec`) is injective by codec lawfulness without magic `0xFE`/`0xFF` octets.

4. **Manual Protobuf bit-twiddling & 3× duplicated `Registration ↔ Result × Array Entry` tables (`HydraRegistryRpc/JobsetRunRegistry/Grpc.lean:105–212, 248–253, 370–374`):**
   - Hand-writes 135 LOC of `putVarint`, `readUInt64Field`, `decodeShape`, `encodeCommand`, `Method.decode`, `encodeEntry`, `decodeEntry`, `encodeReply`, `decodeReply`, and repeats the exact 4-branch `Registration` mapping in `execute` (`L207–211`), `encodeRegistration` (`L248–253`), and `entriesFor` (`L370–374`).

### 6.2 Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` Replacements

- **Three custom deduplication helpers in one package:**
  1. `HydraRegistryRpc/JobsetRunRegistry/Grpc.lean:303–307`: custom recursive `uniqueBy` with `Std.HashSet` → `Array.allDistinctBy` (`HydraFoundation.Distinct`) / `List.Nodup`.
  2. `HydraRegistryShardSQLite/Delegation.lean:53–57`: custom recursive `distinctKeys` with `Std.HashSet` → `Array.allDistinctBy receiptKey`.
  3. `HydraRegistryStorage/JobsetRunRegistry.lean:56–57`: O(N²) `scopes.foldl (fun acc s => if acc.contains s then acc else acc.push s) #[]` → `scopes.distinct` (`HydraFoundation.Distinct`).
- **`Std.TreeMap`:** Replace sorted-array maps in `Allocation.ScopeOwners`, `IetsCoverage.Manifest`, `Sealing.Observation.certify`, and `ShardAuthority.Materialize.positiveFact` (`Materialize.lean:67–71`).
- **`Mathlib.Order.Interval.Set.Disjoint` + `HydraSqlApi` `UInt64 ≃ Int64`:** Replace manual `requestBias := 9223372036854775808` arithmetic in `SQLiteRealizationRegistration.lean:35–43` with a shared `Equiv` `UInt64 ≃ Int64`.

### 6.3 Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)

- **Derived `ProtoCodec` for `JobsetRunRegistry.Grpc` (`Grpc.lean:72–204`):** Replaces ~135 LOC of manual wire field tags/shapes with a declarative message schema and derived encoder/decoder + roundtrip theorem.
- **Typed JSON row projections in `HydraRegistryStorage` (`JobsetRunRegistry.lean:65–107`, `RealizationRegistration.lean:33–63`, `PostgresJobsetRunRegistry.lean:138–149`):** Replaces brittle `':'`, `'|'`, and `' '` delimiter concatenation and `splitOn` parsing with `json_array` / `json_build_array` + `deriving FromJson`.

### 6.4 Dependent Types & Total Domains (Conal Rule 11)

- **Capability-typed `openJournal` (`IetsRun.lean:328–341`):** Return the `Journal.Reader` witness from `openJournal` instead of throwing on uninitialized `IO.Ref`.
- **Sum-typed `ManifestMode` in `IetsRun.Config` (`IetsRun.lean:50–55, 307–311`):** `incrementalManifest : Option Manifest`, `mixedManifest : Option Manifest`, and `input.inventoryRowLimit : Option Nat` have cross-field invariants checked at runtime in `openSQLite` (`L307–311`: `mixedManifest.all (fun m => inventoryRowLimit.isSome && incrementalManifest.isNone ...)`). Replacing dual `Option Manifest` fields with a single 3-way sum `ReplayMode := .full | .incremental Manifest | .mixed (rowLimit : Nat⁺) Manifest` eliminates illegal combinations statically.
- **Nonzero `UInt16` port subtype (`ColocatedSQLite.lean:18–36`):** Eliminates runtime `0 < listener.port && listener.port < UInt16.size`.

### 6.5 Parallel / Monomorphized Implementations

| Parallel / Duplicated Group | Exact Paths & Lines | Duplicated LOC | Collapse Mechanism |
|---|---|---|---|
| `PostgresJobsetRunRegistry` bypassing `RegistrySqlDialect.mkRegistry` | `HydraRegistryPostgres/JobsetRunRegistry.lean:156–186` vs `HydraRegistryStorage/JobsetRunRegistry.lean:146–162` | ~25 LOC | Call `dialect.mkRegistry (checked · true) (ensure execute expected)` directly (as SQLite already does at `SQLiteJobsetRunRegistry.lean:121`) |
| Singular `register_intent` vs batch `register_intents_batch` PL/pgSQL & Lean wrappers | `HydraRegistryPostgres/RealizationRegistration.lean:33–55, 113–121` vs `57–106, 125–147` | ~38 LOC | Define `ensureUsing tx i := (·.val[0]!) <$> ensureBatchUsing tx #[i]`, dropping the singular PL/pgSQL stored function |
| Full journal replay (`Sealing.replayWithin`) vs checkpointed replay (`ReplayCheckpoint.Store.verify`) | `HydraRegistryShardSQLite/Sealing.lean:64–120` vs `ReplayCheckpoint.lean:146–221` | ~65 LOC | Factor one paged journal-verifier loop parameterized over an in-memory vs SQLite `CheckpointSink` |
| 3× `Registration ↔ Result × Array Entry` conversion tables | `HydraRegistryRpc/JobsetRunRegistry/Grpc.lean:207–211, 248–253, 370–374` | ~18 LOC | Single `entriesFor` bijection |

### 6.6 Proof-Surface Collapse

- Representing `Allocation.ScopeOwners` as `Std.TreeMap (String × String) String` collapses `ScopeOwners.bound`, `ScopeOwners.unique`, and `ScopeOwners.exclusive` (`Allocation.lean:177–245`) to trivial map-lookup equalities.
- Sharing `ProtoCodec` derivation and `RegistrySqlDialect.mkRegistry` across Postgres, SQLite, and gRPC allows `HydraRegistryLaws` to verify one shared codec/query homomorphic core instead of separate per-adapter reconstructions.

### 6.7 Quantified LOC Table: `packages/control/registry`

| Module / File Group | Current LOC | Target Derived LOC | Net Δ LOC | Primary Derivation / Collapse Mechanism |
|---|---:|---:|---:|---|
| `api-realizations/*` + `api-runs/*` | 170 | 145 | -25 | Unified batch-primary `Registry` interface |
| `core/{EvaluationWork, JobsetRunRegistry, RealizationHandoff}.lean` + `core/JobsetRunRegistry/Allocation.lean` | 504 | 335 | -169 | `Std.TreeMap` `ScopeOwners` (-60 LOC of array search & proofs), algebraic `AssignmentEnvelope` (no `0xFE`/`0xFF` byte splicing) |
| `core-shards/HydraRegistryShards/ShardAuthority/Materialize.lean` | 215 | 165 | -50 | Total `ensureBatch` contract (drops sequential fallback loops), `Std.TreeMap` `positiveFact` |
| `implementations/grpc/.../Grpc.lean` + `implementations/sqlite-loopback/.../ColocatedSQLite.lean` | 480 | 265 | -215 | Derived `ProtoCodec` (-135 LOC), single `entriesFor`, reuse `allDistinctBy`, nonzero `UInt16` port |
| `implementations/shard-sqlite/{Delegation, IetsCoverage, IetsRun, Registry, ReplayCheckpoint, Sealing}.lean` | 1,791 | 1,240 | -551 | `Std.TreeMap` in `Manifest`/`Sealing`/`IetsRun`, sum-typed `ReplayMode`, session-typed `openJournal` (drops `IO.Ref`), unify `Sealing.replayWithin` & `ReplayCheckpoint.verify`, reuse `allDistinctBy` |
| `implementations/storage-{common,postgres,sqlite}/*` | 1,062 | 755 | -307 | Use `dialect.mkRegistry` in Postgres, delete singular `register_intent` PL/pgSQL duplicate, shared `UInt64 ≃ Int64`, JSON-array row codecs, collapse `*Using` wrappers |
| **Total `packages/control/registry` (22 files)** | **4,222** | **2,905** | **-1,317 (-31.2%)** | |

---

## 7. Slice 2 Full-Read Verification Checklist & Grand Totals

- **Manifest:** `/home/connorbaker/.gemini/antigravity-cli/brain/926763d3-3f9e-4726-ba76-2f7e4966d1d2/scratch/carbon_deep_audit/manifest_slice2.txt`
- **Files read in full (line 1 to EOF, including continuation reads for both >800-line files):** **`148 / 148` files (100.0%)**
  - `HydraQueuePostgres/GroupEvaluationBudget.lean`: lines `1–800` + `801–918` (`918` LOC)
  - `HydraQueuePostgres/NamedEvaluationMaterialization/Successor/Settlement.lean`: lines `1–800` + `801–805` (`805` LOC)
- **Total LOC verified:** **`26,090 / 26,090` LOC (exact match, 0 discrepancy)**

| Package Directory | Manifest File Range | Files Read | Verified Current LOC | Target Derived LOC | Honest Net Δ LOC | Reduction % |
|---|---|---:|---:|---:|---:|---:|
| `packages/control/admission` (`core` + `grpc`/`postgres`/`sqlite`) | `1–29` | `29 / 29` | `3,704` | `2,273` | `-1,431` | `-38.6%` |
| `packages/control/queue/core` | `30–68` | `39 / 39` | `3,938` | `2,695` | `-1,243` | `-31.6%` |
| `packages/control/queue/implementations/{grpc,nix}` | `69–82` | `14 / 14` | `1,390` | `920` | `-470` | `-33.8%` |
| `packages/control/queue/implementations/postgres` | `83–108` | `26 / 26` | `9,937` | `5,930` | `-4,007` | `-40.3%` |
| `packages/control/queue/implementations/sqlite` | `109–126` | `18 / 18` | `2,899` | `2,025` | `-874` | `-30.1%` |
| `packages/control/registry` (`api-*` + `core*` + `implementations/*`) | `127–148` | `22 / 22` | `4,222` | `2,905` | `-1,317` | `-31.2%` |
| **Slice 2 Grand Total** | **`1–148`** | **`148 / 148`** | **`26,090`** | **`16,748`** | **`-9,342`** | **`-35.8%`** |

---

## 8. Top 10 Highest-LOC Structural Collapses in Slice 2 (Ordered by Honest Net Reduction)

All 10 collapses below are mutually disjoint (no line is double-counted across items) and sum to **`-5,572 LOC`** (~60% of the total `-9,342 LOC` reduction across Slice 2):

1. **`-1,350 LOC` — Unify Singleton (`Link = Transfer false`) and Grouped (`GroupLink = Transfer true`) Managed-Warm Pipelines (`HydraQueuePostgres`):**
   - **Where:** `HydraQueuePostgres/NamedEvaluationMaterialization/{ManagedWarm, Reconcile, Roster, Scheduled, Successor/Selection, Successor/Observation, Successor/Poll}.lean` and `HydraQueuePostgres/RegistrationAdmission/ManagedWarm.lean`.
   - **Why & How:** A singleton `Link` is semantically a 1-placement `GroupLink` (`placements.size = 1`). Replace raw `grouped : Bool` branching and 7 pairs of parallel `*` vs `*Group` modules/functions with one pipeline over `Transfer mode` parameterized by a 4-operation `TransferSemantics` dictionary (preserving legacy `"v1"` vs `"group-v2"` wire tags where required).

2. **`-773 LOC` — Interpret Verified Pure `GroupEvaluationBudget` Lattice-Monoid State Machine Under Existing `FOR UPDATE` Singleton Lock (`HydraQueue` + `HydraQueuePostgres`):**
   - **Where:** `HydraQueue/GroupEvaluationBudget.lean:67–410` (`-195 LOC`) and `HydraQueuePostgres/GroupEvaluationBudget.lean:143–815` (`-578 LOC`).
   - **Why & How:** Model active holds in `HydraQueue` with `Std.TreeMap GrantId HoldState` and resource vectors in `Std.TreeMap String Nat` / `Finsupp String Nat` (`+` for independent holds, `⊔` for swap pairs, dropping O(N²) array scans, `held = false` tombstones, and 72 LOC of manual JSON instances). In PostgreSQL — which *already* locks the singleton `group_evaluation_pool` row `FOR UPDATE` on every mutation — execute the pure verified Lean transition on the locked state instead of re-implementing 550+ LOC of unverified PL/pgSQL (`effectiveDemandViolationSql`, GUC return channels, duplicate `completeTakeoverSwap*`).

3. **`-765 LOC` — Consolidate SQLite & PostgreSQL Twins Across Proposal Journals, Cursors, Registration Identities, Report Checkpoints & Registry Storage (`HydraAdmission*`, `HydraQueue*`, `HydraRegistry*`):**
   - **Where:** `HydraAdmission{Postgres,SQLite}/GrantProposalJournal.lean` (`-192 LOC`), `HydraQueue{SQLite,Postgres}` (`Cursor`, `HeldRound`, `Identity`/`Pins`, `JoinedRetry`, `-335 LOC`), `HydraQueueSQLite/NamedEvaluationMaterialization/Journal.lean` (`-130 LOC`), `HydraRegistry{Postgres,SQLite}/{JobsetRunRegistry, RealizationRegistration}.lean` (`-108 LOC`).
   - **Why & How:** Share one `SqlGrantProposalJournal`, `SqlCursor`, and `SqlRegistrationIdentity` over a minimal dialect record; reuse `HydraQueue`'s proved `Checkpoint.Position`/`Range` inside `HydraQueueSQLite` instead of redefining `SQLite.Position`/`checkRange`; call `RegistrySqlDialect.mkRegistry` in `PostgresJobsetRunRegistry` and drop singular `register_intent` PL/pgSQL in favor of `register_intents_batch`.

4. **`-560 LOC` — Collapse 3× Predecessor Quiescence/Retirement/Disposal, 2× Deterministic `"auto-successor-v1"` Derivation, & 3× Realization Replan Flows + Typed `ReconcileError` (`HydraQueuePostgres`):**
   - **Where:** `NamedEvaluationConsumer/Retry.lean:240–308`, `NamedEvaluationMaterialization/Successor.lean:497–523`, `Successor/Settlement.lean:245–804`, `Successor/Poll.lean:123–215`, `RegistrationAdmission/ManagedWarm.lean:500–747`, `Reconciler/Runtime.lean:36–39`.
   - **Why & How:** Factor one `confirmPredecessorQuiescence`, one `deriveDeterministicSuccessor`, one `retireOrDisposePredecessor`, and one `atomicTurnoverAndReplan`; replace English-prose `IO.Error.toString` substring matching (`isOriginalUnreachable` + `sawUnreachable : IO.Ref Bool`, `isCheckpointContention`) with a typed `Except (ReconcileError ε)` sum.

5. **`-399 LOC` — Compile-Time `ProtoCodec` / `MessageIso` Derivation (`Qq` / `deriving`) & Pure `unaryDecode` (`HydraQueueRpc` + `HydraRegistryRpc`):**
   - **Where:** `HydraQueueRpc/BuildIngress/{Wire.lean, Receive.lean, .lean}` (`-226 LOC`) and `HydraRegistryRpc/JobsetRunRegistry/Grpc.lean` (`-173 LOC`).
   - **Why & How:** Derive canonical protobuf encoders/decoders from declarative message schemas (deleting 3 separate hand-rolled wire codecs in `BuildIngress`, raw decimal tag matching in `Receive.lean`, and manual `Shape`/`Field` decoders + 3× `Registration` tables in `JobsetRunRegistry.Grpc`), and make unary gRPC frame decoding pure (`Except String`) to eliminate `MonadAttach` `IO.RealWorld` existentials.

6. **`-385 LOC` — Eliminate 11 Hidden `IO.Ref` Sweep Side-Channels via Explicit `SweepCtx`, Pure Tombstone-Projected `TwoStageLedger`, & Derived `SweepTelemetry` (`HydraAdmission` + `HydraQueue` + `HydraQueueSQLite`):**
   - **Where:** `HydraAdmission/{AdmissionLoop, RetiringAdmission, AdmissionReport}.lean`, `HydraQueue/DurableQueue/RegistrationAdmission.lean`, `HydraQueueSQLite/DurableQueue.lean`.
   - **Why & How:** Parameterize `AdmissionLoop.runPass` over an explicit per-sweep context `SweepCtx` (eliminating 8 `IO.Ref`s in `DurableQueue.run`, 1 in `RegistrationAdmission.runUsing`, 1 in `RetiringAdmission.runOf`, and 1 in `AdmissionReport.Session`), model retirement as a pure tombstone quotient on `TwoStageLedger`, and derive tagged `ToJson` for `AdmissionReport`.

7. **`-380 LOC` — `Std.TreeMap` / `Std.TreeSet` Domain Representations in Shard Authority, Scope Allocation, & Subscriber CAS Snapshots (`HydraRegistryShardSQLite`, `HydraRegistry`, `HydraAdmissionSQLite`):**
   - **Where:** `HydraRegistry/JobsetRunRegistry/Allocation.lean:152–245`, `HydraRegistryShardSQLite/{IetsCoverage, Sealing, IetsRun, Delegation}.lean`, `HydraAdmissionSQLite/{Subscribers, SubscriberController}.lean`.
   - **Why & How:** Replace sorted-array/list simulations of finite maps and sets (`ScopeOwners`, `IetsCoverage.Manifest`, `Subscribers.Snapshot`) with `Std.TreeMap`/`Std.TreeSet` (making CAS snapshot bytes order-independent and `ScopeOwners.unique`/`exclusive` 1-line function properties), unify `Sealing.replayWithin` with `ReplayCheckpoint.verify`, and return `(Admission × Reader)` directly from `openJournal` in `IetsRun.streamingShard`.

8. **`-360 LOC` — Typed `CitationEnvelope`, `TriggerCursorScope`, & `@[strict_json]` Derivation (`HydraAdmission` + `HydraQueue*`):**
   - **Where:** `HydraAdmission/{EvaluationEnrollment, RemoteEvaluationWork/Descriptor}.lean`, `HydraQueue/{DurableQueue/RealizationEnrollment, NamedEvaluationMaterialization/Codec, Joint, Successor/Selection}.lean`, `HydraQueuePostgres/{NamedEvaluationMaterialization/GroupExpansion, NamedRealizationConsumer/ManagedObservation}.lean`, `HydraQueueSQLite/{BuildIngress/Read, DurableQueue/Config}.lean`.
   - **Why & How:** Replace untyped `Json.mkObj`/`.setObjVal!` citation surgery across 6 modules, recursive `replaceJsonStr` cursor-scope rewriting in `GroupExpansion.lean`, fragile `obj.size == N` key-count checks in `BuildIngress/Read.lean`, manual `ObservationDiagnostic` decoding, and duplicate `Array Nat (< 256)` byte codecs with derived strict JSON structures.

9. **`-310 LOC` — Dependent Sums & Subtypes Eliminating Illegal `Bool`/`Option` Product States (`HydraAdmission` + `HydraQueue` + `HydraQueueSQLite`):**
   - **Where:** `HydraAdmission/RemoteEvaluationWork/{Descriptor.lean, .lean}`, `HydraAdmission/EvaluationEnrollment/{.lean, Selection.lean}`, `HydraQueue/DurableQueue/{RequestRange, RegistrationAdmission, RegistrationPage}.lean`, `HydraQueueSQLite/DurableQueue/{Config.lean, .lean}`.
   - **Why & How:** Replace `authority : String` + `requiresAuthority : Bool` with `AuthorityTarget := .ordinary Label | .protected JournalAuthority.Id`; replace `DurableQueue.Config`'s mutually-exclusive `slots`/`resourceLimits` and 4 forecast `Option`s with `CapacityConfig` and `PlacementComparison` sums; index `PagePosition` by `Fin n × Vector SourceCut n`; and replace `RegistrationAdmission`'s `err.toString.splitOn` contention check with `Except ContentionReason`.

10. **`-290 LOC` — Auto-Derived Monadic Algebra Lifters (`@[derive_ops_map]`), Unified `PollOps` & `stepBatch`, `DeadlineT`, & Default-Param Wrapper Collapse (`HydraQueue` + `HydraQueueNix`):**
    - **Where:** `HydraQueue/{DurableQueue/Cursor, DurableQueue/HeldRound, DurableQueue/RegistrationAdmission, NamedEvaluationConsumer/JoinedRetry*, NamedEvaluationMaterialization/Delivery, NamedEvaluationMaterialization/Successor/*, ReportMaterialization/Core}.lean`, `HydraQueueNix/{DurableQueue/RealizationEligibility, Planning/WorkerLocality*}.lean`.
    - **Why & How:** Macro-derive `.map` for all 9 `Ops (m : Type → Type)` records, merge isomorphic `Successor.Reconciliation.Ops` and `Successor.PollOps`, delete sequential `registerRows`/`step` (and redundant `ordinalByIntent` parallel array) in favor of `stepBatch`, factor `DeadlineT` + `Std.TreeMap` `Locality.Estimate` across the 3 worker-locality refiners, and collapse `*Of`/`*WithLog` copy-pasted wrappers via default parameters.
