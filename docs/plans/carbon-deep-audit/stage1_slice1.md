# Carbon Deep Audit — Stage 1, Slice 1: Foundation, Substrates, and Storage

- **Scope:** 187 Lean files across `packages/foundation/{core,core-algebras,core-io,semantics}`, `packages/substrates/{protocol,sql,nix}` (excl. law packages), and `packages/storage/{authority,completion,store,notifications}` (excl. law packages).
- **Auditor Discipline:** Every manifest file read line 1 to EOF (including continuation windows for >800-line files). Evaluated strictly against Conal Elliott's denotational design rules (`reasoning-and-design-guidance.md`) and verified Lean 4.37.1 ecosystem capabilities (`Mathlib`, `Batteries`, `Cslib`, `Std` (`TreeMap`/`TreeSet`/`DTreeMap`/`Do`), `Cli` (`lean4-cli`), `Qq` (`quote4`), `Aesop`, `Plausible`, and Lean 4 metaprogramming/dependent types).

---

## 1. `packages/foundation/{core,core-algebras,core-io,semantics}` (24 files, 4,267 LOC)

### Files Read (24 / 24)
- `packages/foundation/core` (5 files, 1,136 LOC): `Cli.lean` (215), `Config.lean` (471), `Demand.lean` (36), `Distinct.lean` (247), `Hex.lean` (167).
- `packages/foundation/core-algebras` (6 files, 679 LOC): `FencedCell.lean` (190), `MealyLog.lean` (153), `NonEmpty.lean` (57), `Opaque.lean` (70), `TwoStageLedger.lean` (77), `WithReceipts.lean` (132).
- `packages/foundation/core-io` (5 files, 555 LOC): `Async.lean` (184), `Concurrency.lean` (46), `Fs.lean` (96), `Process.lean` (145), `Time.lean` (84).
- `packages/foundation/semantics` (8 files, 1,897 LOC): `BackendContract.lean` (101), `BackendSubstitution.lean` (249), `FencedCell.lean` (188), `FiniteSupport.lean` (139), `KeysetScan.lean` (333), `Temporal.lean` (160), `TwoStageLedger.lean` (409), `WithReceipts.lean` (318).

### What Already Follows Denotational Guidance
- `HydraSemantics/BackendSubstitution.lean` (1–249) and `HydraSemantics/BackendContract.lean` (1–101) are genuine denotational specifications: they reuse `Cslib.LTS` (`HasTau`, `SMTr`, `MTr`) and `Mathlib.Order.GaloisConnection.Basic` (`GaloisConnection contextualView contract`, `contract_greatest`, `connect_safe_iff`) to derive maximal prefix-closed backend trace contracts from joint public observations.
- `HydraFoundation/Demand.lean` (1–36) + `HydraSemantics/FiniteSupport.lean` (1–139) characterize positive evidence demands via `Mathlib.Order.ScottContinuity.Complete` (`UpperScottContinuous demand ↔ ∃ supports, ofSupports supports = demand`) and prove homomorphic composition (`bind_ofSupports`).
- `HydraSemantics/TwoStageLedger.lean` (19–179) separates the abstract `Journal` (`occurred`, `acknowledged`, `acknowledged ⊆ occurred`) from the operational `Queue` (`pending`, `acknowledged`, `Disjoint pending acknowledged`) and derives `Journal.recover_applyChanges` via `List.foldl_hom`.

### 1. Denotational Gaps (Conal Rules 3, 4, 6, 7, 8, 9)
- **Artificial split between `core-algebras` and `semantics` over a debunked `Mathlib`-avoidance rule:**
  - `HydraFoundation/Demand.lean:3` *already* `public import Mathlib.Data.Set.Defs` in `foundation/core`! Yet `foundation/core-algebras` claims "Zero external dependencies" and splits `FencedCell`, `TwoStageLedger`, and `WithReceipts` across two separate packages (`HydraFoundationAlgebras/*` vs `HydraSemantics/*`).
  - Because `core-algebras` avoided `Mathlib`, `TwoStageLedger.lean:38-42` defines custom `updateEntry` ("without importing `Mathlib`") and `WithReceipts.lean:57-61` defines custom `updateKey` ("without importing `Mathlib`"), forcing `HydraSemantics/TwoStageLedger.lean:191-197` (`updateEntry_eq_update`) and `HydraSemantics/WithReceipts.lean:19-25` (`updateKey_eq_update`) to prove bridge lemmas back to `Function.update`.
- **Two private homomorphism wrappers for one preorder-monotonicity theorem (Rule 7 & 8):**
  - `HydraSemantics/FencedCell.lean:38-62` defines `FencedHom State` (`epoch : State → Nat`, `mono : step a b → epoch a ≤ epoch b`, `epoch_le_of_steps`), and `HydraSemantics/WithReceipts.lean:133-155` defines `WithReceipts.Hom State Key Request Receipt` (`records : State → Map ...`, `preserves : step a b → Preserves (records a) (records b)`, `record_survives_steps`).
  - Meanwhile, `HydraSemantics/WithReceipts.lean:28-43` already equips `Map Key Request Receipt` with `PartialOrder` (`le := Preserves`)! Both `FencedHom` and `WithReceipts.Hom` (and `TwoStageLedger.Keyed.receiptsHom`, lines 214–253) are special cases of a single 8-line monotone projection theorem over `[Preorder P]`: `(∀ {a b}, step a b → f a ≤ f b) → Relation.ReflTransGen step a b → f a ≤ f b` (directly via `Cslib.Foundations.Relation.Preserves`).
  - Furthermore, `WithReceipts.Map Key Request Receipt` (`Key → Option (Record Request Receipt)` ordered by `Preserves`) is simply the pointwise flat partial order (`FlatOption` / `Option` where `none ≤ some x`), making `commit`/`replayOrRun`/`replayOrGuard` inflationary (`id ≤ f`) endomorphisms.
- **Canonical roster modeled as a sorted `Array` instead of a finite set/map (Rules 2, 3, 6):**
  - `HydraFoundation/Distinct.lean:74-245` encodes `StrictSortedBy` and `CanonicalRoster` via `Array` + `List.mergeSort` + post-hoc runtime `checkStrictPairwise` (`lines 84-99`), manually proving `uint64_lt_trans` and `uint64_lt_irrefl` (`lines 176-182`).
  - Denotationally, `CanonicalRoster` is `{ s : Finset UInt64 // s.Nonempty }` (or `{ s : Std.TreeSet UInt64 // !s.isEmpty }` for $O(\log n)$ runtime operations); `StrictSortedBy key` is `Std.TreeMap β α` (when keys are unique). Using `Array` forces `CanonicalRoster.contains` (`line 232`) to be $O(n)$ instead of $O(\log n)$ and `CanonicalRoster.expand` (`line 242`) to concatenate and re-sort (`O((n+m) \log(n+m))`) instead of set union with disjointness check.
- **Byte-fold operational proof in `Hex.lean` (Rule 2 & 9):**
  - `HydraFoundation/Hex.lean:45-47` implements `encode` via `ByteArray.foldl` mutating a `String` with double `.push`, forcing 56 lines (`lines 70-125`) of brittle internal proof (`encodeLoop_props`) unfolding `ByteArray.foldlM.loop` and `dite_eq_left`. Defining `encodeList (bs : List UInt8) : List Char := bs.flatMap fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]` makes `length = 2 * bs.length` and `all isLowerHexDigit` 3-line `simp` lemmas.

### 2. Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` / `Cli` Replacements
- **`HydraFoundationAlgebras/Opaque.lean:10-28` (`Hydra.Opaque.Bijection`) → `Equiv` (`Mathlib.Logic.Equiv.Defs`):** `Bijection α β` is field-for-field identical to `α ≃ β` (`toFun`, `invFun`, `left_inv`, `right_inv`, `Equiv.refl`). (-35 LOC)
- **`HydraFoundation/Cli.lean:15-130` → `Cli` (`lean4-cli`):** Hand-rolled `Outcome`, `isHelpFlag`, `requireOneOf`, `parseOptionalFlag`, `parseSingleArg`, `parseWithHelp`, `parseWrappedHelpAt`, `run`, `dispatch`, `dispatchWrappedUnitAt` (115 LOC) duplicate pinned `lean4-cli` (`Cli.Cmd`, `Parsed`, auto-`--help`, typed flags/args). Also `Cli.lean:132-163` (`parseJsonFile`, `readJsonWith`, `readJsonFile`, `readStrictJsonObject`) duplicates `Hydra.Config.parseJson`/`readCanonicalJson` (`Config.lean:438-460`), and `Cli.lean:165-213` (`pollWithSignals`) belongs in `HydraFoundationIo`. (-110 LOC)
- **`HydraFoundationAlgebras/MealyLog.lean:11-116` → `StateM` (`List.mapM`) & `Option` (`List.foldlM`):** `replayFrom` and `repliesFrom` traverse `List Cmd` twice with manual induction; `List.mapM (m := StateM St) (fun cmd => modifyGet (step cmd))` defines both in 3 lines and derives `replay_append`/`replies_append` from `List.mapM_append`. `replayOption` (`lines 79-116`) is literally `List.foldlM step init`, with `replayOption_append` = `List.foldlM_append` from `Init`. (-80 LOC)
- **`HydraFoundation/Distinct.lean:74-245` → `Std.TreeSet` / `Std.TreeMap` / `Mathlib.Data.Finset.Sort`:** Replace `StrictSortedBy` and `CanonicalRoster` with `Std.TreeMap` / `Std.TreeSet UInt64` (which maintain strict ordering invariants by construction in `Std.DTreeMap` and provide $O(\log n)$ `contains`, `insert`, `toArray` in sorted order). (-130 LOC)
- **`HydraFoundationIo/Async.lean:152-174` & `Concurrency.lean:17-44` → `IO.waitAny` / `Std.Async`:** `supervise` polls `IO.hasFinished task` in a `while` loop sleeping `pollMs` (`100ms`), and `mapBounded` polls `while !(← IO.hasFinished worker)` sleeping `10ms` (`line 40`). Lean's built-in `IO.waitAny` blocks directly on the first completing `Task` with zero sleep polling.

### 3. Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)
- **`deriving StrictJson` / `SchemaCodec` in `HydraFoundation/Config.lean` (`lines 118-436`):**
  - `Config.lean` builds a 318-LOC runtime combinator DSL (`SchemaObj` + `TaggedJson` + `field`/`optField`/`fieldD`/`canonicalField`/`optCanonicalField`/`nestedObj`) to compensate for `deriving FromJson` not accumulating errors or rejecting unknown fields.
  - Because `SchemaObj` has no `deriving` handler or `Qq` macro, **every downstream API and implementation module** hand-writes symmetric `ToJson` + `SchemaObj` field lists and string literals. Adding a `deriving StrictJson` handler (via `Lean.Elab.Deriving` + `Qq`) in `HydraFoundation` will retain a ~150-LOC runtime kernel (`Validate` + `SchemaObj`) while eliminating **thousands of LOC** of manual JSON codecs across `completion`, `notifications`, `store`, `nix`, and services.

### 4. Dependent Types & Total Domains (Rule 11)
- **Unrefined TCP ports (`Config.lean:202-209, 271-298`):** `validatePort` and `parsePort` check `0 < port && port < UInt16.size` and return raw `UInt16`, discarding the `0 < p` proof. Return `Port := { p : UInt16 // 0 < p }`.
- **Unrefined filesystem paths (`Config.lean:340-357`, `Fs.lean:26-94`):** `Validate.absolutePath` checks `isSafeAbsolutePath` and returns raw `System.FilePath`; `Fs.withFileLock`, `Fs.writeAtomicBytes`, and `Fs.publishOnce` then thread untyped `validateLock` / `validateStaging : System.FilePath → IO Unit` callbacks (`Fs.lean:30, 51, 80`). Defining `SafeAbsPath (allowNewlines : Bool := true)` eliminates runtime path re-validation callbacks.
- **Unrefined poll intervals (`Cli.lean:170-171`):** `pollWithSignals` checks `unless 0 < intervalMs && intervalMs < UInt32.size do throw ...` at runtime instead of taking a positive `UInt32` subtype (or `Duration`).
- **Split hex types (`Hex.lean:27-28` vs `Hex.lean:151-165`):** `HexDigest (bytes : Nat)` refines `String`, while `HexBytes` wraps raw `ByteArray` and takes `size? : Option Nat := none` in `decodeExact`/`ofHex?`. Unifying on `BytesN (n : Nat) := { b : ByteArray // b.size = n }` + `HexBytes` with a total `Equiv` to `HexDigest n` eliminates optional length checks.

### 5. Parallel / Monomorphized Implementations
- **3x duplicated `clampPollMs` inside `HydraFoundationIo`:**
  - `HydraFoundationIo/Time.lean:10`: `(max 1 (min ms 2147483647)).toUInt32`
  - `HydraFoundationIo/Process.lean:58`: `private def clampSleepMs (ms : Nat) : UInt32 := (max 1 (min ms 2147483647)).toUInt32`
  - `HydraFoundationIo/Async.lean:154`: `let sleepMs := (max 1 (min pollMs 2147483647)).toUInt32`
- **2x duplicated JSON file readers across `Cli.lean` and `Config.lean`:**
  - `HydraFoundation/Cli.lean:132-163` (`parseJsonFile`, `readJsonWith`, `readJsonFile`, `readStrictJsonObject`) overlaps `HydraFoundation/Config.lean:438-460` (`parseJson`, `parseJsonIO`, `readCanonicalJson`).
- **2x duplicated `BoundedAllocator` theorems (`HydraSemantics/WithReceipts.lean:206-281`):**
  - `allocateBatch_{fresh,replay,conflict,exhausted,preserves}` and `allocate_{fresh,replay,conflict,exhausted,preserves}` (where `allocate` is `allocateBatch ... 1`, exposed via `@[expose]`).
- **2x duplicated keyset prefix pagination (`HydraSemantics/KeysetScan.lean:48-92` vs `142-167`):**
  - `confirmed_prefix` (over `[LinearOrder Key]`) and `take_add_filter_lt` (over `lt : α → α → Bool`). Also empty `section Counterexamples` stub at `KeysetScan.lean:329-331`.

### 6. Proof-Surface Collapse
- Merging `foundation/core-algebras` into `foundation/semantics` (and using `Function.update`, `Equiv`, `StateM`/`Option` `List.foldlM`, and a single `[Preorder P]` monotone-step homomorphism in place of `FencedHom` + `WithReceipts.Hom`) collapses ~480 LOC of duplicate definitions and bridge lemmas inside `foundation` while giving downstream `*Laws` packages direct `Mathlib` simp-normal forms (`Function.update`, `Std.TreeSet`, `Equiv`) instead of custom `updateKey`/`updateEntry`/`StrictSortedBy` wrappers.

### 7. Quantified LOC Table — `packages/foundation`

| Package | Current LOC | Target Derived LOC | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---|
| `foundation/core` | 1,136 | 710 | -426 | `lean4-cli` in `Cli.lean` (-110); `Std.TreeSet`/`TreeMap` in `Distinct.lean` (-130); `List.flatMap` hex + unified `BytesN` in `Hex.lean` (-76); deduplicate JSON file IO & refine `Port`/`SafeAbsPath` (-110, offset by +100 `deriving StrictJson` macro that saves >1,500 LOC downstream) |
| `foundation/core-algebras` | 679 | 0 (merged) | -679 | Merge into `foundation/semantics`; delete `Opaque.Bijection` (`Equiv`), `updateKey`/`updateEntry` (`Function.update`), `MealyLog` manual folds (`List.mapM`/`List.foldlM`), `NonEmpty` (`{ l : List α // l ≠ [] }` / `Batteries`) |
| `foundation/core-io` | 555 | 465 | -90 | Deduplicate 3x `clampPollMs`, replace sleep-polling in `supervise`/`mapBounded` with `IO.waitAny`, use `SafeAbsPath` in `Fs.lean`, absorb `pollWithSignals` |
| `foundation/semantics` | 1,897 | 1,920 | +23 | Absorbs ~340 LOC of non-redundant domain types (`FencedCell`, `TwoStageLedger`, `WithReceipts`) from `core-algebras` while collapsing -317 LOC via unified `[Preorder P]` monotone projection, deduplicated `KeysetScan` & `BoundedAllocator` lemmas |
| **Subtotal (`foundation`)** | **4,267** | **3,095** | **-1,172** | **-27.5% net reduction in foundation + unlocks `deriving StrictJson` downstream** |

---

## 2. `packages/storage/authority/{core,session}` (20 files, 3,055 LOC)

### Files Read (20 / 20)
- `packages/storage/authority/core` (15 files, 2,220 LOC): `AuthorityPromotion.lean` (212), `CompletionJournal.lean` (184), `Discovery.lean` (18), `DispatchDiscovery.lean` (54), `ExecutionAdmission.lean` (32), `Fencing/Publication.lean` (75), `GrantProposal.lean` (209), `InvocationNamespace.lean` (48), `PreparedPlacement.lean` (211), `ProposalRetirement/Ledger.lean` (38), `ProposalRetirement.lean` (520), `Protocol/ReservationGrant.lean` (52), `SharedAdmission.lean` (88), `WorkerExecution.lean` (227), `WorkerRecovery.lean` (252).
- `packages/storage/authority/session` (5 files, 835 LOC): `Execution/Protocol/CompletionRecovery.lean` (148), `Execution/Protocol/CompletionSession.lean` (77), `Execution/Protocol/Reconciliation.lean` (342), `Protocol/CompletionSession.lean` (31), `Protocol/ReservationGrant.lean` (237).

### What Already Follows Denotational Guidance
- `ExecutionAdmission.lean` (1–32) and `WorkerExecution.lean:199-225` (`observed_outstanding_capacity`) reduce capacity safety to `Finset.card_le_card_of_injOn`.
- `InvocationNamespace.lean` (1–48) characterizes allocator-key erasure as `Function.Injective key ↔ Set.univ.PairwiseDisjoint ranges` and constructs `disjointIntervals` via `Function.Embedding.sigmaMap`.
- `WorkerRecovery.lean` (1–252) specifies partial physical inventory snapshots via set intersection (`Observation.Interprets`) and proves soundness + partial-domain counterexample (`partial_empty_inventory_counterexample`).

### 1. Denotational Gaps (Conal Rules 3, 4, 6, 7, 8, 9)
- **Project-run-reinject round-trip in `ProposalRetirement.lean` (`lines 20-65, 274-427`):**
  - `ProposalRetirement.State` stores `decisions : Map (Key × Operation) (Request ...) (Unit ⊕ GrantRecovery.Receipt)`, then defines `State.completionSlice` (`lines 38-46`) to strip `.inl ()` retirements, runs `state.authority.reserveGrant` on the stripped slice in `submit` (`lines 274-283`), and manually re-injects any resulting grant receipt via `updateKey state.decisions ... (.inr receipt)`.
  - Proving that this strip-run-reinject dance agrees with `reserveGrant` (`submit_authority_of_not_retired`, `lines 334-427`) takes **94 lines** of manual key-by-key case splits!
  - Denotationally, retirement is simply a third terminal receipt constructor alongside `.granted a` and `.rejected` in the single `WithReceipts.Map` (or `GrantRecovery` parameterized over receipt extensions). Making retirement native to the receipt algebra eliminates the slice/re-injection impedance mismatch and collapses ~250 LOC of `ProposalRetirement.lean`.
- **Generic Mealy journal refinement monomorphized to `CompletionJournal.lean` (`lines 79-182`):**
  - `JournalOf.{replayFrom, repliesFrom, recover, commit, commit_refines}` (`lines 79-128`) uses **zero** properties of `Completion` — it holds for *any* `MealyLog.Machine Cmd St Reply` (`(log ++ [cmd]).recover = (cmd.run log.recover).2` by `replayFrom_append`).
  - Worse, `lines 130-182` (53 LOC) re-declare every definition and theorem of `JournalOf` as `Journal.*` wrappers fixing `Outcome' := Completion.Outcome`. Moving `recover`/`commit`/`commit_refines` into `MealyLog.Machine` (10 LOC) reduces `CompletionJournal.lean` from 184 LOC to ~40 LOC.
- **Disconnected GADT path vs untyped choreography payload list in `Reconciliation.lean` (`lines 55-99, 176-259`):**
  - `HydraAuthoritySession/Execution/Protocol/Reconciliation.lean` defines an indexed GADT `Message : Phase → Phase → Type` (`lines 55-93`) and proves `Cycle.sessionPath : Path .ready cycle.finalPhase` (`lines 176-193`) using `Relation.TransGen Nonempty` — which **erases the computational path of messages** into `Prop`!
  - Because `Path` erased the messages, `lines 204-258` have to define a second untyped `Payload` sum type, a `Message.payload` translator (`lines 232-245`, dead code never used in `Cycle.messages`!), and a hand-written `Cycle.messages` list (`lines 249-258`) with no theorem tying `Cycle.sessionPath` to `Cycle.messages`!
  - Using `Mathlib.Combinatorics.Quiver.Path` (`Quiver (Phase ...)`) keeps the typed GADT path in `Type`, so `Cycle.messages` is *derived* directly by mapping `Message.payload` over `Cycle.sessionPath`!

### 2. Concrete `Mathlib` / `Cslib` / `Batteries` / `Std` Replacements
- **`Quiver.Path` (`Mathlib.Combinatorics.Quiver.Path`) for indexed session GADTs:**
  - `HydraAuthoritySession/Execution/Protocol/CompletionSession.lean:9-13` and `Reconciliation.lean:95-120` both define `Step := Nonempty (Message s t)` and `Path := Relation.TransGen Step`, repeating identical sink-impossibility inductions (`terminal_has_no_path`, `read_failure_stops`). Using `Quiver.Path` (`Quiver` instance `Hom := Message`) preserves message witnesses, composes via `Quiver.Path.comp`, and gives a 5-line generic sink lemma.
- **Generic simulation / monotone projection (`Cslib.Foundations.Relation` / `Mathlib.Logic.Relation`):**
  - `AuthorityPromotion.lean:103-210` defines three separate `ReflTransGen` lifters: `State.preserves_of_steps` (preorder monotonicity on `Nat × List Entry` ordered by `(≤) × (<+:)`), `ConstrainedStep` (`lines 134-166`, 33 LOC), and `MonotoneProjection` (`lines 171-210`, 40 LOC). `ConstrainedStep` is just `MonotoneProjection` with `project = id`, and `MonotoneProjection.project_steps` is standard `Relation.ReflTransGen` simulation lifting (`Cslib` LTS simulation). (-65 LOC)
- **`Std.TreeMap` / `Finset` in `SharedAdmission.lean` (`lines 24-86`):**
  - `SharedAdmission.Ledger` stores `members : List (Subscriber P O)` with extrinsic `unique : (members.map Subscriber.key).Nodup` and `withdrawn : List Key`, and inserts `letI : BEq Key := instBEqOfDecidableEq` 3 times (`lines 45, 59, 70`) even though `Completion.Key` already derives `BEq, LawfulBEq, DecidableEq`! Modeling `members : Std.TreeMap Key (P × O)` (or `Finmap`) and `withdrawn : Finset Key` eliminates `unique`, `letI`, and linear list scans. (-30 LOC)

### 3. Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)
- **Choreography boilerplate across `HydraAuthoritySession` (`CompletionRecovery.lean:45-108`, `Reconciliation.lean:261-318`, `ReservationGrant.lean:155-204`):**
  - Each session file re-declares ~45 LOC of identical CSLib `Mech` type aliases and boilerplate: `Role` (`deriving DecidableEq`), `localSig`, `sig`, `exchange`, `Endpoint`, `endpoints`, `Configuration`, `Label`, `endpointLts := Cfg.lts`. Bundling `EndpointNetwork` as a parameterized structure in `HydraSessions` (or a small macro) eliminates ~100 LOC of repeated type-alias plumbing in `authority/session` (and even more in `protocol/sessions`).

### 4. Dependent Types & Total Domains (Rule 11)
- **Constant `proposal : Input` duplicated across every constructor of `Phase` and `Event` (`Authority/Protocol/ReservationGrant.lean:16-50` & `AuthoritySession/Protocol/ReservationGrant.lean:33-92`):**
  - Every constructor of `Phase Input` (`ready`, `awaiting`, `uncertain`, `reservationRefused`, `answered`) and `Event Input` (`call`, `transportCut`, `response`) carries `(proposal : Input)`, forcing `Phase.proposal`, `Event.proposal`, `Message.preserves_proposal`, `trace_preserves_proposal`, and `trace_events_keep_proposal` (`lines 66-92`) to prove that `proposal` never changes! Factoring `proposal : Input` out of the phase machine makes constancy structural and deletes all 5 definitions/theorems.
- **Overlapping caller-proposal state machines (`GrantProposal.State`, `PreparedPlacement.Caller`, `ReservationGrant.Phase`):**
  - `GrantProposal.lean:45-51` (`unprepared | pending call | settled call receipt`) and `PreparedPlacement.lean:64-68` (`call` + `resolution : Option (comparison receipt | retired)`) model the same caller-side monotonic cell (`Option (Call × FlatOption Resolution)`), differing only by `.retired`. Unifying `GrantProposal.State` over a generic `Resolution` parameter eliminates `Caller.ofGrant` and duplicate preservation theorems (`prepared_through_events` vs `observes_preserve_resolution`).

### 5. Parallel / Monomorphized Implementations
- **`JournalOf` vs `Journal` & `CommandOf` vs `Command` (`CompletionJournal.lean:25-182`):** 58 LOC of `Outcome`-monomorphized `abbrev` and theorem wrappers (`lines 33-35, 65-68, 76-77, 130-182`). (Note: defaulting `(Outcome : Type* := Completion.Outcome)` on `Command`/`Journal` eliminates the `*Of` split completely!)
- **Split `CompletionSession` files (`Protocol/CompletionSession.lean` 31 LOC + `Execution/Protocol/CompletionSession.lean` 77 LOC):** Same namespace `Hydra.Protocol.CompletionSession` split across two files.

### 6. Proof-Surface Collapse
- Folding retirement into the `WithReceipts` receipt sum type instead of projecting/re-injecting `ProposalRetirement.State.completionSlice` eliminates 94 lines of `submit_authority_of_not_retired` in `ProposalRetirement.lean` and directly exposes `WithReceipts.replayOrGuard` lemmas to `hydra-lib-authority-laws`.
- Moving `MealyLog.Machine.{recover, commit, commit_refines}` into `foundation` makes every command-journal refinement proof across `authority` and `notifications` a 1-line instantiation.

### 7. Quantified LOC Table — `packages/storage/authority`

| Package | Current LOC | Target Derived LOC | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---|
| `storage/authority/core` | 2,220 | 1,490 | -730 | Native receipt sum in `ProposalRetirement.lean` (-250); lift `MealyLog` journal + default `Outcome` param in `CompletionJournal.lean` (-140); unify `MonotoneProjection`/`ConstrainedStep` in `AuthorityPromotion.lean` (-65); unify `GrantProposal` & `PreparedPlacement.Caller` (-95); factor constant `proposal` out of `Protocol/ReservationGrant` (-25); `TreeMap`/`Finset` in `SharedAdmission` (-30); streamline `WorkerRecovery`/`WorkerExecution` (-125) |
| `storage/authority/session` | 835 | 545 | -290 | Merge `CompletionSession` files + use `Quiver.Path` to derive `Cycle.messages` from `Cycle.sessionPath` in `Reconciliation.lean` (-145); bundle CSLib `EndpointNetwork` aliases (-95); drop constant-`proposal` preservation lemmas in `ReservationGrant.lean` (-50) |
| **Subtotal (`storage/authority`)** | **3,055** | **2,035** | **-1,020** | **-33.4% net reduction** |

---

## 3. `packages/storage/completion/{api,core,implementations}` (37 files, 9,043 LOC)

### Files Read (37 / 37)
- `packages/storage/completion/api` (17 files, 3,134 LOC): `AuthorizedCompletion.lean` (330), `BlockingReason.lean` (284), `Capacity.lean` (65), `Completion.lean` (282), `Evidence.lean` (35), `EvidencedCompletion.lean` (299), `Execution.lean` (34), `GrantRecovery.lean` (550), `LaunchRecovery.lean` (137), `ManagedRetention.lean` (127), `Reservation.lean` (166), `Reserved.lean` (86), `ReservedEvidence.lean` (22), `ReservedGrant.lean` (273), `ResourceReservation/Json.lean` (62), `ResourceReservation.lean` (328), `Store.lean` (54).
- `packages/storage/completion/core` (2 files, 457 LOC): `Coordinator.lean` (353), `Route.lean` (104).
- `packages/storage/completion/implementations/postgres` (9 files, 3,431 LOC): `Evidence.lean` (391), `Gate.lean` (344), `Launch.lean` (419), `Promotion.lean` (601), `PromotionRoute.lean` (246), `Publication.lean` (32), `Reserved.lean` (218), `ResourceReserved.lean` (772), `Store.lean` (408).
- `packages/storage/completion/implementations/routing` (1 file, 95 LOC): `Provider.lean` (95).
- `packages/storage/completion/implementations/sql` (2 files, 405 LOC): `Codec.lean` (304), `RouteObservation.lean` (101).
- `packages/storage/completion/implementations/sqlite` (6 files, 1,521 LOC): `Evidence.lean` (97), `History.lean` (300), `PromotionRoute.lean` (195), `Reserved.lean` (279), `ResourceReserved.lean` (492), `Store.lean` (158).

### What Already Follows Denotational Guidance
- `HydraCompletionApi/Capacity.lean` (1–65) and `Reservation.lean` (1–166) specify multi-resource capacity cleanly over `[Fintype Resource] [AddCommMonoid Quantity] [LE Quantity]` using `Finset.sum_union` (`∑ allocation ∈ active, charge allocation resource`), including executable counterexamples (`shared_last_slot_counterexample`, `shared_last_slot_rechecked`, `split_write_counterexample`).
- `HydraCompletionApi/AuthorizedCompletion.lean` proves an explicit forgetful homomorphism (`StateOf.history_reserve`, `history_assign`, `resolve_history`) from assignment-guarded completion state down to caller `Completion.History`.
- `HydraCompletionPromotion/Coordinator.lean` proves `VerifiedPromotion.denotesCanPromote` (`lines 159-167`) and `receipt_of_verify`/`verify_receipt` (`lines 199-224`) connecting concrete promotion receipts to `AuthorityPromotion.State.CanPromote`.

### 1. Denotational Gaps (Conal Rules 2, 3, 4, 6, 7, 8, 9)
- **Pure Lean state machines re-implemented TWICE in procedural SQL strings (PL/pgSQL + SQLite `TEMP TABLE` scripts) across 4,952 LOC of SQL adapters (Rules 2, 3, 7, 8):**
  - `HydraCompletionApi` defines total, verified pure Mealy transitions for basic completion, authorized completion, grant recovery, unit-slot reservation, resource-vector reservation, proposal retirement, and promotion routing.
  - Instead of running those verified Lean functions inside an FFI database transaction (read locked rows → apply verified Lean step → write rows), `HydraCompletionPostgres` re-implements every state machine in **PL/pgSQL stored procedures & triggers** (`Store.lean:16-86, 114-213`, `Reserved.lean:16-88`, `Launch.lean:123-194`, `PromotionRoute.lean:36-153`, `ResourceReserved.lean:148-181, 676-745`), and `HydraCompletionSQLite` re-implements every state machine *again* in **SQLite `CREATE TEMP TABLE ... CHECK (ok = 1); UPDATE OR ROLLBACK` scripts** (`Store.lean:28-115`, `History.lean:133-280`, `PromotionRoute.lean:39-174`, `Reserved.lean:18-277`, `ResourceReserved.lean:25-490`)!
  - Worse, both SQL engines serialize replies back to Lean via ad-hoc colon/pipe-delimited `concat(a, ':', b, '|', hex(c))` strings parsed with `String.splitOn ":"` across 304 lines of `HydraCompletionSql/Codec.lean`!
  - And in `Postgres/ResourceReserved.lean:405-426, 466` (`HeldPage.Position.before`), PostgreSQL explicitly casts `UInt64` `generation` and `operation` to `::text COLLATE "C"` (sorting `"10" < "2"`!) solely to mimic SQLite's `TEXT` encoding of `UInt64` — a textbook Conal Rule 2 violation (an accidental SQLite coping mechanism shaping the model and the PostgreSQL index order).
- **Named resource maps encoded as parallel `StrictSortedBy` arrays + 145-LOC merge-walk (`ResourceReservation.lean:27-265`, `BlockingReason.lean:202-282`):**
  - Both `CanonicalLimits` and `CanonicalCharges` are finite maps from nonblank resource names to `Nat`: `Std.TreeMap NonblankString Nat` (or `Finmap`).
  - Encoding them as `Array Limit` and `Array Charge` wrapped in `StrictSortedBy (·.name)` forced:
    1. Manual `string_lt_trans`, `string_lt_irrefl`, `string_ne_of_lt`, `string_ne_of_gt` (`lines 27-37`),
    2. Twin `CanonicalLimits` and `CanonicalCharges` structures/theorems (`lines 43-120`, 78 LOC),
    3. A 145-line custom merge-walk `alignGo` + `alignGo_size` + `alignGo_spec` (`lines 122-265`),
    4. Uncanonical `Array Charge` inside `Binding` (`line 278`), forcing `Binding.encode` (`Json.lean:41-47`) to re-check distinctness, `qsort`, and return `Except String String`, and forcing `Postgres/ResourceReserved.lean:77-94` (`chargeVector`) to maintain a fallback `Std.HashMap` branch for uncanonical limit arrays!
- **`EvidencedCompletion.lean` (299 LOC) wraps `GrantRecovery.StateOf` and `Completion.ObservationOf` in isomorphic newtypes instead of `abbrev`:**
  - `Evidenced.Observation Reference` (`lines 47-55`) is constructor-for-constructor identical to `Completion.ObservationOf (Evidenced.Decision Reference)` (`Observation.ofCompletion` at `lines 69-74` is the identity map!), and `Evidenced.State` (`lines 77-79`) is a 1-field wrapper around `GrantRecovery.StateOf ... (Decision Reference)`. Making both `abbrev`s eliminates ~230 LOC of forwarded operations and re-proved theorems (`lines 80-298`).

### 2. Concrete `Mathlib` / `Batteries` / `Std` Replacements
- **`Std.TreeMap NonblankString Nat` (or `DFinsupp` / `Finmap`) in `ResourceReservation.lean`, `ResourceReservation/Json.lean`, and `BlockingReason.lean`:**
  - Replaces `CanonicalLimits`, `CanonicalCharges`, `alignGo`/`alignTo_spec`, `Binding.demand : Array Charge`, and the `uniqueNames` hypothesis in `diagnoseNamedDemand_isEmpty_iff` (`BlockingReason.lean:226-282`). (-285 LOC)
- **Direct `List.filterMap_eq_nil_iff` proof in `BlockingReason.lean:46-184`:**
  - `diagnose_isEmpty_iff_admissible` currently relies on 5 separate 20-line membership `iff` lemmas (`lines 60-147`), each brute-forcing $2^4 = 16$ `by_cases` branches. Because `l₁ ++ l₂ = [] ↔ l₁ = [] ∧ l₂ = []`, `diagnose_isEmpty_iff_admissible` simplifies directly in ~15 lines (and each individual `mem_diagnose_iff` simplifies via `List.mem_append` without 16-way `by_cases`). (-85 LOC)
- **Lean 4 `module` `private structure` instead of `private opaque ... : Σ carrier, A ≃ carrier` (`Evidence.lean:31,148,162,336`, `Launch.lean:40`, `ResourceReserved.lean:607`):**
  - Six ad-hoc `Σ carrier : Type, Adapter ≃ carrier` opaque wrappers in `HydraCompletionPostgres` can use Lean 4.37's `module`-system `private mk ::` structures (already used in `VerifiedPromotion` and `StrictSortedBy`!), eliminating `.2` / `.2.symm` casts.

### 3. Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)
- **Typed SQL codec & parameterized query macro / typeclass (`FromSqlRow`, `ToSqlParam`):**
  - Across `HydraCompletionSql/Codec.lean` (304 LOC), `RouteObservation.lean` (101 LOC), `Postgres/ResourceReserved.lean` (`HeldPage.decodeRow`, `Decision.parse`), and `SQLite/ResourceReserved.lean` (`decodeRecordedGrant`, `decisionPage`), >600 LOC hand-encode values into SQL literals/hex strings and hand-split `:` / `|` / JSON-array query outputs. Deriving `FromSqlRow` / `StrictJson` over FFI bound parameters (`sqlite3_bind_*` / `PQexecParams`) eliminates ad-hoc delimiter codecs and SQL-injection-prone string interpolation (`s!"... '{assignment}'"`).

### 4. Dependent Types & Total Domains (Rule 11)
- **Stringly-validated `Promotion.Request` (`Coordinator.lean:47-70`, `Route.lean:31-47`):**
  - `Request` stores 5 raw `String`s and unconstrained `expected`/`candidate : Route`, checking `request.valid : Bool` repeatedly (`Coordinator.lean:118, 178, 318`; `Route.lean:33`; `Postgres/PromotionRoute.lean:200`; `SQLite/PromotionRoute.lean:112`). Also `Coordinator.lean:328` checks `validFence` and immediately re-checks it inside `Ready.check` (`line 330`). Defining `NonEmptyId := { s : String // !s.isEmpty }` and ` epochAdvance : expected.epoch < candidate.epoch` inside `Request` makes invalid requests unrepresentable (deleting `.invalidRequest`, `Request.valid`, `Request.epoch_advances`, and repeated runtime guards).
- **Bounded SQL blobs (`BytesLe 16384`, `NonEmptyBytesLe 4096`):**
  - `Sql.encodeDispatchDescriptor` (`Codec.lean:99-103`), `Postgres/ResourceReserved.lean:33-38`, `Postgres/Evidence.lean:43`, `SQLite/History.lean:231-235`, and `Codec.lean:183-187` all perform runtime byte-length checks (`> 16384` or `1..4096`) inside `IO` on every call instead of accepting a refined `BoundedUtf8 16384` / `BoundedBytes 16384` at the boundary.
- **String-sniffing SQL transactions in `Postgres/Gate.lean:40-87`:**
  - `splitExplicitTransactions` inspects raw `Array String` commands for `"BEGIN ISOLATION LEVEL READ COMMITTED READ WRITE;"` and `"COMMIT"` substrings to route between FFI and `psql`. Make transaction boundaries typed (`TxBatch`) rather than parsing raw SQL text at runtime.

### 5. Parallel / Monomorphized Implementations
- **315 LOC of `*Of` → monomorphized pass-through wrappers in `HydraCompletionApi`:**
  - `Completion.lean:202-280` (`History` wrapping `HistoryOf`, 79 LOC),
  - `AuthorizedCompletion.lean:254-328` (`State` wrapping `StateOf`, 75 LOC),
  - `GrantRecovery.lean:388-548` (`State` wrapping `StateOf`, 161 LOC).
  - Defaulting `(Outcome : Type* := Completion.Outcome)` on `History` / `State` eliminates all 315 LOC with zero loss of ergonomics.
- **Cooperative vs Fenced PostgreSQL Promotion twins in `Postgres/Promotion.lean` (`lines 195-345` vs `422-600`, ~210 duplicated LOC):**
  - `Candidate` vs `FencedCandidate`, `observe` vs `observeFenced`, `checkCandidate` vs `checkFencedStandbyCore`/`checkFencedPromoted`, `promote` vs `promoteFenced`, and `activateM` vs `fencedActivate` duplicate the entire standby/promoted observation and `pg_promote` pipeline.
- **Postgres vs SQLite PromotionRoute twins (`Postgres/PromotionRoute.lean` 246 LOC vs `SQLite/PromotionRoute.lean` 195 LOC):**
  - Identical 2-table schema (`routes` + `operations` with `one_pending_operation` partial unique index) and identical 4 operations (`provision`, `observe`, `begin`, `install`) feeding the same `SqlObservation` parser (`RouteObservation.lean`), duplicated across 118 lines of PL/pgSQL and 135 lines of SQLite `TEMP TABLE` SQL.
- **Postgres vs SQLite Store / Reserved / Evidence / ResourceReserved twins (`2,486 LOC` Postgres vs `1,326 LOC` SQLite = 3,812 LOC combined):**
  - Both implement the exact same `Store`, `GuardedStore`, `RecoverableStore`, `EvidenceStore`, `ReservedStore`, `ReservedEvidenceStore`, `ResourceReservation.Store`, `HeldPage`/`heldPage`, and `turnoverWhen` contracts in engine-specific procedural SQL instead of sharing one transactional Lean state-machine interpreter over a thin parameterized row-access trait (`SqlBackend`).

### 6. Proof-Surface Collapse
- **Huge downstream `*Laws` win:** Replacing the 15+ PL/pgSQL functions and 15+ SQLite `TEMP TABLE` multi-statement scripts with **one shared pure-Lean transactional state-machine runner** over a minimal FFI row store (`SELECT ... FOR UPDATE` / `BEGIN IMMEDIATE` → pure `HydraCompletionApi` transition → `INSERT`/`UPDATE`) means:
  1. The state-transition logic executed in production *is literally* the verified `HydraCompletionApi` code (Conal Rule 8), eliminating ~2,400 LOC of unverified procedural SQL strings and colon-delimited codecs.
  2. Downstream `hydra-lib-completion-laws` proofs reduce to proving the 5-method row-store lens laws (`get-put`, `put-get`) once per FFI backend rather than re-verifying every domain operation's SQL encoding.

### 7. Quantified LOC Table — `packages/storage/completion`

| Package | Current LOC | Target Derived LOC | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---|
| `storage/completion/api` | 3,134 | 2,090 | -1,044 | Default `Outcome` param deleting `*Of` wrapper twins (-315); `EvidencedCompletion` as `abbrev` of `GrantRecovery.StateOf` (-235); `Std.TreeMap NonblankString Nat` replacing `CanonicalLimits`/`CanonicalCharges`/`alignGo` (-285); simplify `BlockingReason` proofs (-125); unify `RecoverableStore`/`EvidenceStore` (-84) |
| `storage/completion/core` | 457 | 355 | -102 | Refine `Promotion.Request` (`NonEmptyId`, `epochAdvance`) eliminating `.invalidRequest`, `Request.valid`, and duplicate `validFence` checks |
| `storage/completion/implementations/sql` | 405 | 550 | +145 | Hosts the **shared backend-agnostic SQL state-machine interpreter** (`CompletionSqlEngine`) over parameterized FFI transactions, replacing colon-delimited text parsers in `Codec.lean` (-220) with +365 LOC shared transactional logic |
| `storage/completion/implementations/postgres` | 3,431 | 1,680 | -1,751 | Delegate `Store`, `Reserved`, `Evidence`, `PromotionRoute`, `ResourceReserved` transitions to shared `CompletionSqlEngine` over `PostgresFfi` parameterized queries (-1,540); unify cooperative & fenced promotion in `Promotion.lean` (-211) |
| `storage/completion/implementations/sqlite` | 1,521 | 620 | -901 | Delegate `Store`, `History`, `Evidence`, `PromotionRoute`, `Reserved`, `ResourceReserved` transitions to shared `CompletionSqlEngine` over `SQLiteFfi` parameterized queries (-901) |
| `storage/completion/implementations/routing` | 95 | 80 | -15 | Use refined `Promotion.Request` and `SafeAbsPath` |
| **Subtotal (`storage/completion`)** | **9,043** | **5,375** | **-3,668** | **-40.6% net reduction** |

---

## 4. `packages/storage/notifications/{core,implementations}` (12 files, 1,448 LOC)

### Files Read (12 / 12)
- `packages/storage/notifications/core` (5 files, 492 LOC): `Notifications/BuildDecisions.lean` (81), `Notifications/Inbox.lean` (54), `Notifications/Runtime.lean` (64), `Notifications/Subscribers.lean` (52), `Notifications.lean` (241).
- `packages/storage/notifications/implementations/json` (4 files, 232 LOC): `BuildDecisions.lean` (64), `Journal.lean` (52), `Occurrence.lean` (26), `Recovery.lean` (90).
- `packages/storage/notifications/implementations/postgres` (1 file, 373 LOC): `Postgres.lean` (373).
- `packages/storage/notifications/implementations/sqlite` (2 files, 351 LOC): `BuildDecisions.lean` (110), `SQLite.lean` (241).

### What Already Follows Denotational Guidance
- `HydraNotifications/Notifications.lean` builds directly on `Hydra.Semantics.TwoStageLedger.Keyed` (`Entry`, `WriteResult`, `State`) rather than inventing a separate state model for notification outboxes and inboxes.
- `HydraNotificationsJson/Recovery.lean:59-71` (`Represents`) explicitly states both pointwise lookup agreement (`atKey`) and surjectivity onto stored keys (`covered`, ruling out phantom untyped rows in full-table `pending` scans).

### 1. Denotational Gaps (Conal Rules 2, 3, 6, 8, 9)
- **Hex-over-JSON-over-delimited-text SQL encoding + per-write runtime round-trip check (`Journal.lean:15-50`, `Postgres.lean:122-126`, `SQLite.lean:92-96`):**
  - Instead of passing raw compressed-JSON UTF-8 `ByteArray`s as bound FFI `BLOB`/`bytea` parameters and reading typed columns, both SQL adapters hex-encode every JSON field into SQL text literals (`pg_catalog.decode('<hex>', 'hex')` / `X'<hex>'`), concatenate query results with `:` or `|` delimiters and a leading `count(*)` line (`Postgres.lean:162-175`, `SQLite.lean:166-173`), and run `literal` (`encode` → `Hex.decode` → `fromUTF8?` → `Json.parse` → `fromJson?` → re-`encode` equality check!) at runtime on **every single write and lookup**!
- **Duplicate `casClassifySql` state-machine semantics in both SQL adapters (`Postgres.lean:295-360` vs `SQLite.lean:195-238`):**
  - `Postgres.Mutation.{written, fallback, answer, commit, change}` + `Postgres.Journal` and `SQLite.{effect, commit, tag}` + `SQLite.Snapshot` both re-model the exact same `casClassifySql` SQL `CASE` expression over `Raw := State String String String String` so downstream `*Laws` can prove refinement to `TwoStageLedger.Keyed` twice.

### 2. Concrete `Mathlib` / `Batteries` / `Std` Replacements
- **`List.partition` + `Std.HashSet` / `Finset` in `Notifications.lean:133-138` (`prioritize`):**
  - `prioritize` runs two passes of `inventory.filter` calling `hints.contains` on a `List Id` ($O(|hints| \cdot |inventory|)$). `let (hi, lo) := inventory.partition (hintSet.contains ·.id); hi ++ lo` with `Std.HashSet`/`TreeSet` is single-pass $O(|inventory|)$.
- **Reuse `Hydra.Hex.isLowerHex 64` in `HydraNotificationsJson/BuildDecisions.lean:45-47`:**
  - `rosterBinding` manually checks `journal.identity.utf8ByteSize == 64 && journal.identity == journal.identity.toLower && (Hydra.Hex.decode journal.identity).isSome` instead of `Hydra.Hex.isLowerHex 64 journal.identity` and uses imperative `Array.contains` loops instead of `Array.allDistinct`.

### 3. Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)
- **`deriving StrictJson` in `HydraNotificationsSQLite/BuildDecisions.lean:18-24` and `Occurrence.lean:16-24`:**
  - Replaces manual `FromJson Journal` field-whitelist checking (`["backend", "database", "identity"].contains key`).

### 4. Dependent Types & Total Domains (Rule 11)
- **Redundant duplicate `Subscriber` stored in `Subscribers` / `BuildDecisions` (`Subscribers.lean:16-33`, `BuildDecisions.lean:34-56`):**
  - `Subscribers.occurrence` constructs `Occurrence (Event × Subscriber) Subscriber Payload` as `⟨(event, subscriber), subscriber, payload⟩` — storing `subscriber` in *both* `id.2` and `binding.destination` — and `Subscribers.receiver` must then check `if row.id.2 = row.binding.destination` at runtime on every `deliver` and `verify`! Setting `Destination := Unit` (or projecting `destination` from `id.2`) makes inconsistent subscriber bindings unrepresentable.

### 5. Parallel / Monomorphized Implementations
- **5x copy-pasted `IO` vs `[Monad m]` definitions + `:= rfl` bridge theorems in `notifications/core` (~85 duplicated LOC):**
  - `Notifications.lean:160-189`: `attempt` vs `attemptM` + `attempt_eq_attemptM := rfl`
  - `Notifications.lean:199-240`: `reconcile` vs `sweepWithM` + `reconcile_eq_sweepWithM`
  - `Inbox.lean:24-53`: `receiver` vs `receiverM` + `receiver_toM := rfl`
  - `Subscribers.lean:24-51`: `receiver` vs `receiverM` + `receiver_toM := rfl`
  - `BuildDecisions.lean:40-80`: `receiver` vs `receiverM` + `receiver_toM := rfl`, `retained` vs `retainedM` + `retained_eq_retainedM := rfl`.
  - Because `Store` (`StoreM IO`) and `Receiver` (`ReceiverM IO`) are *already* `abbrev`s, keeping only the `[Monad m]` definitions works transparently for `IO` with zero duplicate code!
- **Dead SQL helpers inside `HydraNotificationsSQLite/SQLite.lean:69-88` (20 LOC):**
  - `private def slot`, `private def mutation`, `private def selectEntry`, `private def selectPending` are never called by `History.store` (`lines 119-174`), which re-inlines all four SQL templates!
- **Postgres vs SQLite Notification Journal twins (`Postgres.lean` 373 LOC vs `SQLite.lean` 241 LOC):**
  - Share identical 5-column `(scope, id, destination, payload, receipt)` schema, `literal`, `decodeWriteResult`, `tag`, `History.store` (`record`, `acknowledge`, `recordBatch?`, `acknowledgeBatch?`, `lookup`, `pending`), `History.publisher`, and `Journal`/`Snapshot` refinement structures (~210 LOC directly shared once parameterized over a small SQL dialect/FFI row store).

### 6. Proof-Surface Collapse
- Unifying `Postgres.lean` and `SQLite.lean` over a single `SqlNotificationEngine` (backed by FFI `BLOB`/`bytea` parameterized statements or one shared `casClassifySql` semantics in `Recovery.lean`) halves the `hydra-lib-notifications-laws` SQL refinement proof surface, and deleting the 5 redundant `IO`-monomorphized `*` twins deletes all `*_toM` bridge lemmas.

### 7. Quantified LOC Table — `packages/storage/notifications`

| Package | Current LOC | Target Derived LOC | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---|
| `storage/notifications/core` | 492 | 380 | -112 | Keep single `[Monad m]` definitions (delete 5 `IO` copy-pastes + `*_toM` lemmas, -85); eliminate duplicate `Subscriber` in `Destination` (-15); single-pass `prioritize` (-12) |
| `storage/notifications/implementations/json` | 232 | 250 | +18 | Hosts shared `SqlNotificationEngine` + unified `casClassifySql` transition model (+70) while simplifying `rosterBinding` with `Hex.isLowerHex`/`allDistinct` and FFI blob codecs (-52) |
| `storage/notifications/implementations/postgres` | 373 | 195 | -178 | Delegate `History.store`, `literal`, `decodeWriteResult`, `tag`, and `Journal` model to shared engine (-178) |
| `storage/notifications/implementations/sqlite` | 351 | 195 | -156 | Delete dead `slot`/`mutation`/`selectEntry`/`selectPending` (-20); delegate `History.store` & `Recovery` model to shared engine (-120); `deriving StrictJson` in `BuildDecisions.lean` (-16) |
| **Subtotal (`storage/notifications`)** | **1,448** | **1,020** | **-428** | **-29.6% net reduction** |

---

## 5. `packages/storage/store/{api,implementations}` (27 files, 4,527 LOC)

### Files Read (27 / 27)
- `packages/storage/store/api` (12 files, 1,597 LOC): `AddressedClosure.lean` (130), `AdmissibleRealization.lean` (49), `Availability.lean` (163), `Capabilities.lean` (176), `Evaluation.lean` (262), `NamedReceipt/Handoff.lean` (47), `NamedReceipt/Report.lean` (13), `NamedReceipt.lean` (153), `Publication.lean` (141), `PublicationEvidence.lean` (289), `Realization.lean` (123), `Retention/Handle.lean` (51).
- `packages/storage/store/implementations/nix` (14 files, 2,780 LOC): `ArtifactTransfer.lean` (65), `DerivationFootprint.lean` (159), `DerivationReplica.lean` (265), `DestinationReader.lean` (93), `DurablePublication.lean` (338), `MutablePublication.lean` (111), `NamedReceipt/Handoff.lean` (27), `NamedReceipt/Probe.lean` (52), `NamedReceipt.lean` (186), `PublicationEvidence.lean` (300), `PublicationSelection.lean` (169), `RealizationObservations.lean` (162), `Retention.lean` (722), `VerifiedTransfer.lean` (131).
- `packages/storage/store/implementations/replica-sqlite` (1 file, 150 LOC): `Registry.lean` (150).

### What Already Follows Denotational Guidance
- `HydraStoreApi/Availability.lean` (1–163), `AddressedClosure.lean` (1–130), `Publication.lean` (1–141), `Realization.lean` (1–123), and `Evaluation.lean` (1–262) are exemplary denotational modules: `Availability` models store reachability via `Mathlib.Basic.Rel.SetRel`, proves `galoisConnection_referenceClosure_usableRoots`, and instantiates `Mathlib.Order.Closure.ClosureOperator.ofPred`, while `PublicationEvidence.lean` bridges finite `Std.TreeMap String Metadata` certificates (`checkClosure_sound`, `checkRequisites_sound`) directly to `AddressedClosure.usable` and `Availability.referenceClosure`.

### 1. Denotational Gaps (Conal Rules 3, 4, 6, 7, 8)
- **Four overlapping 3-phase Nix transfer protocols (`ArtifactTransfer.lean`, `VerifiedTransfer.lean`, `DerivationReplica.lean`, `DurablePublication.lean` — 799 LOC combined):**
  - All four express the same denotational operation — *verified closure transport* between two store views (`observeOrigin` → `nix copy` → `captureDestination` + `sameObservation`/`sameMetadata` check) — yet define five separate proof-carrying receipt structures (`ArtifactsReceipt`, `SelectionReceipt`, `DerivationReplica.Receipt`, `DerivationReplica.AdvertisedReceipt`, `DurablePublication.PublishedReceipt`) and 6 different `nix` subprocess wrappers (`PublicationEvidence.invoke`, `DurablePublication.runNix`, `Retention.invoke`, plus raw `IO.Process.output` in `DerivationReplica.lean:216,233`, `PublicationSelection.lean:160`, and `RealizationObservations.lean:146`).
- **`RealizationObservations.lean` (`lines 24-70`) re-implements flat-domain partial map union over `Std.HashMap`:**
  - `Observations` (`paths : Std.HashMap (String × String) String`) with `addPath` (`lines 51-57`: insert if absent, no-op if equal, error if different) is a finite carrier for the partial-map join semilattice (`Hydra.Realization.Interpretation` ordered by `Extends`). Backing `Observations` by `Std.TreeMap (String × String) String` (with a generic consistent-merge operation in `foundation/semantics`) gives deterministic iteration and direct algebraic refinement to `Interpretation.Extends`.

### 2. Concrete `HydraFoundation` / `HydraFoundationIo` / `Std` Replacements (Eliminating Reinvented Primitives)
- **`HydraStore/PublicationEvidence.lean:80-175` (96 LOC) → `Hydra.Process.runChildUntil` (`HydraFoundationIo/Process.lean`):**
  - `readBounded`, `readStderrBounded`, `drainStream`, `cleanupChild`, `pollChild`, and `runWithDeadline` re-implement deadline-bounded subprocess spawning with dedicated stdout/stderr tasks and 5ms sleep polling. (-80 LOC)
- **`HydraStore/Retention.lean` reinventing `HydraFoundation` & `HydraFoundationIo`:**
  - `Retention.lean:25-29` (`freshIdentity`) → `Hydra.Hex.randomHex 32` (`Hex.lean:128`).
  - `HydraStore/NamedReceipt.lean:72-73` (`freshTag`) → `Hydra.Config.randomByteArrayJson 16` (`Config.lean:465`).
  - `Retention.lean:162-167` (`public def absentOr`) → `Hydra.Fs.absentOr` (`Fs.lean:10`, character-for-character duplicate).
  - `Retention.lean:141-145, 433-436, 688-695` (`withLock` & manual `tryLock`/`unlock`) → `Hydra.Fs.withFileLock` (`Fs.lean:26`).
  - `Retention.lean:206-219` (`writeAtomicFile` & `writeRecord`, the latter missing `flush` and error cleanup) → `Hydra.Fs.writeAtomic` (`Fs.lean:66`).
  - `Retention/Handle.lean:12-13` (`validIdentity`) & `StoreApi/NamedReceipt.lean:94` → `Hydra.Hex.isLowerHex 64`. (-55 LOC)
- **`HydraStoreReplicaSQLite/Registry.lean:81-98` → `Std.TreeMap` canonical ordering:**
  - Re-proves `string_lt_trans` and `string_lt_irrefl` a *third* time, runs `StrictSortedBy.checkArray` on `rows`, inserts into `table : Std.TreeMap String Metadata`, and *also* checks `unless table.toArray == rows` (`line 96`)! Since `table.toArray` is strictly sorted with unique keys by `Std.TreeMap`'s invariant, `table.toArray == rows` *already* implies `rows` was strictly sorted and duplicate-free, making `string_lt_trans`, `string_lt_irrefl`, and `StrictSortedBy.checkArray` 100% redundant! (-18 LOC)

### 3. Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)
- **`deriving StrictJson` across `DurablePublication.lean`, `Retention/Handle.lean`, `Retention.lean`, `MutablePublication.lean`, `NamedReceipt.lean`:**
  - `PrivateS3Cache.fromJsonStrict` (`DurablePublication.lean:77-83`), `Target.fromJsonStrict` (`lines 164-177`), `Handle.canonical`/`Handle.decodeReference` (`Retention/Handle.lean:28-49`), and `NamedReceipt.decodeRoots` (`StoreApi/NamedReceipt.lean:99-134`) hand-check unknown JSON keys and canonical round-trips. (-95 LOC)

### 4. Dependent Types & Total Domains (Rule 11)
- **Arity-indexed `Claim (n : Nat)` / `Vector Artifact (n + 1)` unifying `Claim` and `ClaimRoots` (`StoreApi/NamedReceipt.lean:25-151`, `HydraStore/NamedReceipt.lean:18-185`):**
  - `Claim` (1 root) and `ClaimRoots` (`roots : Array Artifact` + `nonempty : !roots.isEmpty = true`) duplicate the entire `NamedReceipt` API and implementation: `Confirmed` vs `ConfirmedRoots`, `confirm` vs `confirmRoots`, `checked` vs `checkedRoots`, `observe` vs `observeRoots`, `Transfer` vs `TransferRoots`, `cacheTransfer` vs `cacheTransferRoots`, `stage` vs `stageRoots`, `receive` vs `receiveRoots` (~120 LOC of pure arity duplication!).
  - Indexing by root list/vector (`Claim (roots : NonEmpty Artifact)` or `ClaimRoots` with `Claim` as `{ c : ClaimRoots // c.roots.size = 1 }` / `Vector Artifact n`) collapses every `*` / `*Roots` pair into one polymorphic definition.
- **Refined store basenames, selectors, and signing key paths (`DurablePublication.lean:33-180`, `Retention.lean:126-153`):**
  - `CachePolicy` validates `binaryCacheSelector` during `fromJsonFields` (`line 123`) and then re-validates `unless binaryCacheSelector u` on every `readSelector` / `writeSelector` / `Target.selectors` / `Target.publicKey` call (`lines 136, 146, 175, 181, 198, 297`)! Storing refined `CacheSelector` and `SafeSigningKeyPath` inside `CachePolicy`/`Target` makes `readSelector` and `writeSelector` total (`String`, not `Except String String`).

### 5. Parallel / Monomorphized Implementations
- **8x `*` vs `*WithVerifyOptions` twins across `PublicationEvidence.lean` and `Retention.lean` (~95 duplicated LOC):**
  - `PublicationEvidence.lean:219-272`: `verifyCaptured` vs `verifyCapturedWith`, `capture` vs `captureWithVerifyOptions`.
  - `Retention.lean:248-260, 322-416, 461-474, 616-625`: `capture` vs `captureWith`, `finish` vs `finishWith`, `prepareLocked` vs `prepareLockedWith`, `prepareBinding` vs `prepareBindingWith`, `ensure` vs `ensureWithVerifyOptions`, `observe` vs `observeWith`, `observeReference` vs `observeReferenceWithVerifyOptions`.
  - A single default argument `(verifyOptions : Array String := #[])` collapses all 8 pairs!

### 6. Proof-Surface Collapse
- Collapsing `Claim` + `ClaimRoots` and `*` + `*WithVerifyOptions` removes duplicate `vcgen` targets in `hydra-lib-store-laws` (note `HydraStore/NamedReceipt.lean:64` explicitly admits `confirm` was duplicated solely to stay "unfolded for `vcgen` callers"!), while unifying the 4 closure-transfer receipts under one `TransferReceipt` eliminates repeated `sameMetadata`/`sameObservation` preservation proofs.

### 7. Quantified LOC Table — `packages/storage/store`

| Package | Current LOC | Target Derived LOC | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---|
| `storage/store/api` | 1,597 | 1,465 | -132 | Unify `Claim`/`ClaimRoots` (-75); `deriving StrictJson` & `Hex.isLowerHex` in `NamedReceipt` and `Retention/Handle` (-57) |
| `storage/store/implementations/nix` | 2,780 | 2,060 | -720 | Reuse `Hydra.Process.runChildUntil` (-80) & `Hydra.Fs`/`Hex`/`Config` (-55); default `verifyOptions := #[]` across 8 twin pairs (-95); unify `NamedReceipt` `*`/`*Roots` twins (-110); unify 4 closure-transfer wrappers & `nix` CLI runner (-240); refine `CachePolicy`/`Target` & `deriving StrictJson` (-140) |
| `storage/store/implementations/replica-sqlite` | 150 | 120 | -30 | Drop redundant `StrictSortedBy.checkArray` + `string_lt_*` (-18); reuse `SQLiteFfi` parameterized queries (-12) |
| **Subtotal (`storage/store`)** | **4,527** | **3,645** | **-882** | **-19.5% net reduction** |

---

## 6. `packages/substrates/nix/{api,api-activity,implementations}` (17 files, 1,861 LOC)

### Files Read (17 / 17)
- `packages/substrates/nix/api` (8 files, 597 LOC): `DerivationEvidence.lean` (137), `DerivationJson.lean` (180), `ExecutionPolicy.lean` (20), `Iets/Report.lean` (51), `Nix/Path.lean` (37), `Outputs.lean` (28), `Partition.lean` (110), `Report.lean` (34).
- `packages/substrates/nix/api-activity` (1 file, 67 LOC): `Activity/Types.lean` (67).
- `packages/substrates/nix/implementations/cli` (7 files, 1,126 LOC): `Direct.lean` (211), `Iets.lean` (187), `IetsContext.lean` (195), `Nix/Log.lean` (83), `Nix.lean` (61), `NixActivities.lean` (221), `Realization.lean` (168).
- `packages/substrates/nix/implementations/managed-build` (1 file, 71 LOC): `NixExecutionBoundary/Build.lean` (71).

### What Already Follows Denotational Guidance
- `HydraNixApi/Partition.lean` (1–36) uses dependent types idiomatically (`Geometry` carrying `0 < count` and `count < UInt32.size`, `Partition.chunk : Fin geometry.count`, `Geometry.chunks := Array.ofFn id`).
- `HydraNix/Direct.lean:36-47` (`ObservedDerivation`) bundles the raw JSON text, parsed `Document`, parse witness `DerivationJson.parse json = .ok document`, and `DerivationEvidence.Observation` into one proof-carrying value for offline replay (`interpretRealization`).

### 1. Denotational Gaps (Conal Rules 3, 6, 8, 11)
- **Converting `Lean.Json` finite maps (`Std.TreeMap.Raw`) into `Array (String × α)` association lists and then re-proving key uniqueness at runtime (`DerivationJson.lean:51-91`, `Outputs.lean:1-28`, `DerivationEvidence.lean:87-125`, `Realization.lean:15-99`):**
  - `DerivationJson.readObject` (`lines 87-91`) decodes JSON objects (`Std.TreeMap.Raw String Json`, whose keys are *already* strictly sorted and unique!) into `Array (String × α)` association arrays for `Document.derivations`, `Derivation.outputs`, `Derivation.inputDerivations`, and `InputDerivation.dynamicOutputs` (and `Realization.Bundle.outputs` at `Realization.lean:58-77` does the same).
  - Throwing away the map invariant forces `Document.find?` (`line 68`) and `Bundle.output?` (`Realization.lean:98`) to run $O(n)$ `Array.find?` scans, and forces `DerivationEvidence.Observation` (`lines 98-124`) to carry `uniqueEntry : Outputs.named document.derivations ... = [derivation]` and `uniqueOutput : Outputs.named derivation.outputs ... = [declaration]` checked at runtime!
  - Keeping `Std.TreeMap` directly makes lookup $O(\log n)$, makes `uniqueEntry` and `uniqueOutput` true by type, and directly matches `Hydra.Realization.Interpretation` (`Derivation → Option (Name → Option Artifact)`).
- **Coupling `DerivationJson.lean:115-156` to `Std.DTreeMap.Internal.Impl` private constructors:**
  - `buildInputNode` / `buildInputObj` pattern-match directly on `Std.DTreeMap.Internal.Impl.leaf` and `.inner` (`fields.inner.inner`). Bounding recursion by fuel (`json` byte length + 1) over public `Json.getObj?` / `TreeMap.Raw.foldlM` stays total without depending on `Std` internal constructors.

### 2. Concrete `HydraFoundation` / `HydraFoundationIo` Replacements
- **`HydraNixApi/Nix/Path.lean:8-9` (`isBase32Char`) → `Hydra.Hex.isNixBase32Char` (`HydraFoundation/Hex.lean:19-20`):** Exact duplicate.
- **`HydraNix/Nix/Log.lean:16-65` & `HydraNix/Iets.lean:38-50` → `Hydra.Process.runChildUntil` (`HydraFoundationIo/Process.lean:64`) + shared 64 KiB tail reader:**
  - `Nix/Log.lean:40-65` hand-rolls a deadline-bounded `IO.Process.spawn` + `IO.asTask` + `while (← IO.monoMsNow) < untilMs ... IO.sleep 10` loop, and both `Nix/Log.lean:16-38` (`readTail`) and `Iets.lean:38-50` (`readStderrTail`) implement 64 KiB sliding-tail stream readers. (-55 LOC)
- **`HydraNix/Nix.lean:16-24, 34-43` & `HydraNix/Direct.lean:14-30` → `Hydra.Process.runChecked` (`HydraFoundationIo/Process.lean:12`):** Replaces repeated `IO.Process.output` + exit-code error formatting. (-25 LOC)
- **`HydraNixActivityApi/Activity/Types.lean:12-16, 23-27` → `deriving BEq`:** Manual `instance : BEq ActivityKind` and `instance : BEq ActivityOutcome` right below `deriving DecidableEq, Repr`! (-12 LOC)

### 3. Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)
- **`deriving StrictJson` in `Iets/Report.lean:14-47`, `Partition.lean:55-96`, `IetsContext.lean:47-61`:** Eliminates auxiliary one-off private `FromJson` structs (`ReportHeader`, `JobRow`, `DiagnosticRow`, `VersionField`, `BranchInventoryMode`, `ProfileBindingDescriptor`, `BranchInventoryVersion`). (-45 LOC)

### 4. Dependent Types & Total Domains (Rule 11)
- **Four separate store-basename validators (`Nix/Path.lean:24-35`, `Realization.lean:33-40`, `DerivationEvidence.lean:51-71`, `DerivationJson.lean:98-107`):**
  - Defining `StoreBasename` and `DrvBasename` subtypes once in `HydraNixApi.Nix.Path` replaces `storeBasename?`, `baseName`, `derivationBaseName`, and inline `fileName`/`"."`/`".."` checks across all 4 files. (-45 LOC)

### 5. Parallel / Monomorphized Implementations
- **64 KiB stream-tail readers duplicated between `Nix/Log.lean:16-38` and `Iets.lean:38-50`.**
- **4x store-basename extractors across `Path.lean`, `Realization.lean`, `DerivationEvidence.lean`, `DerivationJson.lean`.**

### 6. Proof-Surface Collapse
- Representing `DerivationJson.Document` and `Derivation.outputs` with `Std.TreeMap` deletes `uniqueEntry`/`uniqueOutput` obligations from `DerivationEvidence.Observation` and gives `Std.TreeMap` lookup lemmas directly to `hydra-lib-nix-laws`.

### 7. Quantified LOC Table — `packages/substrates/nix`

| Package | Current LOC | Target Derived LOC | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---|
| `substrates/nix/api` | 597 | 455 | -142 | `Std.TreeMap` in `DerivationJson`/`DerivationEvidence` (-65); unified `StoreBasename`/`DrvBasename` & `Hex.isNixBase32Char` (-32); `deriving StrictJson` in `Iets/Report` & `Partition` (-45) |
| `substrates/nix/api-activity` | 67 | 55 | -12 | `deriving BEq` on `ActivityKind` and `ActivityOutcome` (-12) |
| `substrates/nix/implementations/cli` | 1,126 | 970 | -156 | Reuse `Hydra.Process.runChildUntil`/`runChecked` + shared 64 KiB tail reader (-80); `Std.TreeMap` in `Realization.Bundle` & `StoreBasename` (-46); streamline `IetsContext` JSON decoding (-30) |
| `substrates/nix/implementations/managed-build` | 71 | 62 | -9 | Use `SafeAbsPath` in `buildCommand` (-9) |
| **Subtotal (`substrates/nix`)** | **1,861** | **1,542** | **-319** | **-17.1% net reduction** |

---

## 7. `packages/substrates/protocol/{api,implementations/grpc,sessions}` (31 files, 4,528 LOC)

### Files Read (31 / 31)
- `packages/substrates/protocol/api` (4 files, 131 LOC): `AuthorityCall/Unary.lean` (16), `AuthorityCall.lean` (45), `JointObservation.lean` (11), `RequestReply.lean` (59).
- `packages/substrates/protocol/implementations/grpc` (10 files, 1,262 LOC): `Grpc/Callback.lean` (22), `Grpc/Connection.lean` (24), `Grpc/Gzip.lean` (38), `Grpc/Replay.lean` (178), `Grpc/Routes.lean` (28), `Grpc/Varint.lean` (31), `Grpc.lean` (585), `Proto/Canonical.lean` (44), `Proto/Schema.lean` (150), `Proto/Strict.lean` (162).
- `packages/substrates/protocol/sessions` (17 files, 3,135 LOC): `AsyncAuthorityCall.lean` (295), `AuthorityCall/Projection.lean` (86), `AuthorityCall/Reply.lean` (37), `AuthorityCall/Unary.lean` (34), `AuthorityCall.lean` (663), `Dialogue.lean` (98), `Discovery.lean` (54), `DiscoveryProjection.lean` (135), `EndpointSteps.lean` (77), `JointObservation.lean` (78), `Progress.lean` (73), `ReceiptHandoff/Retention.lean` (175), `ReceiptHandoff.lean` (196), `RequestReply.lean` (85), `RequestReplyChoreo.lean` (279), `StraightLine.lean` (557), `Transcript.lean` (213).

### What Already Follows Denotational Guidance
- `HydraSessions/StraightLine.lean` (1–557), `Transcript.lean` (1–213), and `RequestReplyChoreo.lean` (1–279) provide a clean, reusable choreographic projection and hub-mediated completeness theorem (`trace_sound`, `trace_residual`, `trace_complete`) directly over `Cslib.Languages.Mech.Choreography` and `Cslib.Languages.StatefulProcesses.Network`.
- `HydraSessions/AsyncAuthorityCall.lean` (1–295) proves transport-to-session trace erasure (`project_to_authorityCall`) cleanly via `Cslib.LTS.IsSimulationMap` and `LTS.mapHom`.
- `HydraSessions/AuthorityCall/Projection.lean:58-84` characterizes key-based reply correlation cleanly as `Function.FactorsThrough answers key`.

### 1. Denotational Gaps (Conal Rules 3, 6, 7, 8, 9)
- **204-LOC non-dependent vs dependent twin inside `HydraSessions/AuthorityCall.lean` (`lines 1-456` vs `namespace Dep`, `lines 458-661`):**
  - `AuthorityCall.lean` defines `Phase`, `Message`, `Event`, `caller`, `Value`, `localSig`, `sig`, `cell`, `replyRel`, `exchange`, `Endpoint`, `endpoints`, `Configuration`, `serviceLts`, `initial`, `service_trace`, `service_completed_trace`, `Delivered`, `delivered_iff`, and `simulate_caller` for non-dependent `Reply : Type`, and then **re-defines all 20 declarations verbatim** under `namespace Dep` (`lines 458-661`) for dependent `Reply : Request → Type`!
  - By Conal Rule 8 ("Generalize the definition until one rule remains"), non-dependent `Reply : Type` is the constant family `fun (_ : Request) => Reply`. Defining `AuthorityCall` once over `{Reply : Request → Type}` with a 1-line `abbrev` for constant `Reply` deletes 200+ LOC immediately.
- **Artificial `protocol/api` vs `protocol/sessions` split over debunked `Cslib`-avoidance (`RequestReply.lean:3`):**
  - `HydraProtocolApi` (4 tiny files, 131 LOC) exists solely to avoid importing `Cslib` in `HydraTransport.Grpc`, causing `HydraProtocolApi/AuthorityCall/Unary.lean:8-14` (`receiveOne?`) and `HydraSessions/AuthorityCall/Unary.lean:24-32` (`receive?`) to duplicate the exact same singleton-array refinement check.
- **Split two-pass Protobuf validation vs schema projection (`Proto/Strict.lean` vs `Proto/Schema.lean`):**
  - `ProtoSchema.MessageIso.decode` (`Schema.lean:142-147`) calls lenient `Proto.Wire.decodeFields` instead of `Strict.decodeStrict` (`Strict.lean:64-126`), while `Strict.decodeStrict` validates wire bytes using a *separate* enum (`Strict.FieldKind` vs `ProtoSchema.ScalarKind`), re-encodes varints into `ByteArray` slices (`Strict.lean:104`: `Proto.Wire.encodeVarint ByteArray.empty value.toUInt64`), and pushes an intermediate `Array Field` only for `projectSchema` to linearly scan `fields` once per field (`O(F^2)`)!
  - Unifying `FieldSpec` (adding `required : Bool := false`) and decoding `ByteArray → Except String (HValues s)` directly in one strict streaming pass eliminates `Strict.FieldKind`, `ScalarKind.toStrict?`, intermediate `Array Field` allocation, varint re-encoding, and caller-side duplicate schema arrays.

### 2. Concrete `Mathlib` / `Cslib` / `HydraFoundation` Replacements
- **`HydraTransport/Proto/Strict.lean:144-161` → `HydraFoundation.Config` & `HydraSqlApi`:**
  - `Strict.decodeCanonical` (`lines 144-149`) duplicates `Hydra.Config.decodeCanonical` (`Config.lean:360-365`).
  - `Strict.canonicalNat` and `Strict.canonicalUInt64` (`lines 151-161`) duplicate `Hydra.Sql.parseCanonicalNat` and `parseCanonicalUInt64` (belongs once in `HydraFoundation`). (-20 LOC)
- **`HydraTransport/Grpc/Replay.lean:13-31` → `deriving instance DecidableEq`:**
  - Three manual 5-line tactic `DecidableEq` instances for `Hpack.HeaderField`, `H2.Response`, and `StreamResponse` collapse to `deriving instance DecidableEq for Hpack.HeaderField, H2.Response, StreamResponse`. (-15 LOC)

### 3. Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)
- **`deriving ProtoCodec` handler over `HydraTransport.Proto.ProtoSchema` (`Schema.lean:1-150`):**
  - `ProtoSchema` + `HValues` + `MessageIso` already implements the runtime generic representation for protobuf structs, but lacks a compile-time `deriving` handler or `Qq` macro. Adding a ~90-LOC `deriving ProtoCodec` handler in `HydraTransport.Proto` eliminates manual `ProtoSchema` field lists, nested tuple `MessageIso` boilerplate, and per-message canonical round-trip proofs across every gRPC service in Hydra.

### 4. Dependent Types & Total Domains (Rule 11)
- **Refined `Endpoint` (`ValidHost` + `Port := { p : UInt16 // 0 < p }`) in `Grpc.lean:29-33, 274` & `Connection.lean:11-15`:**
  - Eliminates repeated runtime checks `if host.isEmpty || host.contains '\x00' || port == 0 then throw ...` on every RPC call.
- **Unified connection target sum type in `Grpc.lean:272-505`:**
  - `Grpc.lean` duplicates `withConnectionBefore`, `callBefore`, `callCheckedBefore`/`callCheckedAddressBefore`, and `receiveCheckedBefore`/`receiveCheckedAddressBefore` for DNS `Endpoint` vs pre-resolved `SocketAddressV4`. A 2-constructor `ConnectTarget` collapses all four pairs.

### 5. Parallel / Monomorphized Implementations
- **`AuthorityCall` vs `AuthorityCall.Dep` (`HydraSessions/AuthorityCall.lean:1-456` vs `458-661`):** 204 LOC of non-dependent/dependent twins.
- **`CallError` vs `UnaryError` + `receiveChecked` vs `UnaryEndpoint.receiveChecked` (`HydraTransport/Grpc.lean:411-505`):** ~85 LOC of duplicate unary client error types and response classifiers inside the same file.
- **Unbundled `Transcript.*` vs `Transcript.Spec.*` (`HydraSessions/Transcript.lean:26-137` vs `153-211`):** 55 LOC repeating all 7 definitions/theorems twice.
- **`HydraProtocolApi/AuthorityCall/Unary.lean` (`receiveOne?`) vs `HydraSessions/AuthorityCall/Unary.lean` (`receive?`).**

### 6. Proof-Surface Collapse
- Unifying `AuthorityCall` and `AuthorityCall.Dep`, unifying `Strict.decodeStrict` directly with `ProtoSchema` (`HValues`), and merging `CallError`/`UnaryError` directly shrinks `hydra-lib-protocol-laws` (no separate `Strict` vs `ProtoSchema` vs `CanonicalCodec` bridge proofs, and one dependent `AuthorityCall` simulation theorem covers all unary RPCs).

### 7. Quantified LOC Table — `packages/substrates/protocol`

| Package | Current LOC | Target Derived LOC | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---|
| `substrates/protocol/api` | 131 | 0 (merged) | -131 | Merge pure types directly into `HydraSessions` (deletes duplicate `receiveOne?` and duplicate module headers) |
| `substrates/protocol/implementations/grpc` | 1,262 | 1,035 | -227 | Unify `CallError`/`UnaryError` & `Endpoint`/`SocketAddressV4` call helpers in `Grpc.lean` (-165); merge `Proto/Strict` + `Proto/Schema` + `Proto/Canonical` into one single-pass typed schema codec (-132, offset by +85 `deriving ProtoCodec` macro); `deriving DecidableEq` in `Replay.lean` (-15) |
| `substrates/protocol/sessions` | 3,135 | 2,845 | -290 | Absorbs ~95 non-redundant LOC from `protocol/api` (+95); collapse `AuthorityCall` + `AuthorityCall.Dep` (-204); deduplicate unbundled `Transcript` vs `Transcript.Spec` (-55); bundle repeated CSLib `Mech` `localSig`/`sig`/`Configuration` boilerplate (-126) |
| **Subtotal (`substrates/protocol`)** | **4,528** | **3,880** | **-648** | **-14.3% net reduction + unlocks `deriving ProtoCodec` across all gRPC services** |

---

## 8. `packages/substrates/sql/{api,implementations}` (19 files, 2,696 LOC)

### Files Read (19 / 19)
- `packages/substrates/sql/api` (7 files, 708 LOC): `Batch.lean` (102), `Contention.lean` (233), `Identifier.lean` (42), `KeyedPool.lean` (72), `Reply.lean` (59), `ReplyPlain.lean` (150), `SlotTracker.lean` (50).
- `packages/substrates/sql/implementations/postgres` (3 files, 426 LOC): `Codec.lean` (152), `Service.lean` (139), `Transaction.lean` (135).
- `packages/substrates/sql/implementations/postgres-ffi` (3 files, 694 LOC): `Connection.lean` (329), `Persistent.lean` (250), `Pool.lean` (115).
- `packages/substrates/sql/implementations/process` (1 file, 44 LOC): `Batch.lean` (44).
- `packages/substrates/sql/implementations/sqlite` (2 files, 312 LOC): `Client.lean` (240), `Lineage.lean` (72).
- `packages/substrates/sql/implementations/sqlite-ffi` (3 files, 512 LOC): `Connection.lean` (148), `Persistent.lean` (247), `Pool.lean` (117).

### What Already Follows Denotational Guidance
- `HydraSqlPostgresFfi/Connection.lean:20-30, 239-261` and `HydraSqlSQLiteFfi/Connection.lean:17-23, 51-72` already implement typed binary/bound parameter execution (`PostgresFfi.Param` with binary `int8`/`bytea`/`textArray`/`byteaArray` + 64-slot LRU `queryRowsPrepared`, and `SQLiteFfi.Param` with `sqlite3_bind_*` + `execBatchParams`), and `HydraSqlApi/Batch.lean:13-30` already introduces the capability-indexed `Tx (mode : TxAccess)` phantom type (`ReadOnlyTx`, `WriteTx`).

### 1. Denotational Gaps (Conal Rules 2, 3, 6, 7, 8)
- **Lowest-common-denominator `String → Bool → IO String` CLI abstraction sabotaging the FFI substrate (`HydraSqlApi/Batch.lean:10`, `Postgres/Service.lean:45-96`, `SQLite/Client.lean:11-222`):**
  - Even though both `PostgresFfi` and `SQLiteFfi` already support native transactions, prepared statements, and typed binary `ByteArray`/`Int64`/`String` bindings, `HydraSqlApi` keeps `abbrev Transaction := String → Bool → IO String` as the primary SQL abstraction so every call can fall back to spawning `psql` or `sqlite3` over stdin!
  - Maintaining this dual CLI/FFI lowest common denominator forces:
    1. Post-`COMMIT` stdout sentinel hacks (`commitMarker := "hydra-journal-committed"` in `Postgres/Transaction.lean:51-79`, `marker := "hydra-batch-finished"` in `SQLite/Client.lean:152-177`),
    2. Runtime SQL-text lexing inside the FFI driver (`SQLiteFfi/Persistent.lean:198-210`, `hasExplicitTransaction`, stripping `--` comments and `PRAGMA`s line-by-line to guess whether raw SQL text starts with `"BEGIN"`!) and raw string-slicing of `"BEGIN IMMEDIATE;"` in `SQLite/Lineage.lean:33-43`,
    3. Double-size hex-string expansion of every binary blob (`pg_catalog.decode('<hex>', 'hex')` in `Postgres/Codec.lean:20-31, 35-82` and `X'<hex>'` in `SQLite/Client.lean:20-26`) instead of zero-copy FFI `Param.bytea` / `Param.blob`.
  - Elevating a typed parameterized `MonadSqlTx` capability (`Tx (mode : TxAccess)` executing `SqlStmt Params Row` over `PostgresFfi` / `SQLiteFfi`, with fault-injection at the Lean `MonadSqlTx` interface rather than fake `psql`/`sqlite3` shell scripts) eliminates the CLI batch layer, SQL string-sniffing, and hex-literal codecs across both `substrates/sql` and `storage/{completion,notifications,store}`.

### 2. Concrete `HydraFoundation` / `HydraFoundationIo` Replacements
- **10 hex/blob wrapper aliases in `HydraSqlApi/{Batch,ReplyPlain}.lean` → `HydraFoundation.Hex`:**
  - `Batch.lean:67-95` (`decodeBlob`, `decodeBlobPure`, `decodeBlobExact`, `decodeBlobUtf8`, `decodeBlobIO`, `encodeBlob`) and `ReplyPlain.lean:49-79` (`decodeHex`, `decodeHexExact`, `decodeUtf8`, `decodeHexUtf8`, `decodeTextBlob`, `decodeTextBlobIO`) create 12 names for 3 functions in `HydraFoundation.Hex`. (-55 LOC)
- **`HydraSqlPostgresFfi/Persistent.lean:187-196` → `HydraFoundationIo/Time.lean`:**
  - `private def remainingMs` (`lines 187-190`) is a verbatim copy of `Hydra.Time.remainingMs` (`Time.lean:15-18`), and `(max 1 (min rem 2147483647)).toUInt32` (`line 195`) is the 4th copy of `Hydra.Time.clampPollMs` (`Time.lean:10`). (-10 LOC)

### 3. Lean 4 Metaprogramming (`deriving`, `Qq`, Macros, Elaborators)
- **Bidirectional `SqlEnum` / `SqlAppCode` bijection (`Contention.lean:177-227`):**
  - `SqlAppCode.code` (`lines 201-210`) and `SqlAppCode.ofCode?` (`lines 214-224`) manually mirror 9 string tags (`"P0401"`..`"P0409"`), just like `Outcome`, `Observation`, `ResolveResult`, `Permission`, `Claim`, `Retirement`, and `WriteResult` in `storage/{completion,notifications}`. A small `deriving SqlToken` macro (or finite `Fintype` lookup from `code`) derives `ofCode?` and `ofCode?_code : ofCode? c.code = some c` automatically.

### 4. Dependent Types & Total Domains (Rule 11)
- **Length-indexed `SlotPool (n : Nat)` (`[NeZero n]`) in `HydraSqlApi/SlotTracker.lean:12-48`:**
  - `SlotTracker` stores `active : Array Nat` detached from `slots : Array α`, requiring three defensive runtime `throw`s (`if slots.isEmpty`, `if st.active.size < slots.size`, and `else ... throw "pool index out of bounds"`, `lines 23-43`) plus `Array.set!`/`getD`. Pairing `slots : Vector α n` and `active : Vector Nat n` under `[NeZero n]` indexes every slot with `Fin n` (`Fin.ofNat n st.nextOverflow`), eliminating all 3 runtime error branches and bounds checks.
- **Complete migration from `Bool` read-only flag to `Tx (mode : TxAccess)` (`HydraSqlApi/Batch.lean:10, 51-58`, `Postgres/Transaction.lean:119-122`):**
  - `ReadOnlyTx.asTransaction` and `Postgres.readOnlyTx` adapt read-only handles back to `String → Bool → IO String` by throwing a runtime `IO.userError` when `readOnly = false`. Typing callers against `Tx mode` (`ReadOnlyTx` / `WriteTx`) catches write-on-readonly bugs at compile time and deletes both runtime adapters.
- **Typed `Param.numericArray` (`PostgresFfi/Connection.lean:28, 55-68, 114-121`):**
  - `Param.numericArray (values : Array String)` runs a 20-line decimal character scanner (`scanDecimalFrac`, `scanDecimalInt`, `isValidDecimalNumeric`) at runtime on every call instead of taking typed `Array Int` / `Array Nat` (or a refined `Decimal` subtype).

### 5. Parallel / Monomorphized Implementations
- **`PostgresFfi/{Persistent,Pool}.lean` (365 LOC) vs `SQLiteFfi/{Persistent,Pool}.lean` (364 LOC):**
  - Both implement the same mutex-guarded `ClientState` (`conn : Option Connection`, `closed : Bool`), `dropSlot`, health-checked `acquire`, `close`, `isOpen`/`isConnected`, `withClient`, and `KeyedResourcePool` + `SlotTracker` reader/writer pool (~230 LOC directly shared via a generic `ManagedConnection` + `ReadWritePool` in `HydraSqlApi`).
- **Pure (`Except String α`) vs `IO` parser twins across `Identifier.lean`, `Reply.lean`, and `ReplyPlain.lean` (~75 duplicated LOC):**
  - `decodeUInt64Pure`/`decodeUInt64`, `parseNat`/`parseNatIO`, `parseOptionalNat`/`parseOptionalNatIO`, `parseBool`/`parseBoolIO`, `decodeTextBlob`/`decodeTextBlobIO`, `parseSingleLinePure`/`parseSingleLine`, `parseOptionalLinePure`/`parseOptionalLine`, `parseLinesPure`/`parseLines`, `decodeJsonArrPure`/`decodeJsonArr`, `decodeJsonUInt64Pure`/`decodeJsonUInt64`.
- **4x `beginTransactionSql` copies:** `HydraSqlApi/Batch.lean:61`, `HydraSqlPostgres/Transaction.lean:20, 58-62`, `HydraSqlPostgresFfi/Connection.lean:295-298`, `HydraSqlPostgresFfi/Persistent.lean:13`.

### 6. Proof-Surface Collapse
- Exposing a single pure `Except String α` codec surface (instead of parallel `*Pure` + `*IO` + `decodeUInt64_eq_ofExcept` bridge lemmas like `Identifier.lean:29-31`) and eliminating SQL text-sniffing (`hasExplicitTransaction`, `Lineage.transaction`) removes `IO` monadic wrapping and SQL-lexer edge cases from `hydra-lib-sql-laws`.

### 7. Quantified LOC Table — `packages/substrates/sql`

| Package | Current LOC | Target Derived LOC | Net Δ LOC | Primary Mechanism |
|---|---:|---:|---:|---|
| `substrates/sql/api` | 708 | 730 | +22 | Delete 10 hex aliases & `*Pure`/`*IO` parser twins (-135); `Vector`/`Fin` `SlotTracker` & drop `Bool` `Transaction` shims (-33); host shared `ManagedConnection`/`ReadWritePool` (+130) & typed `MonadSqlTx` (+60) |
| `substrates/sql/implementations/postgres` | 426 | 240 | -186 | Retire legacy `psql` commit-marker stdin batching & `PgHex` string-literal hex wrappers in favor of `PostgresFfi` binary `Param`s |
| `substrates/sql/implementations/postgres-ffi` | 694 | 480 | -214 | Delegate `PersistentClient` & `Pool` lifecycle to shared `ManagedConnection`/`ReadWritePool` (-185); reuse `Hydra.Time.remainingMs`/`clampPollMs` & `beginTransactionSql`, typed numeric params (-29) |
| `substrates/sql/implementations/process` | 44 | 0 (merged) | -44 | Fold thin `Hydra.Process.runChecked` wrappers; retire CLI SQL batch transport |
| `substrates/sql/implementations/sqlite` | 312 | 125 | -187 | Retire `sqlite3` CLI `hydra-batch-finished` sentinel batching & raw `"BEGIN IMMEDIATE;"` string-slicing in `Lineage.lean` |
| `substrates/sql/implementations/sqlite-ffi` | 512 | 325 | -187 | Delegate `PersistentClient` & `Pool` lifecycle to shared `ManagedConnection`/`ReadWritePool` (-165); delete `hasExplicitTransaction` SQL string lexer (-22) |
| **Subtotal (`substrates/sql`)** | **2,696** | **1,900** | **-796** | **-29.5% net reduction** |

---

## Slice 1 Master Rollup Table (All 8 Package Groups)

| # | Package Group | Files | Current LOC | Target Derived LOC | Net Δ LOC | % Reduction |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `packages/foundation/{core,core-algebras,core-io,semantics}` | 24 | 4,267 | 3,095 | -1,172 | -27.5% |
| 2 | `packages/storage/authority/{core,session}` | 20 | 3,055 | 2,035 | -1,020 | -33.4% |
| 3 | `packages/storage/completion/{api,core,implementations}` | 37 | 9,043 | 5,375 | -3,668 | -40.6% |
| 4 | `packages/storage/notifications/{core,implementations}` | 12 | 1,448 | 1,020 | -428 | -29.6% |
| 5 | `packages/storage/store/{api,implementations}` | 27 | 4,527 | 3,645 | -882 | -19.5% |
| 6 | `packages/substrates/nix/{api,api-activity,implementations}` | 17 | 1,861 | 1,542 | -319 | -17.1% |
| 7 | `packages/substrates/protocol/{api,implementations/grpc,sessions}` | 31 | 4,528 | 3,880 | -648 | -14.3% |
| 8 | `packages/substrates/sql/{api,implementations}` | 19 | 2,696 | 1,900 | -796 | -29.5% |
| | **Slice 1 Total** | **187** | **31,425** | **22,492** | **-8,933** | **-28.4%** |

*(Note: The `+100 LOC` `deriving StrictJson` investment in `foundation/core` and `+85 LOC` `deriving ProtoCodec` investment in `substrates/protocol/implementations/grpc` are already charged against Slice 1's Target Derived LOC above; their largest payoffs — >2,000 additional LOC of deleted manual JSON/Protobuf codecs and round-trip proofs — accrue across `*Laws`, Slice 2, and Slice 3.)*

---

## Top 10 Highest-LOC Structural Collapses in Slice 1 (Disjoint, Non-Overlapping Accounting)

1. **Shared Transactional Lean State-Machine Engine over Typed FFI Row Stores for `HydraCompletion` (`-2,507 LOC` net across `storage/completion/implementations/{sql,postgres,sqlite}`):**
   - *Evidence:* `HydraCompletionPostgres` (`3,431 LOC`) and `HydraCompletionSQLite` (`1,521 LOC`) re-implement the already-verified pure Lean `HydraCompletionApi` transitions twice more in unverified procedural SQL strings — 15+ PL/pgSQL functions/triggers (`Store.lean:16-213`, `Reserved.lean:16-88`, `Launch.lean:123-194`, `PromotionRoute.lean:36-153`, `ResourceReserved.lean:148-181, 676-745`) and 15+ SQLite `CREATE TEMP TABLE ... UPDATE OR ROLLBACK` scripts (`SQLite/Store.lean:28-115`, `History.lean:133-280`, `PromotionRoute.lean:39-174`, `Reserved.lean:18-277`, `ResourceReserved.lean:25-490`) — communicating back to Lean via `concat(a, ':', b, '|', hex(c))` text parsed in `HydraCompletionSql/Codec.lean` (`304 LOC`).
   - *Mechanism:* Execute the verified pure `HydraCompletionApi` transitions directly inside a `PostgresFfi`/`SQLiteFfi` transaction (`SELECT ... FOR UPDATE` / `BEGIN IMMEDIATE` → pure Lean step → parameterized `INSERT`/`UPDATE`), collapsing both SQL engine implementations and collapsing `hydra-lib-completion-laws` proofs to row-store lens laws.

2. **Monomorphization & Wrapper-Twin Elimination Across `completion/api`, `authority/core`, `notifications/core`, `protocol/sessions`, and `store/nix` (`-1,064 LOC` net):**
   - *Evidence & Breakdown (100% disjoint):*
     - Default `(Outcome : Type* := Completion.Outcome)` deleting `*Of` → `*` pass-through namespaces in `Completion.lean:202-280` (`-79`), `AuthorizedCompletion.lean:254-328` (`-75`), `GrantRecovery.lean:388-548` (`-161`), and `CompletionJournal.lean:33-182` + lifting `MealyLog.Machine.commit_refines` (`-140`);
     - Make `Evidenced.Observation` and `Evidenced.State` (`EvidencedCompletion.lean:47-298`) `abbrev`s of `Completion.ObservationOf` and `GrantRecovery.StateOf` (`-235`);
     - Generalize `HydraSessions/AuthorityCall.lean` once over dependent `{Reply : Request → Type}`, deleting the entire 204-line `namespace Dep` twin (`lines 458-661`, `-204`);
     - Delete 5 `IO`-monomorphized copy-pastes + `*_toM := rfl` lemmas in `HydraNotifications/Notifications{,/Inbox,/Subscribers,/BuildDecisions}.lean` (`-85`);
     - Add default `(verifyOptions : Array String := #[])` across 8 `*` / `*WithVerifyOptions` twin pairs in `HydraStore/{PublicationEvidence,Retention}.lean` (`-85`).

3. **Eliminate Debunked Zero-Dependency Package Splits & Reinvented `Mathlib`/`Std`/`Cli` Primitives in `foundation` + `protocol/api` (`-895 LOC` net):**
   - *Evidence:* `foundation/core-algebras` (`679 LOC`) and `substrates/protocol/api` (`131 LOC`) exist solely to avoid `Mathlib`/`Cslib` imports that are *already* linked (`Demand.lean:3` already imports `Mathlib` in `foundation/core`!).
   - *Mechanism:* Merge `core-algebras` into `foundation/semantics` and `protocol/api` into `HydraSessions`; replace `Opaque.Bijection` with `Equiv`, `updateKey`/`updateEntry` + bridge theorems with `Function.update`, `MealyLog` double recursion with `StateM`/`Option` `List.mapM`/`foldlM`, `FencedHom` + `WithReceipts.Hom` + `AuthorityPromotion.ConstrainedStep` with one `[Preorder P]` monotone-step projection, `StrictSortedBy`/`CanonicalRoster` (`Distinct.lean:74-245`) with `Std.TreeMap`/`Std.TreeSet`, and hand-rolled `HydraFoundation/Cli.lean:15-130` with pinned `lean4-cli`.

4. **Typed `MonadSqlTx` FFI Substrate + Unified `ManagedConnection` / `ReadWritePool` (`-796 LOC` net across `substrates/sql`):**
   - *Evidence:* `PostgresFfi/{Persistent,Pool}.lean` (`365 LOC`) and `SQLiteFfi/{Persistent,Pool}.lean` (`364 LOC`) duplicate ~230 LOC of mutex/reconnect/slot-pool lifecycle, while `HydraSqlPostgres/Transaction.lean`, `HydraSql/Batch.lean`, and `HydraSqlSQLite/{Client,Lineage}.lean` maintain a legacy CLI stdin-sentinel transport (`hydra-journal-committed`, `hydra-batch-finished`), SQL `"BEGIN"` string-sniffing (`SQLiteFfi/Persistent.lean:198-210`), 10 hex wrapper aliases, and 10 `*Pure`/`*IO` parser twins.
   - *Mechanism:* Factor one generic `ManagedConnection` + `Fin n`-indexed `ReadWritePool` in `HydraSqlApi`, promote `Tx (mode : TxAccess)` with binary FFI `Param`s to the sole SQL execution trait, and retire CLI batch/hex-literal shims.

5. **Unified Nix Closure-Transfer Engine, Arity-Indexed `NamedReceipt.Claim`, & `HydraFoundationIo` Reuse in `HydraStore` (`-565 LOC` net across `storage/store`):**
   - *Evidence:* Four modules (`ArtifactTransfer.lean`, `VerifiedTransfer.lean`, `DerivationReplica.lean`, `DurablePublication.lean`, `799 LOC` total) re-implement 3-phase `observe → nix copy → capture` receipts with 6 separate `nix` CLI wrappers; `NamedReceipt` (`StoreApi/NamedReceipt.lean` + `HydraStore/NamedReceipt.lean`, `339 LOC`) duplicates every type and operation for single-root `Claim` vs multi-root `ClaimRoots`; `PublicationEvidence.lean:80-175` (`96 LOC`) and `Retention.lean` re-implement `Hydra.Process.runChildUntil`, `Hydra.Fs.{absentOr, withFileLock, writeAtomic}`, `Hydra.Hex.randomHex`, and `Hydra.Config.randomByteArrayJson`.
   - *Mechanism:* Unify closure transfer over one `TransferReceipt` (`-240`), index `NamedReceipt.Claim` over non-empty root vectors/arrays (`-185`), and delegate process/FS/hex primitives to `HydraFoundationIo` (`-140`).

6. **`Std.TreeMap` Finite-Map Representation for Named Resource Capacities & Nix Derivation JSON (`-502 LOC` net across `completion/api` and `substrates/nix`):**
   - *Evidence:* `ResourceReservation.lean:27-265` spends 239 LOC on `string_lt_*`, twin `CanonicalLimits`/`CanonicalCharges` `StrictSortedBy` structs, and a 145-LOC custom `alignGo` merge-walk, while `BlockingReason.lean:46-282` spends 236 LOC on 16-way `by_cases` lemmas and `Array` `uniqueNames` hypotheses. Similarly, `DerivationJson.lean:51-91` and `Realization.lean:58-77` convert `Lean.Json`'s `Std.TreeMap.Raw` into `Array (String × α)` association lists and then re-verify key uniqueness in `DerivationEvidence.lean:98-124`.
   - *Mechanism:* Represent resource maps as `Std.TreeMap NonblankString Nat` (`-391` across `ResourceReservation` + `BlockingReason`) and derivation/output maps as `Std.TreeMap` (`-111` across `HydraNixApi` + `HydraNix`).

7. **Native Receipt-Sum Algebra in `ProposalRetirement` & `Quiver.Path`-Derived Choreographies in `HydraAuthority` (`-490 LOC` net across `storage/authority`):**
   - *Evidence:* `ProposalRetirement.lean:38-65, 274-427` strips `.inl ()` retirements into `State.completionSlice`, runs `reserveGrant`, and re-injects receipts, requiring a 94-line `submit_authority_of_not_retired` proof; `HydraAuthoritySession/Execution/Protocol/Reconciliation.lean:55-259` erases GADT message witnesses via `Relation.TransGen Nonempty` and maintains a disconnected `Payload` sum type + manual `Cycle.messages` list alongside repeated CSLib `Mech` network aliases.
   - *Mechanism:* Add `.retired` directly to the receipt sum algebra (`-250`) and represent typed session paths with `Mathlib.Combinatorics.Quiver.Path` + bundled `EndpointNetwork` (`-240`).

8. **Unified `SqlNotificationEngine` Across PostgreSQL and SQLite (`-316 LOC` net across `storage/notifications/implementations`):**
   - *Evidence:* `HydraNotificationsPostgres/Postgres.lean` (`373 LOC`) and `HydraNotificationsSQLite/SQLite.lean` (`241 LOC`, including `20 LOC` of dead SQL helpers at `lines 69-88`) duplicate the same 5-column `(scope, id, destination, payload, receipt)` store methods, per-write `literal` decode/re-encode checks, `decodeWriteResult`, `tag`, and `Journal`/`Snapshot` refinement models.
   - *Mechanism:* Share one `SqlNotificationEngine` + `casClassifySql` refinement model over FFI `BLOB`/`bytea` bindings.

9. **Single-Pass `ProtoSchema` Strict Decoder + Unified gRPC Unary Surface + `deriving StrictJson` / `deriving ProtoCodec` (`-312 LOC` net inside Slice 1; >2,000 LOC downstream impact):**
   - *Evidence:* `HydraTransport/Proto/{Strict,Schema,Canonical}.lean` (`356 LOC`) maintains two separate field-kind enums and decodes in two passes via an intermediate `Array Field`; `HydraTransport/Grpc.lean:272-505` duplicates `CallError` vs `UnaryError`, `receiveChecked` vs `UnaryEndpoint.receiveChecked`, and `Endpoint` vs `SocketAddressV4` call helpers; JSON/Protobuf codecs across `store`, `nix`, and services are hand-written for lack of `deriving` handlers.
   - *Mechanism:* Decode wire bytes strictly into `HValues s` in one pass, merge `CallError`/`UnaryError` and `ConnectTarget` (`-227` net in `grpc` even after adding `+85 LOC` `deriving ProtoCodec`), and apply `deriving StrictJson` across `DurablePublication`, `Retention`, `Partition`, and `Iets/Report` (`-85` in Slice 1).

10. **Unified Cooperative & Fenced PostgreSQL Standby Promotion Pipeline (`-211 LOC` net in `HydraCompletionPostgres/Promotion.lean`):**
    - *Evidence:* `Promotion.lean` (`601 LOC`) duplicates standby/promoted SQL observation queries, timeline-fork checks, `pg_promote` calls, and 3-phase activation drivers across `Candidate`/`observe`/`checkCandidate`/`promote`/`activateM` (`lines 195-345`) and `FencedCandidate`/`observeFenced`/`checkFencedStandbyCore`/`checkFencedPromoted`/`promoteFenced`/`fencedActivate` (`lines 422-600`).
    - *Mechanism:* Parameterize a single candidate query and 3-phase promotion driver over `FenceMode` (`.cooperative | .attested (FenceAttestation plan)`).

---

## Verified Manifest Audit Checklist (`187 / 187` Files, `31,425 / 31,425` LOC)

- **Manifest file count:** `187 / 187` files read in full (`line 1` to `EOF`, zero files skipped or sampled; maximum single-file length was `772` lines in `HydraCompletionPostgres/ResourceReserved.lean`, so every file fit cleanly within a single `1..800` read window).
- **Exact LOC verification:** Sum of `read_file` line counts across all 187 files = **`31,425 / 31,425` LOC** (`0` discrepancy).

| # | Manifest Range | Package Directory | Files Read | Exact LOC | Status |
|---:|---|---|---:|---:|---|
| 1 | `1..5` | `packages/foundation/core` | 5 / 5 | 1,136 | Read 1–EOF |
| 2 | `6..11` | `packages/foundation/core-algebras` | 6 / 6 | 679 | Read 1–EOF |
| 3 | `12..16` | `packages/foundation/core-io` | 5 / 5 | 555 | Read 1–EOF |
| 4 | `17..24` | `packages/foundation/semantics` | 8 / 8 | 1,897 | Read 1–EOF |
| 5 | `25..39` | `packages/storage/authority/core` | 15 / 15 | 2,220 | Read 1–EOF |
| 6 | `40..44` | `packages/storage/authority/session` | 5 / 5 | 835 | Read 1–EOF |
| 7 | `45..61` | `packages/storage/completion/api` | 17 / 17 | 3,134 | Read 1–EOF |
| 8 | `62..63` | `packages/storage/completion/core` | 2 / 2 | 457 | Read 1–EOF |
| 9 | `64..72` | `packages/storage/completion/implementations/postgres` | 9 / 9 | 3,431 | Read 1–EOF |
| 10 | `73` | `packages/storage/completion/implementations/routing` | 1 / 1 | 95 | Read 1–EOF |
| 11 | `74..75` | `packages/storage/completion/implementations/sql` | 2 / 2 | 405 | Read 1–EOF |
| 12 | `76..81` | `packages/storage/completion/implementations/sqlite` | 6 / 6 | 1,521 | Read 1–EOF |
| 13 | `82..86` | `packages/storage/notifications/core` | 5 / 5 | 492 | Read 1–EOF |
| 14 | `87..90` | `packages/storage/notifications/implementations/json` | 4 / 4 | 232 | Read 1–EOF |
| 15 | `91` | `packages/storage/notifications/implementations/postgres` | 1 / 1 | 373 | Read 1–EOF |
| 16 | `92..93` | `packages/storage/notifications/implementations/sqlite` | 2 / 2 | 351 | Read 1–EOF |
| 17 | `94..105` | `packages/storage/store/api` | 12 / 12 | 1,597 | Read 1–EOF |
| 18 | `106..119` | `packages/storage/store/implementations/nix` | 14 / 14 | 2,780 | Read 1–EOF |
| 19 | `120` | `packages/storage/store/implementations/replica-sqlite` | 1 / 1 | 150 | Read 1–EOF |
| 20 | `121..128` | `packages/substrates/nix/api` | 8 / 8 | 597 | Read 1–EOF |
| 21 | `129` | `packages/substrates/nix/api-activity` | 1 / 1 | 67 | Read 1–EOF |
| 22 | `130..136` | `packages/substrates/nix/implementations/cli` | 7 / 7 | 1,126 | Read 1–EOF |
| 23 | `137` | `packages/substrates/nix/implementations/managed-build` | 1 / 1 | 71 | Read 1–EOF |
| 24 | `138..141` | `packages/substrates/protocol/api` | 4 / 4 | 131 | Read 1–EOF |
| 25 | `142..151` | `packages/substrates/protocol/implementations/grpc` | 10 / 10 | 1,262 | Read 1–EOF |
| 26 | `152..168` | `packages/substrates/protocol/sessions` | 17 / 17 | 3,135 | Read 1–EOF |
| 27 | `169..175` | `packages/substrates/sql/api` | 7 / 7 | 708 | Read 1–EOF |
| 28 | `176..178` | `packages/substrates/sql/implementations/postgres` | 3 / 3 | 426 | Read 1–EOF |
| 29 | `179..181` | `packages/substrates/sql/implementations/postgres-ffi` | 3 / 3 | 694 | Read 1–EOF |
| 30 | `182` | `packages/substrates/sql/implementations/process` | 1 / 1 | 44 | Read 1–EOF |
| 31 | `183..184` | `packages/substrates/sql/implementations/sqlite` | 2 / 2 | 312 | Read 1–EOF |
| 32 | `185..187` | `packages/substrates/sql/implementations/sqlite-ffi` | 3 / 3 | 512 | Read 1–EOF |
| | **1..187** | **TOTAL** | **187 / 187** | **31,425** | **100% Verified** |
