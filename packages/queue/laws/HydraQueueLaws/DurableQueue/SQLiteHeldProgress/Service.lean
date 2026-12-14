module

public import HydraQueueLaws.DurableQueue.SQLiteHeldProgress
public import HydraQueueLaws.DurableQueue.HeldDecision
public import HydraQueue.NamedRealizationConsumer.SQLite
import all HydraCompletionSQLite.ResourceReserved
import all HydraCompletionApi.GrantRecovery

/-! From winning SQLite held reads to polling opportunities. One trace
covers one pinned ledger and claimant roster. Successful worker service,
the order of winning revisions, the SQL snapshots and their connection to
the authority remain separate obligations. -/

namespace Hydra.Completion.ResourceReservedSQLite

open Cslib Filter Controller.JobsetRunRegistry.Recovery
open Controller.NamedRealizationConsumer
open CausalAdmission

local notation "Journal" => GrantRecovery.State UInt64 UInt64 String
variable {K : Type} [LinearOrder K]

/-- The SQL responses and ordered snapshots supplied for one held scan.
Each index counts one successful call winning the marker comparison. -/
public structure Scan (K : Type) where
  /-- Configured SQLite executable. -/
  exe : System.FilePath
  /-- Fixed queue, ledger path and realization routes. -/
  config : Config
  /-- Reservation lineage checked by inventory reads. -/
  pin : LedgerLineage
  /-- Inclusive lower request bound. -/
  lo : UInt64
  /-- Inclusive upper request bound. -/
  hi : UInt64
  /-- Order embedding of the SQL anchor tuples. -/
  key : String → K
  /-- Starting cursor before every eligible tuple. -/
  bottom : K
  /-- Realization batch bound checked at startup. -/
  batch : 0 < config.realizationBatch.getD 8 ∧ config.realizationBatch.getD 8 ≤ 32
  /-- Saved marker at each call. -/
  marker : Nat → String
  /-- Decoded exclusive tuple position. -/
  anchor : Nat → String
  /-- Decoded inclusive round bound. -/
  cut : Nat → UInt64
  /-- Ordered snapshot used for the suffix. -/
  suffix : Nat → List K
  /-- Ordered snapshot at a restart. -/
  fresh : Nat → List K
  /-- Held request numbers at the separate maximum read. -/
  requests : Nat → Set Nat
  /-- Page returned to the realization consumer. -/
  rows : Nat → Array RecordedGrant
  /-- Marker returned with the page. -/
  next : Nat → Option String

/-- Count calls before a guaranteed revisit from the saved cursor. -/
@[expose] public def Scan.delay (s : Scan K) (target : RecordedGrant) (start : Nat)
    (possible : Finset K) :=
  (possible.filter (s.key (s.anchor start) < ·)).card +
    (possible.filter (· < s.key target.anchor)).card

/-- Exact successful reads and faithful marker transfer through the first
hit or the finite budget, whichever comes first. An empty suffix and its
fresh read still count as one call. -/
@[expose] public def Scan.Wins (s : Scan K) (target : RecordedGrant) (start : Nat)
    (possible : Finset K) : Prop :=
  let size := s.config.realizationBatch.getD 8
  let db := s.config.ledger
  let hit := s.key target.anchor
  let request := target.call.key.request.toNat
  let out := fun i => (s.rows i).toList.map (fun r => s.key r.anchor)
  s.bottom < hit ∧ s.lo ≤ target.call.key.request ∧ hit ∈ possible ∧
  (∀ g : RecordedGrant, s.key g.anchor = hit →
    g.call.key = target.call.key ∧ g.call.operation = target.call.operation) ∧
  ∀ n ≤ s.delay target start possible, (∀ j < n, hit ∉ out (start+j)) →
    let i := start+n
    (∀ k ∈ s.suffix i ++ s.fresh i, k ∈ possible) ∧
    (s.suffix i).Pairwise (· < ·) ∧ (s.fresh i).Pairwise (· < ·) ∧
    markerFields (s.marker i) = some (s.anchor i, s.cut i) ∧
    (∀ g : RecordedGrant, ∀ through, s.next i = some (markerText g.anchor through) →
      s.anchor (i+1) = g.anchor ∧ s.cut (i+1) = through) ∧
    ∃ u t, heldRound s.exe db s.hi (some (s.marker i)) size s.lo (some s.pin) u =
      .ok (s.rows i, s.next i) t ∧
    (∀ rs v, heldPage s.exe db (s.cut i) (some (s.anchor i)) size s.lo (some s.pin) u =
      .ok rs v →
      rs.toList.map (fun r => s.key r.anchor) = page id (s.key (s.anchor i)) size (s.suffix i) ∧
      (request ≤ (s.cut i).toNat → s.key (s.anchor i) < hit → hit ∈ s.suffix i)) ∧
    (∀ v q w, heldPage s.exe db (s.cut i) (some (s.anchor i)) size s.lo (some s.pin) u =
      .ok #[] v → heldUpper s.exe db (some s.pin) s.hi v = .ok q w →
      ∃ r, q = some r ∧ request ∈ s.requests i ∧ IsGreatest (s.requests i) r.toNat ∧
        (heldPage s.exe db r none size s.lo (some s.pin) w = .ok (s.rows i) t →
          out i = page id s.bottom size (s.fresh i) ∧ hit ∈ s.fresh i))

/-- The original comparison is immutable. Every returned row must be
backed by its full receipt on an extension of the same protected history. -/
@[expose] public def Scan.Authentic (s : Scan K) (target : RecordedGrant) : Prop :=
  ∃ history : Nat → Journal,
    (history 0).records (target.call.key, target.call.operation) =
      some ⟨target.call.request, .granted target.assignment⟩ ∧
    (∀ i, Relation.ReflTransGen GrantRecovery.State.Step (history i) (history (i+1))) ∧
    ∀ i, ∀ row ∈ s.rows i, (history i).records (row.call.key, row.call.operation) =
        some ⟨row.call.request, .granted row.assignment⟩

variable {s : Scan K} {target : RecordedGrant} {start : Nat} {possible : Finset K}

/-- A successful pinned call at this index, with the supplied rows and
the returned marker. Winning its cursor update is an external premise. -/
@[expose] public def Scan.Read (s : Scan K) (i : Nat) : Prop :=
  ∃ u t, heldRound s.exe s.config.ledger s.hi (some (s.marker i))
    (s.config.realizationBatch.getD 8) s.lo (some s.pin) u = .ok (s.rows i, s.next i) t

/-- The exact comparison and assignment reappear, including the original
expectation and descriptor that the ordering tuple alone omits. -/
public theorem Scan.Wins.exact_row (seen : s.Wins target start possible)
    (auth : s.Authentic target) :
    ∃ d ≤ s.delay target start possible, s.Read (start+d) ∧ target ∈ s.rows (start+d) := by
  classical
  obtain ⟨low, fromLo, inRange, distinguish, calls⟩ := seen
  obtain ⟨first, bound, g, listed, sameKey, sameOp⟩ :=
    held_progress (exe := s.exe) (db := s.config.ledger) (hi := s.hi) (pin := some s.pin)
      s.key s.bottom target possible (fun _ => s.config.realizationBatch.getD 8)
      (fun i => s.marker (start+i))
      (fun i => s.anchor (start+i))
      (fun i => s.cut (start+i)) (fun i => s.suffix (start+i))
      (fun i => s.fresh (start+i)) (fun i => s.requests (start+i)) (fun i => s.rows (start+i))
      (fun i => s.next (start+i)) low fromLo inRange distinguish
      (fun i h prior => ⟨s.batch.1, calls i h prior⟩)
  let positions := fun i => (s.rows (start+i)).toList.map fun r => s.key r.anchor
  have found : s.key target.anchor ∈ positions first :=
    List.mem_map.mpr ⟨g, Array.mem_toList_iff.mpr listed, by
      simp [RecordedGrant.anchor, sameKey, sameOp]⟩
  have hit : ∃ i, s.key target.anchor ∈ positions i := ⟨first, found⟩
  let d := Nat.find hit
  have within : d ≤ s.delay target start possible := (Nat.find_min' hit found).trans bound
  obtain ⟨_, _, _, _, _, u, t, reading, _⟩ :=
    calls d within (fun _ before => Nat.find_min hit before)
  obtain ⟨row, listed, eq⟩ := List.mem_map.mp (Nat.find_spec hit)
  have mem := Array.mem_toList_iff.mp listed
  obtain ⟨key, operation⟩ := distinguish row eq
  obtain ⟨history, stored, later, snapshots⟩ := auth
  have steps (i : Nat) : Relation.ReflTransGen GrantRecovery.State.Step (history 0) (history i) := by
    induction i with
    | zero => exact .refl
    | succ i ih => exact ih.trans (later i)
  have record := snapshots _ row mem
  rw [key, operation, GrantRecovery.State.records_survive_steps (steps (start+d)) stored] at record
  have same : row = target := by
    cases row with | mk call assignment =>
      cases call
      cases target with | mk goal value =>
        cases goal
        simp at key operation record
        simp [key, operation, record.1, record.2]
  exact ⟨d, within, ⟨u, t, reading⟩, same ▸ mem⟩

/-- Interpret the first allocation from its registered descriptor. The
provider must justify the interpretation of the work, including its origin. -/
@[expose] public def RecordedGrant.selection (row : RecordedGrant)
    (interpret : String → Option Work) : Option Candidate := do
  guard (row.assignment = 0 ∧ row.call.request.expected = none)
  return ⟨row.call.key, row.call.operation.toNat, row.call.request.claimant.toNat,
    ← interpret row.call.request.descriptor⟩

/-- Rows which can be offered to a configured client as initial assignments.
The map lookup is the one used by the realization consumer. A route alone
establishes neither successful verification nor worker service. -/
@[expose] public def Scan.pages {α : Type} (s : Scan K) (clients : Std.HashMap UInt64 α)
    (interpret : String → Option Work) : ωSequence (List (K × Candidate)) :=
  ⟨fun t => (s.rows t).toList.filterMap fun row => do
    let _ ← clients[row.call.request.claimant]?
    return (s.key row.anchor, ← row.selection interpret)⟩

variable {α R : Type} {connect : Route → α}
  {clients : Std.HashMap UInt64 α} {interpret : String → Option Work}
  {c : Candidate} {available : ωSequence Bool}

/-- An exact held read within the service interval has a configured route
for the original claimant. Service includes successful
verification, routing, and delivery. Presence in the client map by itself
does not guarantee any of these effects. -/
public theorem Scan.Wins.contact (seen : s.Wins target start possible)
    (auth : s.Authentic target)
    (opened : s.config.clients connect = .ok clients)
    (routed : target.call.request.claimant ∈ s.config.realizationWorkers.map Route.claimant)
    (selected : target.selection interpret = some c)
    (ready : ∀ d ≤ s.delay target start possible, available (start+d) = true) :
    ∃ d ≤ s.delay target start possible, s.Read (start+d) ∧ target ∈ s.rows (start+d) ∧
      Held.contact (s.pages clients interpret) (s.key target.anchor) c available (start+d) = true := by
  obtain ⟨d, bound, read, mem⟩ := seen.exact_row auth
  have known := ((Config.client_keys opened).2 _).mpr routed
  obtain ⟨client, lookup⟩ :=
    Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp known)
  refine ⟨d, bound, read, mem, ?_⟩
  have hit : (s.key target.anchor, c) ∈ s.pages clients interpret (start+d) := by
    apply List.mem_filterMap.mpr
    exact ⟨target, Array.mem_toList_iff.mpr mem, by simp [lookup, selected]⟩
  simp [Held.contact, hit, ready _ bound]

/-- Discharge the polling premise for one continuously pending dispatch.
Assume arbitrarily late windows of winning calls with service through the
target call and a policy-accepted report that stays available once seen. -/
public theorem Scan.continuing {run : ωSequence (Scope R)}
    {report : ωSequence (Candidate → Option Outcome)} {accept : Work → Outcome → Bool}
    (opened : s.config.clients connect = .ok clients)
    (routed : target.call.request.claimant ∈ s.config.realizationWorkers.map Route.claimant)
    (selected : target.selection interpret = some c)
    (fair : (∀ t, (run t).completion.pendingDispatch c.key =
        some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩) →
      s.Authentic target ∧
      (∃ᶠ i in atTop, ∃ cut, s.Wins target i cut ∧
        ∀ d ≤ s.delay target i cut, available (i+d) = true) ∧
      (∃ t o, report t c = some o ∧ accept c.work o = true) ∧
      (∀ t o, report t c = some o → accept c.work o = true → report (t+1) c = some o)) :
    Continuing accept c run (Held.contact (s.pages clients interpret) (s.key target.anchor) c available)
      report := by
  intro pending
  obtain ⟨auth, often, ⟨t, o, result, ok⟩, keep⟩ := fair pending
  constructor
  · apply frequently_atTop.mpr
    intro n
    obtain ⟨i, after, cut, win, ready⟩ := frequently_atTop.mp often n
    obtain ⟨d, _, _, _, hit⟩ := win.contact auth opened routed selected ready
    exact ⟨i+d, by omega, hit⟩
  · refine eventually_atTop.mpr ⟨t, fun i later => ⟨o, ?_, ok⟩⟩
    induction i, later using Nat.le_induction with
    | base => exact result
    | succ i _ ih => exact keep i o ih ok

/-- Changing only the original expectation preserves the ordering tuple
and every field exposed by the current dispatch. Replaying that modified
request conflicts and it cannot witness the first allocation. -/
public theorem changed_expectation (work : Work) :
    let key : Key := ⟨7, 1⟩
    let initial : Journal := .empty
    let original : RecordedGrant := ⟨⟨key, 4, ⟨5, none, "work"⟩⟩, 0⟩
    let changed : RecordedGrant := ⟨⟨key, 4, ⟨5, some 0, "work"⟩⟩, 0⟩
    let state := ((initial.reserve key).grant key original.call.operation original.call.request).2
    let interpret := fun _ : String => some work
    changed.anchor = original.anchor ∧
      state.pendingDispatch changed.call.key =
        some ⟨changed.call.operation, changed.call.request.claimant, changed.assignment,
          changed.call.request.descriptor⟩ ∧
      original.selection interpret = some ⟨key, 4, 5, work⟩ ∧
      changed.selection interpret = none ∧
      state.grant key changed.call.operation changed.call.request = (.conflict, state) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Hydra.Completion.ResourceReservedSQLite
