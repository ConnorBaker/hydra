module

public import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress
import all HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress
public import HydraQueueLaws.DurableQueue.HeldDecision
public import HydraPlacementLaws.Admission.FramedPolling
public import HydraQueueSQLite.NamedRealizationConsumer
import all HydraCompletionSQLite.ResourceReserved
import all HydraCompletionApi.GrantRecovery
public import HydraQueueSQLiteLaws.NamedRealizationConsumer
import HydraFoundationProof.WP
import HydraSemantics.KeysetScan
import Mathlib.Data.Finset.Card

/-! From winning SQLite held reads to polling opportunities. One trace
covers one pinned ledger and claimant roster. Successful worker service,
the order of winning revisions, the SQL snapshots and their connection to
the authority remain separate obligations. -/

namespace Hydra.Completion.ResourceReservedSQLite

open Cslib Filter Hydra.Semantics.KeysetScan
open Controller.NamedRealizationConsumer
open CausalAdmission
open Hydra.WP Std.WP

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

omit [LinearOrder K] in
private theorem Scan.Authentic.identify {i : Nat} {row : RecordedGrant}
    (auth : s.Authentic target) (mem : row ∈ s.rows i)
    (key : row.call.key = target.call.key) (operation : row.call.operation = target.call.operation) :
    row = target := by
  obtain ⟨history, stored, later, snapshots⟩ := auth
  have record := snapshots _ row mem
  rw [key, operation, GrantRecovery.State.records_survive_steps
    (Nat.rec (motive := fun n => Relation.ReflTransGen GrantRecovery.State.Step (history 0) (history n))
      .refl (fun n ih => ih.trans (later n)) i) stored] at record
  rcases row with ⟨⟨⟩, _⟩; rcases target with ⟨⟨⟩, _⟩
  simp at key operation record; simp [key, operation, record.1, record.2]

private theorem Scan.Wins.first_row (seen : s.Wins target start possible)
    (auth : s.Authentic target) :
    ∃ d ≤ s.delay target start possible, s.Read (start+d) ∧ target ∈ s.rows (start+d) ∧
      ∀ n < d, s.key target.anchor ∉ (s.rows (start+n)).toList.map (fun r => s.key r.anchor) := by
  classical
  obtain ⟨low, fromLo, inRange, distinguish, calls⟩ := seen
  obtain ⟨first, bound, g, listed, sameKey, sameOp⟩ :=
    held_progress (exe := s.exe) (db := s.config.ledger) (hi := s.hi) (pin := some s.pin)
      s.key s.bottom target possible (fun _ => s.config.realizationBatch.getD 8)
      (fun i => s.marker (start+i)) (fun i => s.anchor (start+i))
      (fun i => s.cut (start+i)) (fun i => s.suffix (start+i))
      (fun i => s.fresh (start+i)) (fun i => s.requests (start+i)) (fun i => s.rows (start+i))
      (fun i => s.next (start+i)) low fromLo inRange distinguish
      (fun i h prior => ⟨s.batch.1, calls i h prior⟩)
  have found : s.key target.anchor ∈ (s.rows (start+first)).toList.map (fun r => s.key r.anchor) :=
    List.mem_map.mpr ⟨g, Array.mem_toList_iff.mpr listed, by
      simp [RecordedGrant.anchor, sameKey, sameOp]⟩
  have hit : ∃ i, s.key target.anchor ∈ (s.rows (start+i)).toList.map (fun r => s.key r.anchor) :=
    ⟨first, found⟩
  let d := Nat.find hit
  have within : d ≤ s.delay target start possible := (Nat.find_min' hit found).trans bound
  obtain ⟨_, _, _, _, _, u, t, reading, _⟩ := calls d within (fun _ before => Nat.find_min hit before)
  obtain ⟨row, listed, eq⟩ := List.mem_map.mp (Nat.find_spec hit)
  have mem := Array.mem_toList_iff.mp listed
  obtain ⟨key, operation⟩ := distinguish row eq
  exact ⟨d, within, ⟨u, t, reading⟩, auth.identify mem key operation ▸ mem,
    fun _ before => Nat.find_min hit before⟩

/-- The exact comparison and assignment reappear, including the original
expectation and descriptor that the ordering tuple alone omits. -/
public theorem Scan.Wins.exact_row (seen : s.Wins target start possible)
    (auth : s.Authentic target) :
    ∃ d ≤ s.delay target start possible, s.Read (start+d) ∧ target ∈ s.rows (start+d) :=
  let ⟨d, within, read, mem, _⟩ := seen.first_row auth; ⟨d, within, read, mem⟩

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

private theorem Scan.contact_of_mem {i : Nat} (mem : target ∈ s.rows i)
    (opened : s.config.clients connect = .ok clients)
    (routed : target.call.request.claimant ∈ s.config.realizationWorkers.map Route.claimant)
    (selected : target.selection interpret = some c)
    (ready : available i = true) :
    Held.contact (s.pages clients interpret) (s.key target.anchor) c available i = true := by
  obtain ⟨client, lookup⟩ := Option.isSome_iff_exists.mp
    (Std.HashMap.mem_iff_isSome_getElem?.mp (((Config.client_keys opened).2 _).mpr routed))
  have hit : (s.key target.anchor, c) ∈ s.pages clients interpret i :=
    List.mem_filterMap.mpr ⟨target, Array.mem_toList_iff.mpr mem, by simp [lookup, selected]⟩
  simp [Held.contact, hit, ready]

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
      Held.contact (s.pages clients interpret) (s.key target.anchor) c available (start+d) = true :=
  let ⟨d, bound, read, mem⟩ := seen.exact_row auth
  ⟨d, bound, read, mem, s.contact_of_mem mem opened routed selected (ready _ bound)⟩

/-- Compare ordered page keys at corresponding offsets, through the
first target page of either window. Later arrivals can change the suffix.
Only the order keys must agree. Each winning window independently needs
SQL and cursor evidence, and both use the same protected history. -/
@[expose] public def Scan.Matching (s : Scan K) (target : RecordedGrant)
    (start gap : Nat) (left right : Finset K) : Prop :=
  let keys := fun i => (s.rows i).toList.map (fun r => s.key r.anchor)
  ∀ n ≤ min (s.delay target start left) (s.delay target (start+gap) right),
    (∀ j < n, s.key target.anchor ∉ keys (start+j)) →
    (∀ j < n, s.key target.anchor ∉ keys (start+gap+j)) →
    keys (start+n) = keys (start+gap+n)

/-- Complementary service on matching pages suffices even if neither
window has uninterrupted service. Recover the exact same grant on both
reads and discharge contact on at least one of them. -/
public theorem Scan.Wins.paired {gap : Nat} {other : Finset K}
    (seen : s.Wins target start possible)
    (again : s.Wins target (start+gap) other)
    (same : s.Matching target start gap possible other)
    (auth : s.Authentic target)
    (opened : s.config.clients connect = .ok clients)
    (routed : target.call.request.claimant ∈ s.config.realizationWorkers.map Route.claimant)
    (selected : target.selection interpret = some c)
    (service : ∀ d ≤ min (s.delay target start possible) (s.delay target (start+gap) other),
      available (start+d) = true ∨ available (start+gap+d) = true) :
    ∃ d ≤ min (s.delay target start possible) (s.delay target (start+gap) other),
      s.Read (start+d) ∧ target ∈ s.rows (start+d) ∧
      s.Read (start+gap+d) ∧ target ∈ s.rows (start+gap+d) ∧
      (Held.contact (s.pages clients interpret) (s.key target.anchor) c available (start+d) = true ∨
        Held.contact (s.pages clients interpret) (s.key target.anchor) c available (start+gap+d) = true) := by
  obtain ⟨i, hi, read, mem, before⟩ := seen.first_row auth
  obtain ⟨j, hj, read', mem', before'⟩ := again.first_row auth
  have keys := same (min i j) (min_le_min hi hj)
    (fun _ h => before _ (lt_of_lt_of_le h (min_le_left ..)))
    (fun _ h => before' _ (lt_of_lt_of_le h (min_le_right ..)))
  dsimp only at keys
  have eq : i = j := by
    rcases lt_trichotomy i j with lt | eq | gt
    · rw [min_eq_left lt.le] at keys
      exact (before' i lt (keys ▸ List.mem_map.mpr ⟨target, Array.mem_toList_iff.mpr mem, rfl⟩)).elim
    · exact eq
    · rw [min_eq_right gt.le] at keys
      exact (before j gt (keys.symm ▸ List.mem_map.mpr ⟨target, Array.mem_toList_iff.mpr mem', rfl⟩)).elim
  subst j; exact ⟨i, le_min hi hj, read, mem, read', mem', (service i (le_min hi hj)).imp
    (s.contact_of_mem mem opened routed selected) (s.contact_of_mem mem' opened routed selected)⟩

/-- One way to obtain complementary service. Count winning reads, starting
with either phase. An odd offset changes the phase at every position. -/
public theorem alternating_pair {gap : Nat} (odd : gap % 2 = 1)
    (alternates : ∀ t, available (t+1) = !available t) (start d : Nat) :
    available (start+d) = true ∨ available (start+gap+d) = true := by
  have flip : ∀ n, available (start+d+(2*n+1)) = !available (start+d) :=
    Nat.rec (by simpa using alternates (start+d)) fun n ih => by
      rw [show start+d+(2*(n+1)+1) = start+d+(2*n+1)+1+1 by omega, alternates, alternates,
        Bool.not_not, ih]
  rw [show start+gap+d = start+d+(2*(gap/2)+1) by omega, flip]
  cases available (start+d) <;> simp

/-- Under alternating service, arbitrarily late matching windows an odd
number of winning reads apart give repeated contacts. No report or release
is assumed or concluded. -/
public theorem Scan.recurring_pairs
    (auth : s.Authentic target)
    (opened : s.config.clients connect = .ok clients)
    (routed : target.call.request.claimant ∈ s.config.realizationWorkers.map Route.claimant)
    (selected : target.selection interpret = some c)
    (alternates : ∀ t, available (t+1) = !available t)
    (windows : ∃ᶠ i in atTop, ∃ gap left right, gap % 2 = 1 ∧ s.Wins target i left ∧
      s.Wins target (i+gap) right ∧ s.Matching target i gap left right) :
    ∃ᶠ t in atTop, s.Read t ∧ target ∈ s.rows t ∧
      Held.contact (s.pages clients interpret) (s.key target.anchor) c available t = true := by
  refine frequently_atTop.mpr fun n => ?_
  obtain ⟨i, later, gap, left, right, odd, seen, again, same⟩ := frequently_atTop.mp windows n
  obtain ⟨d, _, read, mem, read', mem', hit | hit⟩ := seen.paired again same auth opened
    routed selected (fun d _ => alternating_pair odd alternates i d)
  · exact ⟨i+d, by omega, read, mem, hit⟩
  · exact ⟨i+gap+d, by omega, read', mem', hit⟩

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
  refine ⟨frequently_atTop.mpr fun n => ?_, eventually_atTop.mpr ⟨t, fun i later =>
    ⟨o, Nat.le_induction result (fun j _ ih => keep j o ih ok) i later, ok⟩⟩⟩
  obtain ⟨i, after, cut, win, ready⟩ := frequently_atTop.mp often n
  obtain ⟨d, _, _, _, hit⟩ := win.contact auth opened routed selected ready
  exact ⟨i+d, by omega, hit⟩

/-- At any contact, the full original comparison can be recovered from
its immutable receipt, even if interpretation forgets descriptor details. -/
public theorem Scan.Authentic.row {i : Nat}
    (auth : s.Authentic target) (selected : target.selection interpret = some c)
    (hit : Held.contact (s.pages clients interpret) (s.key target.anchor) c available i = true) :
    target ∈ s.rows i ∧ available i = true := by
  simp [Held.contact, Scan.pages] at hit; obtain ⟨row, mem, found⟩ := hit.1
  have selectionEq : row.selection interpret = some c := by
    cases lookup : clients[row.call.request.claimant]? <;> cases h : row.selection interpret <;> simp [lookup, h] at found
    exact congrArg some found.2
  have pos (g : RecordedGrant) (h : g.selection interpret = some c) :
      g.call.key = c.key ∧ g.call.operation.toNat = c.operation := by
    cases desc : interpret g.call.request.descriptor <;> simp [RecordedGrant.selection, guard, desc] at h
    split at h <;> simp at h; subst c; exact ⟨rfl, rfl⟩
  obtain ⟨k, op⟩ := pos row selectionEq; obtain ⟨k', op'⟩ := pos target selected
  exact ⟨(auth.identify mem (k.trans k'.symm) (UInt64.toNat_inj.mp (op.trans op'.symm))) ▸ mem, hit.2⟩

open GrantAuthorization (Live)

/-- Each roster member has a decision backed by a successful pinned read
containing its exact grant on one protected SQLite history. The provider
must justify winning cursor updates and relate the serialized authority
steps to the SQL reads, including concurrent completions on one page. -/
public theorem Scan.stable_roster {run : ωSequence (Scope R)}
    {report : ωSequence (Candidate → Option Outcome)} {accept : Work → Outcome → Bool}
    {ctx : Context R} {roster : Set Candidate}
    (finite : roster.Finite) (grant : Candidate → RecordedGrant)
    (service : Candidate → ωSequence Bool)
    (opened : s.config.clients connect = .ok clients)
    (routed : ∀ c ∈ roster, (grant c).call.request.claimant ∈
      s.config.realizationWorkers.map Route.claimant)
    (selected : ∀ c ∈ roster, (grant c).selection interpret = some c)
    (history : Nat → Journal)
    (stored : ∀ c ∈ roster, (history 0).records ((grant c).call.key, (grant c).call.operation) =
      some ⟨(grant c).call.request, .granted (grant c).assignment⟩)
    (later : ∀ i, Relation.ReflTransGen GrantRecovery.State.Step (history i) (history (i+1)))
    (snapshots : ∀ i, s.Read i ∧ ∀ row ∈ s.rows i,
      (history i).records (row.call.key, row.call.operation) =
        some ⟨row.call.request, .granted row.assignment⟩)
    (initial : ∀ c ∈ roster, Live ctx c.call 0 (run 0))
    (steps : ∀ c ∈ roster, FramedPolls accept c run
      (Held.contact (s.pages clients interpret) (s.key (grant c).anchor) c (service c)) report)
    (fair : ∀ c ∈ roster, (∀ t, (run t).completion.pendingDispatch c.key =
        some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩) →
      (∃ᶠ i in atTop, ∃ cut, s.Wins (grant c) i cut ∧
        ∀ d ≤ s.delay (grant c) i cut, service c (i+d) = true) ∧
      (∃ t o, report t c = some o ∧ accept c.work o = true) ∧
      (∀ t o, report t c = some o → accept c.work o = true → report (t+1) c = some o))
    (order : ∀ c ∈ roster, Held.Ordered c run) :
    ∃ cut : Nat, ∀ c ∈ roster, ∃ t < cut, ∃ o,
      s.Read t ∧ grant c ∈ s.rows t ∧ service c t = true ∧
      report t c = some o ∧ accept c.work o = true ∧ Live ctx c.call 0 (run t) ∧
      attempt accept c (run t) true (report t) = some (.committed, run (t+1)) ∧
      (run (t+1)).reservation = (run t).reservation ∧
      ∀ n ≥ cut, Held.Recorded c o (run n) := by
  have auth (c) (mem : c ∈ roster) : s.Authentic (grant c) :=
    ⟨history, stored c mem, later, fun i => (snapshots i).2⟩
  let calls := fun c => Held.contact (s.pages clients interpret) (s.key (grant c).anchor) c (service c)
  have continuing (c) (mem : c ∈ roster) : Continuing accept c run (calls c) report :=
    Scan.continuing opened (routed c mem) (selected c mem) fun pending =>
      ⟨auth c mem, fair c mem pending⟩
  obtain ⟨cut, all⟩ := Held.stable_roster finite calls initial steps continuing order
  refine ⟨cut, fun c mem => ?_⟩
  obtain ⟨t, before, o, hit, result⟩ := all c mem
  obtain ⟨row, ready⟩ := (auth c mem).row (selected c mem) hit
  exact ⟨t, before, o, (snapshots t).1, row, ready, result⟩

/-- Projection can identify distinct requests. Their original comparisons
are still distinguished by replay on one protected history. -/
public theorem descriptor_alias (work : Work) :
    let key : Key := ⟨7, 1⟩
    let initial : Journal := .empty
    let original : RecordedGrant := ⟨⟨key, 4, ⟨5, none, "first"⟩⟩, 0⟩
    let other : RecordedGrant := ⟨⟨key, 4, ⟨5, none, "second"⟩⟩, 0⟩
    let state := ((initial.reserve key).grant key original.call.operation original.call.request).2
    let interpret := fun _ : String => some work
    other.anchor = original.anchor ∧
      original.selection interpret = some ⟨key, 4, 5, work⟩ ∧
      other.selection interpret = original.selection interpret ∧
      state.grant key other.call.operation other.call.request = (.conflict, state) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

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

/-! ### Finite cursor window and query snapshots -/

section Window

variable {s : Scan K} {target : RecordedGrant} {possible : Finset K} {i start : Nat}

/-- A saved position parses as an in-range SQL tuple with a valid
inclusive bound. The marker can refer to a grant no longer held. -/
public def Scan.ValidMarker (s : Scan K) (i : Nat) : Prop :=
  markerFields (s.marker i) = some (s.anchor i, s.cut i) ∧
  ∃ key op, (∀ u, decodeAnchor (s.anchor i) u = .ok (key, op) u) ∧
    s.lo ≤ key.request ∧ key.request ≤ s.cut i ∧ s.cut i ≤ s.hi

omit [LinearOrder K] in
private theorem saved_round (valid : s.ValidMarker i)
    (pin : s.pin.domain = "hydra_resource_reserved")
    {u v : World} {tail : Array RecordedGrant}
    (read : heldPage s.exe s.config.ledger (s.cut i) (some (s.anchor i))
      (s.config.realizationBatch.getD 8) s.lo (some s.pin) u = .ok tail v)
    (result : if tail.isEmpty then
       ∃ upper w t, s.lo ≤ upper ∧
         heldUpper s.exe s.config.ledger (some s.pin) s.hi v = .ok (some upper) w ∧
         heldPage s.exe s.config.ledger upper none (s.config.realizationBatch.getD 8) s.lo
           (some s.pin) w = .ok (s.rows i) t ∧
         s.next i = (s.rows i).back?.map (fun g => markerText g.anchor upper)
      else s.rows i = tail ∧ s.next i = tail.back?.map (fun g => markerText g.anchor (s.cut i))) :
    ∃ t, heldRound s.exe s.config.ledger s.hi (some (s.marker i))
      (s.config.realizationBatch.getD 8) s.lo (some s.pin) u = .ok (s.rows i, s.next i) t := by
  obtain ⟨fields, key, op, decoded, low, high, range⟩ := valid
  have lo := UInt64.le_trans low (UInt64.le_trans high range)
  have size := s.batch
  have parsed : (Lean.Json.parse (s.marker i) >>= Lean.fromJson? : Except String Round) =
      .ok ⟨s.anchor i, s.cut i⟩ := by
    unfold markerFields at fields
    cases eq : (Lean.Json.parse (s.marker i) >>= Lean.fromJson? : Except String Round) with
    | error _ => rw [eq] at fields; contradiction
    | ok r =>
      rw [eq] at fields
      change some (r.after, r.through) = _ at fields
      obtain ⟨a, b⟩ := Prod.mk.inj (Option.some.inj fields)
      rw [← a, ← b]
  by_cases hempty : tail.isEmpty
  · simp only [hempty, ↓reduceIte] at result
    obtain ⟨upper, w, t, le, latest, fresh, next⟩ := result
    refine ⟨t, ?_⟩
    simp only [heldUpper, markerText] at latest fresh next
    apply Triple.ok_of
    unfold heldRound checkLimit grantRound
    simp only [parsed]
    set_option experimental.vcgen true in
    vcgen <;> subst_vars <;> grind [tablePrefix, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at result
    refine ⟨v, ?_⟩
    simp only [markerText] at result
    apply Triple.ok_of
    unfold heldRound checkLimit grantRound
    simp only [parsed]
    set_option experimental.vcgen true in
    vcgen <;> subst_vars <;> grind [tablePrefix, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]

/-- One supplied roster, interpreted as the charged grants in the request
range. The query applies the inclusive request cut before taking the
exclusive keyset page. The target can be above the old cut. -/
public def Scan.Slice (s : Scan K) (target : RecordedGrant) (possible : Finset K)
    (cut : UInt64) (cursor : K) (visible : List K) (rows : Array RecordedGrant) : Prop :=
  ∃ roster : List RecordedGrant,
    target ∈ roster ∧
    (∀ g ∈ roster, s.key g.anchor ∈ possible) ∧
    roster.Pairwise (fun a b => s.key a.anchor < s.key b.anchor) ∧
    let eligible := roster.filter fun g => decide (g.call.key.request ≤ cut)
    visible = eligible.map (fun g => s.key g.anchor) ∧
    rows.toList = page (fun g => s.key g.anchor) cursor (s.config.realizationBatch.getD 8) eligible

private theorem Scan.Slice.project {cut : UInt64} {cursor : K} {visible : List K}
    {rows : Array RecordedGrant} (h : s.Slice target possible cut cursor visible rows) :
    (∀ k ∈ visible, k ∈ possible) ∧ visible.Pairwise (· < ·) ∧
    rows.toList.map (fun g => s.key g.anchor) =
      page id cursor (s.config.realizationBatch.getD 8) visible ∧
    (target.call.key.request.toNat ≤ cut.toNat → s.key target.anchor ∈ visible) := by
  obtain ⟨roster, held, bounded, sorted, rfl, result⟩ := h
  refine ⟨?_, List.pairwise_map.mpr (sorted.filter _), ?_, ?_⟩
  · intro k mem
    obtain ⟨g, listed, rfl⟩ := List.mem_map.mp mem
    exact bounded g (List.mem_filter.mp listed).1
  · rw [result]
    simp only [page, pending, List.map_take, List.filter_map]
    rfl
  · exact fun le => List.mem_map.mpr
      ⟨target, List.mem_filter.mpr ⟨held, decide_eq_true (UInt64.le_iff_toNat_le.mpr le)⟩, rfl⟩

/-- Successful individual database calls in execution order. A nonempty
suffix keeps its bound. On wrap the maximum and the new first page can
come from different snapshots, each still containing the target. -/
public def Scan.Queries (s : Scan K) (target : RecordedGrant) (possible : Finset K) (i : Nat) : Prop :=
  let size := s.config.realizationBatch.getD 8
  let db := s.config.ledger
  ∃ u v tail,
    heldPage s.exe db (s.cut i) (some (s.anchor i)) size s.lo (some s.pin) u = .ok tail v ∧
    s.Slice target possible (s.cut i) (s.key (s.anchor i)) (s.suffix i) tail ∧
    if tail.isEmpty then
      ∃ upper w t,
        heldUpper s.exe db (some s.pin) s.hi v = .ok (some upper) w ∧
        target.call.key.request.toNat ∈ s.requests i ∧ IsGreatest (s.requests i) upper.toNat ∧
        heldPage s.exe db upper none size s.lo (some s.pin) w = .ok (s.rows i) t ∧
        s.Slice target possible upper s.bottom (s.fresh i) (s.rows i) ∧
        s.next i = (s.rows i).back?.map (fun g => markerText g.anchor upper)
    else
      s.fresh i = [] ∧ s.rows i = tail ∧
      s.next i = tail.back?.map (fun g => markerText g.anchor (s.cut i))

/-- A finite run of retained cursor updates. The application must
supply the SQL ordering on canonical rows and truthful snapshots.
Stop after the first target page and its saved marker. -/
public def Scan.Window (s : Scan K) (target : RecordedGrant) (start : Nat)
    (possible : Finset K) : Prop :=
  s.pin.domain = "hydra_resource_reserved" ∧
  s.bottom < s.key target.anchor ∧
  s.lo ≤ target.call.key.request ∧ target.call.key.request ≤ s.hi ∧
  (∀ g : RecordedGrant, s.key g.anchor = s.key target.anchor →
    g.call.key = target.call.key ∧ g.call.operation = target.call.operation) ∧
  (∀ g : RecordedGrant, ∀ r, markerFields (markerText g.anchor r) = some (g.anchor, r)) ∧
  ∀ n ≤ s.delay target start possible,
    (∀ j < n, s.key target.anchor ∉ (s.rows (start+j)).toList.map (fun g => s.key g.anchor)) →
    s.ValidMarker (start+n) ∧ s.ValidMarker (start+n+1) ∧
    s.Queries target possible (start+n) ∧ s.next (start+n) = some (s.marker (start+n+1))

/-- Ordered query snapshots and the retained bytes imply the installed
bounded scan premise. No composite round result is assumed. -/
public theorem Scan.Window.wins (window : s.Window target start possible) :
    s.Wins target start possible := by
  obtain ⟨pin, low, fromLo, _, separate, codec, calls⟩ := window
  have member : s.key target.anchor ∈ possible :=
    let ⟨_, _, _, _, ⟨_, held, bounded, _⟩, _⟩ := (calls 0 (Nat.zero_le _) (by simp)).2.2.1; bounded _ held
  refine ⟨low, fromLo, member, separate, fun n le prior => ?_⟩
  obtain ⟨here, later, ⟨u, v, tail, read, first, result⟩, saved⟩ := calls n le prior
  obtain ⟨bounded, ordered, mapped, includes⟩ := first.project
  have next := later.1
  have transfer : ∀ g : RecordedGrant, ∀ r, s.next (start+n) = some (markerText g.anchor r) →
      s.anchor (start+n+1) = g.anchor ∧ s.cut (start+n+1) = r := fun g r eq => by
    have same := Option.some.inj (saved.symm.trans eq); rw [same, codec] at next; exact Prod.mk.inj (Option.some.inj next.symm)
  obtain ⟨t, round⟩ := saved_round here pin read (by
    split at result
    · rename_i empty; rw [ite_eq_left empty]
      obtain ⟨upper, w, t, last, live, maximum, fresh, _, marker⟩ := result
      exact ⟨upper, w, t, UInt64.le_trans fromLo (UInt64.le_iff_toNat_le.mpr (maximum.2 live)), last, fresh, marker⟩
    · rename_i full; rw [ite_eq_right full]; exact result.2)
  refine ⟨?_, ordered, ?_, here.1, transfer, u, t, round, ?_, ?_⟩
  · intro k mem; rcases List.mem_append.mp mem with a | b
    · exact bounded k a
    · split at result
      · obtain ⟨_, _, _, _, _, _, _, second, _⟩ := result; exact second.project.1 k b
      · rw [result.1] at b; contradiction
  · split at result
    · obtain ⟨_, _, _, _, _, _, _, second, _⟩ := result; exact second.project.2.1
    · rw [result.1]; exact .nil
  · intro rs v' eq; obtain ⟨rfl, _⟩ := EST.Out.ok.inj (read.symm.trans eq); exact ⟨mapped, fun le _ => includes le⟩
  · intro v' q w' empty last
    obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj (read.symm.trans empty)
    simp only [Array.isEmpty_empty, ↓reduceIte] at result
    obtain ⟨upper, w, _, maximum, live, greatest, _, second, _⟩ := result
    obtain ⟨rfl, _⟩ := EST.Out.ok.inj (last.symm.trans maximum)
    exact ⟨upper, rfl, live, greatest, fun _ => ⟨second.project.2.2.1, second.project.2.2.2 (greatest.2 live)⟩⟩

/-- A finite cursor budget suffices for an exact charged receipt. The
headroom includes the successful update for the target page itself. -/
public theorem Scan.Window.visit (window : s.Window target start possible)
    (auth : s.Authentic target) (revision : Nat)
    (space : revision + s.delay target start possible + 1 < 2^63) :
    ∃ d ≤ s.delay target start possible, d ≤ 2 * possible.card ∧
      revision + d + 1 < 2^63 ∧
      s.Read (start+d) ∧ target ∈ s.rows (start+d) ∧
      s.next (start+d) = some (s.marker (start+d+1)) := by
  obtain ⟨d, le, read, mem, prior⟩ := window.wins.first_row auth
  obtain ⟨_, _, _, _, _, _, saves⟩ := window
  refine ⟨d, le, ?_, by omega, read, mem, (saves d le prior).2.2.2⟩
  have left := possible.card_filter_le (s.key (s.anchor start) < ·)
  have right := possible.card_filter_le (· < s.key target.anchor)
  unfold Scan.delay at le; omega

/-- With a batch of one, lifting the inclusive cut before each suffix
query follows each new arrival. Holding it fixed empties the suffix,
so the wrap can return the older request even at the new maximum.
These are request numbers in range, with one anchor per request. -/
public theorem moving_upper (n : Nat) (within : n+4 < 2^64) :
    let roster := [2, n+3, n+4]
    let through := fun m => roster.filter (fun r => decide (r ≤ m))
    roster.Pairwise (· < ·) ∧
    (∀ r ∈ roster, r < 2^64) ∧
    page id (n+3) 1 (through (n+3)) = [] ∧
    page id 0 1 (through (n+4)) = [2] ∧
    page id (n+3) 1 (through (n+4)) = [n+4] := by
  simp [page, pending, show 2 ≤ n+3 by omega, show 2 ≤ n+4 by omega,
    show ¬ n+3 < 2 by omega, show n+3 ≤ n+4 by omega, show ¬ n+4 ≤ n+3 by omega]
  omega

end Window

end Hydra.Completion.ResourceReservedSQLite
