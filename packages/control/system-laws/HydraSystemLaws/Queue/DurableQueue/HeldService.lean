module

public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import HydraQueueSQLiteLaws.NamedEvaluationConsumer.Service
public import HydraSystemLaws.Queue.NamedRealizationConsumer.Service
public import HydraQueue.DurableQueue.HeldRound
public import HydraQueueLaws.Registry.RealizationInventory
public import HydraQueueLaws.DurableQueue.HeldDecision
public import HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraSemantics.KeysetScan
public import HydraFoundationProof.WP
public import HydraQueueLaws.DurableQueue.RegistrationAdmission
public import HydraPlacementLaws.Admission.Dispatch
public import HydraAuthorityLaws.Execution.StandingObligation
import all HydraQueue.DurableQueue.HeldRound
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraAuthorityLaws.Execution.StandingObligation
import all HydraAuthority.WorkerExecution

/-! Service after grant. Each consumer counts its own winning revisions.
A stalled task can prevent the next cursor advance, even when a different
consumer continues to serve requests. A held row alone grants no permission
to start work or complete it. -/

namespace Hydra.Controller.DurableQueue.HeldRound

open scoped Hydra.Controller.RealizationInventory
open Hydra.WP Std.WP
variable {role : Role} {pin : Hydra.Completion.LedgerLineage}

local notation "Handle" => Task (Except IO.Error Unit)

/-- The traversal submitted this occurrence between the tasks for the
preceding and following rows. This records the task handle, independently
of whether the worker was contacted. -/
public def Submitted (visit : Grant role pin → IO Unit) (rows : Array (Grant role pin))
    (row : Grant role pin) (s : World) : Prop :=
  let spawn := fun g => (liftM (IO.asTask (prio := .dedicated) (visit g)) : IO Handle)
  ∃ before after left task right a b c,
    rows.toList = before ++ row :: after ∧
    before.mapM spawn s = .ok left a ∧
    IO.asTask (prio := .dedicated) (visit row) a = ⟨task, b⟩ ∧
    after.mapM spawn b = .ok right c ∧
    rows.mapM spawn s = .ok (left ++ task :: right).toArray c

/-- Each grant value in a completed consideration has a matching submission, including when
one of the visits reported an error. -/
public theorem consider_submitted
    {visit : Grant role pin → IO Unit} {rows : Array (Grant role pin)} {s t failed}
    (done : consider visit rows s = .ok failed t)
    {row : Grant role pin} (member : row ∈ rows) :
    Submitted visit rows row s := by
  unfold consider at done; obtain ⟨tasks, c, launched, _⟩ := EIO.bind_ok done
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp (Array.mem_toList_iff.mpr member)
  have complete := launched
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp, split, List.mapM_append, List.mapM_cons] at launched
  obtain ⟨_, _, traversed, array⟩ := EIO.bind_ok launched; obtain ⟨left, a, prefixTasks, tail⟩ := EIO.bind_ok traversed
  obtain ⟨_, _, rest, joined⟩ := EIO.bind_ok tail; obtain ⟨task, b, issued, suffixTasks⟩ := EIO.bind_ok rest
  obtain ⟨right, _, suffixTasks', found⟩ := EIO.bind_ok suffixTasks
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok found; obtain ⟨rfl, rfl⟩ := EIO.pure_ok joined; obtain ⟨rfl, rfl⟩ := EIO.pure_ok array
  exact ⟨before, after, left, task, right, a, b, _, split, prefixTasks, EIO.lift_BaseIO_ok issued, suffixTasks', complete⟩

end Hydra.Controller.DurableQueue.HeldRound

namespace Hydra.Controller.HeldService

open Cslib Filter
open Hydra.Completion ResourceReservedSQLite

variable {S L : Type} {ts : LTS S L} {states : ωSequence S} {labels : ωSequence L}

/-- All transitions before this point are present. -/
public def Reached (ts : LTS S L) (states : ωSequence S) (labels : ωSequence L) (n : Nat) : Prop :=
  ∀ i < n, ts.Tr (states i) (labels i) (states (i+1))

/-- An execution either reaches a terminal state after a finite prefix or
keeps taking steps. Values beyond a finite prefix are never inspected. -/
public def Maximal (ts : LTS S L) (states : ωSequence S) (labels : ωSequence L) : Prop :=
  ts.OmegaExecution states labels ∨
    ∃ n, Reached ts states labels n ∧ ts.IsTerminal (states n)

/-- Eligibility starts at a particular winning revision of this roster.
Within the budget only a miss needs to carry it forward. -/
public def Keeps (eligible hit : Nat → Prop) (start budget : Nat) : Prop :=
  eligible start ∧ ∀ d < budget, eligible (start+d) → ¬ hit (start+d) → eligible (start+d+1)

private theorem Keeps.first {eligible hit : Nat → Prop} {start budget : Nat} (keep : Keeps eligible hit start budget)
    (seen : ∃ d ≤ budget, hit (start+d)) : ∃ i ≥ start, i ≤ start + budget ∧ eligible i ∧ hit i := by
  classical
  obtain ⟨d, bound, found⟩ := seen; have existsHit : ∃ k, hit (start+k) := ⟨d, found⟩
  have first := (Nat.find_min' existsHit found).trans bound
  have held : ∀ k ≤ Nat.find existsHit, eligible (start+k) := by
    intro k le; induction k with
    | zero => exact keep.1 | succ k ih => exact keep.2 k (by omega) (ih (by omega)) (Nat.find_min existsHit le)
  exact ⟨_, Nat.le_add_right _ _, Nat.add_le_add_left first _, held _ le_rfl, Nat.find_spec existsHit⟩

/-- The next local revision counts winning held pages. Interleaved calls
and failed attempts may leave it unchanged. Service consumes one revision. -/
public structure Watch (S : Type) where
  /-- Index of the next winning page for this consumer. -/
  next : S → Nat
  /-- The request still needs a productive visit. -/
  pending : S → Prop
  /-- The service opportunity is available at this local revision. -/
  eligible : Nat → Prop

/-- A winning page that actually reaches the watched row while eligible. -/
public def Watch.Visit (w : Watch S) (hit : Nat → Prop) (s t : S) : Prop :=
  w.pending s ∧ w.next t = w.next s + 1 ∧ w.eligible (w.next s) ∧ hit (w.next s)

/-- A pending row rules out deadlock and cannot disappear before its
eligible visit. On an infinite pending run this consumer must continue
winning revisions. The other consumer's revisions do not count. -/
public structure Watch.Fair (w : Watch S) (hit : Nat → Prop)
    (ts : LTS S L) (states : ωSequence S) (labels : ωSequence L) : Prop where
  /-- The execution starts with the watched request pending. -/
  initial : w.pending (states 0)
  /-- Deadlock is excluded only at reached pending states. -/
  enabled : ∀ i, Reached ts states labels i → w.pending (states i) → ¬ ts.IsTerminal (states i)
  /-- A global transition consumes at most one local page. -/
  advances : ∀ i, Reached ts states labels (i+1) → w.pending (states i) →
    w.next (states (i+1)) = w.next (states i) ∨ w.next (states (i+1)) = w.next (states i) + 1
  /-- The watch persists across failed calls and misses. -/
  retained : ∀ i, Reached ts states labels (i+1) → w.pending (states i) →
    ¬ w.Visit hit (states i) (states (i+1)) → w.pending (states (i+1))
  /-- A perpetually pending request sees infinitely many winning revisions. -/
  recurring : ts.OmegaExecution states labels → (∀ i, w.pending (states i)) →
    ∃ᶠ i in atTop, w.next (states (i+1)) = w.next (states i) + 1

/-- A local revision cannot be skipped in an execution that keeps
advancing by at most one. There is no bound on intervening global steps. -/
private theorem crossing {clock : Nat → Nat} (steps : ∀ i, clock (i+1) = clock i ∨ clock (i+1) = clock i + 1)
    (often : ∃ᶠ i in atTop, clock (i+1) = clock i + 1) (page : Nat) (ahead : clock 0 ≤ page) :
    ∃ i, clock i = page ∧ clock (i+1) = clock i + 1 := by
  have mono : Monotone clock := monotone_nat_of_le_succ fun i => by have := steps i; omega
  obtain ⟨f, increasing, moves⟩ := ωSequence.frequently_iff_strictMono.mp often
  have bound (k : Nat) : k < clock (f k + 1) := by
    induction k with | zero => rw [moves]; omega | succ k ih => rw [moves]; exact Nat.succ_lt_succ (ih.trans_le (mono (increasing (Nat.lt_succ_self k))))
  have beyond : ∃ i, page < clock (i+1) := ⟨f page, bound page⟩
  have atMost : clock (Nat.find beyond) ≤ page := by
    cases eq : Nat.find beyond with | zero => exact ahead | succ j => exact Nat.le_of_not_lt (Nat.find_min beyond (m := j) (by omega))
  have := Nat.find_spec beyond; have := steps (Nat.find beyond); exact ⟨Nat.find beyond, by omega, by omega⟩

variable {w : Watch S} {hit : Nat → Prop}

/-- A maximal pending execution must cross an eligible target visit.
A finite deadlock is ruled out only while the watch is still pending.
An infinite execution needs an eligible window only if it stays pending. -/
public theorem Watch.Fair.visit (fair : w.Fair hit ts states labels)
    (run : Maximal ts states labels)
    (window : ts.OmegaExecution states labels → (∀ i, w.pending (states i)) →
      ∃ start ≥ w.next (states 0), ∃ budget,
        Keeps w.eligible hit start budget ∧ ∃ d ≤ budget, hit (start+d)) :
    ∃ i, Reached ts states labels (i+1) ∧ w.Visit hit (states i) (states (i+1)) := by
  by_contra missed
  have waiting (i) (reached : Reached ts states labels i) : w.pending (states i) := by
    induction i with
    | zero => exact fair.initial
    | succ i ih => exact fair.retained i reached (ih fun j lt => reached j (by omega)) (fun s => missed ⟨i, reached, s⟩)
  rcases run with infinite | ⟨n, reached, terminal⟩
  · have full : ∀ n, Reached ts states labels n := fun _ i _ => infinite i
    have pending := fun n => waiting n (full n)
    obtain ⟨start, later, budget, keep, seen⟩ := window infinite pending
    obtain ⟨page, le, _, ready, found⟩ := keep.first seen
    obtain ⟨i, atPage, advance⟩ := crossing (clock := fun j => w.next (states j))
      (fun i => fair.advances i (full _) (pending i)) (fair.recurring infinite pending) page (later.trans le)
    exact missed ⟨i, full _, pending i, advance, atPage.symm ▸ ready, atPage.symm ▸ found⟩
  · exact fair.enabled n reached (waiting n reached) terminal

variable {K : Type} [LinearOrder K]

section Submission

open DurableQueue DurableQueue.HeldRound Hydra.Semantics.KeysetScan
open Hydra.CausalAdmission.Held Hydra.WP
local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Steps" => Relation.ReflTransGen GrantRecovery.State.Step
variable {role : Role} {pin : LedgerLineage}

/-- One local attempt at the winning revision. Identify the source and
visitor independently of the row sought. The role and ledger pin scope
both the source and its visitor. -/
public structure Round (role : Role) (pin : LedgerLineage) where
  /-- The cursor and page reader used by this call. -/
  source : Source role pin
  /-- The callback submitted for each grant. -/
  visit : Grant role pin → IO Unit
  /-- The check between joining all tasks and saving the cursor. -/
  verify : IO Unit
  /-- Whether the caller reports visit errors after saving. -/
  once : Bool
  /-- Input world of this call. -/
  start : World
  /-- Output world of this call. -/
  stop : World

/-- Require an actual winning comparison after the joins and verification.
A losing caller's observation does not identify the winning page. -/
public def Round.Won (r : Round role pin) (rows : Array (Grant role pin)) : Prop :=
  ∃ cursor token u v failed x y,
    r.source.observe r.start = .ok cursor u ∧
    r.source.read cursor.after u = .ok (rows, some token) v ∧
    consider r.visit rows v = .ok failed x ∧
    r.verify x = .ok () y ∧ cursor.advance token y = .ok true r.stop

/-- The matching submission belongs to the same read, verification and
successful cursor update. Include the result of the actual round. -/
public def Round.Submits (r : Round role pin) (rows : Array (Grant role pin))
    (row : Grant role pin) : Prop :=
    ∃ cursor token u v failed x y,
      r.source.observe r.start = .ok cursor u ∧
      r.source.read cursor.after u = .ok (rows, some token) v ∧
      Submitted r.visit rows row v ∧ consider r.visit rows v = .ok failed x ∧
      r.verify x = .ok () y ∧ cursor.advance token y = .ok true r.stop ∧
      let result := HeldRound.run r.source r.visit r.verify r.once r.start
      if failed && r.once then ∃ cause, result = .error cause r.stop else result = .ok () r.stop

/-- A one-shot invocation can report a failed visit after successfully
saving its cursor. The submission still precedes that comparison. -/
public theorem Round.Won.submitted {r : Round role pin} {rows : Array (Grant role pin)}
    {row : Grant role pin} (won : r.Won rows) (member : row ∈ rows) : r.Submits rows row := by
  obtain ⟨cursor, token, u, v, failed, x, y, seen, page, joined, check, saved⟩ := won
  have actual := run_joined r.source r.visit r.verify r.once seen page joined; rw [check] at actual; simp only [saved] at actual
  exact ⟨cursor, token, u, v, failed, x, y, seen, page, consider_submitted joined member, joined, check, saved, actual⟩

private theorem exact_grant {row other : Grant role pin} {ledger : Ledger}
    (recorded : ledger.records (row.call.key, row.call.operation) = some ⟨row.call.request, .granted row.assignment⟩)
    (found : ledger.records (other.call.key, other.call.operation) = some ⟨other.call.request, .granted other.assignment⟩)
    (same : (other.call.key, other.call.operation) = (row.call.key, row.call.operation)) : other = row := by
  rw [same, recorded] at found; rcases row with ⟨⟨_, _, _⟩, _⟩; rcases other with ⟨⟨_, _, _⟩, _⟩; simp at same found; grind

private theorem steps_of_succ {ledger : Nat → Ledger} {lo hi : Nat}
    (order : ∀ j, lo ≤ j → j < hi → Steps (ledger j) (ledger (j+1)))
    (j : Nat) (left : lo ≤ j) (right : j ≤ hi) : Steps (ledger lo) (ledger j) := by
  induction j, left using Nat.le_induction with | base => exact .refl | succ j left ih => exact (ih (by omega)).trans (order j left right)

/-- After a protected grant, a fair winning revision eventually submits
the complete recorded comparison and assignment. The source supplies
ordered page positions, including the wrap from the retained suffix,
and faithfully reads held grants from one extending ledger. No other
role needs to advance. The assignment can have been superseded. -/
public theorem held_submission (target : Grant role pin)
    (round : Nat → Round role pin) (pages : Nat → Array (Grant role pin))
    (ledger : Nat → Ledger) (held : Nat → Set (Key × Authorized.Assignment))
    (legal : Steps GrantRecovery.State.empty (ledger 0))
    (stored : (ledger 0).records (target.call.key, target.call.operation) =
      some ⟨target.call.request, .granted target.assignment⟩)
    (order : ∀ j, Steps (ledger j) (ledger (j+1)))
    (faithful : ∀ j, ∀ g ∈ pages j,
      (ledger j).records (g.call.key, g.call.operation) =
        some ⟨g.call.request, .granted g.assignment⟩ ∧ (g.call.key, g.assignment) ∈ held j)
    (run : Maximal ts states labels)
    (fair : w.Fair (fun j => target ∈ pages j) ts states labels)
    (wins : ∀ i, Reached ts states labels (i+1) → w.pending (states i) →
      w.next (states (i+1)) = w.next (states i) + 1 → (round i).Won (pages (w.next (states i))))
    (anchor : Key × UInt64 → K) (unique : Function.Injective anchor)
    (window : ts.OmegaExecution states labels → (∀ i, w.pending (states i)) →
      ∃ start ≥ w.next (states 0), ∃ old fresh : Sweep K,
        let key := anchor (target.call.key, target.call.operation)
        fresh.cursor 0 < key ∧
        (∀ m, fresh.cursor m < key → key ∈ fresh.visible m) ∧
        (∀ n, (∀ i < n, old.rows i ≠ []) → old.rows n ≠ [] →
          (pages (start + n)).toList.map (fun g => anchor (g.call.key, g.call.operation)) =
            old.rows n) ∧
        (∀ n, old.rows n = [] → (∀ i < n, old.rows i ≠ []) →
          ∀ m, (∀ i < m, fresh.rows i ≠ []) → fresh.rows m ≠ [] →
            n + m ≤ budget key old fresh →
            (pages (start + (n + m))).toList.map (fun g => anchor (g.call.key, g.call.operation)) =
              fresh.rows m) ∧
        Keeps w.eligible (fun j => target ∈ pages j) start (budget key old fresh)) :
    ∃ i, let j := w.next (states i)
      Reached ts states labels (i+1) ∧
      w.Visit (fun n => target ∈ pages n) (states i) (states (i+1)) ∧
      (round i).Submits (pages j) target ∧
      (target.call.key, target.assignment) ∈ held j ∧
      Steps GrantRecovery.State.empty (ledger j) ∧
      (ledger j).grant target.call.key target.call.operation target.call.request =
        (.recorded (.granted target.assignment), ledger j) := by
  have extendsLedger (j : Nat) : Steps (ledger 0) (ledger j) := steps_of_succ (fun j _ _ => order j) j (Nat.zero_le _) le_rfl
  have recorded (j) := GrantRecovery.State.records_survive_steps (extendsLedger j) stored
  obtain ⟨i, reached, visit⟩ := fair.visit run fun infinite pending => by
    obtain ⟨start, later, old, fresh, low, visible, _, returned, keeps⟩ := window infinite pending
    obtain ⟨n, m, empty, prior, prefixPages, found, bound⟩ := Sweep.held_revisit old fresh _ low visible
    rw [← returned n empty prior m prefixPages (List.ne_nil_of_mem found) bound] at found
    obtain ⟨other, mem, eq⟩ := List.mem_map.mp found; have member := Array.mem_toList_iff.mp mem
    exact ⟨start, later, _, keeps, n + m, bound, exact_grant (recorded _) (faithful _ other member).1 (unique eq) ▸ member⟩
  have seen := visit.2.2.2
  exact ⟨i, reached, visit, (wins i reached visit.1 visit.2.1).submitted seen,
    (faithful _ target seen).2, legal.trans (extendsLedger _), GrantRecovery.State.replay _ _ _ _ _ (recorded _)⟩

/-- A reader can observe an older revision than the writer finds
when locking the cursor for the marker comparison. -/
public structure Comparison where
  /-- Revision captured before reading the page. -/
  observed : Nat
  /-- Revision under the lock before the comparison. -/
  locked : Nat
  /-- Whether this invocation advanced the cursor. -/
  won : Bool

/-- Only the winner consumes another revision under the lock. -/
public def Comparison.after (c : Comparison) : Nat := if c.won then c.locked + 1 else c.locked

/-- An absent cursor, changed marker at equal revision or uncertain
acknowledgment supplies neither of these witnesses. -/
public def Comparison.Valid (c : Comparison) : Prop :=
  if c.won then c.locked = c.observed else c.observed < c.locked

/-- Index acknowledged comparisons from zero through the last attempt.
Each new observation follows the preceding comparison in one history. -/
public def Comparison.Serial (c : Nat → Comparison) (last : Nat) : Prop :=
  (∀ i ≤ last, (c i).Valid) ∧ ∀ i < last, (c i).after ≤ (c (i+1)).observed

/-- Even if every comparison loses, one fresh observation per attempt
forces a distinct shared advance for each. -/
public theorem Comparison.Serial.covered {c : Nat → Comparison} {last : Nat}
    (serial : Serial c last) : (c 0).observed + last < (c last).after := by
  have step (i) (le : i ≤ last) : (c i).observed < (c i).after := by
    have valid := serial.1 i le; cases h : (c i).won <;> simp [Valid, after, h] at valid ⊢ <;> omega
  have bound (i) (le : i ≤ last) : (c 0).observed + i < (c i).after := by
    induction i with | zero => exact step 0 le | succ i ih => have := ih (by omega); have := serial.2 i le; have := step (i + 1) le; omega
  exact bound last le_rfl

/-- A single competitor can defeat arbitrarily many readers of the
same revision. Counting the lost replies would invent progress. -/
public theorem Comparison.overlap (n : Nat) :
    let c := fun _ : Nat => (⟨0, 1, false⟩ : Comparison)
    (∀ i ≤ n+1, (c i).Valid) ∧ ¬ Serial c (n+1) ∧ (c (n+1)).after = 1 :=
  ⟨fun _ _ => Nat.zero_lt_one, fun h => Nat.not_succ_le_zero 0 (h.2 0 (Nat.zero_lt_succ n)), rfl⟩

/-- One opportunity spans enough winning pages to drain the old suffix
and reach the watched key after wrap. The rank need only fit this block.
The key projection and the actual charged rows are checked separately. -/
public def Opportunity (target : Grant role pin) (pages : Nat → Array (Grant role pin))
    (anchor : Key × UInt64 → K) (eligible : Nat → Prop) (lo hi : Nat) : Prop :=
  ∃ old fresh : Sweep K,
    let key := anchor (target.call.key, target.call.operation)
    lo + budget key old fresh < hi ∧ fresh.cursor 0 < key ∧
    (∀ m, fresh.cursor m < key → key ∈ fresh.visible m) ∧
    (∀ n, (∀ i < n, old.rows i ≠ []) → old.rows n ≠ [] →
      (pages (lo + n)).toList.map (fun g => anchor (g.call.key, g.call.operation)) = old.rows n) ∧
    (∀ n, old.rows n = [] → (∀ i < n, old.rows i ≠ []) →
      ∀ m, (∀ i < m, fresh.rows i ≠ []) → fresh.rows m ≠ [] →
        n + m ≤ budget key old fresh →
        (pages (lo + (n + m))).toList.map (fun g => anchor (g.call.key, g.call.operation)) =
          fresh.rows m) ∧
    Keeps eligible (fun j => target ∈ pages j) lo (budget key old fresh)

private theorem Opportunity.visit {target : Grant role pin} {pages : Nat → Array (Grant role pin)}
    {anchor : Key × UInt64 → K} {eligible : Nat → Prop} {lo hi : Nat}
    (window : Opportunity target pages anchor eligible lo hi)
    (unique : Function.Injective anchor)
    (original : ∀ j, lo ≤ j → j < hi → ∀ g ∈ pages j,
      (g.call.key, g.call.operation) = (target.call.key, target.call.operation) → g = target) :
    ∃ j, lo ≤ j ∧ j < hi ∧ eligible j ∧ target ∈ pages j := by
  obtain ⟨old, fresh, fits, low, visible, _, returned, keep⟩ := window
  obtain ⟨n, m, empty, prior, prefixPages, found, bound⟩ := Sweep.held_revisit old fresh _ low visible
  rw [← returned n empty prior m prefixPages (List.ne_nil_of_mem found) bound] at found
  obtain ⟨other, mem, eq⟩ := List.mem_map.mp found; have member := Array.mem_toList_iff.mp mem
  have same := original _ (Nat.le_add_right lo (n+m)) ((Nat.add_le_add_left bound lo).trans_lt fits) other member (unique eq)
  obtain ⟨j, left, right, ready, seen⟩ := keep.first ⟨n + m, bound, same ▸ member⟩
  exact ⟨j, left, right.trans_lt fits, ready, seen⟩

/-- The actual joined page submitted its marker after verification. The
callback can have lost its answer. This fact alone cannot identify a
commit, even when the next observed marker equals the submitted one. -/
public def Round.Compared (r : Round role pin) (rows : Array (Grant role pin))
    (before after : Option String) : Prop :=
  ∃ cursor token u v failed x y,
    r.source.observe r.start = .ok cursor u ∧ cursor.after = before ∧
    r.source.read cursor.after u = .ok (rows, some token) v ∧ some token = after ∧
    consider r.visit rows v = .ok failed x ∧ r.verify x = .ok () y ∧
    (cursor.advance token y = .ok true r.stop ∨
      ∃ cause, cursor.advance token y = .error cause r.stop)

/-- A task submitted in the very round whose comparison failed. The
failure propagated unchanged, even when a visit had already failed. -/
public def Round.Interrupted (r : Round role pin) (rows : Array (Grant role pin))
    (row : Grant role pin) : Prop :=
  ∃ cursor token u v failed x y cause,
    r.source.observe r.start = .ok cursor u ∧
    r.source.read cursor.after u = .ok (rows, some token) v ∧
    Submitted r.visit rows row v ∧ consider r.visit rows v = .ok failed x ∧
    r.verify x = .ok () y ∧ cursor.advance token y = .error cause r.stop ∧
    HeldRound.run r.source r.visit r.verify r.once r.start = .error cause r.stop

/-- An interrupted comparison preserves the task evidence but supplies
no winning reply. -/
public theorem Round.Compared.submitted {r : Round role pin} {rows : Array (Grant role pin)}
    {before after : Option String} {row : Grant role pin}
    (compared : r.Compared rows before after) (member : row ∈ rows) :
    r.Submits rows row ∨ r.Interrupted rows row := by
  obtain ⟨cursor, token, u, v, failed, x, y, seen, _, page, _, joined, verified, saved | ⟨cause, interrupted⟩⟩ := compared
  · exact .inl (Round.Won.submitted ⟨cursor, token, u, v, failed, x, y, seen, page, joined, verified, saved⟩ member)
  · have actual := run_joined r.source r.visit r.verify r.once seen page joined; rw [verified] at actual; simp only [interrupted] at actual
    exact .inr ⟨cursor, token, u, v, failed, x, y, cause, seen, page, consider_submitted joined member, joined, verified, interrupted, actual⟩

/-- A joined round with a failed comparison cannot itself supply the
acknowledged win used by the serial comparison bound. -/
public theorem Round.Interrupted.not_won {r : Round role pin} {rows : Array (Grant role pin)}
    {row : Grant role pin} (interrupted : r.Interrupted rows row) : ¬ r.Won rows := by
  obtain ⟨_, _, _, _, _, _, _, _, seen, page, _, joined, verified, err, _⟩ := interrupted
  rintro ⟨_, _, _, _, _, _, _, seen', page', joined', verified', won⟩
  cases seen.symm.trans seen'; cases page.symm.trans page'; cases joined.symm.trans joined'; cases verified.symm.trans verified'; cases err.symm.trans won

/-- Use revisions from two protected reads, including after replacement.
Supply the genuine writer at each intervening revision. Its marker must
join the preceding and following cuts, even if the reply was dropped.
Neither an error nor the two endpoint values establish that provenance. -/
public theorem readback_submission (target : Grant role pin)
    (round : Nat → Round role pin) (pages : Nat → Array (Grant role pin))
    (ledger : Nat → Ledger) (held : Nat → Set (Key × Authorized.Assignment))
    (anchor : Key × UInt64 → K) (unique : Function.Injective anchor)
    (eligible : Nat → Prop) (lo hi : Nat) (marker : Nat → Option String)
    (stored : (ledger lo).records (target.call.key, target.call.operation) =
      some ⟨target.call.request, .granted target.assignment⟩)
    (order : ∀ j, lo ≤ j → j < hi → Steps (ledger j) (ledger (j+1)))
    (writers : ∀ j, lo ≤ j → j < hi →
      (round j).Compared (pages j) (marker j) (marker (j+1)) ∧
      ∀ g ∈ pages j, (ledger j).records (g.call.key, g.call.operation) =
        some ⟨g.call.request, .granted g.assignment⟩ ∧ (g.call.key, g.assignment) ∈ held j)
    (window : Opportunity target pages anchor eligible lo hi) :
    ∃ j, lo ≤ j ∧ j < hi ∧ eligible j ∧
      ((round j).Submits (pages j) target ∨ (round j).Interrupted (pages j) target) ∧
      (target.call.key, target.assignment) ∈ held j ∧
      (ledger hi).grant target.call.key target.call.operation target.call.request =
        (.recorded (.granted target.assignment), ledger hi) := by
  have extendsLedger := steps_of_succ order
  obtain ⟨j, left, right, ready, seen⟩ := window.visit unique fun j a b other mem eq =>
    exact_grant (GrantRecovery.State.records_survive_steps (extendsLedger j a b.le) stored) ((writers j a b).2 other mem).1 eq
  obtain ⟨compared, faithful⟩ := writers j left right
  exact ⟨j, left, right, ready, compared.submitted seen, (faithful _ seen).2,
    GrantRecovery.State.replay _ _ _ _ _ (GrantRecovery.State.records_survive_steps (extendsLedger hi (left.trans right.le) le_rfl) stored)⟩

private theorem strict_mono_of_bounds {n : Nat} {cut : Nat → Nat} {f : Fin n → Nat} (ordered : Monotone cut)
    (lo : ∀ i, cut i.val ≤ f i) (hi : ∀ i, f i < cut (i.val+1)) : StrictMono f :=
  fun i k lt => (hi i).trans_le ((ordered lt).trans (lo k))

/-- Extract strictly ordered submissions for one role and pin across a
finite series of disjoint opportunities. The winning rounds can belong
to other schedulers. The caller must identify those actual rounds and
their authentic rows in the same history, including intervening wins.
A submitted visit can fail, skip a row or find a superseded grant. -/
public theorem serial_submissions (target : Grant role pin)
    (round : Nat → Round role pin) (pages : Nat → Array (Grant role pin))
    (ledger : Nat → Ledger) (held : Nat → Set (Key × Authorized.Assignment))
    (anchor : Key × UInt64 → K) (unique : Function.Injective anchor)
    (eligible : Nat → Prop) (c : Nat → Comparison) (last : Nat) (serial : Comparison.Serial c last)
    (wins : ∀ j, (c 0).observed ≤ j → j < (c last).after →
      (round j).Won (pages j) ∧
      (ledger j).records (target.call.key, target.call.operation) =
        some ⟨target.call.request, .granted target.assignment⟩ ∧
      ∀ g ∈ pages j, (ledger j).records (g.call.key, g.call.operation) =
        some ⟨g.call.request, .granted g.assignment⟩ ∧ (g.call.key, g.assignment) ∈ held j)
    (cut : Nat → Nat) (count : Nat)
    (ordered : Monotone cut) (start : (c 0).observed ≤ cut 0)
    (room : cut count ≤ (c 0).observed + last + 1)
    (windows : ∀ i < count, Opportunity target pages anchor eligible (cut i) (cut (i+1))) :
    ∃ revision : Fin count → Nat, StrictMono revision ∧
      ∀ i, let j := revision i
        cut i.val ≤ j ∧ j < cut (i.val+1) ∧ j < (c last).after ∧ eligible j ∧
        (round j).Submits (pages j) target ∧ (target.call.key, target.assignment) ∈ held j ∧
        (ledger j).grant target.call.key target.call.operation target.call.request =
          (.recorded (.granted target.assignment), ledger j) := by
  have get (i : Fin count) : ∃ j, cut i.val ≤ j ∧ j < cut (i.val+1) ∧ j < (c last).after ∧ eligible j ∧
      (round j).Submits (pages j) target ∧ (target.call.key, target.assignment) ∈ held j ∧
      (ledger j).grant target.call.key target.call.operation target.call.request = (.recorded (.granted target.assignment), ledger j) := by
    have left := start.trans (ordered (Nat.zero_le i.val)); have right : cut (i.val + 1) ≤ (c last).after := (ordered i.isLt).trans (room.trans serial.covered)
    obtain ⟨j, lo, hi, ready, seen⟩ := (windows i i.isLt).visit unique fun j a b other mem eq =>
      exact_grant (wins j (left.trans a) (b.trans_le right)).2.1 ((wins j (left.trans a) (b.trans_le right)).2.2 other mem).1 eq
    obtain ⟨won, receipt, authentic⟩ := wins j (left.trans lo) (hi.trans_le right)
    exact ⟨j, lo, hi, hi.trans_le right, ready, won.submitted seen, (authentic _ seen).2, GrantRecovery.State.replay _ _ _ _ _ receipt⟩
  choose revision h using get
  exact ⟨revision, strict_mono_of_bounds ordered (fun i => (h i).1) (fun i => (h i).2.1), h⟩

/-- Count serial comparisons on a shared held cursor from the fault cut
through a protected readback. Identify each actual writer by the actor,
observed revision and joined round that made the comparison. A failed
actor has no observation beyond the fault revision. Every opportunity
after one potentially outstanding advance then has an eligible survivor
submission, even if the winning comparison lost its reply. -/
public theorem survivor_submission {Actor K : Type} [LinearOrder K] {role : Role} {pin : LedgerLineage}
    (target : Grant role pin) (round : Nat → Round role pin)
    (pages : Nat → Array (Grant role pin))
    (ledger : Nat → Ledger) (held : Nat → Set (Key × Authorized.Assignment))
    (anchor : Key × UInt64 → K) (unique : Function.Injective anchor)
    (eligible : Nat → Prop) (marker : Nat → Option String)
    (survivors : Set Actor) (observed : Actor → Nat → Round role pin → Prop)
    (fault hi : Nat) (c : Nat → Comparison) (last : Nat)
    (serial : Comparison.Serial c last)
    (start : fault ≤ (c 0).observed) (readback : (c last).after ≤ hi)
    (stopped : ∀ actor j r, observed actor j r → actor ∉ survivors → j ≤ fault)
    (stored : (ledger fault).records (target.call.key, target.call.operation) =
      some ⟨target.call.request, .granted target.assignment⟩)
    (order : ∀ j, fault ≤ j → j < hi → Steps (ledger j) (ledger (j+1)))
    (writers : ∀ j, fault ≤ j → j < hi →
      (∃ actor, observed actor j (round j)) ∧
      (round j).Compared (pages j) (marker j) (marker (j+1)) ∧
      ∀ g ∈ pages j, (ledger j).records (g.call.key, g.call.operation) =
        some ⟨g.call.request, .granted g.assignment⟩ ∧ (g.call.key, g.assignment) ∈ held j)
    (cut : Nat → Nat) (count : Nat)
    (ordered : Monotone cut) (later : fault < cut 0)
    (room : cut (count+1) ≤ fault + last + 1)
    (windows : ∀ i ≤ count, Opportunity target pages anchor eligible (cut i) (cut (i+1))) :
    (ledger hi).grant target.call.key target.call.operation target.call.request =
      (.recorded (.granted target.assignment), ledger hi) ∧
    ∃ revision : Fin (count+1) → Nat, StrictMono revision ∧
      ∀ i, let j := revision i
        cut i.val ≤ j ∧ j < cut (i.val+1) ∧ j < hi ∧ eligible j ∧
        (∃ actor ∈ survivors, observed actor j (round j)) ∧
        ((round j).Submits (pages j) target ∨ (round j).Interrupted (pages j) target) ∧
        (target.call.key, target.assignment) ∈ held j := by
  have span := serial.covered; have bound : cut (count+1) ≤ hi := by omega
  have path := steps_of_succ order
  have get (i : Fin (count+1)) : ∃ j, cut i.val ≤ j ∧ j < cut (i.val+1) ∧ j < hi ∧ eligible j ∧
      (∃ actor ∈ survivors, observed actor j (round j)) ∧
      ((round j).Submits (pages j) target ∨ (round j).Interrupted (pages j) target) ∧ (target.call.key, target.assignment) ∈ held j := by
    have left := later.trans_le (ordered (Nat.zero_le i.val)); have right := (ordered i.isLt).trans bound
    have first := GrantRecovery.State.records_survive_steps (path _ left.le ((ordered (Nat.le_succ _)).trans right)) stored
    obtain ⟨j, lo, high, ready, sent, charged, _⟩ :=
      readback_submission target round pages ledger held anchor unique eligible _ _ marker first
        (fun j a b => order j (left.le.trans a) (b.trans_le right))
        (fun j a b => (writers j (left.le.trans a) (b.trans_le right)).2) (windows i.val (Nat.le_of_lt_succ i.isLt))
    obtain ⟨actor, seen⟩ := (writers j (left.le.trans lo) (high.trans_le right)).1
    exact ⟨j, lo, high, high.trans_le right, ready, ⟨actor, by_contra fun gone => (left.trans_le lo).not_ge (stopped actor j _ seen gone), seen⟩, sent, charged⟩
  choose revision h using get
  refine ⟨GrantRecovery.State.replay _ _ _ _ _ (GrantRecovery.State.records_survive_steps (path hi (by omega) le_rfl) stored),
    revision, strict_mono_of_bounds ordered (fun i => (h i).1) (fun i => (h i).2.1), h⟩

/-- Actor zero is lost. Reader two loses the same comparison whether
zero's outstanding update or survivor one's update wins. Every actor
observed revision eight and both histories end at nine. The winner
bits describe effects, independently of delivery to those writers. -/
public theorem Comparison.lost_reader :
    let race := fun (winner actor : Fin 3) =>
      if actor = winner then (⟨8, 8, true⟩ : Comparison) else ⟨8, 9, false⟩
    (∀ actor, (race 0 actor).Valid ∧ (race 1 actor).Valid ∧
      (race 0 actor).observed = 8 ∧ (race 1 actor).observed = 8 ∧
      (race 0 actor).after = 9 ∧ (race 1 actor).after = 9) ∧
    race 0 2 = race 1 2 ∧ (race 0 2).won = false ∧ Serial (fun _ => race 0 2) 0 ∧
    (¬ ∃ actor ≠ 0, (race 0 actor).won = true) ∧
    (∃ actor ≠ 0, (race 1 actor).won = true) := by
  intro race
  refine ⟨fun actor => by simp only [race]; split_ifs <;> simp [Valid, after], rfl, rfl,
    ⟨fun _ _ => Nat.lt_succ_self 8, by simp⟩, fun ⟨actor, alive, won⟩ => by simp [race, alive] at won, ⟨1, by decide, rfl⟩⟩

/-- A legal held comparison can be superseded before a visit. Replaying
its successful grant through the same history never restores permission
to resolve on the old assignment. -/
public theorem superseded_grant :
    let key : Key := ⟨12, 3⟩
    let first : GrantRecovery.Request UInt64 String := ⟨7, none, "old"⟩
    let next : GrantRecovery.Request UInt64 String := ⟨8, some 0, "new"⟩
    let initial := (GrantRecovery.State.empty : Ledger).reserve key
    let granted := (initial.grant key 1 first).2
    let later := (granted.grant key 2 next).2
    Steps GrantRecovery.State.empty later ∧
    later.records (key, 1) = some ⟨first, .granted 0⟩ ∧
    later.pendingDispatch key = some ⟨2, 8, 1, "new"⟩ ∧
    ∀ last, Steps later last → last.grant key 1 first = (.recorded (.granted 0), last) ∧
      last.resolve key 7 0 .succeeded = (.stale, last) := by
  intro key first next initial granted later
  have old : later.records (key, 1) = some ⟨first, .granted 0⟩ := GrantRecovery.State.records_survive_steps (.single (.grant granted key 2 next)) rfl
  refine ⟨((Relation.ReflTransGen.single (.reserve _ key)).tail (.grant initial key 1 first)).tail (.grant granted key 2 next),
    old, rfl, fun last steps => GrantRecovery.State.replay_superseded steps key 1 first .succeeded old (newer := 1) rfl (by decide)⟩

end Submission

section Evaluation
open NamedEvaluationConsumer Hydra.Evaluator

variable {e : Type} {id : JournalAuthority.Id} {p : Sweep K} {x : Target e id}

/-- A successful pinned evaluation read containing the full winning grant. -/
public def evaluationHit (p : Sweep K) (x : Target e id) (j : Nat) : Prop :=
  p.Read j ∧ x.grant ∈ p.rows j

/-- The eligible visit is attributed to an executing actor at the watched
revision. Open settlement, current dispatch, and a responding client are
separate from holding a reservation. A typed failure still witnesses the
Start attempt and its actual held-task return. -/
public theorem evaluation
    (run : Maximal ts states labels)
    (fair : w.Fair (evaluationHit p x) ts states labels)
    (auth : p.Authentic x.grant)
    (window : ts.OmegaExecution states labels → (∀ i, w.pending (states i)) →
      ∃ start ≥ w.next (states 0), ∃ cut, p.Wins x.grant start cut ∧
        Keeps w.eligible (evaluationHit p x) start (p.delay x.grant start cut))
    (actors : Nat → Set (Actor e))
    (serve : ∀ i, Reached ts states labels (i+1) →
      w.Visit (evaluationHit p x) (states i) (states (i+1)) →
        p.Service x (actors i) (w.next (states i))) :
    ∃ i, Reached ts states labels (i+1) ∧
      w.Visit (evaluationHit p x) (states i) (states (i+1)) ∧
      ∃ actor ∈ actors i, ∃ s, actor.runs (w.next (states i)) x.grant s ∧
        actor.store.authority.lineage = some p.pin ∧
        (∃ u v, configure p.config actor.endpointFor u = .ok actor.table v) ∧
        x.Issued p.exe actor.store actor.table s ∧
        ∃ u t answer, x.remote.start ⟨x.work.attempt, x.work.profile⟩
          x.work.profileBinding.toUTF8 x.work.operation u = .ok answer t ∧
          task p.exe actor.store actor.table x.grant s = finish (answer.map JournalAuthority.Receipt.value) t := by
  obtain ⟨i, reached, visit⟩ := fair.visit run fun infinite pending => by
    obtain ⟨start, later, cut, wins, keep⟩ := window infinite pending
    obtain ⟨d, le, read, mem, _⟩ := wins.exact auth; exact ⟨start, later, _, keep, d, le, read, mem⟩
  obtain ⟨actor, member, s, executes, pin, configured, _, _, _, _, ready⟩ := serve i reached visit
  have stored := GrantRecovery.State.records_survive_steps (auth.2.2.1 (Nat.zero_le (p.snapshot (w.next (states i))))) auth.1
  obtain ⟨_, _, _, t, answer, _, _, ⟨_, _, _, u, _, _, start⟩, _, _, _, done⟩ := ready.issued stored
  exact ⟨i, reached, visit, actor, member, s, executes, pin, configured, ready.issued stored, u, t, answer, start, done⟩

end Evaluation

section Realization
open NamedRealizationConsumer NamedRealizationConsumer.Service WorkerDispatch

local notation "LedgerState" => GrantRecovery.State UInt64 UInt64 String
local notation "Path" => Relation.ReflTransGen GrantRecovery.State.Step

variable {scan : Scan K} {row : RecordedGrant}
  {clients : Std.HashMap UInt64 ScopedTransport} {connect : Route → ScopedTransport}

/-- The realization sweep uses its own request bounds and cursor. -/
public def realizationHit (scan : Scan K) (row : RecordedGrant) (j : Nat) : Prop :=
  scan.Read j ∧ row ∈ scan.rows j

/-- Attribute a productive visit to the selected ordinary worker and
its guard in the very history that supports the returned grant rows.
The original receipt and decision survive every later extension. -/
public theorem realization
    (run : Maximal ts states labels)
    (fair : w.Fair (realizationHit scan row) ts states labels)
    (opened : scan.config.clients connect = .ok clients)
    (history : Nat → LedgerState)
    (initial : Path GrantRecovery.State.empty (history 0))
    (order : ∀ j, Path (history j) (history (j+1)))
    (stored : (history 0).records (row.call.key, row.call.operation) =
      some ⟨row.call.request, .granted row.assignment⟩)
    (faithful : ∀ i, ∀ g ∈ scan.rows i, (history i).records (g.call.key, g.call.operation) =
      some ⟨g.call.request, .granted g.assignment⟩)
    (window : ts.OmegaExecution states labels → (∀ i, w.pending (states i)) →
      ∃ start ≥ w.next (states 0), ∃ cut, scan.Wins row start cut ∧
        Keeps w.eligible (realizationHit scan row) start (scan.delay row start cut))
    (executed : Nat → Visit scan clients row → Prop)
    (serve : ∀ i, Reached ts states labels (i+1) →
      w.Visit (realizationHit scan row) (states i) (states (i+1)) →
        ∃ v cut, executed i v ∧ v.AtCut (history (w.next (states i))) cut (history (w.next (states i)+1))) :
    ∃ i, Reached ts states labels (i+1) ∧
      w.Visit (realizationHit scan row) (states i) (states (i+1)) ∧
      ∃ v cut, executed i v ∧ v.AtCut (history (w.next (states i))) cut (history (w.next (states i)+1)) ∧
        v.Confirmed cut connect ∧
        ∀ last, Path (history (w.next (states i)+1)) last →
          last.authority row.call.key = .terminal row.assignment .succeeded ∧
          last.grant row.call.key row.call.operation row.call.request =
            (.recorded (.granted row.assignment), last) := by
  obtain ⟨i, reached, visit⟩ := fair.visit run fun infinite pending => by
    obtain ⟨start, later, cut, wins, keep⟩ := window infinite pending
    obtain ⟨d, le, read, mem⟩ := wins.exact_row ⟨history, stored, order, faithful⟩; exact ⟨start, later, _, keep, d, le, read, mem⟩
  have reachable (j : Nat) : Path GrantRecovery.State.empty (history j) := by
    induction j with | zero => exact initial | succ j ih => exact ih.trans (order j)
  obtain ⟨v, cut, scheduled, placed⟩ := serve i reached visit
  exact ⟨i, reached, visit, v, cut, scheduled, placed, v.confirmed placed opened (reachable _)⟩

end Realization

/-- A fair scan can reach a target within one further revision from
every starting point while all eligible advances miss the target. -/
public def Misses (ts : LTS Nat Unit) (w : Watch Nat) (hit : Nat → Prop) : Prop :=
  w.Fair hit ts ⟨fun i => i⟩ ⟨fun _ => ()⟩ ∧
  (∀ n, ∃ d ≤ 1, hit (n+d)) ∧
  (∃ᶠ i in atTop, w.next (i+1) = w.next i + 1 ∧ w.eligible (w.next i)) ∧
  (∃ᶠ i in atTop, w.next (i+1) = w.next i + 1 ∧ hit (w.next i)) ∧
  (∀ i, ¬ w.Visit hit i (i+1)) ∧
  (∀ start, ¬ Keeps w.eligible hit start 1)

/-- Alternate evaluation and realization advances exactly. Both roles
see the target on odd local revisions and service on even ones. The
counterexample concerns visit timing independently of any SQL contents. -/
public theorem out_of_phase :
    let ts : LTS Nat Unit := ⟨fun i _ j => j = i + 1⟩
    let watch := fun (shift : Nat) =>
      (⟨fun i => (i + shift) / 2, fun _ => True, fun j => j % 2 = 0⟩ : Watch Nat)
    let hit := fun j : Nat => j % 2 = 1
    Maximal ts ⟨fun i => i⟩ ⟨fun _ => ()⟩ ∧
      Misses ts (watch 1) hit ∧ Misses ts (watch 0) hit := by
  intro ts watch hit
  have both (shift : Nat) (le : shift ≤ 1) : Misses ts (watch shift) hit := by
    have ready : ∃ᶠ i in atTop, (watch shift).next (i+1) = (watch shift).next i + 1 ∧ (watch shift).eligible ((watch shift).next i) :=
      frequently_atTop.mpr fun n => ⟨4*n+1-shift, by omega, by dsimp [watch]; omega, by dsimp [watch]; omega⟩
    refine ⟨⟨trivial, fun i _ _ terminal => terminal () (i+1) rfl, fun i _ _ => by dsimp [watch]; omega,
      fun _ _ _ _ => trivial, fun _ _ => ready.mono fun _ h => h.1⟩,
      fun n => by by_cases h : n % 2 = 1 <;> [exact ⟨0, by decide, h⟩; exact ⟨1, by decide, by dsimp [hit]; omega⟩],
      ready, frequently_atTop.mpr fun n => ⟨4*n+3-shift, by omega, by dsimp [watch]; omega, by dsimp [watch, hit]; omega⟩,
      by rintro i ⟨_, _, eligible, present⟩; dsimp [watch, hit] at eligible present; omega,
      by rintro start ⟨eligible, keep⟩; have later := keep 0 (by decide) eligible (by dsimp [watch, hit] at *; omega); dsimp [watch] at later eligible; omega⟩
  exact ⟨.inl (fun _ => rfl), both 1 le_rfl, both 0 (by decide)⟩

end Hydra.Controller.HeldService

namespace Hydra.Controller.HeldService.Admission

open Cslib Filter Hydra.CausalAdmission Hydra.Scheduler Hydra.SchedulerProgress
open Hydra.GrantAuthorization (Live)

variable {S L R : Type} [Fintype R] {ts : LTS S L} {states : ωSequence S} {labels : ωSequence L}

/-- A fixed interpretation of states and transitions for one watched call.
A global step unrelated to the call may give an unavailable contact. -/
public structure Projection (S L R : Type) where
  /-- Caller and shared authority on this cut. -/
  focus : S → Focus R
  /-- Exact retry or matching receipt observation on this transition. -/
  contact : L → Contact
  /-- Concurrent authority effects following the retry. -/
  events : L → Batch

/-- Read a trace from the preparation cut. -/
public def suffix {A B : Type} (f : A → B) (xs : ωSequence A) (start : Nat) : ωSequence B :=
  ⟨fun i => f (xs (start + i))⟩

variable (ts states labels)
variable (view : Projection S L R) (start : Nat) (c : Candidate)
local notation "cuts" => suffix view.focus states start
local notation "calls" => suffix view.contact labels start
local notation "effects" => suffix view.events labels start

/-- No joint opportunity has yet been followed by an observation.
An observed refusal before a lost grant cannot settle it. -/
public def Waiting (states : ωSequence (Focus R)) (contacts : ωSequence Contact)
    (c : Candidate) (n : Nat) : Prop :=
  ∀ g u, g ≤ u → u < n → Hydra.CausalAdmission.Opportunity (states g).authority c (contacts g) →
    contacts u ≠ .observed

/-- Local assumptions after actual preparation. Deadlock exclusion applies
only to reached pending states before recovery. Event histories are needed
only up to and including the first matching observation. -/
public structure Fair (s : Snapshot) (p : Snapshot.Plan) (x : Snapshot.Selection) : Prop where
  /-- The prepared caller has this exact worker, operation and request. -/
  pending : (cuts 0).caller = .pending c.call
  /-- No previous comparison of this operation. -/
  fresh : (cuts 0).record c.call = none
  /-- Neither refusal nor reply loss can strand the pending caller. -/
  enabled : ∀ n, Reached ts states labels (start+n) → Waiting cuts calls c n →
    (cuts n).caller = .pending c.call → ¬ ts.IsTerminal (states (start+n))
  /-- Preserve the watched projections and track all effects after grant.
  Protect the assignment comparison at genuine fresh opportunities. -/
  history : ∀ last, Reached ts states labels (start + (last+1)) → Waiting cuts calls c last →
    Reconciles cuts calls c 0 last ∧ Tracked cuts calls effects c last ∧
    ∀ t ≤ last, Hydra.CausalAdmission.Opportunity (cuts t).authority c (calls t) →
      (cuts t).record c.call = none → (cuts t).authority.completion.authority c.key = .pending none
  /-- Conditional joint service, including permission, compatibility,
  usable inputs and capacity when the authority handles the call. -/
  service : ts.OmegaExecution states labels →
    (∀ t, (cuts t).caller = .pending c.call ∧ (cuts t).record c.call = none) →
    ∃ᶠ b in atTop, ∃ last,
      (∀ t, b ≤ t → t ≤ last → Covered s p x (cuts t).authority c ∧
        (cuts t).authority.completion.authority c.key = .pending none) ∧
      ∃ t, b ≤ t ∧ t ≤ last ∧ calls t ≠ .unavailable
  /-- A caller waiting forever on a recorded grant gets repeated observations. -/
  observe : ts.OmegaExecution states labels →
    (∀ᶠ t in atTop, (cuts t).caller = .pending c.call ∧
      (cuts t).record c.call = some ⟨c.call.request, .granted 0⟩) →
    ∃ᶠ t in atTop, calls t = .observed

/-- A serviced grant followed by actual caller settlement. The original
receipt, pending dispatch, reservation context and allocations are live
at every intervening cut, including the one after observation. -/
public def Recovered : Prop :=
  ∃ g v, Reached ts states labels (start + (v+1)) ∧
    FirstSince 0 (fun t => Hydra.CausalAdmission.Opportunity (cuts t).authority c (calls t)) g ∧
    FirstSince g (fun t => calls t = .observed) v ∧ Admitted (cuts g).authority c ∧
    (cuts (v+1)).caller = .settled c.call (.granted 0) ∧
    ∀ k, g < k → k ≤ v+1 → Live (cuts g).authority.reservation.context c.call 0 (cuts k).authority

variable {ts states labels view start c}

/-- Settlement occurs before or at the terminal cut of a finite run.
On an infinite run, joint service and observation are conditional on
the corresponding stalled caller projections. -/
public theorem Fair.recovered {s : Snapshot} {p : Snapshot.Plan} {x : Snapshot.Selection}
    (fair : Fair ts states labels view start c s p x)
    (planned : s.plan = .ok p) (chosen : x ∈ p.selected)
    (prepared : Reached ts states labels start) (run : Maximal ts states labels) :
    Recovered ts states labels view start c := by
  rcases run with infinite | ⟨n, reached, terminal⟩
  · have joint (waiting : ∀ t, (cuts t).caller = .pending c.call ∧ (cuts t).record c.call = none) :
        ∃ᶠ t in atTop, Hydra.CausalAdmission.Opportunity (cuts t).authority c (calls t) :=
      frequently_atTop.mpr fun lower => by
        obtain ⟨b, later, last, budget, t, lo, hi, sent⟩ := frequently_atTop.mp (fair.service infinite waiting) lower
        obtain ⟨cover, current⟩ := budget t lo hi
        exact ⟨t, later.trans lo, sent, (Bool.and_eq_true_iff.mp ((enabled_iff ..).mpr
          (cover.ready (s.plan_valid p planned) chosen (waiting t).2 current))).2⟩
    obtain ⟨g, v, grant, seen, admitted, known, live⟩ :=
      (⟨fair.pending, fair.fresh, fun last => fair.history last (fun i _ => infinite i), joint, fair.observe infinite⟩ : RecurringRetry cuts calls effects c).settles
    exact ⟨g, v, fun i _ => infinite i, grant, seen, admitted, known, live⟩
  · have lower : start ≤ n := le_of_not_gt fun lt => terminal _ _ (prepared n lt)
    by_contra missing
    have still (i : Nat) (le : start + i ≤ n) : (cuts i).caller = .pending c.call ∧ Waiting cuts calls c i := by
      induction i with
      | zero => exact ⟨fair.pending, fun _ _ _ h => by omega⟩
      | succ i ih =>
        have before := (ih (by omega)).2
        have here : Reached ts states labels (start + (i+1)) := fun k lt => reached k (lt.trans_le le)
        obtain ⟨steps, tracked, current⟩ := fair.history i here before
        rcases steps.pending_or_granted fair.pending fair.fresh tracked current with
          ⟨waiting, unheard⟩ | ⟨g, v, grant, seen, hi, admitted, known, live⟩
        · exact ⟨waiting, fun g u a b => unheard g u a (Nat.le_of_lt_succ b)⟩
        have eq : v = i := le_antisymm hi (le_of_not_gt fun lt => before g v seen.1 lt grant.2.1 seen.2.1)
        subst v; exact (missing ⟨g, i, here, grant, seen, admitted, known, live⟩).elim
    obtain ⟨pending, unheard⟩ := still (n-start) (by omega)
    exact fair.enabled (n-start) (by rwa [Nat.add_sub_of_le lower]) unheard pending (by rwa [Nat.add_sub_of_le lower])

/-- The caller learns the exact receipt while the corresponding dispatch
and allocation still exist. This global contact precedes every terminal
cut of the execution. -/
public theorem Recovered.dispatch (done : Recovered ts states labels view start c) :
    ∃ j ≥ start, Reached ts states labels (j+1) ∧ view.contact (labels j) = .observed ∧
      (∀ n, ts.IsTerminal (states n) → j < n) ∧
      let final := view.focus (states (j+1))
      final.caller = .settled c.call (.granted 0) ∧
      final.authority.completion.records (c.key, c.operation) =
        some ⟨c.call.request, .granted 0⟩ ∧
      final.authority.completion.pendingDispatch c.key =
        some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩ ∧
      (c.key, 0) ∈ final.authority.reservation.held := by
  obtain ⟨g, v, reached, _, seen, _, known, live⟩ := done
  obtain ⟨record, dispatch⟩ := live_binding (live (v+1) (Nat.lt_succ_of_le seen.1) le_rfl)
  exact ⟨start+v, by omega, reached, seen.2.1, fun n terminal => lt_of_not_ge fun le => terminal _ _ (reached n (by omega)),
    known, record, dispatch, (live (v+1) (Nat.lt_succ_of_le seen.1) le_rfl).2.2.2 (by simp [Candidate.call])⟩

variable {n : Nat} {i : Fin (n+1)} {snapshots : Nat → Snapshot}

/-- A visible row is eligible when it has room after the predecessor
allowance and is submitted in the declared order on a covering page. -/
public def registration (w : Visits.Watch i snapshots) (next : S → Nat) (pending : S → Prop) :
    Watch S :=
  ⟨next, pending, fun t => w.submitted t ∧
    Visits.Room (snapshots (Visits.slot i t)) (w.offers t) (w.allowance t)⟩

/-- The transition actually consumes the eligible source revision. -/
public def Wins (w : Visits.Watch i snapshots) (next : S → Nat) (pending : S → Prop)
    (states : ωSequence S) (j : Nat) :=
  (registration w next pending).Visit (fun t => (w.page t).visits w.rank)
    (states j) (states (j+1))

/-- The first eligible winning visit to a realization selects an actual
alternative. The adapter must retain this choice through preparation and
identify the exact candidate. Recovery then occurs on the same execution. -/
public theorem first_fit (run : Maximal ts states labels)
    (w : Visits.Watch i snapshots) (kind : w.kind = .realization)
    (next : S → Nat) (pending : S → Prop)
    (fair : (registration w next pending).Fair
      (fun t => (w.page t).visits w.rank) ts states labels)
    (window : ts.OmegaExecution states labels → (∀ j, pending (states j)) →
      ∃ start ≥ next (states 0), ∀ t, start ≤ t → t ≤ start + (w.page start).delay w.rank →
        Visits.Step w.rank (w.page t) (w.page (t+1)) ∧
        (registration w next pending).eligible t)
    (key : Completion.Key) (work : Work)
    (operation worker : Nat → Snapshot.Alternative → Nat)
    (prepare : ∀ j, Reached ts states labels (j+1) → FirstSince 0 (Wins w next pending states) j →
      let t := next (states j)
      ∀ p, (snapshots (Visits.slot i t)).plan = .ok p →
      ∀ a ∈ (w.offers t).toList, Snapshot.Selection.mk w.id .realization a ∈ p.selected →
        let c : Candidate := ⟨key, operation t a, worker t a, work⟩;
          Fair ts states labels view (j+1) c (snapshots (Visits.slot i t)) p
            ⟨w.id, .realization, a⟩) :
    ∃ j, Reached ts states labels (j+1) ∧ FirstSince 0 (Wins w next pending states) j ∧
      let t := next (states j)
      ∃ p, (snapshots (Visits.slot i t)).plan = .ok p ∧
      ∃ a ∈ (w.offers t).toList, Snapshot.Selection.mk w.id .realization a ∈ p.selected ∧
      let c : Candidate := ⟨key, operation t a, worker t a, work⟩;
        (view.focus (states (j+1))).caller = .pending c.call ∧
        Recovered ts states labels view (j+1) c := by
  classical
  have hit : ∃ j, Reached ts states labels (j+1) ∧ Wins w next pending states j := by
    refine fair.visit run fun infinite waiting => ?_
    obtain ⟨b, later, budget⟩ := window infinite waiting
    obtain ⟨t, lo, hi, _⟩ := Visits.bounded (pages := w.page) (k := w.rank) b fun u ge le => (budget u ge le).1
    exact ⟨b, later, (w.page b).delay w.rank,
      ⟨(budget b le_rfl (by omega)).2, fun d _ _ _ => (budget (b+d+1) (by omega) (by omega)).2⟩, t-b, by omega, by rwa [Nat.add_sub_of_le lo]⟩
  let j := Nat.find hit; obtain ⟨reached, won⟩ := Nat.find_spec hit
  have first : FirstSince 0 (Wins w next pending states) j :=
    ⟨Nat.zero_le _, won, fun u _ lt earlier => Nat.find_min hit lt ⟨fun k le => reached k (by omega), earlier⟩⟩
  obtain ⟨_, _, ⟨submitted, room⟩, visited⟩ := won
  have chosen := Visits.selected (submitted visited (List.ne_nil_of_mem room.choose_spec.1)) room; rw [kind] at chosen
  obtain ⟨p, planned, a, offered, selected⟩ := chosen
  have retry := prepare j reached first p planned a offered selected
  exact ⟨j, reached, first, p, planned, a, offered, selected, retry.pending, retry.recovered planned selected reached run⟩

open Hydra.StandingObligation in
/-- Expiry can leave a pending journal entry without a startable task.
Such a row alone cannot establish persistent eligibility. -/
public theorem expired_without_start {Occurrence Job : Type} {policy : Policy Occurrence Job}
    {journal : Hydra.Semantics.TwoStageLedger.Journal (Completion.Key × Occurrence)}
    {now : Nat} {active : Set Completion.Key} {key : Completion.Key} {x : Occurrence} {job : Job}
    {batch : Set (Completion.Key × Occurrence)}
    (lapsed : ∀ k y, ((k,y),job) ∈ policy.supports → policy.expires (k,y) ≤ now)
    (selected : (key,x) ∈ batch) (unpaid : (key,x) ∉ journal.acknowledged) :
    (key,x) ∈ (journal.record batch).recover.pending ∧
      (reconcile True (owing policy (journal.record batch) now) active job .pending).start =
        (.unavailable, .quiescent) := by
  classical
  obtain ⟨waiting, expiredNow⟩ := expired (active := active) lapsed selected unpaid
  exact ⟨waiting, by simp [reconcile, expiredNow, WorkerExecution.Phase.advance, WorkerExecution.Phase.start]⟩

end Hydra.Controller.HeldService.Admission
