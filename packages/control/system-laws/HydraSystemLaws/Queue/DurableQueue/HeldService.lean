module

public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import HydraQueueSQLiteLaws.NamedEvaluationConsumer.Service
public import HydraSystemLaws.Queue.NamedRealizationConsumer.Service
public import HydraQueue.DurableQueue.HeldRound
public import HydraQueueLaws.Registry.RealizationInventory
public import HydraQueueLaws.DurableQueue.HeldDecision
public import HydraCompletionApi.GrantRecovery
public import HydraRegistryLaws.JobsetRunRegistry.HeldRevisits
import HydraFoundationProof.WP
public import HydraQueueLaws.DurableQueue.HeldRound
import all HydraQueue.DurableQueue.HeldRound

/-! Service after grant. Each consumer counts its own winning revisions.
A stalled task can prevent the next cursor advance, even when a different
consumer continues to serve requests. A held row alone grants no permission
to start work or complete it. -/

namespace Hydra.Controller.DurableQueue.HeldRound

open scoped Hydra.Controller.RealizationInventory
open Hydra.WP Std.WP
variable {role : Role} {pin : Hydra.Completion.LedgerLineage}

local notation "World" => ST.Internal.Void IO.RealWorld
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
  unfold consider at done
  have eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : World}
      (h : (x >>= f) s = .ok b t) : ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
    apply Triple.of_ok h
    set_option experimental.vcgen true in vcgen
    subst_vars
    apply Exists.intro; apply Exists.intro; constructor <;> assumption
  have eio_pure_ok {ε α : Type} {a b : α} {s t : World}
      (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
    apply Triple.of_ok h
    set_option experimental.vcgen true in vcgen <;> assumption
  obtain ⟨tasks, c, launched, _⟩ := eio_bind_ok done
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp (Array.mem_toList_iff.mpr member)
  have complete := launched
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp, split, List.mapM_append,
    List.mapM_cons] at launched
  obtain ⟨_, _, traversed, array⟩ := eio_bind_ok launched
  obtain ⟨left, a, prefixTasks, tail⟩ := eio_bind_ok traversed
  obtain ⟨_, _, rest, joined⟩ := eio_bind_ok tail
  obtain ⟨task, b, issued, suffixTasks⟩ := eio_bind_ok rest
  obtain ⟨right, c', suffixTasks', found⟩ := eio_bind_ok suffixTasks
  obtain ⟨rfl, rfl⟩ := eio_pure_ok found
  obtain ⟨rfl, rfl⟩ := eio_pure_ok joined
  obtain ⟨rfl, rfl⟩ := eio_pure_ok array
  have asTaskEq : IO.asTask (prio := .dedicated) (visit row) a = ⟨task, b⟩ := by
    apply Triple.of_ok issued
    set_option experimental.vcgen true in vcgen
    subst_vars
    assumption
  exact ⟨before, after, left, task, right, a, b, _, split, prefixTasks, asTaskEq, suffixTasks', complete⟩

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

private theorem Keeps.first {eligible hit : Nat → Prop} {start budget : Nat}
    (keep : Keeps eligible hit start budget)
    (seen : ∃ d ≤ budget, hit (start+d)) :
    ∃ i ≥ start, i ≤ start + budget ∧ eligible i ∧ hit i := by
  classical
  obtain ⟨d, bound, found⟩ := seen
  have existsHit : ∃ k, hit (start+k) := ⟨d, found⟩
  have first := (Nat.find_min' existsHit found).trans bound
  have held : ∀ k ≤ Nat.find existsHit, eligible (start+k) := by
    intro k le
    induction k with
    | zero => exact keep.1
    | succ k ih =>
      exact keep.2 k (by omega) (ih (by omega)) (Nat.find_min existsHit le)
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
private theorem crossing {clock : Nat → Nat}
    (steps : ∀ i, clock (i+1) = clock i ∨ clock (i+1) = clock i + 1)
    (often : ∃ᶠ i in atTop, clock (i+1) = clock i + 1)
    (page : Nat) (ahead : clock 0 ≤ page) :
    ∃ i, clock i = page ∧ clock (i+1) = clock i + 1 := by
  have mono : Monotone clock := monotone_nat_of_le_succ fun i => by
    have := steps i
    omega
  obtain ⟨f, increasing, moves⟩ := ωSequence.frequently_iff_strictMono.mp often
  have bound (k : Nat) : k < clock (f k + 1) := by
    induction k with
    | zero => rw [moves]; omega
    | succ k ih =>
      rw [moves]
      exact Nat.succ_lt_succ (ih.trans_le (mono (increasing (Nat.lt_succ_self k))))
  have beyond : ∃ i, page < clock (i+1) := ⟨f page, bound page⟩
  have atMost : clock (Nat.find beyond) ≤ page := by
    cases eq : Nat.find beyond with
    | zero => exact ahead
    | succ j => exact Nat.le_of_not_lt (Nat.find_min beyond (m := j) (by omega))
  have := Nat.find_spec beyond
  have step := steps (Nat.find beyond)
  exact ⟨Nat.find beyond, by omega, by omega⟩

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
  have waiting : ∀ i, Reached ts states labels i → w.pending (states i) := by
    intro i reached
    induction i with
    | zero => exact fair.initial
    | succ i ih =>
      exact fair.retained i reached (ih fun j lt => reached j (by omega))
        (fun served => missed ⟨i, reached, served⟩)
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

open DurableQueue DurableQueue.HeldRound JobsetRunRegistry.Recovery
open Hydra.CausalAdmission.Held
local notation "World" => ST.Internal.Void IO.RealWorld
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
  refine ⟨cursor, token, u, v, failed, x, y, seen, page,
    consider_submitted joined member, joined, check, saved, ?_⟩
  have actual := run_joined r.source r.visit r.verify r.once seen page joined
  rw [check] at actual
  simp only [saved] at actual
  exact actual

private theorem exact_grant {row other : Grant role pin} {ledger : Ledger}
    (recorded : ledger.records (row.call.key, row.call.operation) =
      some ⟨row.call.request, .granted row.assignment⟩)
    (found : ledger.records (other.call.key, other.call.operation) =
      some ⟨other.call.request, .granted other.assignment⟩)
    (same : (other.call.key, other.call.operation) = (row.call.key, row.call.operation)) :
    other = row := by
  rw [same, recorded] at found
  rcases row with ⟨⟨_, _, _⟩, _⟩
  rcases other with ⟨⟨_, _, _⟩, _⟩
  simp at same found
  grind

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
  have extendsLedger (j : Nat) : Steps (ledger 0) (ledger j) := by
    induction j with
    | zero => exact .refl
    | succ j ih => exact ih.trans (order j)
  have recorded (j) := GrantRecovery.State.records_survive_steps (extendsLedger j) stored
  obtain ⟨i, reached, visit⟩ := fair.visit run fun infinite pending => by
    obtain ⟨start, later, old, fresh, low, visible, _, returned, keeps⟩ := window infinite pending
    obtain ⟨n, m, empty, prior, prefixPages, found, bound⟩ := held_revisit old fresh _ low visible
    have rows := returned n empty prior m prefixPages (List.ne_nil_of_mem found) bound
    rw [← rows] at found
    obtain ⟨other, mem, eq⟩ := List.mem_map.mp found
    have member := Array.mem_toList_iff.mp mem
    have same := exact_grant (recorded _) (faithful _ other member).1 (unique eq)
    exact ⟨start, later, _, keeps, n + m, bound, same ▸ member⟩
  have seen := visit.2.2.2
  exact ⟨i, reached, visit, (wins i reached visit.1 visit.2.1).submitted seen,
    (faithful _ target seen).2, legal.trans (extendsLedger _),
    GrantRecovery.State.replay _ _ _ _ _ (recorded _)⟩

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
    have valid := serial.1 i le
    cases h : (c i).won <;> simp [Valid, after, h] at valid ⊢ <;> omega
  have bound (i) (le : i ≤ last) : (c 0).observed + i < (c i).after := by
    induction i with
    | zero => exact step 0 le
    | succ i ih =>
      have prior := ih (by omega)
      have read := serial.2 i le
      have advance := step (i + 1) le
      omega
  exact bound last le_rfl

/-- A single competitor can defeat arbitrarily many readers of the
same revision. Counting the lost replies would invent progress. -/
public theorem Comparison.overlap (n : Nat) :
    let c := fun _ : Nat => (⟨0, 1, false⟩ : Comparison)
    (∀ i ≤ n+1, (c i).Valid) ∧ ¬ Serial c (n+1) ∧ (c (n+1)).after = 1 := by
  intro c
  refine ⟨fun _ _ => Nat.zero_lt_one, fun h => ?_, rfl⟩
  exact Nat.not_succ_le_zero 0 (h.2 0 (Nat.zero_lt_succ n))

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
  obtain ⟨n, m, empty, prior, prefixPages, found, bound⟩ := held_revisit old fresh _ low visible
  have rows := returned n empty prior m prefixPages (List.ne_nil_of_mem found) bound
  rw [← rows] at found
  obtain ⟨other, mem, eq⟩ := List.mem_map.mp found
  have member := Array.mem_toList_iff.mp mem
  have same := original _ (Nat.le_add_right lo (n+m))
    ((Nat.add_le_add_left bound lo).trans_lt fits) other member (unique eq)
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
  obtain ⟨cursor, token, u, v, failed, x, y, seen, _, page, _,
    joined, verified, saved | ⟨cause, interrupted⟩⟩ := compared
  · exact .inl (Round.Won.submitted
      ⟨cursor, token, u, v, failed, x, y, seen, page, joined, verified, saved⟩ member)
  · refine .inr ⟨cursor, token, u, v, failed, x, y, cause, seen, page,
      consider_submitted joined member, joined, verified, interrupted, ?_⟩
    have actual := run_joined r.source r.visit r.verify r.once seen page joined
    rw [verified] at actual
    simp only [interrupted] at actual
    exact actual

/-- A joined round with a failed comparison cannot itself supply the
acknowledged win used by the serial comparison bound. -/
public theorem Round.Interrupted.not_won {r : Round role pin} {rows : Array (Grant role pin)}
    {row : Grant role pin} (interrupted : r.Interrupted rows row) :
    ¬ r.Won rows := by
  obtain ⟨cursor, token, u, v, failed, x, y, cause, seen, page, _, joined,
    verified, err, _⟩ := interrupted
  rintro ⟨cursor', token', u', v', failed', x', y', seen', page', joined', verified', won⟩
  cases seen.symm.trans seen'
  cases page.symm.trans page'
  cases joined.symm.trans joined'
  cases verified.symm.trans verified'
  cases err.symm.trans won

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
  have extendsLedger (j) (left : lo ≤ j) (right : j ≤ hi) : Steps (ledger lo) (ledger j) := by
    induction j, left using Nat.le_induction with
    | base => exact .refl
    | succ j left ih => exact (ih (by omega)).trans (order j left right)
  obtain ⟨j, left, right, ready, seen⟩ := window.visit unique fun j a b other mem eq => by
    have receipt := GrantRecovery.State.records_survive_steps (extendsLedger j a b.le) stored
    exact exact_grant receipt ((writers j a b).2 other mem).1 eq
  obtain ⟨compared, faithful⟩ := writers j left right
  have final := GrantRecovery.State.records_survive_steps
    (extendsLedger hi (left.trans right.le) le_rfl) stored
  exact ⟨j, left, right, ready, compared.submitted seen, (faithful _ seen).2,
    GrantRecovery.State.replay _ _ _ _ _ final⟩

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
  have finish := serial.covered
  have get (i : Fin count) : ∃ j, cut i.val ≤ j ∧ j < cut (i.val+1) ∧ j < (c last).after ∧
      eligible j ∧ (round j).Submits (pages j) target ∧ (target.call.key, target.assignment) ∈ held j ∧
        (ledger j).grant target.call.key target.call.operation target.call.request =
          (.recorded (.granted target.assignment), ledger j) := by
    have left := start.trans (ordered (Nat.zero_le i.val))
    have right : cut (i.val + 1) ≤ (c last).after :=
      (ordered i.isLt).trans (room.trans finish)
    obtain ⟨j, lo, hi, ready, seen⟩ := (windows i i.isLt).visit unique fun j a b other mem eq => by
      obtain ⟨_, recorded, faithful⟩ := wins j (left.trans a) (b.trans_le right)
      exact exact_grant recorded (faithful other mem).1 eq
    obtain ⟨won, receipt, authentic⟩ := wins j (left.trans lo) (hi.trans_le right)
    exact ⟨j, lo, hi, hi.trans_le right, ready, won.submitted seen, (authentic _ seen).2,
      GrantRecovery.State.replay _ _ _ _ _ receipt⟩
  choose revision h using get
  refine ⟨revision, ?_, h⟩
  intro i k lt
  exact (h i).2.1.trans_le ((ordered lt).trans (h k).1)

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
  have old : later.records (key, 1) = some ⟨first, .granted 0⟩ := by
    exact GrantRecovery.State.records_survive_steps
      (.single (.grant granted key 2 next)) (by rfl)
  refine ⟨((Relation.ReflTransGen.single (.reserve _ key)).tail
    (.grant initial key 1 first)).tail (.grant granted key 2 next), old, ?_, ?_⟩
  · rfl
  · intro last steps
    exact GrantRecovery.State.replay_superseded steps key 1 first .succeeded old
      (newer := 1) (by rfl) (by decide)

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
    obtain ⟨d, le, read, mem, _⟩ := wins.exact auth
    exact ⟨start, later, _, keep, d, le, read, mem⟩
  obtain ⟨actor, member, s, executes, pin, configured, _, _, _, _, ready⟩ := serve i reached visit
  have stored := GrantRecovery.State.records_survive_steps
    (auth.2.2.1 (Nat.zero_le (p.snapshot (w.next (states i))))) auth.1
  have issued := ready.issued stored
  refine ⟨i, reached, visit, actor, member, s, executes, pin, configured, issued, ?_⟩
  obtain ⟨_, _, _, t, answer, _, _, sent, _, _, _, done⟩ := issued
  obtain ⟨_, _, _, u, _, _, start⟩ := sent
  exact ⟨u, t, answer, start, done⟩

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
  have auth : scan.Authentic row := ⟨history, stored, order, faithful⟩
  obtain ⟨i, reached, visit⟩ := fair.visit run fun infinite pending => by
    obtain ⟨start, later, cut, wins, keep⟩ := window infinite pending
    obtain ⟨d, le, read, mem⟩ := wins.exact_row auth
    exact ⟨start, later, _, keep, d, le, read, mem⟩
  have reachable (j : Nat) : Path GrantRecovery.State.empty (history j) := by
    induction j with
    | zero => exact initial
    | succ j ih => exact ih.trans (order j)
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
    have ready : ∃ᶠ i in atTop, (watch shift).next (i+1) = (watch shift).next i + 1 ∧
        (watch shift).eligible ((watch shift).next i) := by
      apply frequently_atTop.mpr
      intro n
      exact ⟨4*n+1-shift, by omega, by dsimp [watch]; omega, by dsimp [watch]; omega⟩
    refine ⟨⟨trivial, ?_, ?_, fun _ _ _ _ => trivial, ?_⟩, ?_, ready, ?_, ?_, ?_⟩
    · exact fun i _ _ terminal => terminal () (i+1) rfl
    · intro i _ _
      dsimp [watch]
      omega
    · exact fun _ _ => ready.mono fun _ h => h.1
    · intro n
      by_cases h : n % 2 = 1
      · exact ⟨0, by decide, h⟩
      · exact ⟨1, by decide, by dsimp [hit]; omega⟩
    · apply frequently_atTop.mpr
      intro n
      exact ⟨4*n+3-shift, by omega, by dsimp [watch]; omega, by dsimp [watch, hit]; omega⟩
    · rintro i ⟨_, _, eligible, present⟩
      dsimp [watch, hit] at eligible present
      omega
    · rintro start ⟨eligible, keep⟩
      have later := keep 0 (by decide) eligible (by dsimp [watch, hit] at *; omega)
      dsimp [watch] at later eligible
      omega
  exact ⟨.inl (fun _ => rfl), both 1 le_rfl, both 0 (by decide)⟩

end Hydra.Controller.HeldService
