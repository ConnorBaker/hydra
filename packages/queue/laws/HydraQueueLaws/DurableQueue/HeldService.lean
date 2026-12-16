import Cslib.Foundations.Semantics.LTS.OmegaExecution
import Cslib.Foundations.Data.OmegaSequence.InfOcc
import HydraQueueLaws.NamedEvaluationConsumer.Service
import HydraQueueLaws.NamedRealizationConsumer.Service

/-! Service after grant. Each consumer counts its own winning revisions.
A stalled task can prevent the next cursor advance, even when a different
consumer continues to serve requests. A held row alone grants no permission
to start work or complete it. -/

namespace Hydra.Controller.HeldService

open Cslib Filter
open Hydra.Completion ResourceReservedSQLite

variable {S L : Type} {ts : LTS S L} {states : ωSequence S} {labels : ωSequence L}

/-- All transitions before this point are present. -/
def Reached (ts : LTS S L) (states : ωSequence S) (labels : ωSequence L) (n : Nat) : Prop :=
  ∀ i < n, ts.Tr (states i) (labels i) (states (i+1))

/-- An execution either reaches a terminal state after a finite prefix or
keeps taking steps. Values beyond a finite prefix are never inspected. -/
def Maximal (ts : LTS S L) (states : ωSequence S) (labels : ωSequence L) : Prop :=
  ts.OmegaExecution states labels ∨
    ∃ n, Reached ts states labels n ∧ ts.IsTerminal (states n)

/-- Eligibility starts at a particular winning revision of this roster.
Within the budget only a miss needs to carry it forward. -/
def Keeps (eligible hit : Nat → Prop) (start budget : Nat) : Prop :=
  eligible start ∧ ∀ d < budget, eligible (start+d) → ¬ hit (start+d) → eligible (start+d+1)

private theorem Keeps.first {eligible hit : Nat → Prop} {start budget : Nat}
    (keep : Keeps eligible hit start budget)
    (seen : ∃ d ≤ budget, hit (start+d)) :
    ∃ i ≥ start, eligible i ∧ hit i := by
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
  exact ⟨_, Nat.le_add_right _ _, held _ le_rfl, Nat.find_spec existsHit⟩

/-- The next local revision counts winning held pages. Interleaved calls
and failed attempts may leave it unchanged. Service consumes one revision. -/
structure Watch (S : Type) where
  /-- Index of the next winning page for this consumer. -/
  next : S → Nat
  /-- The request still needs a productive visit. -/
  pending : S → Prop
  /-- The service opportunity is available at this local revision. -/
  eligible : Nat → Prop

/-- A winning page that actually reaches the watched row while eligible. -/
def Watch.Visit (w : Watch S) (hit : Nat → Prop) (s t : S) : Prop :=
  w.pending s ∧ w.next t = w.next s + 1 ∧ w.eligible (w.next s) ∧ hit (w.next s)

/-- A pending row rules out deadlock and cannot disappear before its
eligible visit. On an infinite pending run this consumer must continue
winning revisions. The other consumer's revisions do not count. -/
structure Watch.Fair (w : Watch S) (hit : Nat → Prop)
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
theorem Watch.Fair.visit (fair : w.Fair hit ts states labels)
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
    obtain ⟨page, le, ready, found⟩ := keep.first seen
    obtain ⟨i, atPage, advance⟩ := crossing (clock := fun j => w.next (states j))
      (fun i => fair.advances i (full _) (pending i)) (fair.recurring infinite pending) page (later.trans le)
    exact missed ⟨i, full _, pending i, advance, atPage.symm ▸ ready, atPage.symm ▸ found⟩
  · exact fair.enabled n reached (waiting n reached) terminal

variable {K : Type} [LinearOrder K]

section Evaluation
open NamedEvaluationConsumer Hydra.Evaluator

variable {e : Type} {id : JournalAuthority.Id} {p : Sweep K} {x : Target e id}

/-- A successful pinned evaluation read containing the full winning grant. -/
def evaluationHit (p : Sweep K) (x : Target e id) (j : Nat) : Prop :=
  p.Read j ∧ x.grant ∈ p.rows j

/-- The eligible visit is attributed to an executing actor at the watched
revision. Open settlement, current dispatch, and a responding client are
separate from holding a reservation. A typed failure still witnesses the
Start attempt and its actual held-task return. -/
theorem evaluation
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
def realizationHit (scan : Scan K) (row : RecordedGrant) (j : Nat) : Prop :=
  scan.Read j ∧ row ∈ scan.rows j

/-- Attribute a productive visit to the selected ordinary worker and
its guard in the very history that supports the returned grant rows.
The original receipt and decision survive every later extension. -/
theorem realization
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
def Misses (ts : LTS Nat Unit) (w : Watch Nat) (hit : Nat → Prop) : Prop :=
  w.Fair hit ts ⟨fun i => i⟩ ⟨fun _ => ()⟩ ∧
  (∀ n, ∃ d ≤ 1, hit (n+d)) ∧
  (∃ᶠ i in atTop, w.next (i+1) = w.next i + 1 ∧ w.eligible (w.next i)) ∧
  (∃ᶠ i in atTop, w.next (i+1) = w.next i + 1 ∧ hit (w.next i)) ∧
  (∀ i, ¬ w.Visit hit i (i+1)) ∧
  (∀ start, ¬ Keeps w.eligible hit start 1)

/-- Alternate evaluation and realization advances exactly. Both roles
see the target on odd local revisions and service on even ones. The
counterexample concerns visit timing independently of any SQL contents. -/
theorem out_of_phase :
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
