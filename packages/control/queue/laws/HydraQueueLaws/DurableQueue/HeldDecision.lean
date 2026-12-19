module

public import HydraPlacementLaws.Admission.Dispatch
public import HydraRegistryLaws.JobsetRunRegistry.HeldRevisits
import all HydraRegistryLaws.JobsetRunRegistry.HeldRevisits
import all HydraRegistryLaws.JobsetRunRegistry.Recovery

/-! Held pages and service of a remembered dispatch. The time index
counts winning scan calls. The supplied cuts and projected rows must
come from the same scan history. Worker service and report retention
are separate from the page algorithm. -/

namespace Hydra.CausalAdmission.Held

open Cslib Scheduler SchedulerProgress Completion Filter
open GrantAuthorization (Live)
open Controller.JobsetRunRegistry.Recovery (Sweep held_revisit)

variable {K : Type} [LinearOrder K] {R : Type} {c : Candidate}
  {run : ωSequence (Scope R)} {available : ωSequence Bool}
  {report : ωSequence (Candidate → Option Outcome)} {accept : Work → Outcome → Bool}
  {pages : ωSequence (List (K × Candidate))} {key : K}

/-- Number of calls that can precede the target. An empty suffix
restarts on the same call. The target call itself needs service too. -/
@[expose] public def budget (key : K) (old fresh : Sweep K) : Nat :=
  (old.possible.filter (old.cursor 0 < ·)).card + (fresh.possible.filter (· < key)).card

/-- Winning page calls starting partway through a round. Keys come from
the actual old and new cuts. In the new round the watched tuple identifies
the exact dispatch. Faithfully decoding rows and retaining winning cursors
are adapter obligations. -/
public structure Window (pages : ωSequence (List (K × Candidate))) (key : K) (c : Candidate)
    (start : Nat) (old fresh : Sweep K) : Prop where
  low : fresh.cursor 0 < key
  visible : ∀ i, fresh.cursor i < key → key ∈ fresh.visible i
  prior : ∀ n, (∀ i < n, old.rows i ≠ []) → old.rows n ≠ [] →
    (pages (start + n)).map Prod.fst = old.rows n
  restart : ∀ n, old.rows n = [] → (∀ i < n, old.rows i ≠ []) →
    ∀ m, (∀ i < m, fresh.rows i ≠ []) → fresh.rows m ≠ [] → n + m ≤ budget key old fresh →
      (pages (start + (n + m))).map Prod.fst = fresh.rows m ∧
      ∀ other, (key, other) ∈ pages (start + (n + m)) → other = c

/-- Service of the watched worker when its exact row appears. -/
@[expose] public def contact (pages : ωSequence (List (K × Candidate))) (key : K)
    (c : Candidate) (available : ωSequence Bool) : ωSequence Bool :=
  ⟨fun t => decide ((key, c) ∈ pages t) && available t⟩

/-- The bound is local to this pair of rounds. Later rounds can grow. -/
public theorem Window.hit {start : Nat} {old fresh : Sweep K}
    (w : Window pages key c start old fresh)
    (ready : ∀ d ≤ budget key old fresh, available (start + d) = true) :
    ∃ d ≤ budget key old fresh, contact pages key c available (start + d) = true := by
  obtain ⟨n, m, empty, prior, prefixPages, found, bound⟩ :=
    held_revisit old fresh key w.low w.visible
  obtain ⟨rows, unique⟩ := w.restart n empty prior m prefixPages (List.ne_nil_of_mem found) bound
  rw [← rows] at found
  obtain ⟨⟨_, other⟩, mem, rfl⟩ := List.mem_map.mp found
  have eq := unique other mem
  subst other
  exact ⟨n + m, bound, by simp [contact, mem, ready _ bound]⟩

/-- A perpetually pending dispatch has arbitrarily late intervals of
service covering a complete revisit and an acceptable result retained
after its first observation. -/
@[expose] public def Service (old fresh : Nat → Sweep K)
    (pages : ωSequence (List (K × Candidate))) (key : K)
    (c : Candidate) (available : ωSequence Bool) (run : ωSequence (Scope R))
    (report : ωSequence (Candidate → Option Outcome)) (accept : Work → Outcome → Bool) : Prop :=
  (∀ t, (run t).completion.pendingDispatch c.key =
    some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩) →
    (∀ start, Window pages key c start (old start) (fresh start)) ∧
    (∃ᶠ start in atTop,
      ∀ d ≤ budget key (old start) (fresh start), available (start + d) = true) ∧
    (∃ t o, report t c = some o ∧ accept c.work o = true) ∧
    (∀ t o, report t c = some o → accept c.work o = true → report (t+1) c = some o)

variable {old fresh : Nat → Sweep K}

/-- Derive joint polling fairness from page turnover and retained evidence. -/
public theorem Service.continuing (fair : Service old fresh pages key c available run report accept) :
    Continuing accept c run (contact pages key c available) report := by
  intro pending
  obtain ⟨windows, often, ⟨t, o, result, ok⟩, keep⟩ := fair pending
  constructor
  · apply frequently_atTop.mpr
    intro n
    obtain ⟨start, after, ready⟩ := frequently_atTop.mp often n
    obtain ⟨d, _, hit⟩ := (windows start).hit ready
    exact ⟨start + d, by omega, hit⟩
  · refine eventually_atTop.mpr ⟨t, fun i later => ⟨o, ?_, ok⟩⟩
    induction i, later using Nat.le_induction with
    | base => exact result
    | succ i _ ih => exact keep i o ih ok

variable [Fintype R] {states : ωSequence (Focus R)} {contacts : ωSequence Contact}

/-- The exact grant recovered through retries reaches a policy decision
without releasing the reservation. No physical execution or settlement
follows from this service assumption. -/
public theorem decision {s : Snapshot} {p : Snapshot.Plan} {x : Snapshot.Selection}
    {events intervening : ωSequence Batch} {resume service response : Nat}
    (retry : Retry s p x c states contacts resume service response)
    (planned : s.plan = .ok p) (chosen : x ∈ p.selected)
    (track : Tracked states contacts events c (resume + service + response))
    (handoff : run 0 = (states (resume + service + response + 1)).authority)
    (steps : Polls accept c run (contact pages key c available) report intervening)
    (fair : Service old fresh pages key c available run report accept) :
    (states (resume + service + response + 1)).caller = .settled c.call (.granted 0) ∧
    ∃ first, first ≤ resume + service ∧ Admitted (states first).authority c ∧
      Live (states first).authority.reservation.context c.call 0 (run 0) ∧
      ∃ t o, (key, c) ∈ pages t ∧ available t = true ∧
        report t c = some o ∧ accept c.work o = true ∧
        Live (states first).authority.reservation.context c.call 0 (run t) ∧
        attempt accept c (run t) true (report t) = some (.committed, run (t+1)) ∧
        (run (t+1)).completion.authority c.key = .terminal 0 o ∧
        (run (t+1)).reservation = (run t).reservation := by
  obtain ⟨known, first, early, admitted, held, t, o, hit, evidence, ok, live, commit, final⟩ :=
    retry.decision planned chosen track handoff steps fair.continuing
  rw [hit] at commit
  simp [contact] at hit
  exact ⟨known, first, early, admitted, held, t, o, hit.1, hit.2, evidence, ok, live, commit, final⟩

private def pair : Sweep Nat where
  possible := {1, 2}
  visible := fun _ => [1, 2]
  cursor := fun n => min n 2
  limit := fun _ => 1
  bounded := by simp
  ordered := by simp
  positive := by simp
  step := by
    rintro (_ | _ | n) h
    · rfl
    · rfl
    · simp at h
      exact (h rfl).elim

private def remaining : Sweep Nat :=
  { pair with
    cursor := fun n => pair.cursor (n+1)
    step := fun n => pair.step (n+1) }

private def exhausted : Sweep Nat where
  possible := {1, 2}
  visible := fun _ => [1, 2]
  cursor := fun _ => 2
  limit := fun _ => 1
  bounded := by simp
  ordered := by simp
  positive := by simp
  step := fun _ h => (h rfl).elim

/-- With one key per call, even serving every call strictly before the
bound in arbitrarily late rounds can miss the exact dispatch forever.
The report remains acceptable and the same allocation stays live. -/
public theorem missed_page {scope : Scope R} {ctx : Context R}
    (live : Live ctx c.call 0 scope) (o : Outcome) (ok : accept c.work o = true)
    (other : Candidate) :
    ∃ (pages : ωSequence (List (Nat × Candidate))) (available : ωSequence Bool)
        (run : ωSequence (Scope R)) (report : ωSequence (Candidate → Option Outcome))
        (old : Nat → Sweep Nat) (fresh : Sweep Nat),
      Polls accept c run (contact pages 2 c available) report ⟨fun _ => []⟩ ∧
      (∀ start, Window pages 2 c start (old start) fresh) ∧
      (∀ i, pages (2*i) = [(1, other)] ∧ pages (2*i+1) = [(2, c)]) ∧
      (∃ᶠ start in atTop, budget 2 (old start) fresh = 1 ∧
        ∀ d < budget 2 (old start) fresh, available (start + d) = true) ∧
      ∀ t, Live ctx c.call 0 (run t) ∧ report t c = some o ∧ accept c.work o = true ∧
        attempt accept c (run t) (contact pages 2 c available t) (report t) = none := by
  let run : ωSequence (Scope R) := ⟨fun _ => scope⟩
  let pages : ωSequence (List (Nat × Candidate)) :=
    ⟨fun t => if t % 2 = 0 then [(1, other)] else [(2, c)]⟩
  let available : ωSequence Bool := ⟨fun t => decide (t % 2 = 0)⟩
  let report : ωSequence (Candidate → Option Outcome) :=
    ⟨fun _ target => if target = c then some o else none⟩
  have skip : ∀ t, attempt accept c (run t) (contact pages 2 c available t) (report t) = none := by
    intro t
    by_cases h : t % 2 = 0 <;> simp [attempt, contact, pages, available, h]
  have size : budget 2 exhausted pair = 1 := by decide
  let old := fun t : Nat => if t % 2 = 0 then exhausted else remaining
  refine ⟨pages, available, run, report, old, pair, ?_, ?_, ?_, ?_,
    fun t => ⟨live, by simp [report], ok, skip t⟩⟩
  · intro t _
    rw [skip]
    exact ⟨by simp, rfl⟩
  · intro start
    constructor
    · exact Nat.zero_lt_succ _
    · intro _ _
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · intro n prior nonempty
      by_cases h : start % 2 = 0
      · simp only [old, h] at nonempty
        exact (nonempty rfl).elim
      · simp only [old, h] at prior nonempty ⊢
        have zero : n = 0 := by
          by_contra hn
          exact prior 1 (by
            have : n ≠ 1 := by rintro rfl; exact nonempty rfl
            omega) rfl
        simp [pages, zero, h]
        rfl
    · intro n empty prior m earlier nonempty _
      have reset : (start + n) % 2 = 0 := by
        by_cases h : start % 2 = 0
        · simp only [old, h] at prior
          have zero : n = 0 := by
            by_contra hn
            exact prior 0 (by omega) rfl
          omega
        · simp only [old, h] at prior empty
          have : n ≠ 0 := by rintro rfl; contradiction
          have : n ≤ 1 := by
            by_contra hn
            exact prior 1 (by omega) rfl
          omega
      have cases : m = 0 ∨ m = 1 := by
        by_contra h
        have : m ≠ 2 := by rintro rfl; exact nonempty rfl
        exact earlier 2 (by omega) rfl
      rcases cases with rfl | rfl
      · simp [pages, reset]
        rfl
      · simp [pages, ← Nat.add_assoc, reset, Nat.add_mod]
        rfl
  · intro i
    simp [pages]
  · apply frequently_atTop.mpr
    intro i
    refine ⟨2*i, by omega, ?_⟩
    simp [old, size, available]

end Hydra.CausalAdmission.Held
