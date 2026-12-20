module

public import HydraQueueLaws.DurableQueue.HeldDecision
import HydraPlacementLaws.Admission.FramedPolling
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.AuthorizedCompletion
public import HydraSemantics.KeysetScan

/-! The observation at a successful held poll is local to that step.
Follow its authority through later grant, reserve and resolution batches.
An adapter must supply one authentic order across recovery. -/

namespace Hydra.CausalAdmission.Held

open Cslib Scheduler SchedulerProgress Completion Filter
open GrantAuthorization (Live)
open Hydra.Semantics.KeysetScan (Sweep)

variable {R : Type} {c : Candidate} {o : Outcome} {run : ωSequence (Scope R)}

/-- A terminal decision retains the operation and full grant request.
The reservation may subsequently change. -/
@[expose] public def Recorded (c : Candidate) (o : Outcome) (s : Scope R) : Prop :=
  s.completion.authority c.key = .terminal 0 o ∧
  s.completion.latest c.key = some c.operation ∧
  s.completion.records (c.key, c.operation) = some ⟨c.call.request, .granted 0⟩

/-- Require the next sampled completion to extend each terminal sample by
a finite batch of completion operations. Empty batches allow other activity. -/
@[expose] public def Ordered (c : Candidate) (run : ωSequence (Scope R)) : Prop :=
  ∀ t o, (run t).completion.authority c.key = .terminal 0 o →
    Relation.ReflTransGen GrantRecovery.State.Step (run t).completion (run (t+1)).completion

private theorem terminal_batch {Op Claim D : Type*} [DecidableEq Op] [DecidableEq Claim]
    [DecidableEq D] {a b : GrantRecovery.State Op Claim D} {k : Key}
    (steps : Relation.ReflTransGen GrantRecovery.State.Step a b)
    (closed : a.authority k = .terminal 0 o) :
    b.authority k = .terminal 0 o ∧ b.latest k = a.latest k := by
  induction steps with
  | refl => exact ⟨closed, rfl⟩
  | @tail before after _ step ih =>
    obtain ⟨done, same⟩ := ih
    cases step with
    | reserve key =>
      by_cases eq : k = key
      · subst key
        simp [GrantRecovery.State.reserve, Authorized.State.reserve, done, same]
      · unfold GrantRecovery.State.reserve Authorized.State.reserve
        split <;> simp [eq, done, same]
    | grant key op req =>
      unfold GrantRecovery.State.grant
      split
      · by_cases eq : k = key
        · subst key
          simp [GrantRecovery.State.remember, Authorized.State.assign, done, same]
        · simp only [GrantRecovery.State.remember, Authorized.State.assign, Prod.map, id_eq]
          split
          · split <;> rename_i h <;> simp [eq, done, same, h]
          · exact ⟨done, same⟩
      · exact ⟨done, same⟩
    | resolve key claimant assignment outcome =>
      unfold GrantRecovery.State.resolve
      split
      · exact ⟨done, same⟩
      · split
        · by_cases eq : k = key
          · subst key
            simp [Authorized.State.resolve, done, same]; split <;> exact done
          · simp only [Authorized.State.resolve, Prod.map, id_eq]
            split
            · exact ⟨done, same⟩
            · split <;> simp [eq, done, same]
            · split <;> exact ⟨done, same⟩
        · exact ⟨done, same⟩

/-- Both kinds of replay remain possible. Neither a late grant retry nor
the terminal receipt makes the assignment eligible for dispatch again. -/
public theorem Recorded.replay {s : Scope R} (known : Recorded c o s) :
    s.completion.pendingDispatch c.key = none ∧
    s.completion.grant c.key c.operation c.call.request = (.recorded (.granted 0), s.completion) ∧
    s.completion.resolve c.key c.worker 0 o = (.alreadyCommitted, s.completion) := by
  obtain ⟨done, latest, stored⟩ := known
  simp [GrantRecovery.State.pendingDispatch, GrantRecovery.State.grant, stored,
    GrantRecovery.Record.classify, GrantRecovery.State.resolve, GrantRecovery.State.currentRecord,
    Authorized.State.resolve, done, latest, Candidate.call] at *

public theorem Ordered.persistent {t : Nat} (order : Ordered c run)
    (recorded : Recorded c o (run t)) : ∀ i ≥ t, Recorded c o (run i) := by
  intro i after
  induction i, after using Nat.le_induction with
  | base => exact recorded
  | succ i _ prev =>
    have steps := order i o prev.1
    obtain ⟨done, same⟩ := terminal_batch steps prev.1
    exact ⟨done, same.trans prev.2.1, GrantRecovery.State.records_survive_steps steps prev.2.2⟩

private theorem recorded_of_attempt {ctx : Context R} {s next : Scope R}
    {accept : Work → Outcome → Bool} {report : Candidate → Option Outcome}
    (live : Live ctx c.call 0 s) (got : report c = some o)
    (commit : attempt accept c s true report = some (.committed, next)) :
    Recorded c o next := by
  have answer : decideJob accept s c o = some (.committed, next) := by
    simpa [attempt, got] using commit
  have pending := (decision_safe answer).2.1
  have done := (decision_safe answer).2.2.2.2
  have latest : s.completion.latest c.key = some c.operation := by
    unfold GrantRecovery.State.pendingDispatch at pending
    split at pending
    · rename_i a op record _ source
      split at pending
      · have eq := congrArg GrantRecovery.Dispatch.operation (Option.some.inj pending)
        unfold GrantRecovery.State.currentRecord at source
        cases h : s.completion.latest c.key <;> simp [h] at source
        obtain ⟨_, _, rfl, _⟩ := source
        exact congrArg some eq
      · contradiction
    · contradiction
  unfold decideJob at answer
  split at answer
  · have eq := congrArg Prod.snd (Option.some.inj answer)
    dsimp only at eq
    subst next
    refine ⟨done, ?_⟩
    unfold GrantRecovery.State.resolve
    split
    · exact ⟨latest, (live_binding live).1⟩
    · split <;> exact ⟨latest, (live_binding live).1⟩
  · contradiction

/-- One shared cut suffices for a fixed finite roster. Each candidate has
its own commit turn and accepted outcome. The same grant and decision
remain recorded at every sample from that cut, even if holds change. -/
public theorem stable_roster {ctx : Context R} {roster : Set Candidate}
    {accept : Work → Outcome → Bool} {report : ωSequence (Candidate → Option Outcome)}
    (finite : roster.Finite) (calls : Candidate → ωSequence Bool)
    (initial : ∀ c ∈ roster, Live ctx c.call 0 (run 0))
    (steps : ∀ c ∈ roster, FramedPolls accept c run (calls c) report)
    (fair : ∀ c ∈ roster, Continuing accept c run (calls c) report)
    (order : ∀ c ∈ roster, Ordered c run) :
    ∃ cut : Nat, ∀ c ∈ roster, ∃ t < cut, ∃ o,
      calls c t = true ∧ report t c = some o ∧ accept c.work o = true ∧
      Live ctx c.call 0 (run t) ∧
      attempt accept c (run t) true (report t) = some (.committed, run (t+1)) ∧
      (run (t+1)).reservation = (run t).reservation ∧
      ∀ n ≥ cut, Recorded c o (run n) := by
  obtain ⟨cut, past⟩ := (FramedPolls.finite_decisions finite calls initial steps fair).exists
  refine ⟨cut, fun c member => ?_⟩
  obtain ⟨t, before, o, hit, got, ok, live, commit, _, held⟩ := past c member
  rw [hit] at commit
  exact ⟨t, before, o, hit, got, ok, live, commit, held, fun n later =>
    (order c member).persistent (recorded_of_attempt live got commit) n (before.trans_le later)⟩

variable {K : Type} [LinearOrder K] [Fintype R]
  {old fresh : Nat → Sweep K} {pages : ωSequence (List (K × Candidate))} {key : K}
  {available : ωSequence Bool} {report : ωSequence (Candidate → Option Outcome)}
  {accept : Work → Outcome → Bool} {states : ωSequence (Focus R)} {contacts : ωSequence Contact}

/-- Once service reaches a decision, every later sampled completion keeps
the same operation, assignment and outcome. This concerns complete samples
of the supplied history, with no assertion about later physical holds. -/
public theorem stable_decision {s : Snapshot} {p : Snapshot.Plan} {x : Snapshot.Selection}
    {events intervening : ωSequence Batch} {resume service response : Nat}
    (retry : Retry s p x c states contacts resume service response)
    (planned : s.plan = .ok p) (chosen : x ∈ p.selected)
    (track : Tracked states contacts events c (resume + service + response))
    (handoff : run 0 = (states (resume + service + response + 1)).authority)
    (steps : Polls accept c run (contact pages key c available) report intervening)
    (fair : Service old fresh pages key c available run report accept)
    (order : Ordered c run) :
    ∃ t o, (key, c) ∈ pages t ∧ available t = true ∧
      report t c = some o ∧ accept c.work o = true ∧
      attempt accept c (run t) true (report t) = some (.committed, run (t+1)) ∧
      ∀ i > t, Recorded c o (run i) := by
  obtain ⟨_, _, _, _, _, t, outcome, row, ready, got, ok, live, commit, _⟩ :=
    decision retry planned chosen track handoff steps fair
  exact ⟨t, outcome, row, ready, got, ok, commit,
    order.persistent (recorded_of_attempt live got commit)⟩

private def single (cursor : Nat) : Sweep Nat where
  possible := {1}
  visible := fun _ => [1]
  cursor := fun n => min (cursor + n) 1
  limit := fun _ => 1
  bounded := by simp
  ordered := by simp
  positive := by simp
  step := by
    intro n _
    rw [Nat.min_eq_right (show 1 ≤ cursor + (n+1) by omega)]
    cases Nat.eq_zero_or_pos (cursor + n) with
    | inl h => rw [h]; rfl
    | inr h => rw [Nat.min_eq_right h]; rfl

/-- Constant positive service and retained evidence allow a rollback at
every other sample when the polling law alone constrains the authority.
The same grant commits repeatedly, even with a zero-delay revisit. -/
public theorem rollback {scope : Scope R} {ctx : Context R}
    (live : Live ctx c.call 0 scope) (ok : accept c.work o = true) :
    ∃ (run : ωSequence (Scope R)) (pages : ωSequence (List (Nat × Candidate)))
        (report : ωSequence (Candidate → Option Outcome)) (old fresh : Sweep Nat),
      budget 1 old fresh = 0 ∧
      (∀ t, Window pages 1 c t old fresh ∧ (1, c) ∈ pages t ∧ report t c = some o) ∧
      Polls accept c run (contact pages 1 c ⟨fun _ => true⟩) report ⟨fun _ => []⟩ ∧
      ¬ Ordered c run ∧
      ∀ t, run (2*t) = scope ∧ Recorded c o (run (2*t+1)) ∧
        attempt accept c (run (2*t)) true (report (2*t)) = some (.committed, run (2*t+1)) := by
  let next := { scope with completion := (scope.completion.resolve c.key c.worker 0 o).2 }
  let run : ωSequence (Scope R) := ⟨fun i => if i % 2 = 0 then scope else next⟩
  let pages : ωSequence (List (Nat × Candidate)) := ⟨fun _ => [(1, c)]⟩
  let report : ωSequence (Candidate → Option Outcome) :=
    ⟨fun _ target => if target = c then some o else none⟩
  have hit : ∀ i, report i c = some o := by simp [report]
  have reply : decideJob accept scope c o =
      some ((scope.completion.resolve c.key c.worker 0 o).1, next) := by
    simp [decideJob, ok, (live_binding live).2, next]
  have committed := (decision_safe reply).2.2.1
  rw [committed] at reply
  have commit (i : Nat) : attempt accept c scope true (report i) = some (.committed, next) := by
    simpa [attempt, hit] using reply
  have stored := recorded_of_attempt live (hit 0) (commit 0)
  have pending := (live_binding live).2
  refine ⟨run, pages, report, single 1, single 0, by decide, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, by simp [pages], hit t⟩
    constructor
    · exact Nat.zero_lt_succ _
    · intro _ _
      exact List.mem_singleton_self _
    · intro n _ nonempty
      have h : (single 1).cursor n = 1 := Nat.min_eq_right (by omega)
      simp only [Sweep.rows, h] at nonempty
      exact (nonempty rfl).elim
    · intro n _ _ m _ _ bound
      rw [show budget 1 (single 1) (single 0) = 0 by decide] at bound
      have zero : m = 0 := by omega
      subst m
      simp [pages]
      rfl
  · intro t current
    by_cases even : t % 2 = 0
    · have odd : (t+1)%2 ≠ 0 := by omega
      simp [contact, pages, run, even, odd, commit]
    · simp [run, even, stored.replay.1] at current
  · intro order
    have seen : Recorded c o (run 1) := stored
    have closed := (order.persistent seen 2 (by decide)).replay.1
    cases pending.symm.trans closed
  · intro t
    simp [run, stored, commit]

end Hydra.CausalAdmission.Held
