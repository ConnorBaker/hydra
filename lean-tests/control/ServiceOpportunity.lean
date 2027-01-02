module

import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
import HydraSemantics.BackendSubstitution

/-! `backend-response`: call 0 is queued. The backend loads it privately and
answers calls in order (`inl`). The client can interleave numbered local events
(`inr`). A visit advances the backend counter and serves the queue head, which
is call 0 until its reply. -/

open Cslib Cslib.ωSequence Hydra.BackendSubstitution Hydra.BackendSubstitution.Refinement

private inductive Backend : Nat → Option Nat → Nat → Prop where
  | load : Backend 0 none 1
  | reply (i) : Backend (i+1) (some i) (i+2)

private def client : LTS Nat (Option (Nat ⊕ Nat)) where
  Tr k e l := match e with
    | none => False
    | some (.inl _) => k = l
    | some (.inr i) => k = i ∧ l = i+1

private def impl := connect client ⟨Backend⟩
private def visit (s : Nat × Nat) (_ : Option (Nat ⊕ Nat)) (t : Nat × Nat) := s.2 < t.2

-- The contract remembers only how many visits call 0 still needs.
private def spec : LTS Nat (Option (Nat ⊕ Nat)) where
  Tr x e y := match e with
    | none => x = 2 ∧ y = 1
    | some (.inl 0) => x = 1 ∧ y = 0
    | some (.inl (_+1)) => x = 0 ∧ y = 0
    | some (.inr _) => x = y

private def remaining : Nat → Nat
  | 0 => 2
  | 1 => 1
  | _+2 => 0

private def simulation : Match impl spec (fun s y => remaining s.2 = y) where
  advance := by
    rintro ⟨_, _⟩ _ rfl (_ | (i | _)) ⟨_, m⟩ step <;> refine ⟨remaining m, ?_, rfl⟩
    · rcases step with ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · cases h; exact ⟨rfl, rfl⟩
    · cases step.2; cases i <;> exact ⟨rfl, rfl⟩
    · exact congrArg remaining step.2

private theorem response : Response impl spec (fun s y => remaining s.2 = y)
    (0 < ·) id visit (· = .inl 0) where
  enabled := by
    rintro ⟨k, _ | n⟩ _ _ _ stop
    · exact stop none (k, 1) (.inr ⟨rfl, .load⟩)
    · exact stop (some (.inl n)) (k, n+2) ⟨rfl, .reply n⟩
  miss := by
    rintro _ _ e _ _ _ waiting step path _ missed
    rcases e with _ | ((_ | _) | _)
    · obtain ⟨rfl, rfl⟩ := path
      exact ⟨by decide, by decide, fun _ => by decide⟩
    · exact (missed ⟨_, rfl, rfl⟩).elim
    · exact (Nat.lt_irrefl 0 (path.1 ▸ waiting)).elim
    · exact ⟨path ▸ waiting, le_of_eq path.symm, fun h => (Nat.ne_of_lt h step.2).elim⟩

private def served : ωSequence (Nat × Nat) := (0, 0) ::ω (0, 1) ::ω ⟨fun i => (1, i+1)⟩
private def replies : ωSequence (Option (Nat ⊕ Nat)) :=
  none ::ω some (.inr 0) ::ω ⟨fun i => some (.inl i)⟩

-- The private load spends rank. The identically numbered local event does not.
-- Prove visits after every cut without assuming or appealing to a delivered answer.
private theorem delayedAnswer :
    impl.OmegaExecution served replies ∧
    ∃ ys, ys 0 = 2 ∧ spec.OmegaExecution ys replies ∧
      0 < ys 1 ∧ ys 1 < ys 0 ∧ ys 1 = ys 2 ∧
      ∃ i > 1, replies i = some (.inl 0) ∧ ys (i+1) = 0 := by
  have run : impl.OmegaExecution served replies := fun
    | 0 => .inr ⟨rfl, .load⟩
    | 1 => ⟨⟨rfl, rfl⟩, rfl⟩
    | i+2 => ⟨rfl, .reply i⟩
  have visits (n : Nat) : ∃ i ≥ n, visit (served i) (replies i) (served (i+1)) :=
    ⟨n+2, Nat.le_add_right n 2, Nat.lt_succ_self (n+1)⟩
  obtain ⟨⟨ys, start, path, related⟩, i, _, hit, rfl⟩ :=
    simulation.recurring (y := 2) response rfl (by decide) run (fun _ => visits)
  have ⟨pending, _, spent⟩ :=
    response.miss (related 0) (by rw [start]; decide) (run 0) (path 0) (related 1)
      (by rintro ⟨_, h, _⟩; cases h)
  have reply := path i
  rw [hit] at reply
  refine ⟨run, ys, start, path, pending, spent (Nat.lt_succ_self 0), path 1, i, ?_, hit, reply.2⟩
  match i with
  | 0 | 1 => cases hit
  | i+2 => exact Nat.succ_lt_succ (Nat.succ_pos i)

private def stalled : ωSequence (Nat × Nat) := (0, 0) ::ω ⟨fun i => (i, 1)⟩
private def ticks : ωSequence (Option (Nat ⊕ Nat)) := none ::ω ⟨fun i => some (.inr i)⟩

-- Same load and local event, then only local events. The matched obligation stays
-- pending with the reply enabled, yet no further visit occurs. This refutes
-- the exact conditional fairness premise of `Match.recurring`.
private theorem localOnly :
    impl.OmegaExecution stalled ticks ∧
    (∃ ys, ys 0 = 2 ∧ spec.OmegaExecution ys ticks ∧ ∀ i, 0 < ys i) ∧
    (∀ i, ticks i ≠ some (.inl 0)) ∧
    (∀ i, impl.Tr (stalled (i+1)) (some (.inl 0)) (i, 2) ∧
      ¬ visit (stalled (i+1)) (ticks (i+1)) (stalled (i+2))) ∧
    ¬ ((∀ i, ¬ ∃ a, ticks i = some a ∧ a = .inl 0) →
      ∀ n, ∃ i ≥ n, visit (stalled i) (ticks i) (stalled (i+1))) := by
  have run : impl.OmegaExecution stalled ticks :=
    fun | 0 => .inr ⟨rfl, .load⟩ | i+1 => ⟨⟨rfl, rfl⟩, rfl⟩
  obtain ⟨ys, start, path, related⟩ := simulation.omega (y := 2) rfl run
  have misses (i : Nat) : ticks i ≠ some (.inl 0) := by
    intro hit
    cases i <;> cases hit
  refine ⟨run, ⟨ys, start, path, ?_⟩, misses,
    fun _ => ⟨⟨rfl, .reply 0⟩, Nat.lt_irrefl 1⟩, ?_⟩
  · intro i
    rw [← related]
    cases i <;> exact Nat.succ_pos _
  · intro fair
    obtain ⟨_, i, _, hit, rfl⟩ := simulation.recurring (y := 2) response rfl (by decide) run fair
    exact misses i hit
