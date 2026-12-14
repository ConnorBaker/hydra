module

public import HydraExecutionLaws.CausalAdmission
public import HydraPlacement.Snapshot
import all HydraExecutionLaws.CausalAdmission
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraStoreApi.Evaluation
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.Capacity
import all HydraCompletionApi.ReservedGrant

/-! A candidate and its placement alternative must account for the same
resources at admission. The authority may conservatively reserve more. -/

namespace Hydra.CausalAdmission

open Hydra.Completion Hydra.Scheduler

/-- The placement fits when the counted charges bound the previous load
and the demand of this particular worker choice. -/
public theorem Ready.covers {R : Type} {s : Scope R} {c : Candidate}
    (ready : Ready s c) (r : R) {held demand : Nat}
    (baseline : held ≤ Capacity.load s.reservation.context.charge s.reservation.held r)
    (priced : demand ≤ s.reservation.context.charge (c.key, 0) r) :
    held + demand ≤ s.reservation.context.limit r := by
  obtain ⟨_, _, fresh, _, _, _, _, fits⟩ := ready
  have bound := fits r
  rw [Capacity.load, Finset.sum_insert fresh, Nat.add_comm] at bound
  exact (Nat.add_le_add baseline priced).trans bound

/-- Both candidates pass the same initial check separately if the authority
charges only the first worker. The snapshot has a full second worker and
charges each alternative to its own worker, so only the first fits. -/
public theorem worker_charge :
    let job : Job := ⟨"drv", [("dev", none)]⟩
    let seed : Reports := .initial ⟨1, 2, 3⟩
    let reports := (seed.offer ["a"] (.ok job)).2
    let a : Candidate := ⟨⟨1, 0⟩, 7, 1, ⟨4, (1, 2, 3), ["a"], job, "dev"⟩⟩
    let b : Candidate := { a with operation := 8, worker := 2 }
    let offer (c : Candidate) : Snapshot.Alternative :=
      ⟨toString c.operation, toString c.worker, if c.worker = 1 then #[1, 0] else #[0, 1]⟩
    let snapshot : Snapshot := ⟨"s", #[⟨"1", 1, 0⟩, ⟨"2", 1, 1⟩],
      #[⟨"a", .realization, #[offer a, offer b]⟩]⟩
    let plan (c : Candidate) : Snapshot.Plan := ⟨"s", #[⟨"a", .realization, offer c⟩]⟩
    let other : Attempt := (⟨0, 0⟩, 0)
    let context : Context (Fin 2) := ⟨fun _ => reports, fun _ _ _ => true,
      fun _ _ => true, fun _ _ => true, fun i => snapshot.resources[i.val].limit,
      fun k i => if k = other then snapshot.resources[i.val].held else (offer a).charges[i.val]?.getD 0⟩
    let s : Scope (Fin 2) := ⟨⟨{other}, context⟩, GrantRecovery.State.empty.reserve a.key⟩
    Admitted s a ∧ Admitted s b ∧
      (∀ i : Fin 2, snapshot.resources[i.val].held + (offer a).charges[i.val]?.getD 0 ≤
        snapshot.resources[i.val].limit) ∧
      context.charge (b.key, 0) 1 < (offer b).charges[1]?.getD 0 ∧
      snapshot.validate (plan b) ≠ .ok () := by
  intro job seed reports a b offer snapshot plan other context s
  have ready : Ready s a := (enabled_iff ..).mp (by decide +revert)
  refine ⟨admit ready, admit ((enabled_iff ..).mp ?_), ?_, ?_, ?_⟩
  · clear ready
    decide +revert
  · intro i
    apply ready.covers i
    · simp [Capacity.load, s, context]
    · exact le_rfl
  · exact Nat.lt_succ_self 0
  · intro valid
    exact (by decide : ¬ 1 + 1 ≤ 1) (snapshot.validate_capacity _ valid ⟨1, Nat.lt_succ_self 1⟩)

end Hydra.CausalAdmission
