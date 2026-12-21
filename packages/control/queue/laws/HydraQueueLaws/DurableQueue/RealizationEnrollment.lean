module

public import HydraQueue.DurableQueue.RealizationEnrollment
import HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
import HydraFoundation.Config
import HydraFoundation.Hex
import all HydraQueue.DurableQueue.RealizationEnrollment
import all Lean.Data.Json.Basic

/-! Producer citation attribution laws for durable queue realization enrollments. -/

public section

namespace Hydra.Controller.DurableQueue.RealizationEnrollment

open Lean (Json fromJson?)

/-- When the registration carries evaluator evidence, a successful citation
check identifies its exact producer attempt, authority and effective input bytes. -/
theorem attributed {json report} (ok : citation json = .ok report) : Attributed json := by
  intro raw first
  unfold citation checkProducer Hydra.Config.decodeObj at ok
  cases json <;> simp [Json.getObjVal?] at first
  rename_i fields
  cases hFirst : fields.get? "firstEvaluation" with
  | none => simp [hFirst] at first
  | some raw' =>
    rw [hFirst] at first
    cases first
    simp only [Json.getObj?, bind, Except.bind, Pure.pure, Except.pure,
      Hydra.Config.Validate.ofExcept, Hydra.Config.Validate.andThen,
      Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept] at ok
    rw [hFirst] at ok
    dsimp only at ok
    cases parsed : fromJson? (α := UInt64 × String × String) raw with
    | error => rw [parsed] at ok; cases ok
    | ok tuple =>
      obtain ⟨claimant, descriptor, line⟩ := tuple
      rw [parsed] at ok
      dsimp only at ok
      cases decoded : RemoteEvaluationWork.NamedCapacity.interpret descriptor with
      | error => rw [decoded] at ok; cases ok
      | ok work =>
        rw [decoded] at ok
        dsimp only at ok
        unfold Hydra.Config.fieldWith at ok
        cases hRef : fields.get? "headlessReport" with
        | none =>
          rw [hRef] at ok
          simp [Hydra.Config.Validate.fail] at ok
        | some reference =>
          rw [hRef] at ok
          dsimp only at ok
          cases accepted : cites reference work with
          | false =>
            simp [accepted, Hydra.Config.Validate.guard, Hydra.Config.Validate.mapErrors] at ok
          | true =>
            refine ⟨claimant, descriptor, line, work, reference, rfl, decoded, ?_, ?_⟩
            · simp [Json.getObjVal?, hRef]; rfl
            · simpa only [cites, Bool.and_eq_true, beq_iff_eq, and_assoc] using accepted

end Hydra.Controller.DurableQueue.RealizationEnrollment
