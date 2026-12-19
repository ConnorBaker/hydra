module

public import HydraAuthorityLaws.Configuration
public import HydraEvaluationSession.Protocol.EvaluationStart
import all HydraEvaluationSession.Protocol.EvaluationStart

/-! Compare a retained Start across two immutable profile inventories.
The journal transition and request stay fixed, including the operation. -/

namespace Hydra.Protocol.EvaluationStart

open Hydra.Evaluator.Journal (Attempt)
open Hydra.Configuration (Edit)

variable {Profile Binding : Type} (attributeBinding : Binding → Option ByteArray → Binding)
  (old current : Profile → Option Binding) (before after : Attempt → Option Binding)
  (r : Request Profile Binding) {expected : Binding}

/-- Move an inventory replacement across one accepted transition, including
replay of an existing entry. The writes affect different components. The
transition remains defined exactly when the requested profile still matches. -/
public theorem change_commutes_iff (fixed : r.expectedBinding = some expected)
    (answer : Admission)
    (accepted : observesWith attributeBinding old before after r (.accepted answer)) :
    let replace : Edit ((Profile → Option Binding) × (Attempt → Option Binding)) :=
      ⟨fun _ => True, fun x => (current, x.2)⟩
    let confirm : Edit ((Profile → Option Binding) × (Attempt → Option Binding)) :=
      ⟨fun x => observesWith attributeBinding x.1 x.2 after r (.accepted answer),
        fun x => (x.1, after)⟩
    Configuration.apply [replace, confirm] (old, before) =
      Configuration.apply [confirm, replace] (old, before) ↔
        current r.profile = some expected := by
  intro replace confirm
  rw [Configuration.swap_iff replace confirm (old, before) rfl]
  change (True ∧ observesWith attributeBinding current before after r (.accepted answer) ↔
      observesWith attributeBinding old before after r (.accepted answer) ∧ True) ↔ _
  simp only [true_and, and_true, accepted, iff_true]
  cases answer <;> constructor
  all_goals
    first
    | rintro ⟨binding, configured, permits, _⟩
      exact configured.trans (congrArg some (permits expected fixed))
    | intro still
      obtain ⟨binding, _, permits, prior, recorded⟩ := accepted
      rw [← permits expected fixed] at still
      exact ⟨binding, still, permits, prior, recorded⟩

/-- A changed entry can refuse even when the old attempt is already
recorded. An unavailable reply still gives no journal evidence. -/
public theorem changed_profile_replies {replacement : Binding}
    (fixed : r.expectedBinding = some expected)
    (selected : current r.profile = some replacement) (changed : replacement ≠ expected)
    (reply : Reply) :
    observesWith attributeBinding current before after r reply ↔
      reply = .unavailable ∨
        reply = .refused .bindingMismatch ∧ after r.attempt = before r.attempt := by
  have denied : ¬r.permits replacement := fun h => changed (h expected fixed)
  rcases reply with ⟨_ | _⟩ | ⟨_ | _ | _⟩ | _ <;>
    simp [observesWith, selected, denied]

end Hydra.Protocol.EvaluationStart
