module

public import HydraQueue.DurableQueue.RegistrationBinding
public import HydraFoundationProof.WP
import all HydraQueue.DurableQueue.RegistrationBinding

namespace Hydra.Controller.DurableQueue

namespace RegistrationBinding

open Hydra.WP Std.WP

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : World) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem throw_apply {ε α : Type} (e : ε) (s : World) :
    (throw e : EIO ε α) s = .error e s := by
  apply Triple.error_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : World} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem throw_bind_ne_ok {ε α β : Type} {e : ε} {f : α → EIO ε β} {b : β} {s t : World} :
    (throw e >>= f) s = .ok b t → False := by
  intro h
  apply Triple.of_ok h
  vcgen

end

/-- The two observations are ordered. They need no shared snapshot under
the deployment's immutability and non-forking premises. -/
public theorem verified {binding : RegistrationBinding} {s t : ST.Internal.Void IO.RealWorld}
    (ok : binding.verify s = .ok () t) :
    ∃ source u, binding.observe s = .ok source u ∧ binding.permitted source ∧
      binding.authorize u = .ok binding.expected t := by
  unfold verify at ok
  obtain ⟨source, u, read, rest⟩ := bind_ok.mp ok
  split at rest
  · obtain ⟨ledger, v, grant, done⟩ := bind_ok.mp rest
    split at done
    · rw [pure_apply] at done
      cases done
      exact ⟨source, u, read, by assumption, by subst ledger; exact grant⟩
    · rw [throw_apply] at done
      cases done
  · exact False.elim (throw_bind_ne_ok rest)

end RegistrationBinding

end Hydra.Controller.DurableQueue
