module

public import HydraQueue.DurableQueue.RegistrationBinding
public import HydraFoundationProof.WP
import all HydraQueue.DurableQueue.RegistrationBinding

namespace Hydra.Controller.DurableQueue

namespace RegistrationBinding

open Hydra.WP Std.WP

/-- The two observations are ordered. They need no shared snapshot under
the deployment's immutability and non-forking premises. -/
public theorem verified {binding : RegistrationBinding} {s t : World}
    (ok : binding.verify s = .ok () t) :
    ∃ source u, binding.observe s = .ok source u ∧ binding.permitted source ∧
      binding.authorize u = .ok binding.expected t := by
  unfold verify at ok
  obtain ⟨source, u, read, rest⟩ := EIO.bind_ok ok
  split at rest
  · obtain ⟨ledger, v, grant, done⟩ := EIO.bind_ok rest
    split at done
    · rw [EIO.pure_eq] at done
      cases done
      exact ⟨source, u, read, by assumption, by subst ledger; exact grant⟩
    · rw [EIO.throw_eq] at done
      cases done
  · exact False.elim ((by rw [EIO.bind_throw_eq] at rest; cases rest))

end RegistrationBinding

end Hydra.Controller.DurableQueue
