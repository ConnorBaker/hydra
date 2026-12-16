module

public import HydraFoundation.EST
public import Init.System.IO
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.DurableQueue

/-- Independent histories own evaluation invocations and realization keys. -/
public structure RegistrationOrigin where
  /-- History that assigns named evaluation invocations. -/
  evaluation : String
  /-- History that assigns keys to registered realization intents. -/
  realization : String
  deriving DecidableEq

/-- A registration source may require one activated ledger. -/
public structure RegistrationSourceView where
  /-- Registration histories reported by the source. -/
  origin : RegistrationOrigin
  /-- Ledger activation required by the source, when present. -/
  required : Option String
  deriving DecidableEq

/-- The protected reservation history authorizes one registration origin.
The optional activation identifies its worker route. -/
public structure RegistrationAuthorization where
  /-- Registration histories authorized by this ledger. -/
  origin : RegistrationOrigin
  /-- Worker-route activation installed on the ledger, when present. -/
  activation : Option String
  deriving DecidableEq

/-- Retain the original registration pair and ledger activation. Each
observation requires a consistent read. The provider must retain both
bindings through the submitted effects. -/
public structure RegistrationBinding where
  /-- Original authorization captured when the scheduler opened the ledger. -/
  expected : RegistrationAuthorization
  /-- Whether the source required that activation at opening time. -/
  pinned : Bool
  /-- Read the registration histories and required activation at one cut. -/
  observe : IO RegistrationSourceView
  /-- Read the current ledger authorization at one cut. -/
  authorize : IO RegistrationAuthorization

namespace RegistrationBinding

/-- A scheduler opened before enrollment can observe a newly installed pin
only when that pin names its own ledger. An original pin cannot disappear. -/
@[expose] public def permitted (binding : RegistrationBinding) (source : RegistrationSourceView) : Prop :=
  source.origin = binding.expected.origin ∧
    ((source.required = none ∧ binding.pinned = false) ∨
      (source.required.isSome ∧ source.required = binding.expected.activation))

public instance (binding : RegistrationBinding) (source : RegistrationSourceView) :
    Decidable (binding.permitted source) := by unfold permitted; infer_instance

/-- Recheck after enrollment and before submission, including retries. -/
public def verify (binding : RegistrationBinding) : IO Unit := do
  let source ← binding.observe
  unless binding.permitted source do
    throw (IO.userError "different registration authority or different named ledger")
  unless (← binding.authorize) = binding.expected do
    throw (IO.userError "the scheduler ledger binding changed")

/-- The two observations are ordered. They need no shared snapshot under
the deployment's immutability and non-forking premises. -/
public theorem verified {binding : RegistrationBinding} {s t : ST.Internal.Void IO.RealWorld}
    (ok : binding.verify s = .ok () t) :
    ∃ source u, binding.observe s = .ok source u ∧ binding.permitted source ∧
      binding.authorize u = .ok binding.expected t := by
  unfold verify at ok
  obtain ⟨source, u, read, rest⟩ := Hydra.EST.bind_ok.mp ok
  split at rest
  · obtain ⟨ledger, v, grant, done⟩ := Hydra.EST.bind_ok.mp rest
    split at done
    · cases done
      exact ⟨source, u, read, by assumption, by subst ledger; exact grant⟩
    · cases done
  · cases rest

end RegistrationBinding

end Hydra.Controller.DurableQueue
