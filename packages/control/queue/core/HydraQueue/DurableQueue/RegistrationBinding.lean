module

public import Init.System.IO

public section

namespace Hydra.Controller.DurableQueue

/-- Independent histories own evaluation invocations and realization keys. -/
structure RegistrationOrigin where
  /-- History that assigns named evaluation invocations. -/
  evaluation : String
  /-- History that assigns keys to registered realization intents. -/
  realization : String
  deriving DecidableEq

/-- A registration source may require one activated ledger. -/
structure RegistrationSourceView where
  /-- Registration histories reported by the source. -/
  origin : RegistrationOrigin
  /-- Ledger activation required by the source, when present. -/
  required : Option String
  deriving DecidableEq

/-- The protected reservation history authorizes one registration origin.
The optional activation identifies its worker route. -/
structure RegistrationAuthorization where
  /-- Registration histories authorized by this ledger. -/
  origin : RegistrationOrigin
  /-- Worker-route activation installed on the ledger, when present. -/
  activation : Option String
  deriving DecidableEq

/-- Retain the original registration pair and ledger activation. Each
observation requires a consistent read. The provider must retain both
bindings through the submitted effects. -/
structure RegistrationBinding where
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
@[expose] def permitted (binding : RegistrationBinding) (source : RegistrationSourceView) : Prop :=
  source.origin = binding.expected.origin ∧
    ((source.required = none ∧ binding.pinned = false) ∨
      (source.required.isSome ∧ source.required = binding.expected.activation))

instance (binding : RegistrationBinding) (source : RegistrationSourceView) :
    Decidable (binding.permitted source) := by unfold permitted; infer_instance

/-- Recheck after enrollment and before submission, including retries. -/
def verify (binding : RegistrationBinding) : IO Unit := do
  let source ← binding.observe
  unless binding.permitted source do
    throw (IO.userError "different registration authority or different named ledger")
  unless (← binding.authorize) = binding.expected do
    throw (IO.userError "the scheduler ledger binding changed")

end RegistrationBinding

end Hydra.Controller.DurableQueue
