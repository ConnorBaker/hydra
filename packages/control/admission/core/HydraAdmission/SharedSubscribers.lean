module

public import HydraAuthority.SharedAdmission
public import HydraEvaluationApi.Prelaunch.Model

/-! Authority calls for a closed group. Authenticate every retry against
the retained execution and complete roster. A receipt needs its own verifier.
Neither a subscriber nor a delivery receipt attests to physical quiescence. -/

public section

namespace Hydra.Controller.SharedSubscribers


open Completion SharedAdmission

structure Scope where
  history : String
  call : GrantProposal.Call UInt64 UInt64 String
  members : List (Subscriber String String)
  deriving DecidableEq

inductive Change (Receipt : Type) where
  | register
  | withdraw (key : Key)
  | acknowledge (key : Key) (token : String) (receipt : Receipt)

structure Request (Credential Receipt : Type) where
  scope : Scope
  credential : Credential
  change : Change Receipt

/-- Admission checks the principal's authority to register the complete
compatible roster and to permit cancellation of unused work. The receipt
verifier checks actual delivery for the exact key. -/
structure Policy (Credential Receipt : Type) where
  authenticate : Request Credential Receipt → Option String
  admit : Scope → String → Bool
  interruptUnused : Scope → Bool
  /-- Lifetime permission for this closed scope to prevent a guarded offer
  before any producer wins. Ordinary leases cannot be prevented. -/
  preventOffered : Scope → Bool := fun _ => false
  delivered : Scope → String → Key → String → Receipt → Bool

variable {Credential Receipt : Type}

/-- Resolve the caller from the authenticated command. -/
@[expose] def authorize (policy : Policy Credential Receipt) (scope : Scope)
    (q : Request Credential Receipt) : Option String := do
  guard (q.scope = scope)
  let principal ← policy.authenticate q
  match q.change with
  | .register => guard (policy.admit scope principal && policy.interruptUnused scope)
  | .withdraw key =>
    guard (scope.members.any fun m => decide (m.key = key ∧ m.owner = principal))
  | .acknowledge key token receipt =>
    guard (scope.members.any fun m => decide (m.key = key ∧ m.occurrence = token))
    guard (policy.delivered scope principal key token receipt)
  return principal

/-- Refusal makes no provider call. A lost reply to an authorized command
leaves its outcome unknown. The caller can retry the same request. -/
def submit (policy : Policy Credential Receipt) (scope : Scope)
    (apply : String → Change Receipt → IO Unit) (q : Request Credential Receipt) : IO Bool :=
  match authorize policy scope q with
  | none => pure false
  | some principal => do
    apply principal q.change
    return true


/-- The retained physical operation, including the history that issued it. -/
structure Attempt where
  history : String
  key : Key
  dispatch : GrantRecovery.Dispatch UInt64 UInt64 String
  deriving DecidableEq

/-- An issued offer retains its launch permission inside the controller until
one of the two contenders wins. An ordinary issued lease has no such state. -/
inductive Handoff where
  | offered
  | begun
  | prevented
  deriving DecidableEq, Repr

namespace Handoff

open Evaluation.Prelaunch

/-- The controller binds one dispatch per history and generation. The only
prelaunch outcome is cancellation. A producer may later finish normally. -/
@[expose] def binding (attempt : Attempt) : Handoff → Option (Winner Attempt Unit)
  | .offered => none
  | .begun => some (.producer attempt)
  | .prevented => some (.stopped attempt ())

/-- Fresh Begin needs demand at creation. Replay observes the retained
winner. Permission to prevent an issued offer is separate from admission. -/
@[expose] def choose (attempt : Attempt) (state : Handoff) (live permit : Bool)
    (proposal : Handoff) : Bool :=
  match proposal with
  | .offered => false
  | .begun => live && decide ((begin (binding attempt state) attempt).1 = .created)
  | .prevented => !live && permit &&
      decide ((prelaunch (binding attempt state) attempt ()).1 = .created)


end Handoff

/-- Quiescence must cover delayed starts as well as currently active use.
Accepting a result alone cannot free capacity. -/
structure Executor (Evidence : Type) where
  start : Attempt → IO Unit
  inspect : Attempt → IO (Option Evidence)
  quiescent : Attempt → Evidence → Bool
  accept : Attempt → Evidence → Option (Evidenced.Decision ByteArray)

variable {Evidence : Type}

@[expose] def Executor.decision (executor : Executor Evidence) (attempt : Attempt)
    (observation : Option Evidence) : Option (Evidenced.Decision ByteArray) := do
  let evidence ← observation
  guard (executor.quiescent attempt evidence)
  executor.accept attempt evidence


/-- A closed scope authorizes the initial dispatch only. -/
@[expose] def Scope.attempt (scope : Scope) : Attempt :=
  ⟨scope.history, scope.call.key, ⟨scope.call.operation, scope.call.request.claimant, 0,
    scope.call.request.descriptor⟩⟩

/-- Narrow existing withdrawal authority to one attempt. Actual occupancy
must be checked by the provider during the edit. -/
@[expose] def authorizeHeld (policy : Policy Credential Receipt) (scope : Scope)
    (requested : Scope) (credential : Credential) (key : Key) (attempt : Attempt) : Option String :=
  if attempt = scope.attempt then authorize policy scope ⟨requested, credential, .withdraw key⟩
  else none


end Hydra.Controller.SharedSubscribers
