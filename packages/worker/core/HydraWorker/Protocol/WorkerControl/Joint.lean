module

public import HydraWorker.WorkerDispatch.Grant
public import HydraSessions.JointObservation

/-! One checked request for the entire selection of an existing grant.
Neither the joint result reference nor the successor retention reference
needs a particular representation. -/

namespace Hydra.Protocol.WorkerControl.Joint

open Hydra.Agent.Control (DispatchHandle Failure)
open Hydra.Agent.ExecutionAuthority (Settlement)
open Hydra.Controller.WorkerDispatch (Grant)

/-- The caller and worker must agree on this authority independently of
the address of the listener. -/
public structure Route where
  history : String
  scope : String
  boundary : String
  claimant : UInt64
  deriving DecidableEq

/-- Each mutation after launch names the same original evidence. -/
public inductive Command (Reference : Type) where
  /-- Bind or start this held grant and observe the whole result when ready. -/
  | advance
  /-- Propose this observed selection through the completion guard. -/
  | commit (expected : Reference)
  /-- Read the historical selection without requiring live artifacts. -/
  | read
  /-- Confirm successor protection for this exact committed selection. -/
  | retain (expected : Reference)
  /-- Seek quiescence and return the held capacity after handoff. -/
  | settle (expected : Reference)
  deriving DecidableEq

/-- The handle includes the complete admitted description of work. -/
public structure Request (Reference : Type) where
  route : Route
  handle : DispatchHandle
  command : Command Reference
  deriving DecidableEq

/-- A confirmed proposal may have raced another successful proposal.
Historical observation requires no new proposal or live retention. -/
public inductive Reply (Reference Retention : Type) where
  | waiting
  | ready (selection : Reference)
  | accepted (selection : Reference)
  | historical (selection : Reference)
  | retained (selection : Reference) (successor : Retention)
  | settlement (selection : Reference) (outcome : Settlement)
  | refused
  deriving DecidableEq

variable {R T : Type}

/-- Check the particular command and its result. The installation supplies
the relation of an authenticated reference to the entire subject. -/
public def accepts [DecidableEq R] (valid : Request R → R → Bool)
    (retained : Request R → R → T → Bool) (q : Request R) (reply : Reply R T) : Bool :=
  q.handle.dispatch.claimant == q.route.claimant &&
    match q.command, reply with
    | _, .refused | .advance, .waiting => true
    | .advance, .ready actual | .read, .historical actual => valid q actual
    | .retain expected, .retained actual successor =>
      decide (expected = actual) && valid q actual && retained q actual successor
    | .commit expected, .accepted actual
    | .settle expected, .settlement actual _ => decide (expected = actual) && valid q actual
    | _, _ => false

/-- A controller uses the grant obtained from the current dispatch or the
original winning proposal. No operation here reserves or allocates work. -/
public structure Port (Reference Retention : Type) where
  send : Request Reference → BaseIO (Except Failure (Reply Reference Retention))

/-- Refuse an unexpected result even after the peer has acted. -/
public def Port.call [DecidableEq R] (port : Port R T) (route : Route) (grant : Grant)
    (command : Command R) (valid : Request R → R → Bool)
    (retained : Request R → R → T → Bool) : BaseIO (Except Failure (Reply R T)) := do
  let request := ⟨route, grant.handle, command⟩
  unless grant.handle.dispatch.claimant = route.claimant do return .error .scopeRejected
  match ← port.send request with
  | .error cause => return .error cause
  | .ok reply =>
    unless accepts valid retained request reply do
      return .error (.unobserved (IO.userError "uncorrelated joint worker answer"))
    return .ok reply

/-- An accepted commitment in the projected exchange uses exactly the
expected selection and the claimant of the submitted dispatch. -/
public theorem accepted_iff [DecidableEq R] {route h} {expected actual : R}
    {valid : Request R → R → Bool} {retained : Request R → R → T → Bool} :
    JointObservation.Delivered (accepts valid retained) ⟨route, h, .commit expected⟩
        (.accepted actual) ↔
      h.dispatch.claimant = route.claimant ∧ expected = actual ∧
        valid ⟨route, h, .commit expected⟩ actual = true := by
  simp [JointObservation.delivered_iff, accepts]

end Hydra.Protocol.WorkerControl.Joint
