module

public import Hydra.Denotation.GrantProposal
public import Hydra.Scheduler.Snapshot
public import Init.System.IO
public import Std.Data.HashMap.Basic

/-! Interpret a planner reply as the exact calls offered with one snapshot. -/

namespace Hydra.Controller.Planning

open Hydra.GrantProposal (Call)
open Hydra.Scheduler (Snapshot)

/-- A planning observation and the local grant calls captured with its offers.
The caller binds each alternative to the exact call for its work and placement. -/
public structure Offers (OperationId Claimant Descriptor : Type) where
  /-- The particular observation sent to the planner. -/
  snapshot : Snapshot
  /-- Local bindings indexed by request identity and alternative identity. -/
  calls : Std.HashMap (String × String) (Call OperationId Claimant Descriptor)

/-- A planner call or offered batch that could not produce candidates. -/
public inductive Error (PlannerError : Type) where
  | plannerIO (cause : IO.Error)
  | plannerRejected (cause : PlannerError)
  | invalidPlan (message : String)
  | missingBinding (requestId alternativeId : String)

/-- Send one observed snapshot, validate the whole reply against it, and return
the corresponding original calls in reply order. Admission still applies the
authorization and authority checks for those calls at submission. -/
public def candidates {OperationId Claimant Descriptor PlannerError : Type}
    (offers : Offers OperationId Claimant Descriptor)
    (request : Snapshot → IO (Except PlannerError Snapshot.Plan)) :
    BaseIO (Except (Error PlannerError) (Array (Call OperationId Claimant Descriptor))) := do
  match ← (request offers.snapshot).toBaseIO with
  | .error cause => return .error (.plannerIO cause)
  | .ok (.error cause) => return .error (.plannerRejected cause)
  | .ok (.ok plan) =>
    return do
      (Snapshot.validate offers.snapshot plan).mapError .invalidPlan
      plan.selected.mapM fun selection =>
        let key := (selection.requestId, selection.alternative.id)
        match offers.calls[key]? with
        | none => .error (.missingBinding key.1 key.2)
        | some call => .ok call

end Hydra.Controller.Planning
