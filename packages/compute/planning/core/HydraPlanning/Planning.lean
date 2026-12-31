module

public import HydraAuthority.GrantProposal
public import HydraPlanning.PhaseAdvice
public import Init.System.IO
import Std.Data.DHashMap.Basic

/-! Interpret a planner reply as the exact calls offered with one snapshot. -/

namespace Hydra.Controller.Planning

open Hydra.Completion (Key)
open Hydra.GrantProposal (Call)
open Hydra.Scheduler (Snapshot)
open Hydra.Scheduler.PhaseAdvice (Advice Effect)

/-- The planner-facing identity of a request generation in the local authority. -/
public def requestId (key : Key) : String := s!"{key.request}/{key.generation}"

/-- A placement offer with the original grant call for this generation. -/
public structure OfferedAlternative (key : Key) (OperationId Claimant Descriptor : Type) where
  /-- The placement data visible to the planner. -/
  placement : Snapshot.Alternative
  /-- The original grant request to use if the planner selects the placement. -/
  call : Call OperationId Claimant Descriptor
  /-- The selected call applies to the request generation that offered it. -/
  sameRequest : call.key = key

/-- The eligible placements offered for one logical request generation. -/
public structure OfferedRequest (OperationId Claimant Descriptor : Type) where
  key : Key
  kind : Snapshot.Kind
  alternatives : Array (OfferedAlternative key OperationId Claimant Descriptor)

private abbrev Bindings (OperationId Claimant Descriptor : Type) :=
  Std.DHashMap (String × String)
    (fun id => { call : Call OperationId Claimant Descriptor // requestId call.key = id.1 })

/-- The planner snapshot and exact local calls derived from the same offers. -/
public structure Offers (OperationId Claimant Descriptor : Type) where
  private mk ::
  /-- The particular observation sent to the planner. -/
  snapshot : Snapshot
  private bindings : Std.DHashMap (String × String)
    (fun id => { call : Call OperationId Claimant Descriptor // requestId call.key = id.1 })

/-- Capture the snapshot and its bindings together. An alternative ID must be
unique within its request, even when placements for it are supplied twice. -/
public def Offers.capture (id : String) (resources : Array Snapshot.Resource)
    (requests : Array (OfferedRequest OperationId Claimant Descriptor)) :
    Except String (Offers OperationId Claimant Descriptor) := do
  let mut bindings : Bindings OperationId Claimant Descriptor := ∅
  for work in requests do
    for offer in work.alternatives do
      let key := (requestId work.key, offer.placement.id)
      let (seen, next) := bindings.containsThenInsert key ⟨offer.call, congrArg requestId offer.sameRequest⟩
      if seen then throw s!"duplicate offered grant for {key.1}/{key.2}"
      bindings := next
  let proposed := requests.map fun work =>
    ⟨requestId work.key, work.kind, work.alternatives.map (·.placement)⟩
  return ⟨⟨id, resources, proposed⟩, bindings⟩

/-- Look up a captured call by request and alternative ID. The returned call
has the requested generation identity. The plan validator checks the complete
alternative against the snapshot before this lookup is used for admission. -/
public def Offers.callFor (offers : Offers OperationId Claimant Descriptor)
    (request alternative : String) :
    Option { call : Call OperationId Claimant Descriptor // requestId call.key = request } :=
  offers.bindings.get? (request, alternative)

/-- A planner call or offered batch that could not produce candidates. -/
public inductive Error (PlannerError : Type) where
  | plannerIO (cause : IO.Error)
  | plannerRejected (cause : PlannerError)
  | invalidPlan (message : String)
  | missingBinding (requestId alternativeId : String)

/-- The original grant call recovered for one checked placement. -/
public structure BoundSelection (OperationId Claimant Descriptor : Type) where
  private mk ::
  /-- The choice admitted by exact snapshot validation. -/
  selection : Snapshot.Selection
  /-- The original call captured with this alternative. -/
  call : Call OperationId Claimant Descriptor
  /-- The call applies to the selected logical generation. -/
  sameRequest : requestId call.key = selection.requestId

/-- One planner invocation and the local interpretation of its reply.
On success, each selection is bound to its original call. The snapshot is the
caller's offered view, which a planner with a bounded input may restrict. -/
public structure Observation (OperationId Claimant Descriptor PlannerError : Type) where
  private mk ::
  /-- The parent snapshot and its hard capacity observation. A remote planner
  may consider only a window of its work. -/
  snapshot : Snapshot
  /-- Monotonic elapsed milliseconds for the planner call and local validation. -/
  elapsedMilliseconds : Nat
  /-- Either the checked choices with their exact calls in reply order, or the
  reason no candidate batch was recovered. -/
  result : Except (Error PlannerError) (Array (BoundSelection OperationId Claimant Descriptor))
  /-- Outcome of an optional placement comparison for these bound selections.
  The effect is absent on failure or for an empty batch. -/
  phaseAdvice : Option Effect

public abbrev Observer (OperationId Claimant Descriptor PlannerError : Type) :=
  Observation OperationId Claimant Descriptor PlannerError → BaseIO Unit

/-- Optional placement comparison for a validated first reply. The callback
can supply a second answer for this snapshot and incumbent. The comparison
determines both the final plan and its reported effect. -/
public abbrev Refinement :=
  (snapshot : Snapshot) → (incumbent : Snapshot.Plan) → IO (Advice snapshot incumbent)

/-- Compare the checked first plan using the exact calls captured with this
batch. Equal snapshots alone need not have the same local bindings. -/
public abbrev OfferedRefinement (OperationId Claimant Descriptor : Type) :=
  (offers : Offers OperationId Claimant Descriptor) → (incumbent : Snapshot.Plan) →
    IO (Advice offers.snapshot incumbent)

private def invoke {OperationId Claimant Descriptor PlannerError : Type}
    (offers : Offers OperationId Claimant Descriptor)
    (request : Snapshot → IO (Except PlannerError Snapshot.Plan))
    (refine : Option (OfferedRefinement OperationId Claimant Descriptor)) :
    IO (Except (Error PlannerError) (Snapshot.Plan × Option Effect)) := ExceptT.run do
  let incumbent ← match ← ExceptT.lift (request offers.snapshot) with
    | .error cause => throw (.plannerRejected cause)
    | .ok incumbent => pure incumbent
  if let .error reason := offers.snapshot.validate incumbent then throw (.invalidPlan reason)
  -- Advice.result_refines carries hard validation through every comparison.
  match refine with
  | none => return (incumbent, none)
  | some compare => return (← compare offers incumbent).result

private def bindSelection {OperationId Claimant Descriptor PlannerError : Type}
    (offers : Offers OperationId Claimant Descriptor) (choice : Snapshot.Selection) :
    Except (Error PlannerError) (BoundSelection OperationId Claimant Descriptor) :=
  match offers.callFor choice.requestId choice.alternative.id with
  | none => .error (.missingBinding choice.requestId choice.alternative.id)
  | some call => .ok ⟨choice, call.val, call.property⟩

/-- Send one observed snapshot, validate the whole reply against it, and return
the corresponding original calls in reply order. Admission still applies the
authorization and authority checks for those calls at submission. The optional
observer can enqueue a diagnostic about the checked reply. -/
public def candidates {OperationId Claimant Descriptor PlannerError : Type}
    (offers : Offers OperationId Claimant Descriptor)
    (request : Snapshot → IO (Except PlannerError Snapshot.Plan))
    (observe : Option (Observer OperationId Claimant Descriptor PlannerError) := none)
    (refine : Option (OfferedRefinement OperationId Claimant Descriptor) := none) :
    BaseIO (Except (Error PlannerError) (Array (Call OperationId Claimant Descriptor))) := do
  let started ← if observe.isSome then IO.monoMsNow else pure 0
  let reply := (← (invoke offers request refine).toBaseIO).mapError Error.plannerIO |>.bind id
  let interpreted := reply.bind fun (plan, _) => plan.selected.mapM (bindSelection offers)
  if let some observer := observe then
    let elapsed := (← IO.monoMsNow) - started
    let effect := match interpreted with
      | .ok bound => if bound.isEmpty then none else reply.toOption.bind Prod.snd
      | .error _ => none
    observer ⟨offers.snapshot, elapsed, interpreted, effect⟩
  return interpreted.map (·.map BoundSelection.call)

end Hydra.Controller.Planning
