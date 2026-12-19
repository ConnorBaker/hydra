module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
public import HydraQueue.NamedEvaluationMaterialization.Successor.VisitM
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm

/-! A single roster turn chooses one path. A discovered transfer with
an accepted ticket can finish delivery without either evaluator. A fresh
dispatch can only compare the reserved prefix. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator RemoteEvaluationWork

/-- Outcomes of one opt-in roster callback. -/
public inductive Poll where
  /-- No successor transfer at the discovery read. Run ordinary reconciliation. -/
  | ordinary
  /-- A historical grant with no live visit or ticket to repair. -/
  | inactive
  /-- A visit of the pending winner. Even a matched prefix leaves the parent pending. -/
  | visited (result : Visit)
  /-- Confirmed registration and enrollment of an already accepted ticket. -/
  | repaired

/-- Test ticket presence for the original parent, rejecting an orphan
delivery. A positive answer still requires full decoding at repair. -/
public def ticket (l : ManagedWarm.Transfer grouped) (enabled : Bool) (r : Receipt) : IO Bool := do
  if !enabled then return false
  let key := r.original.call.key
  let parent := s!"request_id = {key.request} AND generation = {key.generation}"
  let answer ← l.tx s!"SELECT CASE
    WHEN EXISTS (SELECT FROM hydra_resource_reserved.successor_selection WHERE {parent}) THEN 'accepted'
    WHEN EXISTS (SELECT FROM hydra_resource_reserved.successor_delivery WHERE {parent}) THEN 'orphan'
    ELSE 'absent' END" true
  match answer with
  | "accepted" => return true
  | "absent" => return false
  | _ => throw (IO.userError "invalid successor ticket observation")

/-- Check a live discovery before asking for selection. The provider
rechecks assignment one and the frozen prefix before accepting a row. -/
public def selectGroup (l : ManagedWarm.GroupLink) (render : Render) {id : JournalAuthority.Id}
    (route : Protected ε id) (d : Discovery) : IO Bool := do
  unless d.active do throw (IO.userError "inactive grouped successor")
  Selection.acceptGroup l render d.intent route ⟨d.receipt.successor, 1⟩

/-- Route one registered token using the authority and repair policy pinned
in this roster. Never create an evaluator grant or accept a new selection. -/
public def poll (c : Roster.Config) (render : Render) (original : JournalAuthority.Id)
    {id : JournalAuthority.Id} (route : Protected ε id) (token : ByteArray) : IO Poll := do
  let some (target, repair) := c.successor | throw (IO.userError "missing successor policy")
  unless target = id ∧ route.claimant = c.placement.claimant do
    throw (IO.userError "crossed successor route")
  match ← NamedEvaluationMaterialization.Successor.pollM {
      discover := discover c.link c.scope c.placement original id token
      ticket := fun d => ticket c.link repair d.receipt
      repair := fun d => discard <| Selection.repair c.link render d.intent id route.claimant
      active := Discovery.active
      visit := fun d => visitScheduled c.link c.scope c.placement original route d.request
    } with
  | .ordinary => return .ordinary
  | .inactive => return .inactive
  | .visited v => return .visited v
  | .repaired => return .repaired

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
