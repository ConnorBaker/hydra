module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! A single roster turn chooses one path. A discovered transfer with
an accepted ticket can finish delivery without either evaluator. A fresh
dispatch can only compare the reserved prefix. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator RemoteEvaluationWork

local notation "Token" => ST.Internal.Void IO.RealWorld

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

/-- A positive grouped selection uses exactly the supplied call, with
a fresh comparison and the installed group checks at the original intent. -/
public theorem selectedGroup {l render} {id : JournalAuthority.Id} {route : Protected ε id}
    {d : Discovery} {s t : Token} (ok : selectGroup l render route d s = .ok true t) :
    d.active ∧ Selection.AcceptedGroup l render d.intent route ⟨d.receipt.successor, 1⟩ s t := by
  unfold selectGroup at ok
  split at ok
  case isFalse => cases ok
  exact ⟨by assumption, Selection.acceptedGroup ok⟩

/-- Route one registered token using the authority and repair policy pinned
in this roster. Never create an evaluator grant or accept a new selection. -/
public def poll (c : Roster.Config) (render : Render) (original : JournalAuthority.Id)
    {id : JournalAuthority.Id} (route : Protected ε id) (token : ByteArray) : IO Poll := do
  let some (target, repair) := c.successor | throw (IO.userError "missing successor policy")
  unless target = id ∧ route.claimant = c.placement.claimant do
    throw (IO.userError "crossed successor route")
  let some d ← discover c.link c.scope c.placement original id token | return .ordinary
  if ← ticket c.link repair d.receipt then
    let _ ← Selection.repair c.link render d.intent id route.claimant
    return .repaired
  if !d.active then return .inactive
  return .visited (← visitScheduled c.link c.scope c.placement original route d.request)

/-- The outcome records exactly one branch after discovery. In particular,
a failed repair cannot select an ordinary or fresh dispatch fallback. -/
public def Routed (c : Roster.Config) (render : Render) (original : JournalAuthority.Id)
    {id : JournalAuthority.Id} (route : Protected ε id) (token : ByteArray)
    (result : Poll) (s t : Token) : Prop :=
  ∃ repair, c.successor = some (id, repair) ∧ route.claimant = c.placement.claimant ∧
    match result with
    | .ordinary => discover c.link c.scope c.placement original id token s = .ok none t
    | other => ∃ d a b,
        discover c.link c.scope c.placement original id token s = .ok (some d) a ∧
        match other with
        | .repaired => repair = true ∧ ticket c.link repair d.receipt a = .ok true b ∧
            ∃ item, Selection.repair c.link render d.intent id route.claimant b = .ok item t
        | .inactive => ticket c.link repair d.receipt a = .ok false b ∧ d.active = false ∧ b = t
        | .visited v => ticket c.link repair d.receipt a = .ok false b ∧ d.active = true ∧
            visitScheduled c.link c.scope c.placement original route d.request b = .ok v t
        | .ordinary => False

/-- Successful polling witnesses the exact policy, discovery and action. -/
public theorem routed {c render original} {id : JournalAuthority.Id}
    {route : Protected ε id} {token result s t}
    (ok : poll c render original route token s = .ok result t) :
    Routed c render original route token result s t := by
  unfold poll at ok
  cases enabled : c.successor
  · rw [enabled] at ok; cases ok
  rename_i pair
  rcases pair with ⟨target, repair⟩
  rw [enabled] at ok
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i same
  obtain ⟨rfl, claimant⟩ := same
  refine ⟨repair, enabled, claimant, ?_⟩
  obtain ⟨_ | d, a, found, ok⟩ := Hydra.EST.bind_ok.mp ok
  · cases ok
    exact found
  dsimp only at ok
  obtain ⟨present, b, checked, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases present
  · cases h : d.active with
    | false =>
      rw [h] at ok
      cases ok
      exact ⟨d, a, _, found, checked, h, rfl⟩
    | true =>
      rw [h] at ok
      obtain ⟨v, _, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
      cases ok
      exact ⟨d, a, b, found, checked, h, seen⟩
  · obtain ⟨item, _, sent, ok⟩ := Hydra.EST.bind_ok.mp ok
    cases ok
    have yes : repair = true := by
      cases repair
      · cases checked
      · rfl
    exact ⟨d, a, b, found, yes, checked, item, sent⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
