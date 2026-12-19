module

public import HydraCompletionApi.Completion
public import HydraDelivery.NamedDelivery.Issue

/-! One local issuer, one protected file set per delivery. The companion
record binds the order to the exact occurrence and the producer evidence.
The public order is a recoverable export for the existing delivery command.
Reserve both paths and their staging and lock names in a trusted directory.
The filesystem must preserve atomic rename and the first committed record. -/

public section

namespace Hydra.Controller.NamedDelivery.Issuance

open Lean

/-- Pin one run and one segmented name in a protected registration history. -/
structure Selection where
  /-- Local registration database holding the original trigger and selected intent. -/
  registrations : String
  /-- Project that owns the scheduled jobset. -/
  project : String
  /-- Jobset within that project. -/
  jobset : String
  /-- Original trigger token, even after a newer run has started. -/
  trigger : String
  /-- Canonical decimal identifier for the requested invocation. -/
  invocation : String
  /-- Attribute path segments. A dot inside a segment is part of its name. -/
  job : List String
  /-- Name of the output selected from the positive report. -/
  output : String
  deriving FromJson, ToJson, DecidableEq

/-- Independent local policy and the original worker reference. -/
structure Request where
  /-- Receiving authority chosen by the operator. -/
  receiver : String
  /-- Expected registry directory on the receiving host. -/
  directory : String
  /-- Worker retention reference pinned independently of the supplied receipt. -/
  source : String
  /-- Identity of the reservation history that recorded the winning assignment. -/
  history : String
  /-- Worker launch scope on that history. -/
  scope : String
  /-- Job occurrence and output to resolve in the registration history. -/
  selection : Selection
  deriving FromJson, ToJson, DecidableEq

/-- Protected local evidence. An exported order alone omits the job occurrence. -/
structure Record where
  /-- Original selection, receiving destination and worker reference. -/
  request : Request
  /-- Registered alternatives and the positive report for that selection. -/
  citation : Issue.Citation
  /-- Additional selection evidence compared on each replay. -/
  evidence : Json
  /-- Order assembled from the winner and the original receipt. -/
  order : Order
  deriving FromJson, ToJson

/-- First issue event, saved before exporting the order. Older records
without a worker observation remain replayable but cannot be indexed. -/
structure Stored extends Record where
  /-- Worker read used by this issuance. Never replace it with a later read. -/
  winner? : Option Issue.Winner := none
  /-- Complete registered launch read with the selected output. -/
  registration? : Option Json := none
  deriving FromJson, ToJson

/-- Only the original order can be exported on replay. Use the same JSON
comparisons as the local command for the evidence and worker receipt. -/
def replay (saved current : Record) : Except String Order :=
  if saved.request = current.request ∧ saved.citation == current.citation ∧
      saved.evidence == current.evidence ∧ saved.order == current.order then
    .ok saved.order
  else .error "named delivery evidence changed"

/-- A replay fixes the entire request, including the trigger, invocation
and segmented name. Even an identical order cannot replace this check. -/
theorem replay_iff {saved current : Record} {order : Order} :
    replay saved current = .ok order ↔
      saved.request = current.request ∧ saved.citation == current.citation ∧
      saved.evidence == current.evidence ∧ saved.order == current.order ∧
      order = saved.order := by
  unfold replay
  split <;> simp_all [eq_comm (a := order)]


end Hydra.Controller.NamedDelivery.Issuance
