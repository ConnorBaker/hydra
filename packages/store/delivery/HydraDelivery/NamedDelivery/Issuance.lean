module

public import HydraCompletionApi.Completion
public import HydraDelivery.NamedDelivery.Issue
import HydraDelivery.NamedDelivery.Files

/-! One local issuer, one protected file set per delivery. The companion
record binds the order to the exact occurrence and the producer evidence.
The public order is a recoverable export for the existing delivery command.
Reserve both paths and their staging and lock names in a trusted directory.
The filesystem must preserve atomic rename and the first committed record. -/

namespace Hydra.Controller.NamedDelivery.Issuance

open Lean

/-- Pin one run and one segmented name in a protected registration history. -/
public structure Selection where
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
public structure Request where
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
public structure Record where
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
public structure Stored extends Record where
  /-- Worker read used by this issuance. Never replace it with a later read. -/
  winner? : Option Issue.Winner := none
  /-- Complete registered launch read with the selected output. -/
  registration? : Option Json := none
  deriving FromJson, ToJson

/-- Only the original order can be exported on replay. Use the same JSON
comparisons as the local command for the evidence and worker receipt. -/
public def replay (saved current : Record) : Except String Order :=
  if saved.request = current.request ∧ saved.citation == current.citation ∧
      saved.evidence == current.evidence ∧ saved.order == current.order then
    .ok saved.order
  else .error "named delivery evidence changed"

/-- A replay fixes the entire request, including the trigger, invocation
and segmented name. Even an identical order cannot replace this check. -/
public theorem replay_iff {saved current : Record} {order : Order} :
    replay saved current = .ok order ↔
      saved.request = current.request ∧ saved.citation == current.citation ∧
      saved.evidence == current.evidence ∧ saved.order == current.order ∧
      order = saved.order := by
  unfold replay
  split <;> simp_all [eq_comm (a := order)]

private def invocationOf (request : Request) : IO UInt64 := do
  let sel := request.selection
  unless (System.FilePath.mk sel.registrations).isAbsolute && !sel.registrations.contains '\x00' do
    throw (IO.userError "expected an absolute registration database path")
  let some invocation := sel.invocation.toNat?
    | throw (IO.userError "expected a decimal invocation")
  unless toString invocation == sel.invocation && invocation < UInt64.size do
    throw (IO.userError "expected a canonical UInt64 invocation")
  return invocation.toUInt64

/-- Look up the registration before querying its winning assignment. -/
public structure Readers where
  /-- Resolve the selected output to a citation, replay evidence and registered launch. -/
  selection : IO (Issue.Citation × Json × Json)
  /-- Read the winning assignment and retention observation for the cited generation. -/
  worker : Completion.Key → IO Issue.Winner

/-- With no supplied inputs, recover both from the protected record.
Recheck registration and live worker retention under the same local lock
before exporting. Never adopt an unaccompanied order as an issuance. -/
public def run (destination : System.FilePath) (supplied : Option (Request × Json))
    (openReaders : Request → UInt64 → IO Readers) : IO Unit := do
  unless destination.isAbsolute && !destination.toString.contains '\x00' do
    throw (IO.userError "expected an absolute named delivery order path")
  let binding := System.FilePath.mk (destination.toString ++ ".issuance")
  Command.withLock destination do
    if ← Command.regular (destination.toString ++ ".direct") then
      throw (IO.userError "order path belongs to a direct submission")
    let exported ← Command.regular destination
    let saved ← if ← Command.regular binding then do
        let record : Stored ← Command.readExact binding
        if let some (request, receipt) := supplied then
          unless record.request == request && record.order.receipt == receipt do
            throw (IO.userError "named delivery issuance changed")
        if exported then
          unless (← Command.readExact destination) == record.order do
            throw (IO.userError "named delivery order differs from issuance")
        pure (some record)
      else do
        if exported then throw (IO.userError "named delivery order lacks issuance evidence")
        pure none
    let (request, receipt) ← match supplied, saved with
      | some input, _ => pure input
      | none, some prior => pure (prior.request, prior.order.receipt)
      | none, none => throw (IO.userError "missing named delivery issuance")
    let readers ← openReaders request (← invocationOf request)
    let (citation, evidence, registration) ← readers.selection
    if registration == .null then throw (IO.userError "missing named delivery registration")
    if let some prior := saved then
      unless prior.registration?.all (· == registration) do
        throw (IO.userError "named delivery registration changed")
    unless citation.history == request.history && citation.scope == request.scope do
      throw (IO.userError "named delivery citation scope changed")
    let winner ← readers.worker ⟨citation.request, citation.generation⟩
    let order ← IO.ofExcept (Issue.assemble request.selection.job request.selection.output
      citation winner ⟨request.receiver, request.directory⟩ request.source receipt)
    let record : Record := ⟨request, citation, evidence, order⟩
    let result ← match saved with
      | some prior => IO.ofExcept (replay prior.toRecord record)
      | none => do
        Command.save binding (Stored.mk record (some winner) (some registration))
        pure order
    unless exported do Command.save destination result

end Hydra.Controller.NamedDelivery.Issuance
