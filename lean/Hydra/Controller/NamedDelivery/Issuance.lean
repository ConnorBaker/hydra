module

public import Hydra.Denotation.Completion
public import Hydra.Controller.NamedDelivery.Issue
import Hydra.Controller.NamedDelivery.Command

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
  deriving FromJson, ToJson, BEq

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
  deriving FromJson, ToJson, BEq

private structure Record where
  request : Request
  citation : Issue.Citation
  evidence : Json
  order : Order
  deriving FromJson, ToJson, BEq

/-- Read the operator's exact input, including a lossless attempt number. -/
public def read (file : System.FilePath) : IO (Request × UInt64) := do
  let request : Request ← Command.readExact file
  let sel := request.selection
  unless (System.FilePath.mk sel.registrations).isAbsolute && !sel.registrations.contains '\x00' do
    throw (IO.userError "expected an absolute registration database path")
  let some invocation := sel.invocation.toNat?
    | throw (IO.userError "expected a decimal invocation")
  unless toString invocation == sel.invocation && invocation < UInt64.size do
    throw (IO.userError "expected a canonical UInt64 invocation")
  return (request, invocation.toUInt64)

/-- Check the current evidence even on retry. The original receipt, including
its tag, remains fixed. Never adopt an unaccompanied order as an issuance. -/
public def run (destination : System.FilePath) (request : Request) (receipt : Json)
    (selection : IO (Issue.Citation × Json)) (worker : Completion.Key → IO Issue.Winner) :
    IO Unit := do
  unless destination.isAbsolute && !destination.toString.contains '\x00' do
    throw (IO.userError "expected an absolute named delivery order path")
  let binding := System.FilePath.mk (destination.toString ++ ".issuance")
  Command.withLock destination do
    let exported ← Command.regular destination
    let saved ← if ← Command.regular binding then do
        let record : Record ← Command.readExact binding
        unless record.request == request && record.order.receipt == receipt do
          throw (IO.userError "named delivery issuance changed")
        if exported then
          unless (← Command.readExact destination) == record.order do
            throw (IO.userError "named delivery order differs from issuance")
        pure (some record)
      else do
        if exported then throw (IO.userError "named delivery order lacks issuance evidence")
        pure none
    let (citation, evidence) ← selection
    unless citation.history == request.history && citation.scope == request.scope do
      throw (IO.userError "named delivery citation scope changed")
    let winner ← worker ⟨citation.request, citation.generation⟩
    let order ← IO.ofExcept (Issue.assemble request.selection.job request.selection.output
      citation winner ⟨request.receiver, request.directory⟩ request.source receipt)
    let record : Record := ⟨request, citation, evidence, order⟩
    if let some prior := saved then
      unless prior == record do throw (IO.userError "named delivery evidence changed")
    else
      Command.save binding record
    unless exported do Command.save destination order

end Hydra.Controller.NamedDelivery.Issuance
