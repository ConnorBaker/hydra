module

public import HydraDelivery.NamedDelivery.Issuance
import HydraDeliveryFiles.NamedDelivery.Files

namespace Hydra.Controller.NamedDelivery.Issuance

open Lean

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
