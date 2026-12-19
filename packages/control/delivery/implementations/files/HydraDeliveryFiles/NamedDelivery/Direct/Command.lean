module

public import HydraDelivery.NamedDelivery.Direct
import HydraDeliveryFiles.NamedDelivery.Files

/-! One operator-owned direct order. The registration reader checks the saved
build against the protected approved target. The worker reader authenticates
the actual winner and live source retention before the original receipt is
used. A changed observation tag does not change the original order. -/

namespace Hydra.Controller.NamedDelivery.Direct

open Lean

/-- The operator pins the scope, receipt coordinates, original approved
build, source reference and receiver. Numbers use canonical decimal strings. -/
public structure Request where
  /-- Logical ingress that accepted the submission. -/
  authority : String
  /-- Pinned named reservation history. -/
  history : String
  /-- Worker launch scope. -/
  scope : String
  /-- Original scoped submission token. -/
  token : String
  /-- Registered request number. -/
  request : UInt64
  /-- Registered generation. -/
  generation : UInt64
  /-- Winning operation. -/
  operation : UInt64
  /-- Canonical decimal winning assignment. -/
  assignment : String
  /-- Original build in the ingress target format. -/
  build : Json
  /-- Independently pinned worker reference. -/
  source : String
  /-- Operator-selected receiving authority. -/
  receiver : String
  /-- Expected absolute receiving registry directory. -/
  directory : String
  deriving FromJson, ToJson

/-- Registered alternatives and immutable replay evidence, followed by the
managed worker read on the same protected ledger. -/
public structure Readers where
  /-- Check the approved build and recover the registered alternatives. -/
  registration : Request → IO (BuildIngress.CheckedExpectation × Array Issue.Offer × Json)
  /-- Read the successful dispatch and current worker retention. -/
  worker : Request → IO Issue.Winner

private structure Record where
  request : Request
  registration : Json
  winner : Issue.Winner
  order : Order
  deriving FromJson, ToJson

/-- Bind before export. Retry with the original request and receipt to
restore a lost export. Never infer the original token from the order alone. -/
public def run (destination : System.FilePath) (request : Request) (receipt : Json)
    (readers : Readers) : IO Unit := do
  unless destination.isAbsolute && !destination.toString.contains '\x00' do
    throw (IO.userError "expected an absolute direct delivery order path")
  let binding := System.FilePath.mk (destination.toString ++ ".direct")
  Command.withLock destination do
    if ← Command.regular (destination.toString ++ ".issuance") then
      throw (IO.userError "order path belongs to a scheduled submission")
    let exported ← Command.regular destination
    let prior ← if ← Command.regular binding then do
        let record : Record ← Command.readExact binding
        unless toJson record.request == toJson request && record.order.receipt == receipt do
          throw (IO.userError "direct delivery request or receipt changed")
        if exported then
          unless (← Command.readExact destination) == record.order do
            throw (IO.userError "direct delivery export changed")
        pure (some record)
      else do
        if exported then throw (IO.userError "missing direct delivery binding")
        pure none
    let (q, offers, registration) ← readers.registration request
    let id : BuildIngress.Identity :=
      ⟨⟨request.authority, request.history, request.scope⟩, request.token⟩
    let key : Completion.Key := ⟨request.request, request.generation⟩
    unless q.identity == id && q.key == key && q.grant.operation == request.operation &&
        toString q.grant.assignment == request.assignment do
      throw (IO.userError "direct delivery grant differs from observed submission")
    let winner ← readers.worker request
    let target : Issue.Target := ⟨request.receiver, request.directory⟩
    let assemble := fun w => IO.ofExcept (issue q target
      ⟨id, key, q.build, offers, w, target, request.source, receipt⟩)
    let order ← assemble winner
    if let some record := prior then
      unless record.registration == registration && record.order == order &&
          (← assemble record.winner) == order do
        throw (IO.userError "direct delivery registration or order changed")
    else
      Command.save binding (Record.mk request registration winner order)
    unless exported do Command.save destination order

end Hydra.Controller.NamedDelivery.Direct
