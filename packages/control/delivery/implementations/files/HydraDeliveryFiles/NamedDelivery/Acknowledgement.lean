module

public import HydraDelivery.NamedDelivery
public import HydraDelivery.NamedDelivery.Publication
import HydraDeliveryFiles.NamedDelivery.Files
import Std.Data.HashSet.Basic

/-! The sender and gateway share one acknowledgement format and path convention.
A reader checks the protected issuance and first confirmation under the sender
lock. A current receiver observation remains a separate operation. -/

namespace Hydra.Controller.NamedDelivery.Command

open Lean

/-- Direct publication pins the configured locators as well as the logical
receiver in the order. Authenticating their physical targets is external. -/
public structure DirectRoute where
  /-- Host configured for the receiving confirmation service. -/
  host : String
  /-- Port configured for the receiving confirmation service. -/
  port : Nat
  /-- Unix socket passed to the stock Nix client for the copy. -/
  socket : String
  deriving FromJson, ToJson, BEq, ReflBEq, LawfulBEq, DecidableEq

private structure Record where
  order : Order
  report : Option Json
  directRoute? : Option DirectRoute := none
  deriving FromJson, ToJson

private def publicationPath (path : System.FilePath) : System.FilePath :=
  path.toString ++ ".publication"

/-- The issuer's record precedes the export. Preserve the first worker
observation across retries, even if the current observation has a new tag. -/
public def validateEvent (order : Order) (event : Issuance.Stored) : IO Issue.Winner := do
  unless event.registration?.isSome do throw (IO.userError "missing named delivery registration")
  let some winner := event.winner? | throw (IO.userError "missing named delivery winner")
  let r := event.request
  unless event.order == order && event.citation.history == r.history &&
      event.citation.scope == r.scope do throw (IO.userError "named delivery issuance changed")
  let assembled ← IO.ofExcept (Issue.assemble r.selection.job r.selection.output event.citation
    winner ⟨r.receiver, r.directory⟩ r.source order.receipt)
  unless assembled == order do throw (IO.userError "named delivery winner changed")
  return winner

private def checkPath (path : String) : IO Unit := do
  unless path.startsWith "/" && !path.contains '\x00' &&
      ((path.splitOn "/").drop 1).all (fun part => !["", ".", ".."].contains part) do
    throw (IO.userError "expected canonical absolute named delivery paths")

private def ackNames (path : String) : List String :=
  [path, path ++ ".new", path ++ ".lock", path ++ ".publication", path ++ ".publication.new"]

/-- Check canonical absolute ACK names, including staging, lock and publication
companions, against all other ACKs and all protected inputs. Inputs may repeat.
The deployment must separately exclude filesystem aliases. -/
public def checkAckPaths (acks : Array String) (reserved : Array String := #[]) : IO Unit := do
  let mut used : Std.HashSet String := {}
  for input in reserved do
    checkPath input
    used := used.insert input
  for ack in acks do
    checkPath ack
    for name in ackNames ack do
      let (duplicate, next) := used.containsThenInsert name
      if duplicate then throw (IO.userError "overlapping named delivery paths")
      used := next

end Hydra.Controller.NamedDelivery.Command

namespace Hydra.Controller.NamedDelivery.Publication

private def readPair (path : System.FilePath) : IO (Option Entry) := do
  let binding := Command.publicationPath path
  unless ← Command.regular binding do return none
  unless ← Command.regular path do return none
  let event : Issuance.Stored ← Command.readExact binding
  let saved : Command.Record ← Command.readExact path
  let winner ← Command.validateEvent saved.order event
  let some first := saved.report | return none
  let _ ← IO.ofExcept (event.order.checkReport first)
  return some ⟨event.toRecord, winner, first, event.registration?⟩

/-- Read the protected pair under the existing sender lock. A missing
association, interrupted pending write or unconfirmed ACK provides no entry.
Readers need only read access. Protect all paths against aliasing and rollback. -/
public def loadAck (path : System.FilePath) : IO (Option Entry) := do
  Command.checkPath path.toString
  let lock := System.FilePath.mk (path.toString ++ ".lock")
  unless ← Command.regular lock do return none
  IO.FS.withFile lock .read fun h => do
    unless ← h.tryLock false do throw (IO.userError "named delivery is in progress")
    try readPair path
    finally h.unlock

end Hydra.Controller.NamedDelivery.Publication
