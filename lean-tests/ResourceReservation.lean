import Hydra.Completion.ResourceReservedSQLite
import Hydra.Denotation.GrantProposal
import Std.Sync.Mutex

open Hydra.Completion
open Hydra.Completion.ResourceReservation (Binding Charge Limit)
open Hydra.GrantProposal (Call)

private abbrev Offer := Call UInt64 UInt64 String
private abbrev ResourceStore := ResourceReservation.Store

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def offer (key : Key) (operation claimant : UInt64) (expected : Option Nat)
    (work : String) (demand : Array Charge) : IO Offer := do
  let descriptor ← IO.ofExcept (Binding.encode ⟨work, demand⟩)
  return ⟨key, operation, ⟨claimant, expected, descriptor⟩⟩

private def submit (store : ResourceStore) (call : Offer) : IO Hydra.ReservedGrant.Result :=
  store.authority.grant call.key call.operation call.request

private def amount (store : ResourceStore) (name : String) : IO Nat := do
  let some load := (← store.capacity).find? (·.name == name)
    | throw (IO.userError s!"missing configured resource {name}")
  return load.held

private def limits : Array Limit := #[⟨"cpu-a", 4⟩, ⟨"cpu-b", 4⟩, ⟨"io", 1⟩]

private def race (sqlite database : System.FilePath) : IO Unit := do
  let leftStore ← ResourceReservedSQLite.openStore sqlite database "fleet" limits
  let rightStore ← ResourceReservedSQLite.openStore sqlite database "fleet" limits.reverse
  let left ← offer ⟨1, 0⟩ 10 51 none "evaluation on a" #[⟨"io", 1⟩, ⟨"cpu-a", 2⟩]
  let right ← offer ⟨2, 0⟩ 20 52 none "realization on b" #[⟨"cpu-b", 2⟩, ⟨"io", 1⟩]
  leftStore.authority.reserve left.key
  rightStore.authority.reserve right.key
  let arrived ← Std.Mutex.new (0 : Nat)
  let ready ← IO.Promise.new (α := Unit)
  let compete (store : ResourceStore) (call : Offer) : IO Hydra.ReservedGrant.Result := do
    let total ← arrived.atomically do
      modify (· + 1)
      get
    if total == 2 then ready.resolve ()
    IO.wait ready.result!
    submit store call
  let attemptA ← IO.asTask (prio := .dedicated) (compete leftStore left)
  let attemptB ← IO.asTask (prio := .dedicated) (compete rightStore right)
  let resultA ← EIO.ofExcept (← IO.wait attemptA)
  let resultB ← EIO.ofExcept (← IO.wait attemptB)
  let (winner, loser) ← match resultA, resultB with
    | .grant (.recorded (.granted 0)), .reservationRefused => pure (left, right)
    | .reservationRefused, .grant (.recorded (.granted 0)) => pure (right, left)
    | _, _ => throw (IO.userError "separate worker offers did not contend for the shared I/O unit")
  expect ((← rightStore.capacity).foldl (fun count load => count + load.held) 0 == 3 &&
    (← rightStore.authority.lookupGrantReceipt loser.key loser.operation loser.request).isNone)
    "refusal charged some of the losing vector or recorded a comparison"
  let decoded ← IO.ofExcept (Binding.decode winner.request.descriptor)
  let reordered ← IO.ofExcept (({ decoded with demand := decoded.demand.reverse } : Binding).encode)
  expect (reordered == winner.request.descriptor) "ordering changed the exact named demand"
  let .grant (.recorded (.granted 0)) ← submit rightStore winner
    | throw (IO.userError "exact replay at full quota did not recover the original assignment")
  let changed ← offer winner.key winner.operation winner.request.claimant none decoded.work #[⟨"io", 0⟩]
  let .grant .conflict ← submit rightStore changed
    | throw (IO.userError "a different named demand recovered the same grant")

  let next ← offer winner.key 30 winner.request.claimant (some 0) "new assignment" #[⟨"cpu-a", 1⟩]
  let .grant (.recorded (.granted 1)) ← submit rightStore next
    | throw (IO.userError "a compatible replacement did not obtain its own hold")
  let .reservationRefused ← submit rightStore loser
    | throw (IO.userError "takeover released the predecessor's shared resource")
  expect ((← amount rightStore "io") == 1 && (← rightStore.authority.held).size == 2)
    "the predecessor and successor did not keep distinct charges"
  let #[first] ← ResourceReservedSQLite.heldPage sqlite database winner.key.request none 1
    | throw (IO.userError "the bounded inventory did not return the superseded hold")
  let #[second] ← ResourceReservedSQLite.heldPage sqlite database winner.key.request (some first.anchor) 1
    | throw (IO.userError "the bounded inventory did not reach the original successor")
  expect (decide (first.call = winner ∧ second.call = next) &&
    first.assignment == 0 && second.assignment == 1)
    "the held inventory changed the predecessor or successor comparison"
  expect (← rightStore.authority.release winner.key 0) "the original assignment's vector could not settle"
  expect (!(← leftStore.authority.release winner.key 0) && (← amount leftStore "io") == 0 &&
    (← leftStore.authority.held) == #[(winner.key, 1)]) "repeated release affected another assignment"

  let .committed ← leftStore.authority.resolve next.key next.request.claimant 1 .succeeded
    | throw (IO.userError "the current assignment could not resolve")
  expect ((← amount leftStore "cpu-a") == 1) "a terminal verdict prematurely released CPU capacity"
  let .grant (.recorded (.granted 0)) ← submit leftStore loser
    | throw (IO.userError "the refused comparison could not retry after exact release")
  let reopened ← ResourceReservedSQLite.openStore sqlite database "fleet" limits
  expect (decide ((← reopened.authority.lookupGrantReceipt loser.key loser.operation loser.request) =
    some (.recorded (.granted 0))) && (← amount reopened "io") == 1) "reopening lost charges or history"
  let .error _ ← (ResourceReservedSQLite.openStore sqlite database "fleet" #[⟨"io", 2⟩]).toBaseIO
    | throw (IO.userError "reopening accepted different named limits")

private def large (sqlite database : System.FilePath) : IO Unit := do
  let maximum := 9223372036854775807
  let store ← ResourceReservedSQLite.openStore sqlite database "exact-integer" #[⟨"large", maximum⟩]
  let first ← offer ⟨1, 0⟩ 1 1 none "large charge" #[⟨"large", maximum⟩]
  let later ← offer ⟨2, 0⟩ 2 1 none "last unit" #[⟨"large", 1⟩]
  store.authority.reserve first.key
  store.authority.reserve later.key
  let .grant (.recorded (.granted 0)) ← submit store first
    | throw (IO.userError "the exact maximum-sized charge was refused")
  let .reservationRefused ← submit store later | throw (IO.userError "prospective arithmetic overflowed")
  expect ((← amount store "large") == maximum) "SQLite changed the exact large charge"
  let invalid ← offer later.key 3 1 none "out of range" #[⟨"large", maximum + 1⟩]
  let .error _ ← (submit store invalid).toBaseIO | throw (IO.userError "SQLite accepted an out of range demand")
  let unknown ← offer later.key 4 1 none "unknown resource" #[⟨"missing", 0⟩]
  let .error _ ← (submit store unknown).toBaseIO | throw (IO.userError "SQLite accepted an undeclared resource")

def main : List String → IO Unit
  | [sqlite, directory] => do
    let directory : System.FilePath := directory
    race sqlite (directory / "race.sqlite")
    large sqlite (directory / "large.sqlite")
  | _ => throw (IO.userError "expected pinned SQLite and a scratch directory")
