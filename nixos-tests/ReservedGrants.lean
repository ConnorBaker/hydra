module

import HydraCompletionPostgres.Reserved
import HydraCompletionSQLite.Reserved

namespace HydraReservedGrantsTest

open Hydra.Completion
open Hydra.ReservedGrant (Result)

private abbrev Request := GrantRecovery.Request UInt64 String
private abbrev Dispatch := GrantRecovery.Dispatch UInt64 UInt64 String
private abbrev OpenPool := String → UInt64 → IO ReservedStore

private def expect [DecidableEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual = expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

private def expectSet [BEq α] [Repr α] (label : String) (actual expected : Array α) : IO Unit := do
  unless actual.size == expected.size && expected.all actual.contains do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

private inductive Side where
  | left
  | right

private def Side.key : Side → Key
  | .left => ⟨18446744073709551615, 18446744073709551615⟩
  | .right => ⟨18446744073709551615, 9223372036854775807⟩

private def Side.other : Side → Side
  | .left => .right
  | .right => .left

private def Side.label : Side → String
  | .left => "left"
  | .right => "right"

private def parseSide : String → IO Side
  | "left" => pure .left
  | "right" => pure .right
  | _ => throw (IO.userError "expected the left or right contender")

private def dormant : Key := ⟨9223372036854775807, 1⟩
private def unknown : Key := ⟨9223372036854775807, 2⟩
private def originalId : UInt64 := 18446744073709551615
private def original : Request := ⟨31, none, ("realize:café\n".push (Char.ofNat 0)) ++ "^out"⟩
private def successor : Request := ⟨44, some 0, original.descriptor ++ ":successor"⟩

private def expectDispatch (store : ReservedStore) (key : Key) (expected : Option Dispatch) : IO Unit := do
  expect "current held dispatch" (← store.dispatch key) expected

private def observe (store : ReservedStore) (keys : Array Key)
    (holds : Array (Key × Authorized.Assignment)) : IO Unit := do
  expectSet "discover current work in the configured pool" (← store.discover) keys
  expectSet "observe physical attempts charged against the pool" (← store.held) holds

private def prepareRace (store : ReservedStore) : IO Unit := do
  observe store #[] #[]
  for key in [Side.left.key, Side.right.key, dormant] do
    store.reserve key
  observe store #[] #[]

private def signalAndWait (marker gate : System.FilePath) : IO Unit := do
  IO.FS.writeFile marker "ready\n"
  let handle ← IO.FS.Handle.mk gate .read
  expect "gate release" (← handle.getLine) "continue\n"

private def originalReceipt (store : ReservedStore) (key : Key) : IO (Option GrantRecovery.Result) :=
  store.lookupGrantReceipt key originalId original

private def observeBeforeCommit (store : ReservedStore) (marker gate : System.FilePath) : IO Unit := do
  signalAndWait marker gate
  for key in [Side.left.key, Side.right.key] do
    expect "an uncommitted submission has no visible receipt" (← originalReceipt store key) none
    expect "an uncommitted submission exposes no assignment" (← store.authority key) (.pending none)
    expectDispatch store key none
  observe store #[] #[]
  IO.println "absent"

private def observeAfterCommit (store : ReservedStore) (side : Side) : IO Unit := do
  let key := side.key
  expect "the committed submission has the exact original receipt" (← originalReceipt store key)
    (some (.recorded (.granted 0)))
  expect "the committed submission exposes its assignment" (← store.authority key) (.pending (some 0))
  expectDispatch store key (some ⟨originalId, original.claimant, 0, original.descriptor⟩)
  observe store #[key] #[(key, 0)]

private def contend (store : ReservedStore) (side : Side) : IO Result :=
  store.grant side.key originalId original

private def queued (store : ReservedStore) (side : Side) (marker gate : System.FilePath) : IO Unit := do
  signalAndWait marker gate
  match ← contend store side with
  | .grant (.recorded (.granted 0)) => IO.println "granted"
  | .reservationRefused => IO.println "refused"
  | result => throw (IO.userError s!"unexpected contender receipt {repr result}")

private def race (first second : ReservedStore) : IO Unit := do
  let start ← IO.Promise.new (α := Unit)
  let awaitGrant := fun store side => do
    IO.wait start.result!
    contend store side
  let left ← IO.asTask (prio := .dedicated) (awaitGrant first .left)
  let right ← IO.asTask (prio := .dedicated) (awaitGrant second .right)
  start.resolve ()
  let leftResult ← IO.ofExcept (← IO.wait left)
  let rightResult ← IO.ofExcept (← IO.wait right)
  let winner ← match leftResult, rightResult with
    | .grant (.recorded (.granted 0)), .reservationRefused => pure Side.left
    | .reservationRefused, .grant (.recorded (.granted 0)) => pure Side.right
    | _, _ => throw (IO.userError s!"expected one admitted contender, got {repr (leftResult, rightResult)}")
  IO.println winner.label

private def granted : Result := .grant (.recorded (.granted 0))
private def rejected : Result := .grant (.recorded .rejected)

private def settleWinner (store : ReservedStore) (winner : Side) : IO Unit := do
  let key := winner.key
  observe store #[key] #[(key, 0)]
  expectDispatch store key (some ⟨originalId, original.claimant, 0, original.descriptor⟩)
  expect "the committed winner's exact receipt is visible" (← originalReceipt store key)
    (some (.recorded (.granted 0)))
  expect "a capacity refusal records no receipt" (← originalReceipt store winner.other.key) none
  expect "lookup separates a changed request from an exact receipt"
    (← store.lookupGrantReceipt key originalId { original with descriptor := "changed" }) (some .conflict)
  expect "lookup separates a different claimant from a changed request"
    (← store.lookupGrantReceipt key originalId { original with claimant := 42 }) (some .claimantMismatch)
  expect "replay the winner at full capacity" (← contend store winner) granted
  expect "changed descriptor conflicts at full capacity"
    (← store.grant key originalId { original with descriptor := "changed" }) (.grant .conflict)
  expect "changed claimant cannot recover a recorded grant at full capacity"
    (← store.grant key originalId { original with claimant := 42 }) (.grant .claimantMismatch)
  expectDispatch store winner.other.key none
  expect "a fresh grant is capacity-refused before comparing unknown authority"
    (← store.grant unknown originalId original) .reservationRefused
  expect "lookup after capacity refusal does not record an unknown comparison"
    (← originalReceipt store unknown) none
  expect "capacity refusal leaves an unknown generation unknown" (← store.read unknown) .unknown
  expect "the winning assignment can resolve"
    (← store.resolve key original.claimant 0 .succeeded) .committed
  observe store #[] #[(key, 0)]
  expect "terminal worker still occupies the slot" (← contend store winner.other) .reservationRefused
  expect "a different generation cannot settle the winning slot" (← store.release winner.other.key 0) false
  expect "a different assignment cannot settle the winning slot" (← store.release key 1) false
  expect "the exact terminal worker releases its slot" (← store.release key 0) true
  expect "the exact settlement replays without releasing another slot" (← store.release key 0) false
  expect "lookup does not grant the losing operation even once capacity is available"
    (← originalReceipt store winner.other.key) none
  observe store #[] #[]
  expect "capacity refusal left the unknown operation fresh for its comparison"
    (← store.grant unknown originalId original) rejected
  store.reserve unknown
  expect "a recorded comparison refusal can be read after reservation"
    (← originalReceipt store unknown) (some (.recorded .rejected))
  expect "that recorded comparison remains refused after reservation"
    (← store.grant unknown originalId original) rejected
  observe store #[] #[]

private def loseRetry (store : ReservedStore) (winner : Side) (marker gate : System.FilePath) : IO Unit := do
  expect "the same formerly capacity-refused operation now commits" (← contend store winner.other) granted
  signalAndWait marker gate
  IO.println "retry receipt returned"

private def recoverRetry (store : ReservedStore) (winner : Side) : IO Unit := do
  let recovered := winner.other.key
  -- Discover the durable hold and dispatch before either historical receipt is retried.
  observe store #[recovered] #[(recovered, 0)]
  expectDispatch store recovered (some ⟨originalId, original.claimant, 0, original.descriptor⟩)
  expect "lookup recovers the lost receipt before any submission retry" (← originalReceipt store recovered)
    (some (.recorded (.granted 0)))
  expect "lookup still returns the settled terminal generation's original receipt"
    (← originalReceipt store winner.key) (some (.recorded (.granted 0)))
  expect "recover original receipt without taking another slot" (← contend store winner.other) granted
  expect "settled winner also retains its historical receipt" (← contend store winner) granted
  expect "a comparison refusal can be replayed at full capacity"
    (← store.grant unknown originalId original) rejected
  expect "winning generation remains terminal" (← store.read winner.key) (.terminal .succeeded)
  observe store #[recovered] #[(recovered, 0)]

private def takeover (store : ReservedStore) : IO Unit := do
  let key := Side.left.key
  let differentGeneration := Side.right.key
  let successorId : UInt64 := 2
  observe store #[] #[]
  for candidate in [key, differentGeneration, dormant] do
    store.reserve candidate
  expect "predecessor grant acquires a slot" (← store.grant key originalId original) granted
  let takeoverReceipt := Result.grant (.recorded (.granted 1))
  expect "successor acquires a different slot" (← store.grant key successorId successor) takeoverReceipt
  observe store #[key] #[(key, 0), (key, 1)]
  expectDispatch store key (some ⟨successorId, successor.claimant, 1, successor.descriptor⟩)
  expect "a superseded attempt still counts against the same pool"
    (← store.grant dormant originalId original) .reservationRefused
  expect "a stale predecessor may not resolve"
    (← store.resolve key original.claimant 0 .succeeded) .stale
  expect "a predecessor's exact old grant receipt remains available"
    (← store.grant key originalId original) granted
  expect "settlement does not cross generation"
    (← store.release differentGeneration 0) false
  expect "the superseded physical attempt settles independently" (← store.release key 0) true
  expect "settling the predecessor leaves the successor current"
    (← store.grant key successorId successor) takeoverReceipt
  observe store #[key] #[(key, 1)]
  expect "the other request now fits the configured pool"
    (← store.grant dormant originalId original) granted
  observe store #[key, dormant] #[(key, 1), (dormant, 0)]
  expect "the successor can resolve"
    (← store.resolve key successor.claimant 1 .failed) .committed
  observe store #[dormant] #[(key, 1), (dormant, 0)]
  expect "terminal generation is still charged on behalf of its physical attempt"
    (← store.grant differentGeneration originalId original) .reservationRefused
  expect "settling the terminal attempt leaves the other request held" (← store.release key 1) true
  observe store #[dormant] #[(dormant, 0)]
  expect "capacity can be reused by another generation"
    (← store.grant differentGeneration originalId original) granted
  expect "settling a pending attempt removes only its dispatch" (← store.release dormant 0) true
  expect "settlement preserves the pending completion state" (← store.read dormant) .pending
  expectDispatch store dormant none
  observe store #[differentGeneration] #[(differentGeneration, 0)]

private def reopenSettled (store : ReservedStore) : IO Unit := do
  let .pending (some previous) ← store.authority dormant
    | throw (IO.userError "expected a settled pending generation to retain its comparison stamp")
  expect "fresh controller observes the original stamp" previous 0
  observe store #[Side.right.key] #[(Side.right.key, 0)]
  expectDispatch store dormant none
  expect "settlement preserves the original receipt without restoring its dispatch"
    (← originalReceipt store dormant) (some (.recorded (.granted 0)))
  let operation : UInt64 := 12
  let request := { successor with expected := some previous }
  let .grant (.recorded (.granted next)) ← store.grant dormant operation request
    | throw (IO.userError "the observed settled stamp did not authorize a fresh grant")
  expect "fresh grant advances the observed stamp" next (previous + 1)
  let dispatch : Dispatch := ⟨operation, request.claimant, next, request.descriptor⟩
  expectDispatch store dormant (some dispatch)
  expect "replacement preserves the original receipt" (← originalReceipt store dormant)
    (some (.recorded (.granted 0)))
  expect "the successor has its own receipt"
    (← store.lookupGrantReceipt dormant operation request) (some (.recorded (.granted next)))
  expect "historical receipt remains available without reacquiring its slot"
    (← store.grant dormant originalId original) granted
  expectDispatch store dormant (some dispatch)
  observe store #[Side.right.key, dormant] #[(Side.right.key, 0), (dormant, next)]

private def singleName := "one-slot"
private def takeoverName := "two-slot"

private def phases (pool : OpenPool) : List String → IO Unit
  | ["seed"] => do prepareRace (← pool singleName 1)
  | ["observe-uncommitted", marker, gate] => do observeBeforeCommit (← pool singleName 1) ⟨marker⟩ ⟨gate⟩
  | ["observe-committed", side] => do observeAfterCommit (← pool singleName 1) (← parseSide side)
  | ["contend", side, marker, gate] => do queued (← pool singleName 1) (← parseSide side) ⟨marker⟩ ⟨gate⟩
  | ["race"] => do race (← pool singleName 1) (← pool singleName 1)
  | ["settle-winner", side] => do settleWinner (← pool singleName 1) (← parseSide side)
  | ["lose-retry", side, marker, gate] => do loseRetry (← pool singleName 1) (← parseSide side) ⟨marker⟩ ⟨gate⟩
  | ["recover-retry", side] => do recoverRetry (← pool singleName 1) (← parseSide side)
  | ["takeover"] => do takeover (← pool takeoverName 2)
  | ["reopen-settled"] => do reopenSettled (← pool takeoverName 2)
  | _ => throw (IO.userError "expected a reserved-grant fixture phase")

public def run : List String → IO Unit
  | "postgres" :: executable :: args => phases (ReservedPostgres.openWith (Hydra.Sql.Postgres.transactionOn { cmd := executable })) args
  | "sqlite" :: executable :: database :: args => phases (ReservedSQLite.openStore ⟨executable⟩ ⟨database⟩) args
  | _ => throw (IO.userError "expected postgres EXECUTABLE or sqlite EXECUTABLE DATABASE")

end HydraReservedGrantsTest
