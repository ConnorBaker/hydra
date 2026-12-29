import HydraCompletionPostgres.ResourceReserved
import HydraCompletionSQLite.ResourceReserved
import HydraAuthority.GrantProposal
import Std.Sync.Mutex
import HydraTestSupport.Assertions

open Hydra.Completion
open Hydra.Completion.ResourceReservation (Binding Charge Limit)
open Hydra.GrantProposal (Call)
open Hydra.TestSupport (expect)

private abbrev Offer := Call UInt64 UInt64 String
private abbrev ResourceStore := ResourceReservation.Store

-- SQL projections follow caller order, not the canonical JSON order. A
-- missing demand is NULL even next to an explicit zero at a zero limit.
#guard Id.run do
  let limits : Array Limit := #[⟨"z", 1⟩, ⟨"b", 3⟩, ⟨"a", 0⟩]
  let .ok raw := Binding.encode ⟨"job", #[⟨"b", 2⟩, ⟨"a", 0⟩]⟩ | return false
  let .ok #[none, some 2, some 0] := ResourceReservedPostgres.chargeVector limits raw | return false
  let .error "resource limits require distinct names" :=
    ResourceReservedPostgres.chargeVector (limits ++ #[⟨" ", 1⟩, ⟨"a", 1⟩]) raw | return false
  return (ResourceReservedPostgres.chargeVector limits.pop raw).isOk.not &&
    (Binding.decode (" " ++ raw)).isOk.not

-- The first observation wins even if a later duplicate has more headroom.
#guard Id.run do
  let loads := #[ResourceReservation.Load.mk "cpu" 1 1] ++
    (Array.range 80).map (fun n => ⟨toString n, 1, 0⟩) ++ #[⟨"cpu", 100, 0⟩]
  let demand := (Array.replicate 17 (Charge.mk "cpu" 1)).push ⟨"missing", 0⟩
  return ResourceReservation.diagnoseNamedDemand loads demand ==
    (Array.replicate 17 (.poolSaturated "cpu" 1)).push (.unknownResource "missing" 0)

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

private def limits : Array Limit := #[⟨"cpu-a", 4⟩, ⟨"cpu-b", 4⟩, ⟨"io", 1⟩, ⟨"gpu", 0⟩]

private abbrev OpenPool := String → Array Limit → IO ResourceStore

private def race (openPool : OpenPool) (inventory : Offer → Offer → IO Unit) : IO Unit := do
  let leftStore ← openPool "fleet" limits
  let rightStore ← openPool "fleet" limits.reverse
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
  inventory winner next
  expect (← rightStore.authority.release winner.key 0) "the original assignment's vector could not settle"
  expect (!(← leftStore.authority.release winner.key 0) && (← amount leftStore "io") == 0 &&
    (← leftStore.authority.held) == #[(winner.key, 1)]) "repeated release affected another assignment"

  let .committed ← leftStore.authority.resolve next.key next.request.claimant 1 .succeeded
    | throw (IO.userError "the current assignment could not resolve")
  expect ((← amount leftStore "cpu-a") == 1) "a terminal verdict prematurely released CPU capacity"
  let .grant (.recorded (.granted 0)) ← submit leftStore loser
    | throw (IO.userError "the refused comparison could not retry after exact release")
  let reopened ← openPool "fleet" limits
  expect (decide ((← reopened.authority.lookupGrantReceipt loser.key loser.operation loser.request) =
    some (.recorded (.granted 0))) && (← amount reopened "io") == 1) "reopening lost charges or history"
  let .error _ ← (openPool "fleet" #[⟨"io", 2⟩]).toBaseIO
    | throw (IO.userError "reopening accepted different named limits")

private def inventory (sqlite database : System.FilePath) (winner next : Offer) : IO Unit := do
  let #[first] ← ResourceReservedSQLite.heldPage sqlite database winner.key.request none 1
    | throw (IO.userError "the bounded inventory did not return the superseded hold")
  let #[second] ← ResourceReservedSQLite.heldPage sqlite database winner.key.request (some first.anchor) 1
    | throw (IO.userError "the bounded inventory did not reach the original successor")
  expect (decide (first.call = winner ∧ second.call = next) &&
    first.assignment == 0 && second.assignment == 1)
    "the held inventory changed the predecessor or successor comparison"

private def large (openPool : OpenPool) : IO Unit := do
  let maximum := 9223372036854775807
  let store ← openPool "exact-integer" #[⟨"large", maximum⟩]
  let first ← offer ⟨1, 0⟩ 1 1 none "large charge" #[⟨"large", maximum⟩]
  let later ← offer ⟨2, 0⟩ 2 1 none "last unit" #[⟨"large", 1⟩]
  store.authority.reserve first.key
  store.authority.reserve later.key
  let .grant (.recorded (.granted 0)) ← submit store first
    | throw (IO.userError "the exact maximum-sized charge was refused")
  let .reservationRefused ← submit store later | throw (IO.userError "prospective arithmetic overflowed")
  expect ((← amount store "large") == maximum) "store changed the exact large charge"
  let invalid ← offer later.key 3 1 none "out of range" #[⟨"large", maximum + 1⟩]
  let .error _ ← (submit store invalid).toBaseIO | throw (IO.userError "store accepted an out of range demand")
  let unknown ← offer later.key 4 1 none "unknown resource" #[⟨"missing", 0⟩]
  let .error _ ← (submit store unknown).toBaseIO | throw (IO.userError "store accepted an undeclared resource")

private def zero (store : ResourceStore) (seed : Bool) : IO Unit := do
  let key : Key := ⟨9223372036854775808, 0⟩
  let first ← offer key 71 19 none "work" #[⟨"gpu", 0⟩]
  let omitted ← offer key 71 19 none "work" #[]
  let stale ← offer key 72 19 none "work" #[⟨"cpu-b", 1⟩]
  let denied ← offer key 73 19 (some 0) "work" #[⟨"gpu", 1⟩]
  let next ← offer key 73 19 (some 0) "work" #[]
  let authority := store.authority
  if seed then
    authority.reserve key
    let .grant (.recorded (.granted 0)) ← submit store first
      | throw (IO.userError "zero charge failed at zero quota")
    let .grant (.recorded .rejected) ← submit store stale
      | throw (IO.userError "stale assignment did not record a rejected comparison")
    let .reservationRefused ← submit store denied
      | throw (IO.userError "positive charge accepted at zero quota")
    let .grant (.recorded (.granted 1)) ← submit store next
      | throw (IO.userError "capacity refusal consumed the operation")
    let .committed ← authority.resolve key 19 1 .succeeded
      | throw (IO.userError "successor failed")
    expect (← authority.release key 1) "successor did not settle"
  let original := first.handle 0
  let some winner ← store.winnerWhileHeld original
    | throw (IO.userError "original zero hold lost")
  expect (winner.operation == 73 && winner.assignment == 1 &&
    winner.descriptor == next.request.descriptor && (← authority.dispatch key).isNone &&
    (← amount store "gpu") == 0 && (← amount store "io") == 1) "wrong settled winner or load"
  expect ((← store.winnerWhileHeld { original with descriptor := "{}" }).isNone)
    "invalid descriptor matched the held comparison"
  -- The replacement still holds one CPU on A. Only the retried loser
  -- remains pending, with two units on its own worker.
  let #[pending] ← authority.discover | throw (IO.userError "expected one pending dispatch")
  let some dispatch ← authority.dispatch pending | throw (IO.userError "lost pending dispatch")
  let (cpuA, cpuB) ← match pending, dispatch.operation with
    | ⟨1, 0⟩, 10 => pure (3, 0)
    | ⟨2, 0⟩, 20 => pure (1, 2)
    | _, _ => throw (IO.userError "unexpected pending comparison")
  expect ((← amount store "cpu-a") == cpuA && (← amount store "cpu-b") == cpuB)
    "incorrect worker charges after replacement and retry"
  let .grant .conflict ← submit store omitted
    | throw (IO.userError "omission recovered explicit zero")
  let .grant .conflict ← submit store denied
    | throw (IO.userError "capacity check masked historical conflict")
  expect ((← authority.lookupGrantReceipt key stale.operation stale.request) == some (.recorded .rejected))
    "stale comparison not retained"
  let .grant (.recorded (.granted 0)) ← submit store first
    | throw (IO.userError "lost historical grant")

-- A successful comparison replaces the dispatch, not the predecessor's
-- charge. Even a missing explicit zero must roll the whole comparison back.
private def rollbackSQLite (sqlite db : System.FilePath) (store : ResourceStore) : IO Unit := do
  let run := fun sql => IO.Process.run {
    cmd := sqlite.toString
    args := #["-batch", "-bail", "-init", "/dev/null", "--", db.toString, sql] }
  let key : Key := ⟨9, 0⟩
  let old ← offer key 1 11 none "old" #[⟨"cpu-b", 1⟩]
  let next ← offer key 2 12 (some 0) "new" #[⟨"cpu-a", 1⟩, ⟨"gpu", 0⟩]
  let ledger := store.authority
  ledger.reserve key
  let .grant (.recorded (.granted 0)) ← submit store old
    | throw (IO.userError "missing predecessor")
  for fault in [
      "BEFORE INSERT ON hydra_resource_reserved_charges WHEN NEW.units = 0 BEGIN SELECT RAISE(IGNORE);",
      "BEFORE INSERT ON hydra_resource_reserved_charges WHEN NEW.units > 0 BEGIN SELECT RAISE(IGNORE);",
      "AFTER INSERT ON hydra_resource_reserved_charges BEGIN
        UPDATE hydra_resource_reserved_charges SET units = 0 WHERE rowid = NEW.rowid;",
      "BEFORE INSERT ON hydra_resource_reserved_grants BEGIN SELECT RAISE(IGNORE);",
      "BEFORE UPDATE OF winning_operation ON hydra_resource_reserved_requests BEGIN SELECT RAISE(IGNORE);"] do
    discard <| run s!"CREATE TRIGGER interrupt {fault} END;"
    let .error cause ← (submit store next).toBaseIO
      | throw (IO.userError s!"acknowledged interrupted comparison: {fault}")
    expect (cause.toString.contains "CHECK constraint failed") s!"unexpected grant failure: {cause}"
    discard <| run "DROP TRIGGER interrupt;"
    expect ((← ledger.lookupGrantReceipt key next.operation next.request).isNone &&
      (← ledger.dispatch key) == some (old.handle 0).dispatch && (← ledger.held) == #[(key, 0)] &&
      (← amount store "cpu-b") == 1 && (← amount store "cpu-a") == 0) "partial comparison after rollback"
  let .grant (.recorded (.granted 1)) ← submit store next
    | throw (IO.userError "could not retry interrupted comparison")
  expect ((← amount store "cpu-b") == 1 && (← amount store "cpu-a") == 1 &&
    (← ledger.release key 0) && (← ledger.release key 1)) "retry lost a charge or failed to settle"
  let .grant (.recorded (.granted 1)) ← submit store next
    | throw (IO.userError "lost settled comparison")
  expect (← ledger.held).isEmpty "settled replay reacquired capacity"

private def rollback (execute : Hydra.Sql.Postgres.Transaction) (store : ResourceStore) : IO Unit := do
  let call ← offer ⟨9, 0⟩ 1 11 none "interrupted" #[⟨"cpu-a", 1⟩, ⟨"cpu-b", 1⟩]
  store.authority.reserve call.key
  discard <| execute "
    CREATE FUNCTION public.skip_charge() RETURNS trigger LANGUAGE plpgsql AS $$
      BEGIN RETURN NULL; END $$;
    CREATE TRIGGER skip_charge BEFORE INSERT ON hydra_resource_reserved.slot_grants
      FOR EACH ROW EXECUTE FUNCTION public.skip_charge()" false
  let .error _ ← (submit store call).toBaseIO | throw (IO.userError "suppressed charge accepted")
  discard <| execute "DROP TRIGGER skip_charge ON hydra_resource_reserved.slot_grants" false
  expect ((← store.authority.lookupGrantReceipt call.key call.operation call.request).isNone &&
    (← store.authority.dispatch call.key).isNone && (← store.authority.held).isEmpty &&
    (← store.capacity).all (·.held == 0)) "partial comparison after rollback"
  let .pending none ← store.authority.authority call.key
    | throw (IO.userError "rollback retained a winner")
  let .grant (.recorded (.granted 0)) ← submit store call
    | throw (IO.userError "could not retry interrupted comparison")
  expect (← store.authority.release call.key 0) "retry failed to settle"

-- A new configured database can have the same pool and policy. An open
-- handle must reject its different identity at the effect itself.
private def switchHistory (execute peer : Hydra.Sql.Postgres.Transaction) : IO Unit := do
  let changed ← IO.mkRef false
  let bound ← ResourceReservedPostgres.openWith (fun sql readOnly => do
    (if ← changed.get then peer else execute) sql readOnly) "fleet" limits
  let second ← ResourceReservedPostgres.openWith peer "fleet" limits
  let key : Key := ⟨100, 0⟩
  changed.set true
  let .error _ ← (bound.authority.reserve key).toBaseIO
    | throw (IO.userError "old handle followed a new pool identity")
  let .unknown ← second.authority.read key
    | throw (IO.userError "old handle modified the other pool")

def main : List String → IO Unit
  | ["seed", psql, other, peer] => do
    let execute := Hydra.Sql.Postgres.transactionOn {cmd := psql}
    let openPool := ResourceReservedPostgres.openWith execute
    let store ← openPool "fleet" limits
    switchHistory execute (Hydra.Sql.Postgres.transactionOn {cmd := psql, args := #["-d", peer]})
    rollback execute store
    race openPool (fun _ _ => pure ())
    zero store true
    large (ResourceReservedPostgres.openWith (Hydra.Sql.Postgres.transactionOn {cmd := psql, args := #["-d", other]}))
  | ["recover", psql] => do
    let store ← ResourceReservedPostgres.openWith (Hydra.Sql.Postgres.transactionOn {cmd := psql}) "fleet" limits
    zero store false
  | [sqlite, directory] => do
    let directory : System.FilePath := directory
    let db := directory / "race.sqlite"
    let openPool := ResourceReservedSQLite.openStore sqlite db
    rollbackSQLite sqlite db (← openPool "fleet" limits)
    race openPool (inventory sqlite db)
    zero (← openPool "fleet" limits) true
    large (ResourceReservedSQLite.openStore sqlite (directory / "large.sqlite"))
  | _ => throw (IO.userError "expected PostgreSQL test phase or SQLite and a scratch directory")
