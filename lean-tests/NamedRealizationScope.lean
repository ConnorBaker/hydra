import Hydra.Controller.NamedRealizationConsumer.SQLite
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Completion.SQLiteHistory
import Hydra.Agent.LaunchDescriptor.NamedCapacity

/-! Two reservation histories grant the identical proposal. Completion on
one cannot send a retirement request to the other, even across a path swap. -/

open Hydra.Agent Hydra.Completion Hydra.Controller Hydra.Controller.NamedRealizationConsumer
open Lean (Json toJson)

private abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

private def expect (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def refuse (action : IO α) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError "mixed worker authority accepted")

private def limits : Array ResourceReservation.Limit := #[⟨"cpu", 1⟩]

private def prepare (sqlite db : System.FilePath) (call : Call) :
    IO (ResourceReservation.Store × Recovery.Journal UInt64 UInt64 String × Identity) := do
  discard <| SQLiteHistory.query sqlite db "
    CREATE TABLE hydra_queue_registration_binding(singleton INTEGER PRIMARY KEY);
    INSERT INTO hydra_queue_registration_binding VALUES(1);
    CREATE TABLE hydra_queue_capacity_mode(mode TEXT);
    INSERT INTO hydra_queue_capacity_mode VALUES('named');" (create := true)
  let store ← ResourceReservedSQLite.openStore sqlite db "fixture" limits
  let launches ← Recovery.openNamedSQLite sqlite db store.authority.lineage
  ReservationScope.openNamedSQLite sqlite db
  let (history, some scope) ← ReservationScope.observeSQLite sqlite db .named
    | throw (IO.userError "missing worker scope")
  store.authority.reserve call.key
  let .grant (.recorded (.granted 0)) ← store.authority.grant call.key call.operation call.request
    | throw (IO.userError "missing fixture grant")
  return (store, launches, ⟨"hydra_resource_reserved", history, scope⟩)

private def run (cmd : String) (args : Array String) : IO Unit := do
  let result ← IO.Process.output { cmd, args }
  unless result.exitCode == 0 do throw (IO.userError result.stderr)

def main (args : List String) : IO Unit := do
  let [sql, bash, link, root] := args | throw (IO.userError "expected SQLITE BASH LN DIRECTORY")
  let dir : System.FilePath := root
  IO.FS.createDirAll dir
  let db := dir / "a"
  let other := dir / "b"
  let aliasFile := dir / "alias"
  let inner ← IO.ofExcept (LaunchDescriptor.encode
    ⟨"test", "/nix/store/demo.drv", "out", some "/nix/store/demo", some "/nix/store", some "local", some "local"⟩)
  let outer ← IO.ofExcept (ResourceReservation.Binding.encode ⟨inner, #[⟨"cpu", 1⟩]⟩)
  let call : Call := ⟨⟨1, 1⟩, 8, ⟨4, none, outer⟩⟩
  let (a, journalA, id) ← prepare sql db call
  let (b, journalB, second) ← prepare sql other call
  let some grant ← WorkerDispatch.current a.authority call.key | throw (IO.userError "missing dispatch")
  expect (id.history != second.history && id.scope != second.scope &&
    (← b.authority.dispatch call.key) == some grant.handle.dispatch) "fixture requires equal grants on different histories"
  let .committed ← b.authority.resolve call.key 4 0 .succeeded | throw (IO.userError "missing second decision")
  let inspect := ReservationScope.observeSQLite sql db .named
  refuse (attach id b journalA inspect)
  refuse (attach id a journalB inspect)
  refuse (attach second b journalB inspect)
  let guarded ← Recovery.openNamedSQLite sql db a.authority.lineage (some id.scope)
  let valid ← attach id a guarded inspect
  let requests ← IO.mkRef (#[] : Array String)
  let transport : WorkerDispatch.ScopedTransport := ⟨fun scope handle command => do
    requests.modify (·.push scope)
    unless handle == grant.handle do return .error .scopeRejected
    match command with
    | .bind => return .ok (.binding .bound)
    | .observe => return .ok (.observation (some ⟨.active, none⟩))
    | _ => return .error .scopeRejected⟩
  refuse (advance valid transport call 1)
  expect (← requests.get).isEmpty "wrong assignment reached worker"
  advance valid transport call 0
  expect ((← requests.get) == #[id.scope, id.scope]) "command did not use the pinned worker scope"
  requests.set #[]
  -- Change the route between bind and observe on the same reservation lineage.
  let swapped : WorkerDispatch.ScopedTransport := ⟨fun scope handle command => do
    let result ← transport.send scope handle command
    if let .error cause ← (SQLiteHistory.query sql db
        "UPDATE hydra_resource_worker_scope SET identity = randomblob(32);").toBaseIO then
      return .error (.unobserved cause)
    return result⟩
  refuse (advance valid swapped call 0)
  expect ((← requests.get) == #[id.scope]) "a later command escaped the original activation"
  let .unavailable ← guarded.retire call.key grant.handle.dispatch
    | throw (IO.userError "retired after a change of worker scope")
  requests.set #[]
  let cfg := dir / "config.json"
  let configure := fun (exe ledger : System.FilePath) =>
    IO.FS.writeFile cfg (Json.mkObj [("sqlite", toJson exe.toString), ("ledger", toJson ledger.toString),
      ("pool", toJson "fixture"), ("resourceLimits", toJson limits),
      ("realizationWorkers", toJson #[Json.mkObj [("claimant", toJson "4"),
        ("host", toJson "127.0.0.1"), ("port", toJson 1)]])]).compress
  -- The SQLite consumer opens both handles together. Check that it observes
  -- a fresh activation between bind and observe even within one grant.
  configure sql db
  let current ← ReservationScope.readNamedSQLite sql db
  runFile cfg 0 100 true (fun _ => transport)
  expect ((← requests.get) == #[current, current]) "SQLite consumer missed the active scope"
  requests.set #[]
  refuse (runFile cfg 0 100 true (fun _ => swapped))
  expect ((← requests.get) == #[current] && (← ReservationScope.readNamedSQLite sql db) != current)
    "SQLite consumer failed to stop after the activation changed"
  requests.set #[]
  -- Swap the path immediately after reading the route and history together.
  run link #["-s", db.toString, aliasFile.toString]
  let swap := dir / "swap"
  let some bin := (System.FilePath.mk link).parent | throw (IO.userError "expected an absolute ln path")
  IO.FS.writeFile swap s!"#!{bash}\nset -eu\n'{sql}' \"$@\"\ncase \"$*\" in\n*hydra_resource_worker_scope*) '{link}' -sfn '{other}' '{aliasFile}' ;;\nesac\n"
  run (bin / "chmod").toString #["+x", swap.toString]
  configure swap aliasFile
  refuse (runFile cfg 0 100 true (fun _ => transport))
  expect ((← ReservationScope.readNamedSQLite sql aliasFile) == second.scope) "startup swap did not occur"
  expect (← requests.get).isEmpty "the startup swap reached a worker"
  for (store, journal) in #[(a, journalA), (b, journalB)] do
    expect ((← store.authority.held) == #[(call.key, 0)]) "mixed ledger lost a hold"
    let .unrecorded ← journal.read call.key grant.handle.dispatch
      | throw (IO.userError "mixed ledger retired launch permission")
  -- An unchanged activation still allows the intended terminal retirement.
  let validB ← Recovery.openNamedSQLite sql other b.authority.lineage (some second.scope)
  let .unused ← validB.retire call.key grant.handle.dispatch
    | throw (IO.userError "the correct named scope could not retire a terminal hold")
  let .retiredUnused ← journalB.read call.key grant.handle.dispatch
    | throw (IO.userError "retirement was not durable")
  let .unrecorded ← journalA.read call.key grant.handle.dispatch
    | throw (IO.userError "terminal retirement crossed histories")
