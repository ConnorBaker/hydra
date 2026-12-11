import Hydra.Agent.Grpc
import Hydra.Completion.ReservedSQLite

open Hydra.Agent.Grpc Hydra.Completion

private def expect [DecidableEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual = expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

private def running : DispatchHandle := ⟨⟨11, 0⟩, ⟨14, 17, 0, "gated"⟩⟩
private def unused : DispatchHandle := ⟨⟨12, 0⟩, ⟨15, 17, 0, "gated"⟩⟩
private def contender : DispatchHandle := ⟨⟨13, 0⟩, ⟨16, 17, 0, "gated"⟩⟩

private def grant (ledger : ReservedStore) (handle : DispatchHandle) : IO Hydra.ReservedGrant.Result :=
  ledger.grant handle.key handle.dispatch.operation
    ⟨handle.dispatch.claimant, none, handle.dispatch.descriptor⟩

private def expectHeld (ledger : ReservedStore) (expected : Array DispatchHandle) : IO Unit := do
  let observed ← ledger.held
  unless observed.size == expected.size && expected.all (fun handle =>
      observed.contains (handle.key, handle.dispatch.assignment)) do
    throw (IO.userError s!"unexpected held assignments: {repr observed}")

private def seed (ledger : ReservedStore) : IO Unit := do
  for handle in [running, unused, contender] do ledger.reserve handle.key
  for handle in [running, unused] do
    expect "reserve and grant original worker work" (← grant ledger handle) (.grant (.recorded (.granted 0)))
  expectHeld ledger #[running, unused]

private def command (channel : _root_.Grpc.Channel) (handle : DispatchHandle)
    (operation : Command) : IO Reply := do
  match ← callOn channel ⟨handle, operation⟩ with
  | .ok reply => return reply
  | .error (.transport cause) => throw cause
  | .error (.status status) => throw (IO.userError status.message)
  | .error (.invalidRequest reason) | .error (.invalidReply reason) => throw (IO.userError reason)

private def startOriginal (channel : _root_.Grpc.Channel) : IO Unit := do
  expect "bind the unused permit" (← command channel unused .bind) (.binding .bound)
  expect "revoke before any start" (← command channel unused .revoke) (.phase (some .quiescent))
  expect "bind the running permit" (← command channel running .bind) (.binding .bound)
  expect "start the gated external build" (← command channel running .start) (.start .started)
  expect "exact start replay on the live worker" (← command channel running .start) (.start .existing)

private def recover (ledger : ReservedStore) (channel : _root_.Grpc.Channel) : IO Unit := do
  expectHeld ledger #[running, unused]
  expect "replacement cannot bind a claimed permit"
    (← command channel running .bind) (.binding .unavailable)
  expect "replacement cannot repeat the physical launch"
    (← command channel running .start) (.start .unavailable)
  expect "missing process-local entry cannot revoke an active launch to quiescence"
    (← command channel running .revoke) (.phase none)
  expect "replacement cannot infer quiescence"
    (← command channel running .confirmQuiescence) (.phase none)
  expect "replacement cannot settle an unobserved execution"
    (← command channel running .settle) (.settlement .unknown)
  expectHeld ledger #[running, unused]
  expect "contender still sees full physical capacity" (← grant ledger contender) .reservationRefused

  expect "unused retired permit can recover its exact binding"
    (← command channel unused .bind) (.binding .bound)
  expect "recovered retirement cannot start" (← command channel unused .start) (.start .unavailable)
  expect "settle only the retired unused permit" (← command channel unused .settle)
    (.settlement (.settled true))
  expect "exact retirement settlement replays" (← command channel unused .settle)
    (.settlement (.settled false))
  expectHeld ledger #[running]
  expect "contender can use the released slot" (← grant ledger contender) (.grant (.recorded (.granted 0)))
  expectHeld ledger #[running, contender]

private def verifyAfterExit (ledger : ReservedStore) (channel : _root_.Grpc.Channel) : IO Unit := do
  expect "the worker has no attestation just because its old client has vanished"
    (← command channel running .confirmQuiescence) (.phase none)
  expect "a build completing in the external daemon does not settle its hold"
    (← command channel running .settle) (.settlement .unknown)
  expectHeld ledger #[running, contender]

private def withWorker (portText : String) (run : _root_.Grpc.Channel → IO Unit) : IO Unit := do
  let some port := portText.toNat? | throw (IO.userError "expected an IPv4 TCP port")
  let channel ← _root_.Grpc.Channel.connectH2c "127.0.0.1" port.toUInt16
  try run channel finally _root_.Grpc.Channel.close channel

private def openLedger (sqlite path pool : String) : IO ReservedStore :=
  ReservedSQLite.openStore sqlite path pool 2

def main : List String → IO Unit
  | ["seed", sqlite, path, pool] => do
    let ledger ← openLedger sqlite path pool
    seed ledger
  | ["start", port] => withWorker port startOriginal
  | ["recover", port, sqlite, path, pool] => do
    let ledger ← openLedger sqlite path pool
    withWorker port (recover ledger)
  | ["verify-exit", port, sqlite, path, pool] => do
    let ledger ← openLedger sqlite path pool
    withWorker port (verifyAfterExit ledger)
  | _ => throw (IO.userError "expected seed, start, recover, or verify-exit")
