import HydraWorkerRpc.Grpc
import HydraCompletionSQLite.Reserved
import HydraCompletionSQLite.ResourceReserved
import HydraWorkerRecoverySQLite.Recovery
import HydraWorker.LaunchDescriptor.Core
import HydraTransport.Grpc.Connection

open Hydra.Agent.Control (DispatchHandle)
open Hydra.Transport.Grpc (UnaryChannel)

open Hydra.Agent.Grpc Hydra.Completion

private def expect [DecidableEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual = expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

private def handles (drv output : String) : IO (DispatchHandle × DispatchHandle × DispatchHandle) := do
  let descriptor ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"gated", drv, "out", some output, some "/nix/store", some "daemon", some "daemon"⟩)
  return (⟨⟨11, 0⟩, ⟨14, 17, 0, descriptor⟩⟩, ⟨⟨12, 0⟩, ⟨15, 17, 0, descriptor⟩⟩,
    ⟨⟨13, 0⟩, ⟨16, 17, 0, descriptor⟩⟩)

private def grant (ledger : ReservedStore) (handle : DispatchHandle) : IO Hydra.ReservedGrant.Result :=
  ledger.grant handle.key handle.dispatch.operation
    ⟨handle.dispatch.claimant, none, handle.dispatch.descriptor⟩

private def expectHeld (ledger : ReservedStore) (expected : Array DispatchHandle) : IO Unit := do
  let observed ← ledger.held
  unless observed.size == expected.size && expected.all (fun handle =>
      observed.contains (handle.key, handle.dispatch.assignment)) do
    throw (IO.userError s!"unexpected held assignments: {repr observed}")

private def seed (ledger : ReservedStore) (drv output : String) : IO Unit := do
  let (running, unused, contender) ← handles drv output
  for handle in [running, unused, contender] do ledger.reserve handle.key
  for handle in [running, unused] do
    expect "reserve and grant original worker work" (← grant ledger handle) (.grant (.recorded (.granted 0)))
  expectHeld ledger #[running, unused]

private def command (channel : UnaryChannel) (handle : DispatchHandle)
    (operation : Command) : IO Reply := do
  match ← callOn channel ⟨handle, operation⟩ with
  | .ok reply => return reply
  | .error (.transport cause) => throw cause
  | .error (.status status) => throw (IO.userError status.message)
  | .error (.invalidRequest reason) | .error (.invalidReply reason) => throw (IO.userError reason)

private def startOriginal (drv output : String) (channel : UnaryChannel) : IO Unit := do
  let (running, unused, _) ← handles drv output
  expect "bind the unused permit" (← command channel unused .bind) (.binding .bound)
  expect "revoke before any start" (← command channel unused .revoke) (.phase (some .quiescent))
  expect "bind the running permit" (← command channel running .bind) (.binding .bound)
  expect "start the gated external build" (← command channel running .start) (.start .started)
  expect "exact start replay on the live worker" (← command channel running .start) (.start .existing)

private def recover (ledger : ReservedStore) (drv output : String) (channel : UnaryChannel) : IO Unit := do
  let (running, unused, contender) ← handles drv output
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

private def verifyAfterExit (ledger : ReservedStore) (drv output : String) (channel : UnaryChannel) : IO Unit := do
  let (running, _, contender) ← handles drv output
  expect "the worker has no attestation just because its old client has vanished"
    (← command channel running .confirmQuiescence) (.phase none)
  expect "a build completing in the external daemon does not settle its hold"
    (← command channel running .settle) (.settlement .unknown)
  expectHeld ledger #[running, contender]

private def withWorker (portText : String) (run : UnaryChannel → IO Unit) : IO Unit := do
  let some port := portText.toNat? | throw (IO.userError "expected an IPv4 TCP port")
  UnaryChannel.withH2c "127.0.0.1" port.toUInt16 run

private def openLedger (sqlite path pool : String) : IO ReservedStore :=
  ReservedSQLite.openStore sqlite path pool 2

-- Two unused attempts, a consumed permission without exit evidence and
-- the current dispatch all compete for the same four units.
private def offline (sqlite path drv output : String) (seedPool : Bool) : IO Unit := do
  let store ← ResourceReservedSQLite.openStore sqlite path "offline" #[⟨"cpu", 4⟩]
  let ledger := store.authority
  let journal ← Hydra.Agent.Recovery.openNamedSQLite sqlite path ledger.lineage
  let launch ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"gated", drv, "out", some output, some "/nix/store", some "daemon", some "daemon"⟩)
  let one ← IO.ofExcept (ResourceReservation.Binding.encode ⟨launch, #[⟨"cpu", 1⟩]⟩)
  let two ← IO.ofExcept (ResourceReservation.Binding.encode ⟨launch, #[⟨"cpu", 2⟩]⟩)
  let key : Key := ⟨9223372036854775808, 0⟩
  let fresh : Key := ⟨key.request + 1, 0⟩
  let dispatch := fun (n : Nat) =>
    (⟨10 + n.toUInt64, 20 + n.toUInt64, n, one⟩ : GrantRecovery.Dispatch UInt64 UInt64 String)
  if seedPool then
    ledger.reserve key
    ledger.reserve fresh
    for n in [:4] do
      let d := dispatch n
      let previous := if n == 0 then none else some (n - 1)
      expect "successive named grant"
        (← ledger.grant key d.operation ⟨d.claimant, previous, one⟩) (.grant (.recorded (.granted n)))
      if n == 2 then expect "consume before takeover" (← journal.claim ⟨key, d⟩) .acquired
    expect "no space for fresh work" (← ledger.grant fresh 14 ⟨24, none, two⟩) .reservationRefused
  else
    for n in [:2] do
      expect "unused tombstone" (← journal.read ⟨key, (dispatch n)⟩) .retiredUnused
      expect "stale start cannot claim" (← journal.claim ⟨key, (dispatch n)⟩) .refused
    expect "new work can now use both units"
      (← ledger.grant fresh 14 ⟨24, none, two⟩) (.grant (.recorded (.granted 0)))
    expect "both other holds survive" ((← ledger.held).size) 3
  expect "replacement still current" (← ledger.dispatch key) (some (dispatch 3))
  expect "replacement never started" (← journal.read ⟨key, (dispatch 3)⟩) .unrecorded

def main : List String → IO Unit
  | ["seed-offline", sqlite, path, drv, output] => offline sqlite path drv output true
  | ["verify-offline", sqlite, path, drv, output] => offline sqlite path drv output false
  | ["seed", sqlite, path, pool, drv, output] => do
    let ledger ← openLedger sqlite path pool
    seed ledger drv output
  | ["start", port, drv, output] => withWorker port (startOriginal drv output)
  | ["recover", port, sqlite, path, pool, drv, output] => do
    let ledger ← openLedger sqlite path pool
    withWorker port (recover ledger drv output)
  | ["verify-exit", port, sqlite, path, pool, drv, output] => do
    let ledger ← openLedger sqlite path pool
    withWorker port (verifyAfterExit ledger drv output)
  | _ => throw (IO.userError "expected a worker recovery fixture phase")
