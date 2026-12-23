import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRpc.Grpc
import HydraCompletionSQLite.Reserved
import HydraTransport.Grpc.Connection
import HydraWorker.LaunchDescriptor.Core

open Hydra.Transport.Grpc (UnaryChannel)

open Hydra.Agent.Grpc Hydra.Completion

private def expect [DecidableEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual = expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

private def waiting : Key := ⟨12, 0⟩

private def expectHeld (store : ReservedStore) (build : DispatchHandle) (expected : Bool) : IO Unit := do
  expect "retains exact capacity hold"
    ((← store.held).contains (build.key, build.dispatch.assignment)) expected

private def command (channel : UnaryChannel) (build : DispatchHandle) (operation : Command) : IO Reply := do
  match ← callOn channel ⟨build, operation⟩ with
  | .ok reply => return reply
  | .error (.transport cause) => throw cause
  | .error (.status status) => throw (IO.userError status.message)
  | .error (.invalidRequest reason) | .error (.invalidReply reason) => throw (IO.userError reason)

private def exercise (mode : String) (port : UInt16) (sqlite database pool drv output : String) : IO Unit := do
  let descriptor ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"gated", drv, "out", some output, some "/nix/store", some "local", some "local"⟩)
  let build : DispatchHandle := ⟨⟨11, 0⟩, ⟨14, 17, 0, descriptor⟩⟩
  let store ← ReservedSQLite.openStore sqlite database pool 1
  UnaryChannel.withH2c "127.0.0.1" port fun channel => do
    match mode with
    | "start" =>
      store.reserve build.key
      expect "reserve and grant" (← store.grant build.key build.dispatch.operation
        ⟨build.dispatch.claimant, none, build.dispatch.descriptor⟩)
        (.grant (.recorded (.granted build.dispatch.assignment)))
      expect "initial binding" (← command channel build .bind) (.binding .bound)
      expect "start durable occurrence" (← command channel build .start) (.start .started)
      expectHeld store build true
    | "retire-active" =>
      expect "record retirement while the active cgroup still owns capacity"
        (← command channel build .revoke) (.phase (some .active))
      let journal ← Hydra.Agent.Recovery.openSQLite sqlite database
      expect "retirement survives replacement" (← journal.read build.key build.dispatch) .retiredClaimed
      expectHeld store build true
    | "live" =>
      expect "replacement binds the same occurrence" (← command channel build .bind) (.binding .bound)
      expect "replacement does not start a second build" (← command channel build .start) (.start .unavailable)
      expect "no local result after replacement" (← command channel build .observe)
        (.observation (some ⟨.active, none⟩))
      expect "whole action is still live" (← command channel build .confirmQuiescence) (.phase (some .active))
      expect "live action cannot release capacity" (← command channel build .settle) (.settlement .busy)
      expectHeld store build true
    | "joined" =>
      let journal ← Hydra.Agent.Recovery.openSQLite sqlite database
      let some managed := journal.managed | throw (IO.userError "expected a managed launch journal")
      let some claim ← managed.read build.key build.dispatch
        | throw (IO.userError "missing exact managed claim")
      expect "persisted terminal observation" claim.quiescence (some "whole-action-joined")
      expect "automatic settlement did not resolve the logical result" (← store.read build.key) .pending
      expect "replacement preserves the exact settled binding" (← command channel build .bind) (.binding .bound)
      expect "settled work cannot relaunch" (← command channel build .start) (.start .unavailable)
      expect "settlement replay" (← command channel build .settle) (.settlement (.settled false))
      expectHeld store build false
    | "failed-running" =>
      expect "replacement finds exact claimed work" (← command channel build .bind) (.binding .bound)
      expect "replacement cannot start the claimed work" (← command channel build .start) (.start .unavailable)
      expect "still active without a recovered result" (← command channel build .observe)
        (.observation (some ⟨.active, none⟩))
      expect "settlement cannot retire active work" (← command channel build .settle) (.settlement .busy)
      let journal ← Hydra.Agent.Recovery.openSQLite sqlite database
      expect "has no retirement before the whole failed command drains"
        (← journal.read build.key build.dispatch) .claimed
      expect "an unconfirmed command leaves the logical outcome pending" (← store.read build.key) .pending
      expectHeld store build true
      store.reserve waiting
      expect "independent waiter cannot acquire the held capacity" (← store.grant waiting 0 ⟨17, none, descriptor⟩)
        .reservationRefused
    | "failed-reaped" =>
      let journal ← Hydra.Agent.Recovery.openSQLite sqlite database
      let some managed := journal.managed | throw (IO.userError "expected a managed launch journal")
      let some claim ← managed.read build.key build.dispatch
        | throw (IO.userError "missing exact managed claim")
      expect "persisted drain for failed command" claim.quiescence (some "whole-action-joined")
      expect "a failed command leaves the logical outcome pending" (← store.read build.key) .pending
      expect "original permit permanently retired" (← journal.read build.key build.dispatch) .retiredClaimed
      expect "replay recovers the same binding" (← command channel build .bind) (.binding .bound)
      expect "original permit cannot start again" (← command channel build .start) (.start .unavailable)
      expect "no result was recovered as success" (← command channel build .observe)
        (.observation (some ⟨.settled, none⟩))
      expect "exact settlement replay" (← command channel build .settle) (.settlement (.settled false))
      expectHeld store build false
      expect "independent waiter can retry and acquire the released slot" (← store.grant waiting 0 ⟨17, none, descriptor⟩)
        (.grant (.recorded (.granted 0)))
    | _ => throw (IO.userError "expected a managed Nix worker fixture mode")

def main : List String → IO Unit
  | [mode, port, sqlite, database, pool, drv, output] => do
    let some port := port.toNat? | throw (IO.userError "expected the worker TCP port")
    exercise mode port.toUInt16 sqlite database pool drv output
  | _ => throw (IO.userError "expected MODE PORT SQLITE DATABASE POOL DRV OUTPUT")
