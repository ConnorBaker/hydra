import HydraWorkerRpc.Grpc
import HydraWorker.LaunchDescriptor.Core
import HydraCompletionSQLite.Reserved
import HydraTransport.Grpc.Connection

namespace HydraKubernetesBuilderTest

open Hydra.Agent.Control (DispatchHandle)
open Hydra.Transport.Grpc (UnaryChannel)

open Hydra Agent.Grpc Completion

private def expect [DecidableEq α] [Repr α] (label : String) (actual expected : α) : IO Unit :=
  unless actual = expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

private def request (drv output : String) : IO DispatchHandle := do
  let descriptor ← IO.ofExcept <| Agent.LaunchDescriptor.encode {
    profile := "fixture"
    derivationPath := drv
    outputName := "out"
    outputPath := some output
    originStore := some "local"
    targetStore := some "local"
    storeDir := some "/nix/store" }
  return ⟨⟨41, 0⟩, ⟨9, 0, 0, descriptor⟩⟩

private def seed (sqlite path pool drv output : String) : IO Unit := do
  let handle ← request drv output
  let ledger ← ReservedSQLite.openStore sqlite path pool 1
  ledger.reserve handle.key
  expect "initial grant" (← ledger.grant handle.key handle.dispatch.operation
    ⟨handle.dispatch.claimant, none, handle.dispatch.descriptor⟩)
    (.grant (.recorded (.granted 0)))

private def command (channel : UnaryChannel) (handle : DispatchHandle) (op : Command) : IO Reply := do
  match ← callOn channel ⟨handle, op⟩ with
  | .ok reply => return reply
  | .error (.transport cause) => throw cause
  | .error (.status status) => throw (IO.userError status.message)
  | .error (.invalidReply reason) | .error (.invalidRequest reason) => throw (IO.userError reason)

private def observe (channel : UnaryChannel) (handle : DispatchHandle) : IO Evidence := do
  for _ in [:600] do
    match ← command channel handle .observe with
    | .observation (some ⟨_, some (.ok result)⟩) => return result
    | .observation (some ⟨_, none⟩) => IO.sleep 50
    | _ => throw (IO.userError "the worker did not produce the exact requested output")
  throw (IO.userError "timed out observing the native worker")

private def exercise (mode host : String) (port : UInt16) (drv output : String) : IO Unit := do
  let handle ← request drv output
  UnaryChannel.withH2c host port fun channel => do
    if mode == "wrong" then
      let .error (.status status) ← callOn channel ⟨handle, .bind⟩
        | throw (IO.userError "the other worker accepted a profile for different work")
      unless status.code == .notFound do
        throw (IO.userError "the other worker did not reject the exact selection")
      return
    let call := command channel handle
    expect "bind from the Kubernetes Service" (← call .bind) (.binding .bound)
    if mode == "start" then
      expect "launch the exact grant" (← call .start) (.start .started)
      expect "repeat the same start" (← call .start) (.start .existing)
      return
    if mode == "busy" || mode == "recovered" then
      if mode == "recovered" then
        expect "replacement has no local action or fresh permission" (← call .start) (.start .unavailable)
      expect "no result before the whole action joins" (← call .observe)
        (.observation (some ⟨.active, none⟩))
      expect "unjoined cgroup stays active" (← call .confirmQuiescence) (.phase (some .active))
      expect "live descendant keeps the hold" (← call .settle) (.settlement .busy)
      return
    let result ← observe channel handle
    expect "check the exact result" result ⟨drv, "out", output⟩
    expect "record logical completion" (← call (.complete result)) (.completion (.decided .committed))
    unless (← call .confirmQuiescence) ∈ [.phase (some .quiescent), .phase (some .settled)] do
      throw (IO.userError "the managed worker did not confirm whole-attempt evidence")
    let .settlement (.settled _) ← call .settle
      | throw (IO.userError "the managed worker did not settle the exact reservation")
    expect "replay released grant" (← call .start) (.start .unavailable)

def run : List String → IO Unit
  | ["descriptor", drv, output] => do
    IO.print (← request drv output).dispatch.descriptor
  | ["seed", sqlite, path, pool, drv, output] => seed sqlite path pool drv output
  | [mode, host, port, drv, output] => do
    unless mode ∈ ["start", "busy", "recovered", "finish", "wrong"] do throw (IO.userError "invalid worker fixture mode")
    let some port := port.toNat? | throw (IO.userError "expected the worker TCP port")
    exercise mode host port.toUInt16 drv output
  | _ => throw (IO.userError "expected a local seed or remote worker command")

end HydraKubernetesBuilderTest
