import Grpc
import HydraWorkerRpc.Grpc
import HydraNixExecutionRecovery.Boundary
import HydraWorker.LaunchDescriptor.Core

open Hydra.Agent.Control (DispatchHandle)
open Lean (Json toJson)
open Hydra.Agent.Grpc Hydra.Completion

private def pool := "detached-worker"
private def output : Evidence := ⟨"/nix/store/selected.drv", "out", "/nix/store/expected"⟩

private def expect [DecidableEq α] [Repr α] (expected actual : α) : IO Unit := do
  unless actual = expected do
    throw (IO.userError s!"expected {repr expected}, got {repr actual}")

private def call (channel : Hydra.Transport.Grpc.UnaryChannel) (handle : DispatchHandle)
    (command : Command) : IO Reply := do
  match ← callOn channel ⟨handle, command⟩ with
  | .ok reply => return reply
  | .error (.transport cause) => throw cause
  | .error (.status status) => throw (IO.userError status.message)
  | .error (.invalidRequest reason) | .error (.invalidReply reason) => throw (IO.userError reason)

private def connect (port : UInt16) : Nat → IO _root_.Grpc.Channel
  | 0 => throw (IO.userError "managed PostgreSQL worker did not start")
  | n + 1 => do
    try _root_.Grpc.Channel.connectH2c "127.0.0.1" port
    catch _ =>
      IO.sleep 50
      connect port n

private def awaitResult (channel : Hydra.Transport.Grpc.UnaryChannel) (handle : DispatchHandle) :
    Nat → IO Evidence
  | 0 => throw (IO.userError "detached PostgreSQL executor did not return a checked result")
  | n + 1 => do
    match ← call channel handle .observe with
    | .observation (some ⟨_, some (.ok result)⟩) => return result
    | .observation (some ⟨_, some (.error _)⟩) =>
      throw (IO.userError "detached executor did not check the managed result")
    | _ =>
      IO.sleep 50
      awaitResult channel handle n

private def exercise (service : Hydra.Agent.RecoveryPostgres.Service) (worker nix systemd root : System.FilePath)
    (port : UInt16) : IO Unit := do
  let boundary := root / "managed-postgres-boundary"
  discard <| Hydra.Agent.ExecutionBoundary.Boundary.openNew boundary
  let descriptor ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"gated", output.derivationPath, output.outputName, some output.outputPath,
      some "/nix/store", some "local", some "local"⟩)
  let handle : DispatchHandle := ⟨⟨11, 0⟩, ⟨14, 17, 0, descriptor⟩⟩
  let config := Json.mkObj [
    ("nix", toJson nix), ("nixStore", toJson nix),
    ("ledger", Json.mkObj [
      ("backend", .str "postgres"), ("executable", toJson service.psql),
      ("pool", .str pool), ("slots", toJson (1 : Nat)), ("durableLaunches", .bool true),
      ("postgres", Json.mkObj [("service", .str service.name), ("serviceFile", toJson service.serviceFile)])]),
    ("managedNix", Json.mkObj [("directory", toJson boundary), ("systemdRun", toJson systemd)]),
    ("profiles", Json.arr #[Json.mkObj [
      ("key", .str "gated"), ("originStore", .str "local"), ("targetStore", .str "local"),
      ("derivationPath", .str output.derivationPath), ("outputName", .str output.outputName),
      ("outputPath", .str output.outputPath)]])]
  let file := root / "managed-postgres-worker.json"
  IO.FS.writeFile file config.compress
  let (store, _) ← Hydra.Agent.RecoveryPostgres.openService service pool 1
  store.reserve handle.key
  expect (.grant (.recorded (.granted handle.dispatch.assignment)))
    (← store.grant handle.key handle.dispatch.operation ⟨handle.dispatch.claimant, none, handle.dispatch.descriptor⟩)
  let server ← IO.Process.spawn {
    cmd := worker.toString, args := #[file.toString, s!"127.0.0.1:{port}"],
    env := #[("PGHOST", some "/no-such-postgres-socket"), ("PGDATABASE", some "unrelated"),
      ("PGSERVICEFILE", some "/no-such-postgres-service"), ("PGPASSWORD", some "synthetic-unrelated-password")]
  }
  try
    let owner ← connect port 160
    try
      let channel : Hydra.Transport.Grpc.UnaryChannel := ⟨← owner.get, owner.host⟩
      expect (.binding .bound) (← call channel handle .bind)
      expect (.start .started) (← call channel handle .start)
      expect output (← awaitResult channel handle 160)
      expect (.start .existing) (← call channel handle .start)
      let some _ ← Hydra.Agent.RecoveryPostgres.readClaim service pool 1 handle
        | throw (IO.userError "detached worker lost its exact claim")
      let other ← Hydra.Agent.RecoveryPostgres.readClaim service "other-pool" 1 handle
      expect true other.isNone
      expect (.completion (.decided .committed)) (← call channel handle (.complete output))
      expect (.phase (some .quiescent)) (← call channel handle .confirmQuiescence)
      expect (.settlement (.settled true)) (← call channel handle .settle)
      expect #[] (← store.held)
    finally
      _root_.Grpc.Channel.close owner
  finally
    server.kill
    discard <| server.wait
  IO.println "Managed PostgreSQL worker completed and settled through its detached reader."

def main : List String → IO Unit
  | [psql, serviceFile, worker, nix, systemd, root, port] => do
    let some port := port.toNat? | throw (IO.userError "expected decimal worker port")
    exercise ⟨psql, serviceFile, "managed-worker"⟩ worker nix systemd root port.toUInt16
  | _ => throw (IO.userError "expected PSQL SERVICE_FILE WORKER NIX_FIXTURE SYSTEMD_FIXTURE ROOT PORT")
