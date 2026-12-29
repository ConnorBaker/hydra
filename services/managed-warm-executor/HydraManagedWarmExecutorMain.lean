module

import HydraFoundation.Cli
import HydraManagedBuild.NixExecutionBoundary.Build
import HydraNixExecution.NixExecutionBoundary.Admitted
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorkerRpc.NamedAuthority.ManagedAdmission

open Hydra.Agent

private def usage : String :=
  "usage: hydra-managed-warm-executor --execute-managed-warm-nix REQUEST\n" ++
  "       hydra-managed-warm-executor --execute-scoped-warm-nix REQUEST\n" ++
  "       hydra-managed-warm-executor --init-managed-nix DIRECTORY"

private def executeWarm (manager : NixExecutionBoundary.ProcessManager) (request : String) : IO UInt32 := do
  match ← NixExecutionBoundary.Admitted.execute request (fun host port timeoutMs =>
      NamedAuthority.ManagedAdmission.Grpc.client ⟨host, port, timeoutMs⟩) manager with
  | .completed report => IO.print report *> pure 0
  | .retryPendingRoute => throw (IO.userError "instance-bound admission cannot request a route retry")

private def parseArgs : List String → Except String (IO UInt32)
  | ["--init-managed-nix", directory] => .ok do
    discard <| ExecutionBoundary.Boundary.openNew directory
    return 0
  | ["--execute-managed-warm-nix", request] => .ok (executeWarm .systemd request)
  | ["--execute-scoped-warm-nix", request] => .ok (executeWarm .scoped request)
  | [_, _] => Hydra.Cli.failUsage usage
  | args => do
    let some command := NixExecutionBoundary.buildHelper? args | Hydra.Cli.failUsage usage
    return do
      IO.print (Lean.toJson (← command)).compress
      return 0

public def main : List String → IO UInt32 :=
  Hydra.Cli.dispatch usage parseArgs id
