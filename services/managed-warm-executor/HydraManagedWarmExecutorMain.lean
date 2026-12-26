module

import HydraFoundation.Cli
import HydraFoundationIo.ServiceCli
import HydraManagedBuild.NixExecutionBoundary.Build
import HydraNixExecution.NixExecutionBoundary.Admitted
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorkerRpc.NamedAuthority.ManagedAdmission

open Hydra.Agent

private def usage : String :=
  "usage: hydra-managed-warm-executor --execute-managed-warm-nix REQUEST\n" ++
  "       hydra-managed-warm-executor --execute-scoped-warm-nix REQUEST\n" ++
  "       hydra-managed-warm-executor --init-managed-nix DIRECTORY"

private inductive ExecutorCommand where
  | initManagedNix (directory : String)
  | executeWarm (manager : NixExecutionBoundary.ProcessManager) (request : String)
  | buildHelper (command : IO NixExecutionBoundary.CommandExit)

private def parseArgs : List String → Except String ExecutorCommand
  | ["--init-managed-nix", directory] => .ok (.initManagedNix directory)
  | ["--execute-managed-warm-nix", request] => .ok (.executeWarm .systemd request)
  | ["--execute-scoped-warm-nix", request] => .ok (.executeWarm .scoped request)
  | [_, _] => Hydra.Cli.failUsage usage
  | args =>
    match NixExecutionBoundary.buildHelper? args with
    | some command => .ok (.buildHelper command)
    | none => Hydra.Cli.failUsage usage

private def execute : ExecutorCommand → IO UInt32
  | .initManagedNix directory => do
    let path : System.FilePath :=
      match Cli.ParseableType.parse? (τ := Hydra.ServiceCli.SafeAbsPath) directory with
      | some p => p.path
      | none => directory
    discard <| ExecutionBoundary.Boundary.openNew path
    return 0
  | .executeWarm manager request => do
    match ← NixExecutionBoundary.Admitted.execute request (fun host port timeoutMs =>
        NamedAuthority.ManagedAdmission.Grpc.client ⟨host, port, timeoutMs⟩) manager with
    | .completed report => IO.print report *> pure 0
    | .retryPendingRoute => throw (IO.userError "instance-bound admission cannot request a route retry")
  | .buildHelper command => do
    IO.print (Lean.toJson (← command)).compress
    return 0

public def main : List String → IO UInt32 :=
  Hydra.Cli.dispatch usage parseArgs execute
