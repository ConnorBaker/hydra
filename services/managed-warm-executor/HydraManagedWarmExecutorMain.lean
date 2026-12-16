import HydraManagedBuild.NixExecutionBoundary.Build
import HydraNixExecution.NixExecutionBoundary.Admitted
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorkerRpc.NamedAuthority.ManagedAdmission

open Hydra.Agent

private def usage : String :=
  "usage: hydra-managed-warm-executor --execute-managed-warm-nix REQUEST\n" ++
  "       hydra-managed-warm-executor --init-managed-nix DIRECTORY"

def main : List String → IO UInt32
  | ["--help"] | ["-h"] => IO.println usage *> pure 0
  | ["--init-managed-nix", directory] => do
    discard <| ExecutionBoundary.Boundary.openNew directory
    return 0
  | ["--execute-managed-warm-nix", request] => do
    match ← NixExecutionBoundary.Admitted.execute request fun host port timeoutMs =>
        NamedAuthority.ManagedAdmission.Grpc.client ⟨host, port, timeoutMs⟩ with
    | .completed report => IO.print report *> pure 0
    | .retryPendingRoute => throw (IO.userError "instance-bound admission cannot request a route retry")
  | args => do
    let some command := NixExecutionBoundary.buildHelper? args | throw (IO.userError usage)
    IO.print (Lean.toJson (← command)).compress
    return 0
