module

public import HydraNixExecution.NixExecutionBoundary.Core
import HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraNixExecution.NixExecutionBoundary.Core

/-! An instance-bound named launch uses its original admission port. The
shared local boundary decides whether this occurrence can enter. -/

namespace Hydra.Agent.NixExecutionBoundary.Admitted

open Lean Hydra.Completion
open Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary

/-- Keep the constructor and field names stable for retained handoffs. -/
public inductive Ledger where
  /-- The pinned history and scope for this claimant's admission listener. -/
  | remoteNamed (history scope : String) (claimant : UInt64) (host : String) (port timeoutMs : Nat)
  deriving FromJson, ToJson

public abbrev Configuration := ExecutionConfig Ledger

private def operations (read : RemoteReader) : LedgerOperations Ledger where
  validate
    | .remoteNamed history scope _ host port timeoutMs =>
      validateNamedRoute history scope host port timeoutMs
  pin
    | .remoteNamed history .. => fun boundary lineage => do
      let some expected := lineage | throw (IO.userError "missing remote launch authority")
      unless expected.domain == "hydra_resource_reserved" do
        throw (IO.userError "managed Nix execution requires the configured launch ledger domain")
      verifyNamedHistory history expected
      boundary.pinLedger lineage
  workDescriptor _ descriptor := (·.1) <$> LaunchDescriptor.NamedCapacity.interpret descriptor
  observe
    | .remoteNamed history scope claimant host port timeoutMs =>
      observeNamed read history scope claimant host port timeoutMs
  executorOptions _ := #[]

/-- Read back the original actor and occurrence before entering the local gate. -/
public def execute (request : String) (endpoint : AdmissionEndpoint)
    (manager : ProcessManager := .systemd) : IO ExecutionDisposition := do
  let json ← IO.ofExcept (Json.parse request)
  let admitted : AdmittedHandoff Ledger ← IO.ofExcept (fromJson? json)
  unless toJson admitted == json do throw (IO.userError "invalid instance-bound execution handoff")
  let worker ← IO.ofExcept (WorkerInstance.parse admitted.workerInstance)
  let rooted := admitted.execution
  executeWith (toJson rooted).compress (operations (admittedRead worker rooted.handoff.identity endpoint)) manager

/-- Configure the detached command and retained result reader after the
original supervisor acquired the claim. -/
public def openExecution (config : Configuration) (resolve : String → IO NixSelection)
    (worker : WorkerInstance) (manager : ProcessManager := .systemd) :
    IO (ManagedExecution UInt64 UInt64 String Store.Realization.Bundle) :=
  openExecutionWith (operations fun _ _ _ _ _ _ _ =>
    throw (IO.userError "missing managed launch authority client")) config resolve true (some worker) manager

end Hydra.Agent.NixExecutionBoundary.Admitted
