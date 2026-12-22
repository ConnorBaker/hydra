module

public import HydraNixExecution.LaunchScope.InputRetention.Managed
public import HydraWorker.NamedAuthority
import all HydraNixExecution.LaunchScope.InputRetention.Managed
import HydraWorkerFilesystem.ExecutionBoundary

namespace Hydra.Agent.LaunchScope.Preparation

open Lean Hydra.Agent.Recovery
open Hydra.Agent.Control (DispatchHandle)

namespace InputRetention

/-- Retry one immutable attachment under its original checked route.
The caller opens the writer with the same protected history, fleet and
claimant as the worker. No launch or settlement operation is invoked. -/
public def retry (directory nix : System.FilePath) (profile : ProvisionedScope)
    (route : NamedAuthority.Route) (nativeHistory : String) (journal : Journal UInt64 UInt64 String)
    (cursor : ManagedCursor) : IO Store.Retention.Cleanup := do
  unless retainsLocalInputs profile do
    throw (IO.userError "expected a profile that retains local inputs")
  let some lineage := journal.lineage | throw (IO.userError "missing launch history")
  unless lineage.identity == nativeHistory do throw (IO.userError "wrong native launch history")
  let ledger := some (lineage.domain, route.history)
  let boundary ← ExecutionBoundary.Boundary.reopen directory
  boundary.requireLedger ledger
  unless ← (directory / "inputs").isDir do return .missing
  let (registry, authority) ← localRegistry directory nix profile.launch
  let key := s!"{cursor.key.request}-{cursor.key.generation}-{cursor.assignment}"
  let some (bytes, root) ← registry.tryReadSingleAttachment key | return .missing
  let json ← IO.ofExcept (Json.parse bytes)
  let operation ← IO.ofExcept (json.getObjValAs? UInt64 "operation")
  let descriptor ← IO.ofExcept (json.getObjValAs? String "descriptor")
  let h : DispatchHandle := ⟨cursor.key, operation, route.claimant, cursor.assignment, descriptor⟩
  let id := boundary.identity ⟨h.key, h.dispatch⟩
  unless id.occurrence == key && encode route.history route.scope id h == bytes do return .mismatch
  let ⟨expected, _⟩ ← IO.ofExcept (resolve profile.launch (← IO.ofExcept (work h)))
  unless root.path == expected.derivationPath do return .mismatch
  lineage.verify
  unless ← finished journal h id do throw (IO.userError "input use is not confirmed closed")
  boundary.requireLedger ledger
  authority.tryReleaseAttached key bytes

end InputRetention
end Hydra.Agent.LaunchScope.Preparation
