module

import HydraDirectoryScheduler.ExecutorDirectory.Admission
import HydraDirectoryScheduler.ExecutorDirectory.Command
import HydraElasticityKubernetes.Directory.ExecutorDirectory
import HydraElasticityScheduler.WarmPool.Config

/-! Refresh one enrolled worker from its pinned Deployment without acquiring the scaler or a launch permit. -/

namespace Hydra.Controller.ExecutorDirectory.Kubernetes.Command

open Lean

/-- Validate the exact read used by refresh. A separate preflight read
could miss a route change just before the comparison revision is chosen. -/
private def checked (provider : Provider Address) (role : Role) (expected : Address) :
    Provider Address :=
  { provider with read := do
      let snapshot ← provider.read
      if let some entry := snapshot.lookup role then
        unless entry.route = expected do
          throw (IO.userError "executor directory route differs from configured Service")
      return snapshot }

/-- Refresh the observed instance at a fixed route. A cold worker keeps
its enrollment so that a charge can still trigger its activation. -/
public def runFile (queue pool : System.FilePath) (owner : String) : IO UInt32 := do
  let claimant ← IO.ofExcept (ExecutorDirectory.Command.claimant owner)
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile queue))
  let some psql ← IO.ofExcept (Admission.psql json)
    | throw (IO.userError "expected executorDirectory.psql")
  let role := Role.realization claimant
  let fixed ← IO.ofExcept (Admission.roster json)
  let some expected := fixed[role]? | throw (IO.userError "missing realization route")
  let config ← IO.ofExcept (fromJson? (α := DurableQueue.Config) json)
  let id ← DurableQueue.Pins.read config
  let (cluster, target) ← WarmPool.readTarget pool config.ledger id.history id.scope claimant
  let directory ← Postgres.openProvider psql id
  let result ← refresh cluster id target (checked directory role expected)
  let answer ← match result with
    | .disabled => pure (Json.mkObj [("status", "disabled")])
    | .unavailable => pure (Json.mkObj [("status", "unavailable")])
    | .conflict => throw (IO.userError "executor directory changed, retry the observation")
    | .ready worker route => pure (Json.mkObj [("status", "ready"), ("instance", toJson worker.text),
        ("host", toJson route.host), ("port", toJson route.port)])
  IO.println answer.compress
  return 0

end Hydra.Controller.ExecutorDirectory.Kubernetes.Command
