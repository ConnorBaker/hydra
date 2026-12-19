module

public import HydraElasticityScheduler.WarmPool.Settings
import HydraFoundation.Config
import HydraWorker.ReservationScope.Core

/-! The directory observer and the SQLite scheduler read the same flat file.
Only the scheduler service resolves executables and opens storage. -/

namespace Hydra.Controller.WarmPool

open Lean

/-- File binding shared by the scheduler and its directory observer. -/
public structure Config where
  /-- Optional path to the SQLite client. -/
  sqlite : Option System.FilePath
  /-- Retained SQLite ledger path. -/
  ledger : System.FilePath
  /-- Expected ledger identity. -/
  history : String
  /-- Expected activation scope. -/
  scope : String
  /-- Provider and controller settings. -/
  settings : Settings

/-- Read the original SQLite command format, also used by the directory
observer to check the scheduler's retained binding. -/
public def parseConfig (json : Json) : Except String Config :=
  Hydra.Config.decodeObj json fun obj =>
    let allowed := Hydra.Config.rejectUnknownFields obj
      #["sqlite", "ledger", "history", "scope", "parallelism", "intervalMs", "graceMs",
        "kubernetes", "workers", "pressure"]
    let scopeAndHistory :=
      (Prod.mk <$>
          Hydra.Config.field (α := String) obj "history" <*>
          Hydra.Config.field (α := String) obj "scope").andThen fun (history, scope) =>
        Hydra.Config.Validate.ensure
          (Agent.ReservationScope.valid history && Agent.ReservationScope.valid scope)
          "expected retained warm pool history and scope"
          (history, scope)
    allowed *>
      ((fun sqlite ledger (history, scope) settings => ⟨sqlite, ledger, history, scope, settings⟩) <$>
        Hydra.Config.optField (α := System.FilePath) obj "sqlite" <*>
        Hydra.Config.field (α := System.FilePath) obj "ledger" <*>
        scopeAndHistory <*>
        Hydra.Config.Validate.ofExcept (parseSettings json))

/-- Select one pinned Kubernetes target for an independent observer.
Parsing the scaler configuration acquires no epoch and opens no gates. -/
public def readTarget (file ledger : System.FilePath) (history scope : String) (claimant : UInt64) :
    IO (Kubernetes.Config × Kubernetes.Target) := do
  let config ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind parseConfig)
  unless config.ledger == ledger && config.history == history && config.scope == scope do
    throw (IO.userError "warm pool does not match the named queue")
  let some target := config.settings.workers.find? (·.claimant == claimant)
    | throw (IO.userError "expected a configured warm pool claimant")
  return (config.settings.kubernetes, target)

end Hydra.Controller.WarmPool
