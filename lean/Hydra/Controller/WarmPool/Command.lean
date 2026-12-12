module

import Hydra.Controller.WarmPool.Kubernetes
import Hydra.Controller.WarmPool.SQLite
import Hydra.Agent.ReservationScope.Core
import Hydra.Completion.SQLiteHistory

/-! The opt-in scheduler command for a single trusted warm pool operator. -/

namespace Hydra.Controller.WarmPool

open Lean

private structure Config where
  sqlite : Option System.FilePath := none
  ledger : System.FilePath
  history : String
  scope : String
  intervalMs : Nat
  graceMs : Nat
  kubernetes : Kubernetes.Config
  workers : Array Kubernetes.Target
  deriving FromJson

private def onlyFields (json : Json) (allowed : List String) : Except String Unit := do
  for (key, _) in ← json.getObj? do
    unless allowed.contains key do throw s!"unexpected warm pool field {key}"

private def parseConfig (json : Json) : Except String Config := do
  onlyFields json ["sqlite", "ledger", "history", "scope", "intervalMs", "graceMs", "kubernetes", "workers"]
  onlyFields (← json.getObjVal? "kubernetes") ["k3s", "kubectl", "kubeconfig", "namespace"]
  for worker in ← json.getObjValAs? (Array Json) "workers" do
    onlyFields worker ["name", "uid", "claimant", "baseline"]
  let config : Config ← fromJson? json
  unless Agent.ReservationScope.valid config.history && Agent.ReservationScope.valid config.scope do
    throw "expected retained warm pool history and scope"
  unless 0 < config.intervalMs && config.intervalMs < UInt32.size && 0 < config.graceMs do
    throw "expected a positive uint32 intervalMs and positive graceMs"
  let workers := config.workers.toList
  unless !workers.isEmpty && (workers.map (·.claimant)).Nodup &&
      (workers.map (·.name)).Nodup && (workers.map (·.uid)).Nodup do
    throw "expected a nonempty warm pool with distinct claimants, names and UIDs"
  return config

private def actionName : Action → String
  | .warming => "warming"
  | .activated => "activated"
  | .running => "running"
  | .waiting => "waiting"
  | .raced => "raced"
  | .scaledDown => "scaledDown"
  | .cold => "cold"

/-- The operator preserves a single writer, the same route and worker
bindings, and one continuous monotonic clock per process. Failed turns and
restarts discard idle evidence. A single sweep never waits for convergence. -/
public def runFile (file : System.FilePath) (once : Bool) : IO UInt32 := do
  let config ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind parseConfig)
  let some sqlite ← (match config.sqlite with
    | some path => pure (some path)
    | none => return (← IO.getEnv "HYDRA_SCHEDULER_SQLITE").map System.FilePath.mk)
    | throw (IO.userError "configure sqlite or set HYDRA_SCHEDULER_SQLITE")
  unless sqlite.isAbsolute && config.ledger.isAbsolute && !sqlite.toString.contains '\x00' &&
      !config.ledger.toString.contains '\x00' do
    throw (IO.userError "expected absolute sqlite and ledger paths")
  let providers ← config.workers.mapM (Kubernetes.provider config.kubernetes config.history config.scope)
  let lineage := Completion.SQLiteHistory.atIdentity "hydra_resource_reserved" config.history sqlite config.ledger
  let ledger ← SQLite.openLedger sqlite config.ledger lineage config.scope (config.workers.map (·.claimant))
  let mut idle : Array (Option Idle) := Array.replicate config.workers.size none
  repeat
    let mut next := #[]
    let mut failed := false
    for target in config.workers, provider in providers, since in idle do
      let worker : Worker := ⟨target.claimant, target.baseline⟩
      match ← (reconcile ledger provider config.graceMs IO.monoMsNow worker since).toBaseIO with
      | .error error =>
        IO.eprintln s!"hydra-scheduler: warm-pool {target.name}: {error}"
        failed := true
        next := next.push none
      | .ok (sample, action) =>
        IO.println (Json.mkObj [("claimant", toJson target.claimant), ("name", toJson target.name),
          ("action", toJson (actionName action))]).compress
        next := next.push sample
    if once then return if failed then 1 else 0
    idle := next
    IO.sleep config.intervalMs.toUInt32

end Hydra.Controller.WarmPool
