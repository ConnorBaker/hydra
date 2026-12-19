module

public import HydraElasticityScheduler.WarmPool.Settings
public import HydraElasticityRuntime.WarmPool.Command
public import HydraElasticityFiles.WarmPool.Pressure

/-! Validate Kubernetes providers before opening the configured ledger. -/

namespace Hydra.Controller.WarmPool

private def Settings.prepare (settings : Settings) (history scope program : String) :
    IO Prepared := do
  let sources := Pressure.fileSources (settings.pressure.getD #[])
  let roster ← settings.workers.mapM fun target => do
    let provider ← Kubernetes.provider settings.kubernetes history scope target
    let link := (sources target.claimant).map Prod.fst
    return (⟨⟨target.claimant, target.baseline⟩, target.name, provider, link⟩ : Fleet.Descriptor)
  return ⟨program, roster, fun standby => ((sources standby).map Prod.snd).getD (pure none)⟩

/-- Inspect the original provider roster without taking ownership. -/
public def inspectPrepared (storage : Storage) (settings : Settings) (wireHistory scope : String)
    (program : String := "hydra-scheduler") : IO UInt32 := do
  (← settings.prepare wireHistory scope program).inspect storage

/-- Validate every provider before enrollment. A deployment that orders
replica writes by epoch must install all its writers before any lane starts.
An incomplete installation or unusable ledger ends this invocation. -/
public def runPrepared (storage : Storage) (settings : Settings) (wireHistory scope : String)
    (once : Bool) (takeover : Option (Scaler → IO (Array Provider)) := none)
    (program : String := "hydra-scheduler") : IO UInt32 := do
  let prepared ← settings.prepare wireHistory scope program
  let scaler ← storage.openScaler
  let roster ← match takeover with
    | none => pure prepared.roster
    | some install => do
      let providers ← install scaler
      unless providers.size == prepared.roster.size do
        throw (IO.userError "incomplete warm pool provider takeover")
      pure <| prepared.roster.zipWith (fun worker provider => { worker with provider }) providers
  let active := { prepared with roster }
  active.run scaler settings.parallelism settings.graceMs settings.intervalMs once

end Hydra.Controller.WarmPool
