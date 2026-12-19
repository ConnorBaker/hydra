module

public import HydraDirectoryApi.ExecutorDirectory
public import HydraElasticityKubernetes.WarmPool
import HydraWorker.ReservationScope.Core

/-! Refresh the serving instance for an enrolled realization route.
Use one authorized observer per claimant with fenced handoff. Only the
directory changes. Leave scale and launch gates to their owners. -/

namespace Hydra.Controller.ExecutorDirectory.Kubernetes

open Hydra.Agent (WorkerInstance)
open WarmPool.Kubernetes

/-- Only a ready observation supplies a dispatch candidate. The launch
authority still checks the claimant, activation and serving instance. -/
public inductive Result (Route : Type) where
  | disabled
  | unavailable
  | conflict
  | ready (worker : WorkerInstance) (route : Route)

variable {Route : Type}

private def confirm (directory : Provider Route) (id : Identity) (role : Role)
    (revision : Nat) (entry : Entry Route) (worker : WorkerInstance) : IO Bool := do
  if entry.worker = worker then
    let current ← directory.read
    return decide (current.identity = id ∧ current.revision role = revision)
  directory.update id role revision (.register worker entry.route)

/-- Read the enrollment before querying Kubernetes. Recheck even an
unchanged UID after the query. On conflict or error repeat the entire
observation. A missing serving instance withholds this candidate without
changing enrollment. Never require a candidate to wake a cold worker. -/
public def refresh (config : Config) (id : Identity) (target : Target)
    (directory : Provider Route) : IO (Result Route) := do
  let role := Role.realization target.claimant
  let initial ← directory.read
  unless initial.identity = id ∧ Hydra.Agent.ReservationScope.valid id.history ∧
      Hydra.Agent.ReservationScope.valid id.scope do
    throw (IO.userError "wrong executor directory identity")
  let some entry := initial.lookup role | return .disabled
  if entry.draining then return .disabled
  let p ← provider config id.history id.scope target
  let view ← p.observe target.claimant
  let some worker := view.serving | return .unavailable
  unless ← confirm directory id role (initial.revision role) entry worker do return .conflict
  return .ready worker entry.route


end Hydra.Controller.ExecutorDirectory.Kubernetes
