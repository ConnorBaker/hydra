module

public import HydraElasticityPostgres.Managed
public import HydraWorker.ExecutionAuthority.Core
import all HydraElasticityPostgres.Managed

/-!
Attach an active worker to the same checked pool that supplies its admission
port. One trusted supervisor owns the worker boundary for a claimant. Give
each claimant its own protected boundary and authenticate the worker instance.
The writer checks the supervisor's instance in each maintenance transaction.
Keep the execution directory and its whole-attempt evidence across replacement.
-/

namespace Hydra.Controller.WarmPool.Postgres.Managed

open Hydra.Agent (WorkerInstance)
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority (Route)
open Hydra.Agent.ExecutionAuthority (ManagedExecution openManagedWorkerAt)
open Hydra.Agent.Recovery (ManagedJournal)
open Hydra.Completion

private abbrev Decision := Evidenced.Decision ByteArray

/-- The exact worker and its completion read on the same protected route. -/
public structure Supervisor (route : Route) (Output : Type) where
  private mk ::
  /-- The worker's live bindings, actions and physical settlement. -/
  worker : Agent.ExecutionAuthority.Worker UInt64 UInt64 String Output (Evidenced.Decision ByteArray)
  /-- Read the retained completion from the opened writer. Interpret evidence
  only against the original dispatch. -/
  read : Key → IO (Evidenced.Observation ByteArray)
  /-- Recheck the protected PostgreSQL authority behind the wire route. -/
  verify : IO Unit

private def requireClaimant (route : Route) (dispatch : GrantRecovery.Dispatch UInt64 UInt64 String) : IO Unit :=
  unless dispatch.claimant = route.claimant do
    throw (IO.userError "managed supervisor received another claimant")

private def executionFor (route : Route) (pool : Pool) (managed : ManagedJournal UInt64 UInt64 String)
    (handle : DispatchHandle) : Execution UInt64 UInt64 String Decision where
  dispatch key := do
    requireClaimant route handle.dispatch
    unless key = handle.key do throw (IO.userError "unexpected managed dispatch key")
    let live ← pool.store.dispatch key
    return live.filter (· == handle.dispatch)
  resolve key claimant assignment decision := do
    requireClaimant route handle.dispatch
    unless key = handle.key && claimant == route.claimant && assignment == handle.dispatch.assignment do
      throw (IO.userError "unexpected managed completion coordinates")
    unless (← managed.read key handle.dispatch).isSome do
      throw (IO.userError "missing managed claim for completion")
    pool.store.resolve key claimant assignment decision

/-- Bind fresh Start to the admitted instance and use the existing exact
managed worker for completion and retirement. The boundary must execute as
this instance at the opened route and observe whole-attempt closure. -/
public def ScopedPool.openWorker {route : Route} {Output : Type} (opened : ScopedPool route)
    (actor : WorkerInstance) (boundary : ManagedExecution UInt64 UInt64 String Output) :
    IO (Supervisor route Output) := do
  let pool := opened.supervisorPool actor
  let some native := pool.store.lineage | throw (IO.userError "missing managed PostgreSQL history")
  let some original := pool.journal.managed | throw (IO.userError "missing managed launch journal")
  let lineage := { native with identity := route.history }
  let managed : ManagedJournal UInt64 UInt64 String := {
    read := fun key dispatch => do
      requireClaimant route dispatch
      original.read key dispatch
    claim := fun key dispatch occurrence => do
      if assigned : dispatch.claimant = route.claimant then
        opened.admission.claim actor ⟨⟨key, dispatch⟩, assigned⟩ occurrence
      else return .refused
    recordQuiet := fun key dispatch quiet => do
      requireClaimant route dispatch
      original.recordQuiet key dispatch quiet
    unsettled := fun scope scan => do
      let rows ← original.unsettled scope scan
      unless rows.all (·.dispatch.claimant == route.claimant) do
        throw (IO.userError "execution boundary shared by multiple claimants")
      return rows
    retireUnsettled := fun key dispatch occurrence => do
      requireClaimant route dispatch
      original.retireUnsettled key dispatch occurrence
  }
  let journal : Agent.Recovery.Journal UInt64 UInt64 String := {
    read := fun key dispatch => do
      requireClaimant route dispatch
      pool.journal.read key dispatch
    claim := fun _ _ => pure .refused
    retire := fun key dispatch => do
      requireClaimant route dispatch
      pool.journal.retire key dispatch
    managed := some managed
    lineage := some lineage
  }
  let release := fun (handle : DispatchHandle) => do
    match ← journal.read handle.key handle.dispatch with
    | .retiredClaimed | .retiredUnused =>
      pool.store.release handle.key handle.dispatch.assignment
    | _ => throw (IO.userError "managed launch has not retired")
  let worker ← openManagedWorkerAt (some lineage) (executionFor route pool managed) release journal boundary
  return ⟨worker, pool.store.read, native.verify⟩

end Hydra.Controller.WarmPool.Postgres.Managed
