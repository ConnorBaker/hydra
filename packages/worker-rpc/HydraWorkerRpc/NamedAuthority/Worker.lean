module

public import HydraWorker.ExecutionAuthority.Core
public import HydraWorkerRpc.NamedAuthority
import all HydraWorkerRpc.NamedAuthority

/-! Run direct realization with a remote reservation and launch authority. -/

namespace Hydra.Agent.NamedAuthority

open Hydra.Completion Hydra.Agent.ExecutionAuthority
open Hydra.Agent.Control (DispatchHandle)

/-- Project the common execution interface for one exact dispatch. The worker
only tests whether its own dispatch is current. Other work stays private. -/
public def Route.execution (route : Route) (call : Call) (h : DispatchHandle) :
    Execution UInt64 UInt64 String where
  dispatch key := do
    unless key = h.key do throw (IO.userError "unexpected dispatch key")
    let .current current ← call route (.current h) | throw mismatch
    return if current then some h.dispatch else none
  resolve key claimant assignment decision := do
    unless key = h.key ∧ claimant = h.dispatch.claimant ∧ assignment = h.dispatch.assignment do
      throw (IO.userError "unexpected completion coordinates")
    let .resolve receipt ← call route (.resolve h decision) | throw mismatch
    return receipt

private def Route.release (route : Route) (call : Call) (h : DispatchHandle) : IO Bool := do
  let .release released ← call route (.release h) | throw mismatch
  return released

/-- Connect the live worker cache to one protected history. Only a successful
joined action can attest quiescence under the explicit direct trust policy. -/
public def openWorker (route : Route) (call : Call) (execute : DispatchHandle → IO Output)
    (trustDirectSuccess := false) (source : ClaimSource := .direct) : IO (Worker UInt64 UInt64 String Output) :=
  let journal := route.journal call source
  openDirectWorker journal.lineage (route.execution call) (route.release call) execute
    (fun _ succeeded => pure (trustDirectSuccess && succeeded)) (some journal)

end Hydra.Agent.NamedAuthority
