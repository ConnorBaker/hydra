module

public import HydraJobsetApi.Service
public import HydraWorkerRpc.Grpc.Activities
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraWorkerRpc.WorkerDispatch.Grpc
public import HydraNixApi.DerivationEvidence

/-! Read-only result observation for a successful scheduled selection.
The registry attributes the report and request key to this invocation. The
ledger supplies its terminal assignment and original dispatch. Neither the
decision nor a literal in the report supplies a worker result. -/

@[expose] public section

namespace Hydra.Web.Jobsets.NamedResult

open Hydra.Jobset Hydra.Agent Hydra.Agent.Control Hydra.Completion

open Hydra.Controller.WorkerDispatch

/-- The checked citation plus the successful assignment of this generation. -/
structure Query where
  /-- The realization request and generation registered for this selection. -/
  key : Key
  /-- The assignment that won the successful terminal decision. -/
  assignment : Authorized.Assignment
  /-- The segmented job name and output selected for this invocation. -/
  selection : Selection
  /-- The derivation in the cited evaluator report. -/
  derivationPath : String
  /-- The reported output names and any paths known at evaluation time. -/
  outputs : Array (String × Option String)

/-- Require the unique selected report entry and the exact path restriction
of the original named grant. A floating entry allows a worker to resolve
the path within the selected store namespace. -/
def agrees (q : Query) (h : DispatchHandle) (ev : Evidence) : Bool :=
  match LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor with
  | .error _ => false
  | .ok (_, work) => match work.storeDir with
    | none => false
    | some dir =>
      decide (q.key = h.key) && q.assignment == h.dispatch.assignment &&
        q.derivationPath == work.derivationPath && q.selection.output == work.outputName &&
        q.outputs.filter (·.1 == work.outputName) == #[(work.outputName, work.outputPath)] &&
        ev.derivationPath == work.derivationPath && ev.outputName == work.outputName &&
        work.outputPath.all (· == ev.outputPath) && work.originStore.isSome && work.targetStore.isSome &&
        (Evaluator.DerivationEvidence.request dir
          ⟨ev.derivationPath, #[(ev.outputName, some ev.outputPath)]⟩ ev.outputName).isOk

/-- Evidence from one exact assignment. No retention or live-store claim. -/
structure Result (q : Query) where
  /-- The original dispatch supplied to the worker observation. -/
  handle : DispatchHandle
  /-- The named result returned by the worker for this dispatch. -/
  evidence : Evidence
  /-- The result agrees with the assignment, grant and selected report entry. -/
  accepted : agrees q handle evidence = true
  /-- Optional diagnostics for the same dispatch and observed result. -/
  activities : Option Agent.Grpc.Activities.Rows := none
  /-- The result came from the protected observation history. -/
  recorded : Bool := false

/-- A missing observation does not change completion or the cited report. -/
abbrev Reader := (q : Query) → IO (Option (Result q))

/-- Preserve the successful report and add a worker result only when observed. -/
def Query.build (q : Query) (result : Option (Result q)) : Build :=
  let build := Build.scheduled q.selection .succeeded q.derivationPath q.outputs none
  match result with
  | none => build
  | some r => { build with
      outputPath := some r.evidence.outputPath
      activities := r.activities
      worker := some s!"claimant {r.handle.dispatch.claimant}"
      message := some "Worker-observed result. Current availability and retention are unverified." }

/-- The live probe requires a positive worker observation. -/
def probe (q : Query) (scope : String) (h : DispatchHandle) (transport : ScopedTransport) :
    IO (Option (Result q)) := do
  match ← (transport.send scope h .observe).toIO with
  | .ok (.observation (some snap)) =>
    unless snap.replyFitsPhase do return none
    match snap.localReply with
    | some (.ok ev) =>
      if accepted : agrees q h ev = true then return some ⟨h, ev, accepted, none, false⟩
      else return none
    | _ => return none
  | _ => return none

/-- Ask about an already confirmed result without repeating the worker
control request. A failed read leaves the original observation intact. -/
def Result.withActivities {q : Query} (r : Result q) (scope : String)
    (route : Transport.Grpc.Endpoint) (deadline : Nat) : BaseIO (Result q) := do
  if r.recorded then return r
  let query := Agent.Grpc.Activities.Query.mk scope r.handle r.evidence
  let reply ← (Agent.Grpc.Activities.client route deadline query).toBaseIO
  return match reply with
    | .ok (some rows) => { r with activities := some rows }
    | _ => r

/-- The retained path must pass the same citation check as a fresh observation.
Preserve the trace exactly as disclosed, including absence. -/
def recorded (q : Query) (h : DispatchHandle) (ev : Evidence)
    (rows : Option Agent.Grpc.Activities.Rows) : Option (Result q) :=
  if accepted : agrees q h ev then some ⟨h, ev, accepted, rows, true⟩ else none

end Hydra.Web.Jobsets.NamedResult
