import Hydra.Jobset.Service
import Hydra.Agent.Grpc.Activities
import Hydra.Agent.LaunchDescriptor.NamedCapacity
import Hydra.Controller.WorkerDispatch.GrpcObservation

/-! Read-only result observation for a successful scheduled selection.
The registry attributes the report and request key to this invocation. The
ledger supplies its terminal assignment and original dispatch. Neither the
decision nor a literal in the report supplies a worker result. -/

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
  private mk ::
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

/-- A successful build exposes a realized path exactly from the optional
worker result. The evaluator's literal remains separate. -/
theorem Query.displayed (q : Query) (result : Option (Result q)) (path : String) :
    let build := q.build result
    (build.outputPath = some path ↔ ∃ r, result = some r ∧ r.evidence.outputPath = path) ∧
    build.status = .succeeded ∧ build.publication = none ∧
    build.reportedPath = (Build.scheduled q.selection .succeeded q.derivationPath q.outputs none).reportedPath := by
  cases result <;> simp [build, Build.scheduled]

/-- The live probe requires a positive worker observation. -/
def probe (q : Query) (scope : String) (h : DispatchHandle) (transport : ScopedTransport) :
    IO (Option (Result q)) := do
  match ← (transport.send scope h .observe).toIO with
  | .ok (.observation (some snap)) =>
    match snap.localReply with
    | some (.ok ev) =>
      if accepted : agrees q h ev = true then return some ⟨h, ev, accepted, none, false⟩
      else return none
    | _ => return none
  | _ => return none

/-- Positive jobset results preserve the winning assignment and every
known literal. A resolved floating path still has exactly one selected
report entry and a matching worker output. -/
theorem Result.supported {q : Query} (r : Result q) :
    r.handle.key = q.key ∧ r.handle.dispatch.assignment = q.assignment ∧
    r.evidence.derivationPath = q.derivationPath ∧ r.evidence.outputName = q.selection.output ∧
    ∃ work expected, LaunchDescriptor.NamedCapacity.interpret r.handle.dispatch.descriptor =
        .ok (work, expected) ∧
      q.outputs.filter (·.1 == q.selection.output) = #[(q.selection.output, expected.outputPath)] ∧
      (∀ p, expected.outputPath = some p → p = r.evidence.outputPath) := by
  have ok := r.accepted
  unfold agrees at ok
  cases decoded : LaunchDescriptor.NamedCapacity.interpret r.handle.dispatch.descriptor with
  | error => simp [decoded] at ok
  | ok pair =>
    obtain ⟨work, expected⟩ := pair
    cases store : expected.storeDir with
    | none => simp [decoded, store] at ok
    | some dir =>
      simp only [decoded, store, Bool.and_eq_true, decide_eq_true_eq,
        Option.all_eq_true, beq_iff_eq, and_assoc] at ok
      obtain ⟨key, assignment, drv, name, unique, drv', name', path, _⟩ := ok
      exact ⟨key.symm, assignment.symm, drv'.trans drv.symm, name'.trans name.symm,
        work, expected, rfl, by rw [name]; exact unique, path⟩

local notation "Token" => ST.Internal.Void IO.RealWorld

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

/-- A retained result keeps its original claimant, output and trace. In particular
an absent trace cannot be filled by a later worker on the same route. -/
theorem recorded_display {q : Query} {h : DispatchHandle} {ev : Evidence}
    {rows : Option Agent.Grpc.Activities.Rows} {r : Result q}
    (got : recorded q h ev rows = some r) :
    let build := q.build (some r)
    r.handle = h ∧ r.evidence = ev ∧
      build.worker = some s!"claimant {h.dispatch.claimant}" ∧
      build.outputPath = some ev.outputPath ∧ build.activities = rows ∧
      ∀ scope route deadline, r.withActivities scope route deadline = pure r := by
  unfold recorded at got
  split at got
  · cases got
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  · contradiction

/-- A retained observation supplies its own output path exactly when the
original grant, decision assignment and selected report all agree. -/
theorem recorded_output_iff (q : Query) (h : DispatchHandle) (ev : Evidence)
    (rows : Option Agent.Grpc.Activities.Rows) (path : String) :
    (q.build (recorded q h ev rows)).outputPath = some path ↔
      agrees q h ev = true ∧ ev.outputPath = path := by
  unfold recorded
  split <;> simp_all [Query.build, Build.scheduled]

/-- Optional worker diagnostics cannot alter any other displayed field. -/
theorem Result.withActivities_preserves {q : Query} {r displayed : Result q}
    {scope route deadline} {s t : Token}
    (read : r.withActivities scope route deadline s = ⟨displayed, t⟩) :
    q.build (some displayed) = { q.build (some r) with activities := displayed.activities } ∧
      (displayed = r ∨ Agent.Grpc.Activities.client route deadline
        ⟨scope, r.handle, r.evidence⟩ s = .ok displayed.activities t) := by
  unfold Result.withActivities at read
  split at read
  · cases read
    exact ⟨rfl, .inl rfl⟩
  let call := Agent.Grpc.Activities.client route deadline ⟨scope, r.handle, r.evidence⟩
  change ST.Out.mk (σ := IO.RealWorld) (match (call.toBaseIO s).val with
    | .ok (some rows) => { r with activities := some rows }
    | _ => r) (call.toBaseIO s).state = _ at read
  unfold EIO.toBaseIO at read
  change _ ∧ (displayed = r ∨ call s = .ok displayed.activities t)
  cases run : call s with
  | error => rw [run] at read; cases read; exact ⟨rfl, .inl rfl⟩
  | ok rows =>
    rw [run] at read
    cases rows <;> cases read
    · exact ⟨rfl, .inl rfl⟩
    · exact ⟨rfl, .inr rfl⟩

/-- A positive result from the live probe came from a successful unary
observation of exactly the supplied dispatch, under its original scope. -/
theorem observed {q : Query} {scope : String} {h : DispatchHandle} {r : Result q}
    {call : String → String → ByteArray → IO _root_.Grpc.CallResult} {s t : Token}
    (got : probe q scope h (ScopedTransport.viaGrpc call) s = .ok (some r) t) :
    r.handle = h ∧ ∃ snap,
      Agent.Grpc.callVia call ⟨h, .observe⟩ scope s = .ok (.ok (.observation (some snap))) t ∧
      snap.localReply = some (.ok r.evidence) := by
  unfold probe at got
  obtain ⟨reply, u, sent, done⟩ := Hydra.EST.bind_ok.mp got
  rcases reply with _ | (_ | _ | (_ | snap) | _ | _ | _) <;> try cases done
  cases positive : snap.localReply with
  | none => simp only [positive] at done; cases done
  | some value =>
    cases value with
    | error => simp only [positive] at done; cases done
    | ok ev =>
      simp only [positive] at done
      split at done
      · cases done
        exact ⟨rfl, snap, GrpcObservation.via_observation sent, positive⟩
      · cases done

/-- If the corresponding worker interpreter served the positive reply,
the result really names its checked bundle's single output. This does
not prove physical delivery, current availability or retention. -/
theorem interpreted {q : Query} {r : Result q} {snap : Snapshot}
    {worker : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {s t : Token} (served : Agent.Grpc.Interpreted worker r.handle snap s t)
    (positive : snap.localReply = some (.ok r.evidence)) :
    ∃ observed bundle, worker.observe r.handle s = .ok (some observed) t ∧
      observed.reply = some (.ok bundle) ∧ bundle.derivationPath = q.derivationPath ∧
      bundle.outputs.toList = [(q.selection.output, r.evidence.outputPath)] := by
  obtain ⟨observed, obs, _, result⟩ := Agent.Grpc.interpreted_observation served
  cases reply : observed.reply with
  | none => simp [reply, positive] at result
  | some value =>
    cases value with
    | error => simp [reply, positive] at result
    | ok bundle =>
      simp only [reply, positive, Option.some.injEq, Except.ok.injEq] at result
      obtain ⟨ev, extracted, eq⟩ := result
      subst ev
      obtain ⟨drv, outputs⟩ := NativeResult.evidenceOf_exact extracted
      obtain ⟨_, _, path, name, _⟩ := r.supported
      exact ⟨observed, bundle, obs, reply, drv.trans path, by rw [outputs, name]⟩

end Hydra.Web.Jobsets.NamedResult
