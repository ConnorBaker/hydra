module
public import HydraWeb.Jobsets.NamedQueue
public import HydraQueueSQLiteLaws.NamedRealizationConsumer
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc
public import HydraWorkerServerLaws.Grpc
public import HydraFoundationProof.WP
public import HydraWebGatewayLaws.Jobsets.IOBridge
import HydraNixExecutionLaws.NativeResult
import all HydraJobsetApi.Service.Types.Core
import all HydraQueue.NamedRealizationConsumer.Route
import all HydraQueueSQLite.NamedRealizationConsumer
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.NamedQueue.Core
import all HydraWeb.Jobsets.SQLiteMode

namespace Hydra.Web.Jobsets.NamedResult
open Hydra.Jobset Hydra.Agent Hydra.Agent.Control Hydra.Completion Hydra.Controller.WorkerDispatch Hydra.WP

/-- A successful build exposes a realized path exactly from the optional
worker result. The evaluator's literal remains separate. -/
public theorem Query.displayed (q : Query) (result : Option (Result q)) (path : String) :
    let build := q.build result
    (build.outputPath = some path ↔ ∃ r, result = some r ∧ r.evidence.outputPath = path) ∧
    build.status = .succeeded ∧ build.publication = none ∧
    build.reportedPath = (Build.scheduled q.selection .succeeded q.derivationPath q.outputs none).reportedPath := by
  cases result <;> simp [build, Build.scheduled]
/-- Positive jobset results preserve the winning assignment and every
known literal. A resolved floating path still has exactly one selected
report entry and a matching worker output. -/
public theorem Result.supported {q : Query} (r : Result q) :
    r.handle.key = q.key ∧ r.handle.dispatch.assignment = q.assignment ∧
    r.evidence.derivationPath = q.derivationPath ∧ r.evidence.outputName = q.selection.output ∧
    ∃ work expected, LaunchDescriptor.NamedCapacity.interpret r.handle.dispatch.descriptor =
        .ok (work, expected) ∧
      q.outputs.filter (·.1 == q.selection.output) = #[(q.selection.output, expected.outputPath)] ∧
      (∀ p, expected.outputPath = some p → p = r.evidence.outputPath) := by
  have ok := r.accepted; unfold agrees at ok
  cases hdec : LaunchDescriptor.NamedCapacity.interpret r.handle.dispatch.descriptor with
  | error => simp [hdec] at ok
  | ok pair =>
    rcases pair with ⟨work, expected⟩
    cases hdir : expected.storeDir with
    | none => simp [hdec, hdir] at ok
    | some _ =>
      simp only [hdec, hdir, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true, beq_iff_eq, and_assoc] at ok
      obtain ⟨k, a, d, n, u, d', n', p, _⟩ := ok
      exact ⟨k.symm, a.symm, d'.trans d.symm, n'.trans n.symm, work, expected, rfl, by rw [n]; exact u, p⟩
/-- Even with a caller-supplied transport, a live result requires a
snapshot past the held and pending phases. It can be historical. -/
private theorem probe_observed {q : Query} {scope : String} {h : DispatchHandle} {r : Result q}
    {transport : ScopedTransport} {s t : World} (got : probe q scope h transport s = .ok (some r) t) :
    r.handle = h ∧ ∃ snap,
      (transport.send scope h .observe).toIO s = .ok (.ok (.observation (some snap))) t ∧
      snap.localReply = some (.ok r.evidence) ∧ snap.phase ≠ .held ∧ snap.phase ≠ .pending := by
  open Std.WP in
  apply Triple.of_ok got; unfold probe
  set_option experimental.vcgen true in vcgen <;> simp_all [Snapshot.replyFitsPhase] <;> grind
/-- A positive result from the live probe came from a successful unary
observation of exactly the supplied dispatch, under its original scope. -/
public theorem observed {q : Query} {scope : String} {h : DispatchHandle} {r : Result q}
    {call : String → String → ByteArray → IO _root_.Grpc.CallResult} {s t : World}
    (got : probe q scope h (ScopedTransport.viaGrpc call) s = .ok (some r) t) :
    r.handle = h ∧ ∃ snap,
      Agent.Grpc.callVia call ⟨h, .observe⟩ scope s = .ok (.ok (.observation (some snap))) t ∧
      snap.localReply = some (.ok r.evidence) := by
  obtain ⟨same, snap, sent, reply, _⟩ := probe_observed got
  exact ⟨same, snap, GrpcObservation.via_observation sent, reply⟩
/-- If the corresponding worker interpreter served the positive reply,
the result really names its checked bundle's single output. This does
not prove physical delivery, current availability or retention. -/
public theorem interpreted {q : Query} {r : Result q} {snap : Snapshot}
    {worker : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {s t : World} (served : Agent.Grpc.Interpreted worker r.handle snap s t)
    (positive : snap.localReply = some (.ok r.evidence)) :
    ∃ observed bundle, worker.observe r.handle s = .ok (some observed) t ∧
      observed.reply = some (.ok bundle) ∧ bundle.derivationPath = q.derivationPath ∧
      bundle.outputs.toList = [(q.selection.output, r.evidence.outputPath)] := by
  obtain ⟨observed, obs, _, result⟩ := Agent.Grpc.interpreted_observation served
  cases hrep : observed.reply with | none => simp [hrep, positive] at result | some val => cases val with
  | error => simp [hrep, positive] at result
    | ok bundle =>
    simp only [hrep, positive, Option.some.injEq, Except.ok.injEq] at result
    obtain ⟨ev, extracted, _⟩ := result; subst ev
    obtain ⟨drv, outputs⟩ := NativeResult.evidenceOf_exact extracted; obtain ⟨_, _, path, name, _⟩ := r.supported
    exact ⟨observed, bundle, obs, hrep, drv.trans path, by rw [outputs, name]⟩
end Hydra.Web.Jobsets.NamedResult

namespace Hydra.Web.Jobsets.RouteLoad
open Lean Hydra.Jobset Hydra.Controller Hydra.Controller.Planning Hydra.Controller.WarmPool
/-- Successful validation fixes the activation and ordered endpoints. -/
public theorem Manifest.bound {manifest : Manifest} {routes : Array NamedRealizationConsumer.Route}
    {history scope : String} (valid : manifest.validate routes history scope = .ok ()) :
    manifest.history = history ∧ manifest.scope = scope ∧
    manifest.sources.map (address ·.route) = routes.map address := by
  unfold validate at valid; split at valid
  · rename_i h; simpa [and_assoc] using h
  · cases valid
private theorem project_claimants (sources : Array Source) (samples : Array (Option Baseline.Pair))
    (cut : Option Nat) :
    (project sources samples cut).map (·.claimant) = sources.map (·.route.claimant) := by
  ext i <;> simp [project, row]
/-- The table retains every route. A reported cut follows both the
source reads and a successful check of the protected assignment. -/
public theorem observe_exact {sources : Array Source} {read : Reader} {verify : IO Unit}
    {clock : IO (Option Nat)} {s t : Hydra.WP.World} {rows : Array RouteLoad}
    (ok : observe sources read verify clock s = .ok rows t) :
    rows.map (·.claimant) = sources.map (·.route.claimant) ∧
    ∃ samples a cut, sources.mapM (sample read) s = .ok samples a ∧
      rows = project sources samples cut ∧
      (∀ ms, cut = some ms → ∃ b, verify a = .ok () b ∧ clock b = .ok (some ms) t) := by
  open Hydra.WP Std.WP in
  unfold observe at ok
  obtain ⟨samples, a, readings, ok⟩ := EIO.bind_ok ok
  obtain ⟨cut, u, stamp, ok⟩ := EIO.bind_ok ok; obtain ⟨rfl, rfl⟩ := EIO.pure_ok ok
  refine ⟨project_claimants .., samples, a, cut, readings, rfl, fun ms h => ?_⟩
  subst h; apply Triple.of_ok (IOBridge.tryCatch_ok_of_fallback_none stamp)
  set_option experimental.vcgen true in (vcgen; grind)
end Hydra.Web.Jobsets.RouteLoad

namespace Hydra.Web.Jobsets.NamedQueue
open Lean Hydra.Jobset Hydra.Controller Hydra.Completion Hydra.WP Std.WP
open Hydra.Controller.RealizationHandoff (SelectedIntent)

section
set_option experimental.vcgen true
end

end Hydra.Web.Jobsets.NamedQueue
