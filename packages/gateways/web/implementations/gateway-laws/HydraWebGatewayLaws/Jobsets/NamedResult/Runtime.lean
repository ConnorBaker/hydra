module

public import HydraWeb.Jobsets.NamedResult
public import HydraJobsetApi.Service
public import HydraWorkerRpc.Grpc.Activities
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraWorkerRpc.WorkerDispatch.Grpc
public import HydraNixApi.DerivationEvidence
import HydraFoundationProof.WP
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc
import all HydraJobsetApi.Service.Types
import all HydraWeb.Jobsets.NamedResult

namespace Hydra.Web.Jobsets.NamedResult

open Hydra.Jobset Hydra.Agent Hydra.Agent.Control Hydra.Completion

open Hydra.Controller.WorkerDispatch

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

/-- A retained result keeps its original claimant, output and trace. In particular
an absent trace cannot be filled by a later worker on the same route. -/
public theorem recorded_display {q : Query} {h : DispatchHandle} {ev : Evidence}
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
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun scope route deadline => ?_⟩
    simp only [Result.withActivities, ↓reduceIte]
  · contradiction

/-- A retained observation supplies its own output path exactly when the
original grant, decision assignment and selected report all agree. -/
public theorem recorded_output_iff (q : Query) (h : DispatchHandle) (ev : Evidence)
    (rows : Option Agent.Grpc.Activities.Rows) (path : String) :
    (q.build (recorded q h ev rows)).outputPath = some path ↔
      agrees q h ev = true ∧ ev.outputPath = path := by
  unfold recorded
  split <;> simp_all [Query.build, Build.scheduled]

/-- Optional worker diagnostics cannot alter any other displayed field. -/
public theorem Result.withActivities_preserves {q : Query} {r displayed : Result q}
    {scope route deadline} {s t : Token}
    (read : r.withActivities scope route deadline s = ⟨displayed, t⟩) :
    q.build (some displayed) = { q.build (some r) with activities := displayed.activities } ∧
      (displayed = r ∨ Agent.Grpc.Activities.client route deadline
        ⟨scope, r.handle, r.evidence⟩ s = .ok displayed.activities t) := by
  open Hydra.WP Std.WP in
  have base_pure {α : Type} (a : α) (u : Token) : (pure a : BaseIO α) u = ⟨a, u⟩ :=
    Triple.BaseIO_of (by set_option experimental.vcgen true in vcgen)
  have base_bind {α β : Type} {x : BaseIO α} {f : α → BaseIO β} {a : α} {b : β} {s₀ u₀ t₀ : Token}
      (hx : x s₀ = .mk a u₀) (hf : f a u₀ = .mk b t₀) : (x >>= f) s₀ = .mk b t₀ := by
    generalize hk : f = k
    apply Triple.BaseIO_of
    set_option experimental.vcgen true in vcgen
    · rename_i a' u' h1 b' t' h2
      rw [hx] at h1; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h1
      rw [← hk, hf] at h2; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h2; rfl
    · rename_i a' u' h1 b' t' h2
      rw [hx] at h1; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h1
      rw [← hk, hf] at h2; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h2; rfl
  unfold Result.withActivities at read
  split at read
  · rw [base_pure] at read
    cases read
    exact ⟨rfl, .inl rfl⟩
  let call := Agent.Grpc.Activities.client route deadline ⟨scope, r.handle, r.evidence⟩
  change (call.toBaseIO >>= fun reply => pure (match reply with
    | .ok (some rows) => { r with activities := some rows }
    | _ => r)) s = ⟨displayed, t⟩ at read
  change _ ∧ (displayed = r ∨ call s = .ok displayed.activities t)
  cases run : call s with
  | error e u =>
    rw [base_bind (EIO.toBaseIO_eq_error.mpr run) (base_pure r u)] at read
    cases read; exact ⟨rfl, .inl rfl⟩
  | ok rows u =>
    cases rows with
    | none =>
      rw [base_bind (EIO.toBaseIO_eq_ok.mpr run) (base_pure r u)] at read
      cases read; exact ⟨rfl, .inl rfl⟩
    | some rows =>
      rw [base_bind (EIO.toBaseIO_eq_ok.mpr run) (base_pure { r with activities := some rows } u)] at read
      cases read; exact ⟨rfl, .inr rfl⟩

/-- Even with a caller-supplied transport, a live result requires a
snapshot past the held and pending phases. It can be historical. -/
public theorem probe_observed {q : Query} {scope : String} {h : DispatchHandle} {r : Result q}
    {transport : ScopedTransport} {s t : Token}
    (got : probe q scope h transport s = .ok (some r) t) :
    r.handle = h ∧ ∃ snap,
      (transport.send scope h .observe).toIO s = .ok (.ok (.observation (some snap))) t ∧
      snap.localReply = some (.ok r.evidence) ∧ snap.phase ≠ .held ∧ snap.phase ≠ .pending := by
  unfold probe at got
  open Hydra.WP Std.WP in set_option experimental.vcgen true in
  apply Triple.of_ok got
  vcgen <;> simp_all [Snapshot.replyFitsPhase] <;> subst_vars
  · rfl
  · exact ⟨_, Hydra.WP.BaseIO.toIO_eq_ok.mpr ‹_›, ‹_›, ‹_›⟩

/-- A positive result from the live probe came from a successful unary
observation of exactly the supplied dispatch, under its original scope. -/
public theorem observed {q : Query} {scope : String} {h : DispatchHandle} {r : Result q}
    {call : String → String → ByteArray → IO _root_.Grpc.CallResult} {s t : Token}
    (got : probe q scope h (ScopedTransport.viaGrpc call) s = .ok (some r) t) :
    r.handle = h ∧ ∃ snap,
      Agent.Grpc.callVia call ⟨h, .observe⟩ scope s = .ok (.ok (.observation (some snap))) t ∧
      snap.localReply = some (.ok r.evidence) := by
  obtain ⟨same, snap, sent, reply, _⟩ := probe_observed got
  exact ⟨same, snap, GrpcObservation.via_observation sent, reply⟩

end Hydra.Web.Jobsets.NamedResult
