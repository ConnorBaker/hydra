module

public import HydraPlacementLaws.Protocol.PlacementUpload.Global
public import HydraPlacementRpcLaws.Grpc.Upload.Session
public import HydraPlacementRpcLaws.Grpc.Upload.Provenance
import all HydraPlacementLaws.Protocol.PlacementUpload.Global
import all HydraPlacement.Snapshot
import all HydraPlacementRpc.Grpc.Upload.Lifetime
import all HydraPlacementRpc.Grpc.Upload.Read
import all HydraPlacementRpcLaws.Grpc.Upload.Provenance
import HydraFoundationProof.WP

/-! Match the native caller's returned value to the particular invocation
of the planner that supplied the retained bytes. A producer may permit
several different valid answers to the same request. -/

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol
open Hydra.Protocol.Placement.Upload (Header Page assemble)
open Read (World)
open Server (Planner Served solve)

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem io_pure_refl {α : Type} (a : α) (s : Hydra.WP.World) :
    (Pure.pure a : IO α) s = .ok a s :=
  Hydra.WP.Triple.ok_of (by vcgen)

end

variable {planner : Planner} {header : Header} {pages : Array Page} {budget : Nat}
  {snapshot : Snapshot} {plan : Snapshot.Plan} {rows : Array ByteArray}
  {first last before after : World} {token : String} {call : Read.Call}
  {extent completed : Nat}

/-- For a successful solve and a successful Read loop over the same
generation, the caller recovers that exact planner result if and only if
a declared zero was truthful. A positive extent needs no independent
count premise because the first Read corroborates it. -/
public theorem Server.recovery_iff
    (assembled : assemble header pages.toList = some snapshot)
    (solved : solve planner budget header pages first = .ok (.ok rows) last)
    (read : Read.readPlan call token snapshot extent before = .ok (.ok plan) after)
    (served : Served call token snapshot before extent ⟨header, completed, .finished (.ok rows)⟩)
    (codec : ∀ candidate, planner snapshot first = .ok (.ok candidate) last →
      snapshot.Valid candidate → Delivery.Codec snapshot candidate) :
    planner snapshot first = .ok (.ok plan) last ↔ (extent = 0 → rows.size = 0) := by
  obtain ⟨s, retained, input, ran, checked, rfl, _⟩ := solve_ok solved
  rw [assembled] at input
  cases input
  constructor
  · intro actual empty
    rw [ran] at actual
    cases actual
    obtain ⟨_, _, accepted⟩ := Read.readPlan_trace read
    simpa [Delivery.encodeRows, empty] using (Response.reconstruct_exact accepted).2.2.1
  · intro zero
    have valid := (snapshot.validate_iff retained).mp checked
    have same := (Delivery.delivered
      (produces := fun s p => planner s first = .ok (.ok p) last)
      read ran valid.2.1 (codec retained ran valid) (served_matched served)
      (fun empty => by simpa [Delivery.encodeRows] using zero empty)).1
    exact same.symm ▸ ran

/-- A false zero after a successful nonempty solve admits the empty
answer without a single Read. Even if some other planner invocation
could return that answer, this invocation did not. -/
public theorem Server.false_zero
    (assembled : assemble header pages.toList = some snapshot)
    (solved : solve planner budget header pages first = .ok (.ok rows) last)
    (nonempty : rows.size ≠ 0) (call : Read.Call) (token : String) (world : World) :
    let empty : Snapshot.Plan := ⟨snapshot.id, #[]⟩
    Read.readPlan call token snapshot 0 world = .ok (.ok empty) world ∧
      ¬ Placement.Service.Delivered (fun s p => planner s first = .ok (.ok p) last)
        snapshot empty := by
  intro empty
  obtain ⟨s, retained, input, ran, checked, rfl, _⟩ := solve_ok solved
  rw [assembled] at input
  cases input
  constructor
  · have valid : snapshot.Valid empty := by
      refine ⟨((snapshot.validate_iff retained).mp checked).1, rfl, _, .nil _, ?_, ?_⟩
      · exact List.nodup_nil
      · intro choice included
        cases included
    have accepted := (snapshot.validate_iff empty).mpr valid
    change (Pure.pure ((Response.complete snapshot 0 #[]).mapError PlanError.invalidReply) : IO _) world = _
    simp only [Response.complete, ← show empty = ⟨snapshot.id, #[]⟩ from rfl, accepted,
      Except.mapError]
    exact io_pure_refl _ _
  · intro delivered
    have actual : planner snapshot first = .ok (.ok empty) last :=
      ((Placement.Service.exchange_iff ..).mp delivered).1
    rw [ran] at actual
    cases actual
    exact nonempty (by simp [Delivery.encodeRows, empty])

namespace Client

open Hydra.Protocol.Placement.Upload

/-- A successful native caller with a compatible handler history can be
attributed to one validated planner computation. Its exact IO result
supplies the service session on the caller's two page partitions.
Physical identity remains open. Lookup
histories may differ and cleanup requires no acknowledgment. -/
public theorem run_correspondence {endpoint : Endpoint} {deadline : Nat} {limits : Envelope.Limits}
    (ok : run endpoint deadline snapshot limits before = .ok (.ok plan) after)
    (origin : Server.Origin planner (endpoint deadline) snapshot before)
    (codec : ∀ first last candidate, planner snapshot first = .ok (.ok candidate) last →
      snapshot.Valid candidate → Delivery.Codec snapshot candidate) :
    ∃ token inputs outputs startRead lastRead first last header pages budget completed,
      Calls endpoint deadline snapshot before token plan.selected.size inputs outputs after ∧
      Submitted (endpoint deadline) snapshot before token plan.selected.size startRead ∧
      Read.Trace (endpoint deadline) token snapshot 0 startRead outputs lastRead ∧
      Response.reconstruct token snapshot plan.selected.size outputs = .ok plan ∧
      Cleanup endpoint deadline token lastRead after ∧
      assemble header pages.toList = some snapshot ∧
      solve planner budget header pages first = .ok (.ok (Delivery.encodeRows plan)) last ∧
      planner snapshot first = .ok (.ok plan) last ∧
      Served (endpoint deadline) token snapshot startRead plan.selected.size
        ⟨header, completed, .finished (.ok (Delivery.encodeRows plan))⟩ ∧
      (Global.service (fun s p => planner s first = .ok (.ok p) last) snapshot plan).MTr .ready
        (Session.history snapshot token plan.selected.size inputs (outputs.map (·.rows.toList)) plan)
        (.done plan) := by
  obtain ⟨_, token, extent, startRead, lastRead, submitted, read, cleanup⟩ := run_success ok
  obtain ⟨incoming, started, planning, pages, budget, first, last, rows, completed, finished,
    permit, assembled, solved, committed, count, served⟩ :=
    origin token extent startRead submitted
  obtain ⟨_, _, rfl⟩ := Lifetime.finish_compute_iff.mp permit
  simp only [Lifetime.complete, Except.ok.injEq] at committed
  subst finished
  have ran := (Server.recovery_iff assembled solved read served (codec first last)).mpr
    (fun zero => Nat.repr_injective (count zero))
  obtain ⟨s, retained, input, actual, _, rfl, _⟩ := Server.solve_ok solved
  rw [assembled] at input
  cases input
  rw [ran] at actual
  cases actual
  obtain ⟨outputs, calls, decoded⟩ := Read.readPlan_trace read
  obtain ⟨inputs, wire, client⟩ := submitted.session calls decoded cleanup
  have length := (Response.reconstruct_exact decoded).2.2.1
  subst extent
  exact ⟨token, inputs, outputs, startRead, lastRead, first, last, incoming.header, pages, budget,
    completed, wire, submitted, calls, decoded, cleanup, assembled, solved, ran, served,
    (Global.lift_trace client ⟨ran, rfl⟩).1⟩

end Client
end Hydra.Scheduler.Grpc.Upload
