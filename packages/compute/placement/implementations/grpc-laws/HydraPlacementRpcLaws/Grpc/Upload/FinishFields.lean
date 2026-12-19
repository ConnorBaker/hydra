module

public import HydraPlacementRpc.Grpc
public import HydraPlacementRpcLaws.Grpc.Upload.Trace
import all HydraPlacementRpcLaws.Grpc
import all HydraPlacementRpcLaws.Grpc.Upload.Trace
import all HydraPlacementRpc.Grpc
import all HydraPlacementRpc.Grpc.Upload.Client
import HydraFoundationProof.WP

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals assumption

end

/-! What a successful placement upload establishes about the Finish reply.
The native caller names the method. The response has no method field. -/

namespace Hydra.Scheduler.Grpc.Upload.Client

open hydra_scheduler_v1 (UploadAck UploadPosition)
open Hydra.Scheduler.Grpc (callNativeBefore headerValues)
open Read (World)
open Hydra.Scheduler.Grpc.Unary (received)

variable {token id : String} {extent : Nat} {payload : ByteArray}

private theorem present {field : Option String} {n : Nat}
    (same : field.getD "" = toString n) : field = some (toString n) := by
  cases field with
  | none => exact (Nat.repr_ne_empty same.symm).elim
  | some _ => exact congrArg some same

/-- Both numeric strings come from the payload. An absent field would
supply the empty string, which differs even from canonical zero. -/
public theorem count_fields
    (ok : decodeAck payload = .ok ⟨token, id, toString 0, toString extent⟩) :
    let text := (Proto.Wire.WireType.lengthDelimited, true)
    Grpc.checkFields payload #[text, text, text, text] = .ok () ∧
    ∃ fields, Proto.Wire.decodeFields (Bytes.Slice.ofByteArray payload) = .ok fields ∧
      Proto.Wire.fieldString? fields 3 = some (toString 0) ∧
      Proto.Wire.fieldString? fields 4 = some (toString extent) := by
  let text := (Proto.Wire.WireType.lengthDelimited, true)
  dsimp only [decodeAck] at ok
  cases checked : Grpc.checkFields payload #[text, text, text, text] with
  | error e => rw [checked] at ok; cases ok
  | ok _ =>
    refine ⟨checked, ?_⟩
    rw [checked] at ok
    change (UploadAck.decode payload).mapError PlanError.invalidReply = _ at ok
    cases decoded : Proto.Wire.decodeFields (Bytes.Slice.ofByteArray payload) with
    | error => simp [UploadAck.decode, decoded, Except.mapError] at ok
    | ok fields =>
      simp [UploadAck.decode, decoded, Except.mapError] at ok
      exact ⟨fields, rfl, present ok.2.2.1, present ok.2.2.2⟩

/-- A successful native plan has a checked Finish reply on the caller's
actual request. Neither a missing total nor a padded count can explain an
empty plan, even though a different method can emit the same bytes. -/
public theorem planBefore_count {host : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {limits : Envelope.Limits} {snapshot : Snapshot}
    {plan : Snapshot.Plan} {before after : World}
    (ok : planBefore host address deadline snapshot limits before = .ok (.ok plan) after) :
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore host address d limits service
    ∃ token sealed startRead reply fields pages last,
      let bytes := UploadPosition.encode ⟨token, toString snapshot.requests.size⟩
      Submitted (peer deadline) snapshot before token plan.selected.size startRead ∧
      Read.Trace (peer deadline) token snapshot 0 startRead pages last ∧
      Response.reconstruct token snapshot plan.selected.size pages = .ok plan ∧
      Cleanup peer deadline token last after ∧
      callNativeBefore host address deadline limits service "Finish" bytes sealed =
        .ok (.ok reply) startRead ∧
      (reply.status.code == .ok) = true ∧
      headerValues reply.trailers "grpc-status" == #[_root_.Grpc.Metadata.ascii "0"] ∧
      reply.message.size ≤ limits.replyBytes ∧
      decodeAck reply.message = .ok ⟨token, snapshot.id, toString 0, toString plan.selected.size⟩ ∧
      Proto.Wire.decodeFields (Bytes.Slice.ofByteArray reply.message) = .ok fields ∧
      Proto.Wire.fieldString? fields 3 = some (toString 0) ∧
      Proto.Wire.fieldString? fields 4 = some (toString plan.selected.size) := by
  obtain ⟨_, token, extent, startRead, last, pages, submitted, reads, assembled, cleanup⟩ := planBefore_trace ok
  obtain ⟨_, _, size, _⟩ := Response.reconstruct_exact assembled
  subst extent
  have sent := submitted
  obtain ⟨_, _, _, sealed, _, _, _, _, payload, call, decoded⟩ := submitted
  dsimp only [unaryPayloadBefore] at call
  split at call
  · cases (eio_pure_ok call).1
  obtain ⟨reply, ran, status, trailers, limit, rfl⟩ := received call
  obtain ⟨_, fields, parsed⟩ := count_fields decoded
  exact ⟨token, sealed, startRead, reply, fields, pages, last, sent, reads, assembled, cleanup,
    ran, status, trailers, limit, decoded, parsed⟩

end Hydra.Scheduler.Grpc.Upload.Client
