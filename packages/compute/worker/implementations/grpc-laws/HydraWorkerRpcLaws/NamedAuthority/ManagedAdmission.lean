module

public import HydraWorkerRpc.NamedAuthority.ManagedAdmission
public import HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec
public import HydraWorker.NamedAuthority.ManagedAdmission
public import HydraWorkerRpc.Grpc
public import HydraWorkerRpc.NamedAuthority.ManagedAdmission.Generated
public import HydraTransportLaws.Grpc.Reply
public import HydraFoundationProof.WP
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission.Generated

namespace Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc

open Hydra.Transport.Grpc Hydra.WP Std.WP
open Hydra.Protocol.AuthorityCall
open hydra_authority_v1 (ManagedAdmissionReply)

/-- A decoded command carries the claimant match and the original request
encodes this exact route, invocation and command. -/
public theorem decodeAt_exact {route bytes nonce command}
    (decoded : decodeAt route bytes = .ok (nonce, command)) :
    nonce.size = 32 ∧ bytes = encodeRequest nonce route command.val := by
  unfold decodeAt at decoded
  repeat' (split at decoded <;> try contradiction)
  cases decoded; assumption

/-- A decoded reply ends both projected roles at the exact invocation
and supplies the answer indexed by the original command. -/
public theorem decodeReply_answered {nonce route command bytes} {result : Response command}
    (decoded : decodeReply nonce route command bytes = .ok result) (old : Value ByteArray ByteArray) :
    Answered (fun request reply => decodeRequest route request = .ok (nonce, command) ∧
      reply = encodeReply request command result)
      (encodeRequest nonce route command) old [bytes] bytes := by
  unfold decodeReply at decoded; dsimp only at decoded
  by_cases checked : decodeRequest route (encodeRequest nonce route command) = .ok (nonce, command) ∧
      bytes.size ≤ maxReply <;> simp only [checked, ↓reduceIte] at decoded
  · cases parsed : (ManagedAdmissionReply.decode bytes).bind (parseReply · command) <;>
      simp only [parsed] at decoded
    · cases decoded
    · by_cases canonical : bytes = encodeReply (encodeRequest nonce route command) command (by assumption) <;>
        simp only [canonical, ↓reduceIte] at decoded
      · cases decoded; exact answered_iff.mpr ⟨rfl, checked.1, canonical⟩
      · cases decoded
  · cases decoded

/-- An invalid request returns before the protected authority port runs. -/
public theorem handle_invalid {route request cause} (invalid : decodeAt route request = .error cause)
    (authority : At route) :
    handle authority request = pure (ByteArray.empty, .invalidArgument "invalid managed admission request") := by
  unfold handle
  rw [invalid]

/-- A decoded invocation whose port raises an IO error emits an unobserved
reply at that exact final world. The error does not rule out a prior effect. -/
public theorem handle_unobserved {route authority request nonce command cause} {s t : World}
    (decoded : decodeAt route request = .ok (nonce, command))
    (failed : dispatch authority command s = .error cause t) :
    handle authority request s =
      .ok (ByteArray.empty, .unavailable "managed admission outcome unobserved") t := by
  apply Triple.ok_of
  unfold handle
  rw [decoded]
  set_option experimental.vcgen true in vcgen <;> simp_all

/-- A successful handler emission accounts for the exact port operation
and its answer. Losing the emitted reply does not undo that invocation. -/
public theorem handle_emitted {route : Route} {authority : At route} {request response} {s t : World}
    (served : handle authority request s = .ok (response, .ok) t) :
    ∃ (nonce : ByteArray) (command : RoutedCommand route) (result : Response command.val),
      decodeAt route request = .ok (nonce, command) ∧
      dispatch authority command s = .ok result t ∧
      response = encodeReply request command.val result := by
  change id _
  apply Triple.of_ok served
  unfold handle
  set_option experimental.vcgen true in
  vcgen
  · subst_vars
    obtain ⟨rfl, _⟩ := Prod.mk.inj ‹_›
    exact ⟨_, _, _, ‹_›, ‹_›, rfl⟩
  all_goals simp_all [_root_.Grpc.Status.ok, _root_.Grpc.Status.unavailable,
    _root_.Grpc.Status.invalidArgument]

end Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc