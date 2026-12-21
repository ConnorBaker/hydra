module

public import HydraWorkerRpc.NamedAuthority.Managed.Codec
public import HydraWorkerRpc.NamedAuthority.Grpc
public import HydraWorkerRpcLaws.NamedAuthority.Grpc
public import HydraWorkerRpc.NamedAuthority.Managed.Generated
public import HydraTransportLaws.Grpc.Unary
import all HydraWorkerRpc.NamedAuthority.Managed.Codec
import all HydraWorkerRpc.NamedAuthority.Managed.Generated

namespace Hydra.Agent.NamedAuthority.Managed

open hydra_worker_v1 (HeldDispatch)

open hydra_authority_v1 (ManagedRequest ManagedReply ManagedRow ManagedOffer)

public theorem decodeRequest_exact {route : Route} {bytes : ByteArray} {command : Command}
    (h : decodeRequest route bytes = .ok command) :
    ∃ nonce, nonce.size = 32 ∧ bytes = encodeRequest nonce route command := by
  unfold decodeRequest at h
  split at h
  · split at h
    · cases h
      exact ⟨_, by assumption⟩
    · contradiction
  · contradiction

/-- The echoed invocation includes the full route and dispatch, even on retry. -/
public theorem decodeReply_exact {route : Route} {request bytes : ByteArray} {result : Result}
    (h : decodeReply route request bytes = .ok result) :
    ∃ nonce command, nonce.size = 32 ∧ request = encodeRequest nonce route command ∧
      decodeRequest route request = .ok command ∧ command.accepts route result = true ∧
      bytes = encodeReply request result := by
  unfold decodeReply at h
  split at h
  · split at h
    · cases h
      obtain ⟨nonce, size, encoded⟩ := decodeRequest_exact (by assumption :
        decodeRequest route request = .ok _)
      exact ⟨nonce, _, size, encoded, by assumption, by assumption⟩
    · contradiction
  · contradiction

open Hydra.Protocol.AuthorityCall

/-- One accepted physical exchange realizes the projected client and service
steps with the retained request and its permitted canonical response. -/
public theorem decodeReply_answered {route : Route} {request bytes : ByteArray} {result : Result}
    (h : decodeReply route request bytes = .ok result) (old : Value ByteArray ByteArray) :
    Answered (fun req response => ∃ command, decodeRequest route req = .ok command ∧
      command.accepts route result = true ∧ response = encodeReply req result)
      request old [bytes] bytes := by
  obtain ⟨_, command, _, _, decoded, permitted, exactBytes⟩ := decodeReply_exact h
  exact answered_iff.mpr ⟨rfl, command, decoded, permitted, exactBytes⟩

end Hydra.Agent.NamedAuthority.Managed
