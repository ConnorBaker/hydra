module

public import HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec
public import HydraWorker.NamedAuthority.ManagedAdmission
public import HydraWorkerRpc.Grpc
public import HydraWorkerRpc.NamedAuthority.ManagedAdmission.Generated
public import HydraTransportLaws.Grpc.Reply
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission.Generated

namespace Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc

open Hydra.Agent.Control (DispatchHandle)

open Hydra.Agent.Recovery (Claim ExecutionIdentity)

open hydra_authority_v1 (ManagedAdmissionRequest ManagedAdmissionReply)

/-- A decoded command carries the claimant match and the original request
encodes this exact route, invocation and command. -/
public theorem decodeAt_exact {route bytes nonce command}
    (decoded : decodeAt route bytes = .ok (nonce, command)) :
    nonce.size = 32 ∧ bytes = encodeRequest nonce route command.val := by
  unfold decodeAt at decoded
  split at decoded <;> try contradiction
  split at decoded <;> try contradiction
  split at decoded <;> try contradiction
  split at decoded <;> try contradiction
  cases decoded
  assumption

open Hydra.Protocol.AuthorityCall

/-- A decoded reply ends both projected roles at the exact invocation
and supplies the answer indexed by the original command. -/
public theorem decodeReply_answered {nonce route command bytes} {result : Response command}
    (decoded : decodeReply nonce route command bytes = .ok result) (old : Value ByteArray ByteArray) :
    Answered (fun request reply => decodeRequest route request = .ok (nonce, command) ∧
      reply = encodeReply request command result)
      (encodeRequest nonce route command) old [bytes] bytes := by
  unfold decodeReply at decoded
  dsimp only at decoded
  by_cases checked : decodeRequest route (encodeRequest nonce route command) = .ok (nonce, command) ∧
      bytes.size ≤ maxReply
  · rw [ite_eq_left checked] at decoded
    cases parsed : (ManagedAdmissionReply.decode bytes).bind (parseReply · command) with
    | error => rw [parsed] at decoded; cases decoded
    | ok observed =>
      rw [parsed] at decoded
      dsimp only at decoded
      by_cases canonical : bytes = encodeReply (encodeRequest nonce route command) command observed
      · rw [ite_eq_left canonical] at decoded
        cases decoded
        exact answered_iff.mpr ⟨rfl, checked.1, canonical⟩
      · rw [ite_eq_right canonical] at decoded; cases decoded
  · rw [ite_eq_right checked] at decoded; cases decoded

end Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc
