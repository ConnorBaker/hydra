module

public import HydraElasticityRpc.Planning.Baseline.Grpc
import all HydraElasticityRpc.Planning.Baseline.Grpc

/-! Request/reply correspondence laws for baseline gRPC endpoints. -/

namespace Hydra.Controller.Planning.Baseline.Grpc

open hydra_baseline_v1 (Challenge Observation)

public theorem decodeRequest_exact {bytes nonce : ByteArray} (accepted : decodeRequest bytes = some nonce) :
    bytes = encodeRequest nonce := by
  simpa using (Option.filter_eq_some_iff.mp accepted).2

public theorem decodeReply_exact {nonce bytes : ByteArray} {pair : Pair}
    (accepted : decodeReply nonce bytes = some pair) : bytes = encodeReply nonce pair := by
  simpa using (Option.filter_eq_some_iff.mp accepted).2

/-- Both decoders check the nonce length. At that length, the request
has a common protobuf header followed by the complete nonce. -/
public theorem same_nonce {sent received response : ByteArray} {pair : Pair}
    (request : decodeRequest (encodeRequest sent) = some received)
    (reply : decodeReply sent response = some pair) : sent = received ∧ sent.size = 32 := by
  have first : sent.size = 32 := by
    cases h : sent.size == 32 with
    | true => exact beq_iff_eq.mp h
    | false =>
      simp only [decodeReply, observation, h, Bool.false_and, Option.filter] at reply
      contradiction
  have second : received.size = 32 := by
    have read := (Option.filter_eq_some_iff.mp request).1
    unfold challenge at read
    simp [Option.bind_eq_some_iff, guard] at read
    obtain ⟨_, _, _, size, rfl⟩ := read
    exact size
  have eq := decodeRequest_exact request
  refine ⟨?_, first⟩
  simpa [encodeRequest, Challenge.encode, ByteArray.isEmpty, first, second,
    Proto.Wire.encodeBytes, Bytes.Pool.pushBytes, ByteArray.append_right_inj] using eq
