module

public import HydraTransportLaws.Grpc.Unary
public import HydraTransportLaws.Proto.ProtoSchema
public import HydraTransportLaws.Proto.ProtoSchema.MessageIso
public import HydraTransportLaws.Proto.Strict
import all HydraTransport.Grpc
import all HydraTransport.Proto.Schema
import all HydraTransport.Proto.Canonical

/-! Generic `CanonicalCodec.ofProtoMessage` round-trip bridge and
`ChallengeEchoSpec.call_ok` verification theorem. -/

namespace Hydra.Transport.Proto

open Hydra.Transport.Proto.ProtoSchema (ProtoMessage MessageIso ValidFieldNums)

/-- Lift any `ProtoMessage` into a `CanonicalCodec` using its derived encoder and decoder. -/
@[expose] public def CanonicalCodec.ofProtoMessage (α : Type) [ProtoMessage α]
    (label : String := "protobuf") : CanonicalCodec α where
  encode := ProtoMessage.encode
  decode := ProtoMessage.decode
  label := label

/-- Universal round-trip law for `CanonicalCodec.ofProtoMessage` when the encoded
message fits in `UInt64` and its schema has valid distinct field numbers. -/
public theorem CanonicalCodec.ofProtoMessage_roundtrip {α : Type} [ProtoMessage α]
    (label : String := "protobuf") (m : α)
    (hv : ValidFieldNums (ProtoMessage.schema (α := α)))
    (hsize : (ProtoMessage.encode m).size < UInt64.size) :
    (CanonicalCodec.ofProtoMessage α label).decode (ProtoMessage.encode m) = .ok m :=
  MessageIso.decode_encode (ProtoMessage.iso (α := α)) m
    (ProtoMessage.left_inv (α := α)) hv hsize

end Hydra.Transport.Proto

namespace Hydra.Transport.Grpc

open Hydra.WP

/-- Generic observation theorem for any successful `ChallengeEchoSpec.call`:
returns the exact 32-byte fresh nonce generated, the validated encoded request
within `maxRequestBytes`, the resolved deadline, the raw reply bytes from
`endpoint.callBodyBefore`, and proof that `decodeReply` accepted `(request, bytes)`. -/
public theorem ChallengeEchoSpec.call_ok {α : Type} (spec : ChallengeEchoSpec α)
    {endpoint : Endpoint} {deadline? : Option Nat} {resolve : AddressResolver}
    {answer : α} {u t : Token}
    (ok : spec.call endpoint deadline? resolve u = .ok answer t) :
    ∃ (nonce : ByteArray) (d : Nat) (bytes : ByteArray) (w₁ w₂ w₃ : Token),
      let request := spec.encodeRequest nonce
      IO.getRandomBytes 32 u = .ok nonce w₁ ∧
      nonce.size = 32 ∧
      request.size ≤ spec.maxRequestBytes ∧
      spec.validRequest request = true ∧
      (match deadline? with
        | some dl => dl = d ∧ w₁ = w₂
        | none => endpoint.deadline w₁ = ⟨d, w₂⟩) ∧
      spec.endpoint.callBodyBefore endpoint d request resolve w₂ = .ok bytes w₃ ∧
      spec.decodeReply request bytes = .ok answer ∧
      w₃ = t := by
  unfold ChallengeEchoSpec.call at ok
  obtain ⟨nonce, w₁, hrand, rest⟩ := EIO.bind_ok ok
  by_cases hcond : ((nonce.size == 32 && decide ((spec.encodeRequest nonce).size ≤ spec.maxRequestBytes) &&
      spec.validRequest (spec.encodeRequest nonce)) = true)
  · simp only [hcond, ↓reduceIte] at rest
    obtain ⟨h12, hval⟩ := Bool.and_eq_true_iff.mp hcond
    obtain ⟨hsz, hle⟩ := Bool.and_eq_true_iff.mp h12
    have hsz' : nonce.size = 32 := eq_of_beq hsz
    have hle' : (spec.encodeRequest nonce).size ≤ spec.maxRequestBytes := of_decide_eq_true hle
    cases deadline? with
    | some dl =>
      dsimp only at rest
      obtain ⟨d, w₂, hdl, rest⟩ := EIO.bind_ok rest
      obtain ⟨heq, hw⟩ := EIO.pure_ok hdl
      obtain ⟨bytes, w₃, hcall, hdec⟩ := EIO.bind_ok rest
      obtain ⟨hd, hw3⟩ := IO.ofExcept_ok hdec
      exact ⟨nonce, d, bytes, w₁, w₂, w₃, hrand, hsz', hle', hval, ⟨heq, hw⟩, hcall, hd, hw3⟩
    | none =>
      dsimp only at rest
      obtain ⟨d, w₂, hdl, rest⟩ := EIO.bind_ok rest
      have hdl' : endpoint.deadline w₁ = ⟨d, w₂⟩ := EIO.lift_BaseIO_ok hdl
      obtain ⟨bytes, w₃, hcall, hdec⟩ := EIO.bind_ok rest
      obtain ⟨hd, hw3⟩ := IO.ofExcept_ok hdec
      exact ⟨nonce, d, bytes, w₁, w₂, w₃, hrand, hsz', hle', hval, hdl', hcall, hd, hw3⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at rest
    obtain ⟨_, _, hthrow, _⟩ := EIO.bind_ok rest
    exact (EIO.throw_ok_absurd hthrow).elim

end Hydra.Transport.Grpc
