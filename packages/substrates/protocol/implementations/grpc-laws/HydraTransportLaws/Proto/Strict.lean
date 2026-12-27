module

public import HydraTransport.Proto.Strict
public import HydraTransport.Proto.Canonical
public import Proto.Wire
public import HydraTransportLaws.Grpc.Gzip
public import HydraTransportLaws.Proto.WireRoundtrip
public import HydraTransportLaws.Proto.StrictRoundtrip
import all HydraTransport.Proto.Strict
import all HydraTransport.Proto.Canonical
import all Proto.Wire
import all HydraTransport.Grpc.Varint

/-! Generic varint, field-encoding, decimal byte-size, and canonical inversion laws. -/

namespace Hydra.Transport.Proto.Size

open Proto.Wire (WireType encodeBytes encodeKey encodeString encodeUInt32 encodeVarint)

/-- Encoding a varint strictly increases the accumulator byte size. -/
public theorem varint_grows (acc : ByteArray) (n : UInt64) :
    acc.size < (encodeVarint acc n).size := by
  fun_induction encodeVarint <;> simp_all only [ByteArray.size_push] <;> omega

/-- `encodeVarint` is monotone in both the accumulator size and the numeric value. -/
public theorem varint_mono {a b : ByteArray} {x y : UInt64}
    (h : a.size ≤ b.size) (le : x.toNat ≤ y.toNat) :
    (encodeVarint a x).size ≤ (encodeVarint b y).size := by
  by_cases hx : x < 0x80
  · rw [encodeVarint, dite_eq_left hx, ByteArray.size_push]
    exact Nat.le_trans (Nat.add_le_add_right h 1) (varint_grows b y)
  · have hy : ¬ y < 0x80 := fun less =>
      hx (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt le (UInt64.lt_iff_toNat_lt.mp less)))
    have ha : encodeVarint a x = encodeVarint (a.push ((x.toUInt8 &&& 0x7f) ||| 0x80)) (x >>> 7) := by
      rw [encodeVarint, dite_eq_right hx]
    have hb : encodeVarint b y = encodeVarint (b.push ((y.toUInt8 &&& 0x7f) ||| 0x80)) (y >>> 7) := by
      rw [encodeVarint, dite_eq_right hy]
    rw [ha, hb]
    have h128 : 128 ≤ x.toNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hx)
    have hs : (x >>> 7).toNat < x.toNat := by
      simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide : 0 < 128) h128) (by decide)
    apply varint_mono (by simpa [ByteArray.size_push] using h)
    simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right le
termination_by x.toNat

/-- Appending a varint adds the standalone encoding size to the accumulator size. -/
private theorem encodeVarint_size (acc : ByteArray) (v : UInt64) :
    (encodeVarint acc v).size = acc.size + (encodeVarint ByteArray.empty v).size := by
  simpa [Hydra.Transport.Grpc.Varint.digits] using
    congrArg List.length (Hydra.Transport.Grpc.Varint.encoded acc v)

/-- Appending a protobuf field key adds its standalone key size. -/
private theorem encodeKey_size (acc : ByteArray) (field : Nat) (wt : WireType) :
    (encodeKey acc field wt).size = acc.size + (encodeKey ByteArray.empty field wt).size :=
  encodeVarint_size acc _

/-- Appending a length-delimited `ByteArray` field adds its key, varint length,
and payload size to the accumulator. -/
public theorem encodeBytes_size (acc : ByteArray) (field : Nat) (bytes : ByteArray) :
    (encodeBytes acc field bytes).size =
      acc.size + (encodeVarint (encodeKey ByteArray.empty field .lengthDelimited)
        bytes.size.toUInt64).size + bytes.size := by
  simp only [encodeBytes, Bytes.Pool.pushBytes, ByteArray.size_append,
    encodeVarint_size (encodeKey acc field .lengthDelimited),
    encodeKey_size acc field .lengthDelimited,
    encodeVarint_size (encodeKey ByteArray.empty field .lengthDelimited)]
  omega

/-- A single-byte `encodeUInt32` value (`n < 128`) appears as the final byte
of the encoded buffer. -/
public theorem encodeUInt32_back? (acc : ByteArray) (field : Nat) (n : UInt32)
    (small : n.toUInt64 < 128) :
    (encodeUInt32 acc field n).data.back? = some n.toUInt64.toUInt8 := by
  simp [encodeUInt32, encodeVarint, small]

end Hydra.Transport.Proto.Size

namespace Hydra.Transport.Proto.Strict

/-- `decodeCanonical` succeeds iff `decode` succeeds and re-encoding reproduces `bytes`. -/
public theorem decodeCanonical_ok_iff {α : Type}
    {decode : ByteArray → Except String α} {encode : α → ByteArray}
    {bytes : ByteArray} {message : String} {wire : α} :
    decodeCanonical decode encode bytes message = .ok wire ↔
      decode bytes = .ok wire ∧ encode wire = bytes := by
  unfold decodeCanonical
  cases h : decode bytes with
  | error e => simp [bind, Except.bind]
  | ok w =>
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, beq_iff_eq]
    split
    · rename_i heq
      constructor
      · intro hok; cases hok; exact ⟨rfl, heq⟩
      · rintro ⟨hok, _⟩; cases hok; rfl
    · rename_i hne
      constructor
      · intro hbad; cases hbad
      · rintro ⟨hok, heq⟩; cases hok; exact absurd heq hne

/-- Any value returned by `decodeCanonical` re-encodes to the exact input bytes. -/
public theorem decodeCanonical_canonical {α : Type}
    {decode : ByteArray → Except String α} {encode : α → ByteArray}
    {bytes : ByteArray} {message : String} {wire : α}
    (ok : decodeCanonical decode encode bytes message = .ok wire) :
    encode wire = bytes :=
  (decodeCanonical_ok_iff.mp ok).2

/-- A round-tripping `decode` lifts directly to `decodeCanonical`. -/
public theorem decodeCanonical_encode {α : Type}
    {decode : ByteArray → Except String α} {encode : α → ByteArray}
    {x : α} {message : String} (roundtrip : decode (encode x) = .ok x) :
    decodeCanonical decode encode (encode x) message = .ok x :=
  decodeCanonical_ok_iff.mpr ⟨roundtrip, rfl⟩

end Hydra.Transport.Proto.Strict

namespace Hydra.Transport.Proto

/-- `CanonicalCodec.decodeCanonical` succeeds iff `decode` succeeds and re-encoding matches `bytes`. -/
public theorem CanonicalCodec.decodeCanonical_ok_iff {α : Type} {codec : CanonicalCodec α}
    {bytes : ByteArray} {wire : α} :
    codec.decodeCanonical bytes = .ok wire ↔
      codec.decode bytes = .ok wire ∧ codec.encode wire = bytes :=
  Strict.decodeCanonical_ok_iff

/-- Any value accepted by `CanonicalCodec.decodeCanonical` re-encodes identically to `bytes`. -/
public theorem CanonicalCodec.decodeCanonical_canonical {α : Type} {codec : CanonicalCodec α}
    {bytes : ByteArray} {wire : α} (ok : codec.decodeCanonical bytes = .ok wire) :
    codec.encode wire = bytes :=
  Strict.decodeCanonical_canonical ok

/-- If `decode` inverts `encode`, then `decodeCanonical` also inverts `encode`. -/
public theorem CanonicalCodec.decodeCanonical_encode {α : Type} {codec : CanonicalCodec α}
    {x : α} (roundtrip : codec.decode (codec.encode x) = .ok x) :
    codec.decodeCanonical (codec.encode x) = .ok x :=
  Strict.decodeCanonical_encode roundtrip

end Hydra.Transport.Proto
