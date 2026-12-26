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
import all Init.Data.Nat.ToString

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

private theorem digitChar_utf8Size (n : Nat) (h : n < 10) : n.digitChar.utf8Size = 1 := by
  match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl | _ + 10 => omega

/-- Every ASCII digit in `Nat.repr` occupies one UTF-8 byte. -/
private theorem decimal_bytes (n : Nat) : n.repr.utf8ByteSize = n.repr.length := by
  by_cases small : n < 10
  · rw [Nat.repr_of_lt small]; simpa using digitChar_utf8Size n small
  · rw [Nat.repr_of_ge (Nat.le_of_not_gt small)]
    have one : (n % 10).digitChar.utf8Size = 1 := digitChar_utf8Size _ (Nat.mod_lt n (by decide))
    simp [one, decimal_bytes (n / 10)]
termination_by n
decreasing_by omega

/-- Decimal string UTF-8 byte size is monotone for natural numbers. -/
public theorem decimal_bytes_mono {x y : Nat} (le : x ≤ y) :
    x.repr.toUTF8.size ≤ y.repr.toUTF8.size := by
  change x.repr.utf8ByteSize ≤ y.repr.utf8ByteSize
  rw [decimal_bytes, decimal_bytes, Nat.length_repr_le_iff Nat.length_repr_pos]
  exact Nat.lt_of_le_of_lt le ((Nat.length_repr_le_iff Nat.length_repr_pos).mp (Nat.le_refl _))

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

/-- Any text accepted by `canonicalNat` is the exact decimal rendering of its result. -/
public theorem canonicalNat_roundtrip {text label : String} {value : Nat}
    (ok : canonicalNat text label = .ok value) :
    toString value = text := by
  unfold canonicalNat at ok
  cases h : text.toNat? with
  | none => simp [h, throw, throwThe, MonadExceptOf.throw] at ok
  | some v =>
    simp only [h, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, beq_iff_eq] at ok
    split at ok
    · cases ok; assumption
    · cases ok

/-- Any text accepted by `canonicalUInt64` is the exact decimal rendering of its result. -/
public theorem canonicalUInt64_roundtrip {text label : String} {value : UInt64}
    (ok : canonicalUInt64 text label = .ok value) :
    toString value = text := by
  unfold canonicalUInt64 at ok
  cases h : canonicalNat text label with
  | error e => simp [h, bind, Except.bind] at ok
  | ok v =>
    have hnat := canonicalNat_roundtrip h
    simp only [h, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at ok
    split at ok
    · cases ok
      rw [show (toString (UInt64.ofNatLT v ‹_›)) = toString v from by
        change toString (UInt64.ofNatLT v ‹_›).toNat = toString v
        simp [UInt64.toNat_ofNatLT]]
      exact hnat
    · cases ok

/-- Extracting a repeated bytes field from an empty field array returns `#[]`. -/
public theorem decodeRepeatedBytes_nil (field : Nat) (label : String := "protobuf") :
    decodeRepeatedBytes #[] field label = .ok #[] := by
  simp [decodeRepeatedBytes, bind, Except.bind, pure, Except.pure]

/-- Extracting a matching length-delimited field from a singleton array returns its payload. -/
public theorem decodeRepeatedBytes_singleton_ok (field : Nat) (payload : ByteArray)
    (label : String := "protobuf") :
    decodeRepeatedBytes #[⟨field, .lengthDelimited, payload⟩] field label = .ok #[payload] := by
  simp only [decodeRepeatedBytes, ← Array.forIn_toList,
    List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure,
    beq_self_eq_true, ↓reduceIte]
  rfl

/-- Extracting a repeated bytes field rejects a matching field with a non-length-delimited wire type. -/
public theorem decodeRepeatedBytes_wrong_wireType (field : Nat) (wt : Proto.Wire.WireType)
    (payload : ByteArray) (wrong : wt ≠ .lengthDelimited) (label : String := "protobuf") :
    decodeRepeatedBytes #[⟨field, wt, payload⟩] field label =
      .error s!"wrong wire type for repeated {label} field" := by
  have hbeq : (wt == Proto.Wire.WireType.lengthDelimited) = false := by
    cases wt <;> first | exact absurd rfl wrong | decide
  simp [decodeRepeatedBytes, ← Array.forIn_toList, hbeq, bind, Except.bind,
    pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

end Hydra.Transport.Proto.Strict

namespace Hydra.Transport.Proto

/-- Identity canonical codec over raw protobuf wire bytes. -/
@[expose] public def CanonicalCodec.id (label : String := "bytes") : CanonicalCodec ByteArray where
  encode := fun b => b
  decode := fun b => .ok b
  label := label

/-- Pull back a `CanonicalCodec` through a validated partial bijection. -/
@[expose] public def CanonicalCodec.xmap {α β : Type} (codec : CanonicalCodec α)
    (toBeta : α → Except String β) (fromBeta : β → α)
    (label : String := codec.label) : CanonicalCodec β where
  encode := fun b => codec.encode (fromBeta b)
  decode := fun bytes => codec.decode bytes >>= toBeta
  label := label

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

/-- A left-inverse `decode` implies `encode` is injective. -/
public theorem CanonicalCodec.encode_injective_of_roundtrip {α : Type} {codec : CanonicalCodec α}
    (roundtrip : ∀ x, codec.decode (codec.encode x) = .ok x) :
    Function.Injective codec.encode := by
  intro x y heq
  have hx := roundtrip x
  have hy := roundtrip y
  rw [heq] at hx
  exact Except.ok.inj (hx.symm.trans hy)

/-- Canonical decoding is injective: equal decoded values came from identical wire bytes. -/
public theorem CanonicalCodec.decodeCanonical_injective {α : Type} {codec : CanonicalCodec α}
    {b₁ b₂ : ByteArray} {x : α}
    (h₁ : codec.decodeCanonical b₁ = .ok x)
    (h₂ : codec.decodeCanonical b₂ = .ok x) :
    b₁ = b₂ :=
  (decodeCanonical_canonical h₁).symm.trans (decodeCanonical_canonical h₂)

/-- The identity canonical codec always round-trips. -/
public theorem CanonicalCodec.id_roundtrip (label : String := "bytes") (b : ByteArray) :
    (CanonicalCodec.id label).decodeCanonical ((CanonicalCodec.id label).encode b) = .ok b :=
  decodeCanonical_encode rfl

/-- `CanonicalCodec.xmap` preserves round-tripping whenever both layers round-trip. -/
public theorem CanonicalCodec.xmap_roundtrip {α β : Type} {codec : CanonicalCodec α}
    {toBeta : α → Except String β} {fromBeta : β → α} {label : String}
    (baseRoundtrip : ∀ a, codec.decode (codec.encode a) = .ok a)
    (mapRoundtrip : ∀ b, toBeta (fromBeta b) = .ok b) (b : β) :
    (codec.xmap toBeta fromBeta label).decodeCanonical
      ((codec.xmap toBeta fromBeta label).encode b) = .ok b := by
  apply decodeCanonical_encode
  change (codec.decode (codec.encode (fromBeta b)) >>= toBeta) = .ok b
  rw [baseRoundtrip]
  exact mapRoundtrip b

/-- Canonical decoding through `xmap` succeeds iff the underlying bytes are
canonical for `fromBeta b` and `toBeta` accepts that representation. -/
public theorem CanonicalCodec.xmap_decodeCanonical_ok_iff {α β : Type}
    {codec : CanonicalCodec α} {toBeta : α → Except String β} {fromBeta : β → α}
    {label : String} {bytes : ByteArray} {b : β} :
    (codec.xmap toBeta fromBeta label).decodeCanonical bytes = .ok b ↔
      (∃ a, codec.decode bytes = .ok a ∧ toBeta a = .ok b) ∧
      codec.encode (fromBeta b) = bytes := by
  rw [decodeCanonical_ok_iff]
  constructor
  · rintro ⟨hdec, henc⟩
    change (codec.decode bytes >>= toBeta) = .ok b at hdec
    cases ha : codec.decode bytes with
    | error e => simp [ha, bind, Except.bind] at hdec
    | ok a =>
      simp only [ha, bind, Except.bind] at hdec
      exact ⟨⟨a, rfl, hdec⟩, henc⟩
  · rintro ⟨⟨a, ha, hb⟩, henc⟩
    refine ⟨?_, henc⟩
    change (codec.decode bytes >>= toBeta) = .ok b
    simp [ha, bind, Except.bind, hb]

end Hydra.Transport.Proto
