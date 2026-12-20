module

public import HydraTransport.Proto.Strict
public import HydraTransport.Proto.Canonical
import all HydraTransport.Proto.Strict
import all HydraTransport.Proto.Canonical

/-! Generic inversion and injectivity theorems for `Hydra.Transport.Proto.Strict`
and `CanonicalCodec`. -/

namespace Hydra.Transport.Proto.Strict

/-- `decodeCanonical` succeeds exactly when `decode` succeeds and canonical
re-encoding reproduces `bytes` byte-for-byte. -/
public theorem decodeCanonical_iff {α : Type}
    {decode : ByteArray → Except String α} {encode : α → ByteArray}
    {bytes : ByteArray} {message : String} {value : α} :
    decodeCanonical decode encode bytes message = .ok value ↔
      decode bytes = .ok value ∧ encode value = bytes := by
  unfold decodeCanonical
  cases h : decode bytes with
  | error err =>
    simp [bind, Except.bind]
  | ok wire =>
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      beq_iff_eq]
    split
    · rename_i heq
      simp only [Except.ok.injEq]
      constructor
      · rintro rfl
        exact ⟨rfl, heq⟩
      · rintro ⟨rfl, _⟩
        rfl
    · rename_i hne
      simp only [reduceCtorEq, false_iff, not_and]
      rintro hok
      cases hok
      exact hne

/-- A successful `decodeCanonical` yields the underlying `decode` result. -/
public theorem decodeCanonical_ok {α : Type}
    {decode : ByteArray → Except String α} {encode : α → ByteArray}
    {bytes : ByteArray} {message : String} {value : α}
    (h : decodeCanonical decode encode bytes message = .ok value) :
    decode bytes = .ok value :=
  (decodeCanonical_iff.mp h).1

/-- A successful `decodeCanonical` guarantees `encode value = bytes`. -/
public theorem decodeCanonical_exact {α : Type}
    {decode : ByteArray → Except String α} {encode : α → ByteArray}
    {bytes : ByteArray} {message : String} {value : α}
    (h : decodeCanonical decode encode bytes message = .ok value) :
    encode value = bytes :=
  (decodeCanonical_iff.mp h).2

/-- A successful `canonicalNat` parse preserves the decimal text as `toString value`. -/
public theorem canonicalNat_eq {text label : String} {value : Nat}
    (h : canonicalNat text label = .ok value) :
    toString value = text := by
  unfold canonicalNat at h
  cases hnat : text.toNat? with
  | none => simp [hnat] at h
  | some n =>
    rw [hnat] at h
    dsimp only at h
    split at h
    · cases h
      rename_i same
      exact beq_iff_eq.mp same
    · cases h

/-- Equal `Nat` values decoded via `canonicalNat` come from identical decimal strings. -/
public theorem canonicalNat_injective {text₁ text₂ label₁ label₂ : String} {value : Nat}
    (h₁ : canonicalNat text₁ label₁ = .ok value)
    (h₂ : canonicalNat text₂ label₂ = .ok value) :
    text₁ = text₂ :=
  (canonicalNat_eq h₁).symm.trans (canonicalNat_eq h₂)

/-- A successful `canonicalUInt64` parse preserves the decimal text as `toString value`. -/
public theorem canonicalUInt64_eq {text label : String} {value : UInt64}
    (h : canonicalUInt64 text label = .ok value) :
    toString value = text := by
  unfold canonicalUInt64 at h
  cases hnat : canonicalNat text label with
  | error err =>
    simp [hnat, bind, Except.bind] at h
  | ok n =>
    simp only [hnat, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    split at h
    · cases h
      rename_i fits
      change toString (UInt64.ofNatLT n fits).toNat = text
      rw [UInt64.toNat_ofNatLT]
      exact canonicalNat_eq hnat
    · cases h

/-- Equal `UInt64` values decoded via `canonicalUInt64` come from identical decimal strings. -/
public theorem canonicalUInt64_injective {text₁ text₂ label₁ label₂ : String} {value : UInt64}
    (h₁ : canonicalUInt64 text₁ label₁ = .ok value)
    (h₂ : canonicalUInt64 text₂ label₂ = .ok value) :
    text₁ = text₂ :=
  (canonicalUInt64_eq h₁).symm.trans (canonicalUInt64_eq h₂)

end Hydra.Transport.Proto.Strict

namespace Hydra.Transport.Proto

/-- `CanonicalCodec.decodeCanonical` succeeds exactly when `codec.decode` succeeds
and `codec.encode value = bytes`. -/
public theorem CanonicalCodec.decodeCanonical_iff {α : Type} {codec : CanonicalCodec α}
    {bytes : ByteArray} {value : α} :
    codec.decodeCanonical bytes = .ok value ↔
      codec.decode bytes = .ok value ∧ codec.encode value = bytes :=
  Strict.decodeCanonical_iff

/-- A successful `CanonicalCodec.decodeCanonical` yields the underlying `codec.decode` result. -/
public theorem CanonicalCodec.decodeCanonical_ok {α : Type} {codec : CanonicalCodec α}
    {bytes : ByteArray} {value : α}
    (h : codec.decodeCanonical bytes = .ok value) :
    codec.decode bytes = .ok value :=
  Strict.decodeCanonical_ok h

/-- A successful `CanonicalCodec.decodeCanonical` guarantees `codec.encode value = bytes`. -/
public theorem CanonicalCodec.decodeCanonical_exact {α : Type} {codec : CanonicalCodec α}
    {bytes : ByteArray} {value : α}
    (h : codec.decodeCanonical bytes = .ok value) :
    codec.encode value = bytes :=
  Strict.decodeCanonical_exact h

end Hydra.Transport.Proto
