module

public import Init.System.IO

/-! Bounded decimal identifiers shared by SQL adapters. -/

namespace Hydra.Sql

/-- Purely parse a bounded `UInt64` identifier with the registry diagnostics. -/
public def decodeUInt64Pure (digits : String) : Except String UInt64 := do
  let some value := digits.toNat?
    | throw "invalid unsigned integer from SQL realization registry"
  if fits : value < UInt64.size then return UInt64.ofNatLT value fits
  throw "identifier exceeds UInt64 in SQL realization registry"

/-- Reject malformed and out-of-range identifiers before conversion. -/
public def parseUInt64 (digits : String) : Option UInt64 :=
  (decodeUInt64Pure digits).toOption

/-- Parse a canonical decimal `UInt64` (no leading zeros, strictly below `UInt64.size`). -/
@[expose] public def parseCanonicalUInt64 (text : String) : Option UInt64 := do
  let value ← text.toNat?
  guard (toString value == text)
  if fits : value < UInt64.size then some (UInt64.ofNatLT value fits) else none

/-- Preserve the original registry diagnostics for SQL clients. -/
public def decodeUInt64 (digits : String) : IO UInt64 :=
  IO.ofExcept (decodeUInt64Pure digits)

/-- `decodeUInt64` is a pure `IO.ofExcept` conversion. -/
public theorem decodeUInt64_eq_ofExcept (digits : String) :
    ∃ e : Except String UInt64, decodeUInt64 digits = IO.ofExcept e :=
  ⟨decodeUInt64Pure digits, rfl⟩

end Hydra.Sql

-- Compatibility for callers using the original completion namespace.
namespace Hydra.Completion.Sql

export Hydra.Sql (parseUInt64 decodeUInt64 decodeUInt64_eq_ofExcept)

end Hydra.Completion.Sql
