module

public import Init.System.IO

/-! Bounded decimal identifiers shared by SQL adapters. -/

namespace Hydra.Sql

private def identifier (digits : String) : Except String UInt64 := do
  let some value := digits.toNat?
    | throw "invalid unsigned integer from SQL realization registry"
  if fits : value < UInt64.size then return UInt64.ofNatLT value fits
  throw "identifier exceeds UInt64 in SQL realization registry"

/-- Reject malformed and out-of-range identifiers before conversion. -/
public def parseUInt64 (digits : String) : Option UInt64 :=
  (identifier digits).toOption

/-- Preserve the original registry diagnostics for SQL clients. -/
public def decodeUInt64 (digits : String) : IO UInt64 :=
  IO.ofExcept (identifier digits)

end Hydra.Sql

-- Compatibility for callers using the original completion namespace.
namespace Hydra.Completion.Sql

export Hydra.Sql (parseUInt64 decodeUInt64)

end Hydra.Completion.Sql
