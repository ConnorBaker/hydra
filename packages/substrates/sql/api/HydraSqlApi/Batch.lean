module

import HydraFoundation.Hex

/-! Pure hexadecimal BLOB codecs shared across SQL adapters. -/

namespace Hydra.Sql

/-- Recover bytes from the lowercase hexadecimal representation emitted by SQL. -/
public def decodeBlob (encoded : String) : Option ByteArray :=
  Hex.decode encoded

/-- Encode bytes for use in a hexadecimal SQL blob literal. -/
public def encodeBlob (bytes : ByteArray) : String :=
  Hex.encode bytes

end Hydra.Sql

-- Compatibility for callers using the original completion namespace.
namespace Hydra.Completion.Sql

export Hydra.Sql (encodeBlob decodeBlob)

end Hydra.Completion.Sql
