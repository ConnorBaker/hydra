module

import HydraFoundation.Hex

/-! Pure hexadecimal BLOB codecs shared across SQL adapters. -/

namespace Hydra.Sql

/-- Recover bytes from the lowercase hexadecimal representation emitted by SQL. -/
public def decodeBlob (encoded : String) : Option ByteArray :=
  Hex.decode encoded

/-- Recover bytes from lowercase hexadecimal or throw an I/O error with `message`. -/
public def decodeBlobIO (message : String) (encoded : String) : IO ByteArray := do
  let some bytes := decodeBlob encoded | throw (IO.userError message)
  return bytes

/-- Encode bytes for use in a hexadecimal SQL blob literal. -/
public def encodeBlob (bytes : ByteArray) : String :=
  Hex.encode bytes

end Hydra.Sql

-- Compatibility for callers using the original completion namespace.
namespace Hydra.Completion.Sql

export Hydra.Sql (encodeBlob decodeBlob decodeBlobIO)

end Hydra.Completion.Sql
