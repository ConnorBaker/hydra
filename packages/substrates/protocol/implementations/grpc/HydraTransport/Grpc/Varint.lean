module

public import Proto.Wire
import all Proto.Wire

/-! Consume one unsigned protobuf varint at a time from a bounded message.
The pinned encoder accepts a running accumulator. The inverse leaves the
following fields untouched. -/

public section

namespace Hydra.Transport.Grpc.Varint

open Proto.Wire (encodeVarint)

def take : Nat → List UInt8 → Option (UInt64 × List UInt8)
  | 0, _ | _, [] => none
  | fuel + 1, byte :: rest =>
    if byte < 128 then some (byte.toUInt64, rest)
    else do
      let (high, tail) ← take fuel rest
      guard (high ≠ 0 ∧ high < 2^57)
      return ((high.toNat * 128 + (byte.toNat - 128)).toUInt64, tail)

/-- Read at most ten bytes, rejecting truncation, overflow and redundant groups. -/
def read := take 10

/-- Bytes emitted by the pinned encoder without a preceding field. -/
def digits (v : UInt64) := (encodeVarint ByteArray.empty v).data.toList

end Hydra.Transport.Grpc.Varint
