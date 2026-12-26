module

public import Lean.Data.Json
public import HydraSqlApi.ReplyPlain

/-! Backend-agnostic SQL JSON reply decoding combinators, re-exporting all
JSON-free helpers from `HydraSqlApi.ReplyPlain`. -/

namespace Hydra.Sql

/-- Decode a canonical lowercase hexadecimal blob containing UTF-8 JSON for `α`,
verifying that re-encoding `(Lean.toJson value).compress` yields the exact same
hexadecimal text (rejecting whitespace, field reordering, uppercase hex, or
dropped unknown fields). -/
@[expose] public def decodeCanonicalJsonHex [Lean.FromJson α] [Lean.ToJson α]
    (invalidMessage noncanonicalMessage encoded : String) : Except String α := do
  let raw ← decodeTextBlob invalidMessage encoded
  let value : α ← match Lean.Json.parse raw >>= Lean.fromJson? with
    | .ok parsed => .ok parsed
    | .error err => .error err
  unless encodeBlob (Lean.toJson value).compress.toUTF8 == encoded do
    throw noncanonicalMessage
  return value

/-- Parse JSON from `text` and decode as `α`, reporting byte length without echoing payloads. -/
@[expose] public def parseJsonAs [Lean.FromJson α] (text : String) : Except String α :=
  if text.isEmpty then .error "empty JSON input (bytes=0)"
  else
    match Lean.Json.parse text with
    | .error err => .error s!"JSON parse error (bytes={text.utf8ByteSize}): {err}"
    | .ok json =>
      (Lean.fromJson? json).mapError fun _ =>
        s!"JSON decode error (bytes={text.utf8ByteSize})"

/-- Decode UTF-8 bytes and parse JSON as `α`. -/
@[expose] public def parseUtf8Json [Lean.FromJson α] (message : String) (bytes : ByteArray) :
    Except String α := do
  parseJsonAs (← decodeUtf8 message bytes)

/-- Decode a JSON array row returned by a SQL query or return `message`. -/
@[expose] public def decodeJsonArrPure (message row : String) : Except String (Array Lean.Json) :=
  match Lean.Json.parse row >>= Lean.Json.getArr? with
  | .ok fields => .ok fields
  | .error _ => .error s!"{message} (bytes={row.utf8ByteSize})"

/-- Decode a JSON array row returned by a SQL query or raise `message`. -/
@[expose] public def decodeJsonArr (message row : String) : IO (Array Lean.Json) :=
  IO.ofExcept (decodeJsonArrPure message row)

/-- Decode a string-encoded `UInt64` identifier from a JSON value. -/
@[expose] public def decodeJsonUInt64Pure (json : Lean.Json) : Except String UInt64 := do
  let digits : String ← Lean.fromJson? json
  decodeUInt64Pure digits

/-- Decode a string-encoded `UInt64` identifier from a JSON value. -/
@[expose] public def decodeJsonUInt64 (json : Lean.Json) : IO UInt64 :=
  IO.ofExcept (decodeJsonUInt64Pure json)

end Hydra.Sql
