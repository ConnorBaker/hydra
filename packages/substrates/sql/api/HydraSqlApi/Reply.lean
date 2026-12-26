module

public import Init.System.IO
public import Lean.Data.Json
public import HydraSqlApi.Batch
public import HydraSqlApi.Identifier

/-! Backend-agnostic SQL reply parsing, JSON field decoding, and SQL text
literal quoting combinators shared by SQLite and PostgreSQL adapters. -/

namespace Hydra.Sql

/-- Non-empty newline-delimited lines from a SQL adapter reply. -/
@[expose] public def nonEmptyLines (reply : String) : List String :=
  (reply.splitOn "\n").filter (!·.isEmpty)

/-- Parse a canonical decimal natural number (no leading zeros), returning
`invalid` on non-digits and `noncanonical` on leading zeros. -/
@[expose] public def parseCanonicalNat (invalid noncanonical text : String) : Except String Nat := do
  let some value := text.toNat? | throw invalid
  unless toString value == text do throw noncanonical
  return value

/-- Parse a canonical decimal natural number from a SQL reply field or return `message`. -/
@[expose] public def parseNat (message digits : String) : Except String Nat :=
  parseCanonicalNat message message digits

/-- Parse a canonical decimal natural number from a SQL reply field or raise `message`. -/
@[expose] public def parseNatIO (message digits : String) : IO Nat :=
  IO.ofExcept (parseNat message digits)

/-- Parse an optional decimal natural number field (`""` yields `none`). -/
@[expose] public def parseOptionalNat (message digits : String) : Except String (Option Nat) :=
  if digits.isEmpty then .ok none else some <$> parseNat message digits

/-- Parse an optional decimal natural number field (`""` yields `none`). -/
@[expose] public def parseOptionalNatIO (message digits : String) : IO (Option Nat) :=
  IO.ofExcept (parseOptionalNat message digits)

/-- Parse a boolean SQL reply field matching `trueTok` or `falseTok`, or return `message`. -/
@[expose] public def parseBool (trueTok falseTok message reply : String) : Except String Bool :=
  if reply == trueTok then .ok true
  else if reply == falseTok then .ok false
  else .error message

/-- Parse a boolean SQL reply field matching `trueTok` or `falseTok`, or raise `message`. -/
@[expose] public def parseBoolIO (trueTok falseTok message reply : String) : IO Bool :=
  IO.ofExcept (parseBool trueTok falseTok message reply)

/-- Decode lowercase hexadecimal bytes or return `message`. -/
public abbrev decodeHex := decodeBlobPure

/-- Decode canonical lowercase hexadecimal bytes with an optional exact byte
length check, or return `message`. -/
@[expose] public def decodeHexExact (message encoded : String) (size? : Option Nat := none) :
    Except String ByteArray :=
  match Hex.decodeExact encoded size? with
  | some bytes => .ok bytes
  | none => .error message

/-- Decode UTF-8 bytes into text or return `message`. -/
@[expose] public def decodeUtf8 (message : String) (bytes : ByteArray) : Except String String :=
  match String.fromUTF8? bytes with
  | some text => .ok text
  | none => .error message

/-- Decode a lowercase hexadecimal blob into UTF-8 text or return `message`. -/
@[expose] public def decodeHexUtf8 (message encoded : String) : Except String String :=
  match Hex.decodeUtf8 encoded with
  | some text => .ok text
  | none => .error message

/-- Decode a lowercase hexadecimal blob into UTF-8 text or return `message`. -/
public abbrev decodeTextBlob := decodeHexUtf8

/-- Decode a lowercase hexadecimal blob into UTF-8 text or raise `message`. -/
@[expose] public def decodeTextBlobIO (message encoded : String) : IO String :=
  IO.ofExcept (decodeTextBlob message encoded)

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

/-- Shared SQL `CASE` expression classifying an idempotent conditional write:
`'recorded'` when `insertedCond` holds, otherwise `'replayed'` if the existing
row in `table` matching `whereCond` satisfies `exactCond`, `'conflict'` if it
differs, and `'unknown'` if no row is visible. -/
@[expose] public def casClassifySql (insertedCond table whereCond exactCond : String) : String :=
  s!"SELECT CASE WHEN {insertedCond} THEN 'recorded' ELSE COALESCE((
    SELECT CASE WHEN {exactCond} THEN 'replayed' ELSE 'conflict' END
    FROM {table} WHERE {whereCond}), 'unknown') END"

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

/-- Execute `sql` through `tx` and require the exact reply `expected`, else throw `message`. -/
@[expose] public def checkReply (tx : Transaction) (sql expected message : String)
    (readOnly : Bool := false) : IO Unit := do
  unless (← tx sql readOnly) == expected do throw (IO.userError message)

/-- Parse an expected single non-empty line reply purely or return `message`. -/
@[expose] public def parseSingleLinePure (message reply : String)
    (parse : String → Except String α) : Except String α :=
  match nonEmptyLines reply with
  | [line] => parse line
  | _ => .error message

/-- Parse an expected single non-empty line reply or raise `message`. -/
@[expose] public def parseSingleLine (message reply : String) (parse : String → IO α) : IO α :=
  match nonEmptyLines reply with
  | [line] => parse line
  | _ => throw (IO.userError message)

/-- Parse an optional single-line reply purely (`""` yields `none`, rejecting embedded newlines). -/
@[expose] public def parseOptionalLinePure (reply : String) (parse : String → Except String α)
    (message : String := "unexpected multi-line reply from SQL adapter") :
    Except String (Option α) :=
  if reply.isEmpty then .ok none
  else if reply.contains '\n' then .error message
  else some <$> parse reply

/-- Parse an optional single-line reply (`""` yields `none`, rejecting embedded newlines). -/
@[expose] public def parseOptionalLine (reply : String) (parse : String → IO α)
    (message : String := "unexpected multi-line reply from SQL adapter") : IO (Option α) :=
  if reply.isEmpty then pure none
  else if reply.contains '\n' then throw (IO.userError message)
  else some <$> parse reply

/-- Parse every non-empty line of a SQL reply purely into an array. -/
@[expose] public def parseLinesPure (reply : String) (parse : String → Except String α) :
    Except String (Array α) :=
  (nonEmptyLines reply).toArray.mapM parse

/-- Parse every non-empty line of a SQL reply into an array. -/
@[expose] public def parseLines (reply : String) (parse : String → IO α) : IO (Array α) :=
  (nonEmptyLines reply).toArray.mapM parse

/-- Escape single quotes inside a SQL string literal body. -/
@[expose] public def sqlQuote (text : String) : String :=
  text.replace "'" "''"

/-- Wrap `text` as a single-quoted SQL text literal with escaped single quotes. -/
@[expose] public def sqlTextLiteral (text : String) : String :=
  s!"'{sqlQuote text}'"

/-- Wrap `text` as a single-quoted SQL text literal with escaped single quotes,
rejecting embedded NUL bytes. -/
@[expose] public def sqlTextLiteral? (text : String) : Except String String :=
  if text.contains '\x00' then .error "SQL text literal contains NUL byte"
  else .ok (sqlTextLiteral text)

/-- Format an optional string as either `NULL` or a quoted SQL text literal. -/
@[expose] public def sqlOptTextLiteral (text : Option String) : String :=
  match text with
  | none => "NULL"
  | some value => sqlTextLiteral value

end Hydra.Sql
