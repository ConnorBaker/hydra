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

/-- Parse a canonical decimal natural number from a SQL reply field or raise `message`. -/
@[expose] public def parseNatIO (message digits : String) : IO Nat := do
  let some value := digits.toNat? | throw (IO.userError message)
  unless toString value == digits do throw (IO.userError message)
  return value

/-- Parse an optional decimal natural number field (`""` yields `none`). -/
@[expose] public def parseOptionalNatIO (message digits : String) : IO (Option Nat) :=
  if digits.isEmpty then pure none else some <$> parseNatIO message digits

/-- Decode a lowercase hexadecimal blob into UTF-8 text or raise `message`. -/
@[expose] public def decodeTextBlobIO (message encoded : String) : IO String := do
  let bytes ← decodeBlobIO message encoded
  let some text := String.fromUTF8? bytes | throw (IO.userError message)
  return text

/-- Decode a JSON array row returned by a SQL query or raise `message`. -/
@[expose] public def decodeJsonArr (message row : String) : IO (Array Lean.Json) :=
  match Lean.Json.parse row >>= Lean.Json.getArr? with
  | .ok fields => pure fields
  | .error _ => throw (IO.userError s!"{message} (bytes={row.utf8ByteSize})")

/-- Decode a string-encoded `UInt64` identifier from a JSON value. -/
@[expose] public def decodeJsonUInt64 (json : Lean.Json) : IO UInt64 := do
  let digits : String ← IO.ofExcept (Lean.fromJson? json)
  decodeUInt64 digits

/-- Parse an expected single non-empty line reply or raise `message`. -/
@[expose] public def parseSingleLine (message reply : String) (parse : String → IO α) : IO α :=
  match nonEmptyLines reply with
  | [line] => parse line
  | _ => throw (IO.userError message)

/-- Parse an optional single-line reply (`""` yields `none`, rejecting embedded newlines). -/
@[expose] public def parseOptionalLine (reply : String) (parse : String → IO α)
    (message : String := "unexpected multi-line reply from SQL adapter") : IO (Option α) :=
  if reply.isEmpty then pure none
  else if reply.contains '\n' then throw (IO.userError message)
  else some <$> parse reply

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
