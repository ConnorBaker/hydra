module

public import Init.System.IO

/-! Backend-agnostic SQL contention, SQLSTATE, and transient-transport error
classification helpers. These classifiers inspect client-observed error text
only and never certify whether a submitted write committed. -/

namespace Hydra.Sql

/-- Structured class of retry-relevant SQL contention or transport failures. -/
public inductive SqlContentionKind where
  /-- PostgreSQL `40001` (`serialization_failure`). -/
  | serializationFailure
  /-- PostgreSQL `40P01` (`deadlock_detected`). -/
  | deadlockDetected
  /-- PostgreSQL `55P03` (`lock_not_available`) or lock timeout. -/
  | lockNotAvailable
  /-- PostgreSQL `23505` (`unique_violation`). -/
  | uniqueViolation
  /-- SQLite busy or locked database contention. -/
  | sqliteBusy
  /-- Transient connection or transport interruption. -/
  | transientTransport
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Whether a contention kind typically warrants bounded retry of idempotent or
aborted operations. Unique violations (`23505`) represent key conflict rather
than transient lock contention. -/
public def SqlContentionKind.isRetryable : SqlContentionKind → Bool
  | .uniqueViolation => false
  | _ => true

private def isAsciiAlphaNum (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

private def isAsciiUpperOrDigit (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('A' ≤ c && c ≤ 'Z')

private def isSqlStateSep (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == ':' || c == '=' || c == '\'' || c == '"'

private def takeSqlState? (chars : List Char) : Option String :=
  let rec skipSep : List Char → List Char
    | c :: rest => if isSqlStateSep c then skipSep rest else c :: rest
    | [] => []
  match skipSep chars with
  | c1 :: c2 :: c3 :: c4 :: c5 :: rest =>
    let code := [c1, c2, c3, c4, c5].map Char.toUpper
    let boundaryOk := match rest with
      | [] => true
      | next :: _ => !isAsciiAlphaNum next
    if boundaryOk && code.all isAsciiUpperOrDigit then
      some (String.ofList code)
    else none
  | _ => none

/-- Extract the first valid 5-character SQLSTATE code following a `SQLSTATE`
label in `message` (e.g. `"(SQLSTATE 40001): ..."` or `"SQLSTATE '40P01'"`). -/
public def extractSqlState (message : String) : Option String :=
  let lower := message.map Char.toLower
  match lower.splitOn "sqlstate" with
  | [] | [_] => none
  | _ :: rest => rest.findSome? fun seg => takeSqlState? seg.toList

/-- Classify a 5-character SQLSTATE code into a structured contention kind. -/
public def classifySqlState (sqlstate : String) : Option SqlContentionKind :=
  match sqlstate.map Char.toUpper with
  | "40001" => some .serializationFailure
  | "40P01" => some .deadlockDetected
  | "55P03" => some .lockNotAvailable
  | "23505" => some .uniqueViolation
  | _ => none

/-- Whether a SQLSTATE code is a retryable concurrency/lock failure
(`40001`, `40P01`, or `55P03`). -/
public def isRetryableSqlState (sqlstate : String) : Bool :=
  match classifySqlState sqlstate with
  | some kind => kind.isRetryable
  | none => false

/-- Check whether `message` indicates a transient connection or transport
interruption rather than an application or schema error. -/
public def isTransientTransportMessage (message : String) : Bool :=
  let lower := message.map Char.toLower
  lower.contains "connection refused" ||
  lower.contains "connection reset" ||
  lower.contains "broken pipe" ||
  lower.contains "econnrefused" ||
  lower.contains "econnreset" ||
  lower.contains "timed out" ||
  lower.contains "timeout expired" ||
  lower.contains "deadline_exceeded" ||
  lower.contains "unavailable" ||
  lower.contains "could not connect" ||
  lower.contains "network is unreachable" ||
  lower.contains "terminating connection" ||
  lower.contains "server closed the connection unexpectedly" ||
  lower.contains "failed to connect" ||
  lower.contains "eof"

/-- Check whether an `IO.Error` indicates a transient connection or transport
interruption. -/
public def isTransientTransportError (err : IO.Error) : Bool :=
  isTransientTransportMessage err.toString

/-- Classify an error message into a structured `SqlContentionKind`, checking
embedded SQLSTATE codes first and falling back to PostgreSQL, SQLite, and
transient-transport diagnostic phrases. -/
public def classifyContentionMessage (message : String) : Option SqlContentionKind :=
  if let some kind := extractSqlState message >>= classifySqlState then
    some kind
  else
    let lower := message.map Char.toLower
    if lower.contains "could not serialize access" then
      some .serializationFailure
    else if lower.contains "deadlock detected" then
      some .deadlockDetected
    else if lower.contains "lock timeout" || lower.contains "lock not available" then
      some .lockNotAvailable
    else if lower.contains "duplicate key value violates unique constraint" then
      some .uniqueViolation
    else if lower.contains "database is locked" ||
            lower.contains "database table is locked" ||
            lower.contains "sqlite_busy" ||
            lower.contains "sqlite_locked" then
      some .sqliteBusy
    else if isTransientTransportMessage message then
      some .transientTransport
    else
      none

/-- Classify an `IO.Error` into a structured `SqlContentionKind`. -/
public def classifyContentionError (err : IO.Error) : Option SqlContentionKind :=
  classifyContentionMessage err.toString

/-- Whether `message` represents any recognized SQL contention or transient
transport error. -/
public def isContentionMessage (message : String) : Bool :=
  (classifyContentionMessage message).isSome

/-- Whether `message` represents a serialization failure (`40001`) or deadlock (`40P01`). -/
public def isSerializationOrDeadlock (message : String) : Bool :=
  match classifyContentionMessage message with
  | some .serializationFailure | some .deadlockDetected => true
  | _ => false

/-- Whether `message` represents lock contention (`55P03` / lock timeout). -/
public def isLockNotAvailable (message : String) : Bool :=
  classifyContentionMessage message == some .lockNotAvailable

/-- Whether `message` represents a unique constraint violation (`23505`). -/
public def isUniqueViolation (message : String) : Bool :=
  classifyContentionMessage message == some .uniqueViolation

end Hydra.Sql
