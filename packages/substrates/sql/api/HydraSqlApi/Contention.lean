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
  c == ' ' || c == '\t' || c == ':' || c == '=' || c == '\'' || c == '"' ||
  c == '(' || c == ')' || c == '[' || c == ']'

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

/-- Extract the first valid 5-character SQLSTATE code following a word-bounded
`SQLSTATE` label in `message` (e.g. `"(SQLSTATE 40001): ..."`, `"SQLSTATE(40P01)"`). -/
public def extractSqlState (message : String) : Option String :=
  let lower := message.map Char.toLower
  match lower.splitOn "sqlstate" with
  | [] | [_] => none
  | first :: rest =>
    let rec go (prev : String) : List String → Option String
      | [] => none
      | seg :: more =>
        let leadingOk := match prev.toList.getLast? with
          | none => true
          | some c => !isAsciiAlphaNum c
        if leadingOk then
          match takeSqlState? seg.toList with
          | some code => some code
          | none => go seg more
        else go seg more
    go first rest

/-- Classify a 5-character SQLSTATE code into a structured contention or
connection-failure kind (`08xxx` and `57P01`–`57P03` map to `transientTransport`). -/
public def classifySqlState (sqlstate : String) : Option SqlContentionKind :=
  let upper := sqlstate.map Char.toUpper
  match upper with
  | "40001" => some .serializationFailure
  | "40P01" => some .deadlockDetected
  | "55P03" => some .lockNotAvailable
  | "23505" => some .uniqueViolation
  | "57P01" | "57P02" | "57P03" => some .transientTransport
  | _ =>
    if upper.length == 5 && upper.startsWith "08" && upper.toList.all isAsciiUpperOrDigit then
      some .transientTransport
    else none

/-- Whether a SQLSTATE code is a retryable concurrency/lock/connection failure. -/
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
  lower.contains "temporarily unavailable" ||
  lower.contains "service unavailable" ||
  lower.contains "grpc-status: 14" ||
  lower.contains "could not connect" ||
  lower.contains "network is unreachable" ||
  lower.contains "terminating connection" ||
  lower.contains "server closed the connection unexpectedly" ||
  lower.contains "failed to connect" ||
  lower.contains "unexpected eof" ||
  lower.contains ": eof" ||
  lower.contains "end of file"

/-- Check whether an `IO.Error` indicates a transient connection or transport
interruption. -/
public def isTransientTransportError (err : IO.Error) : Bool :=
  isTransientTransportMessage err.toString

/-- Extract the numeric extended SQLite error code from `[SQLITE_ERRCODE N]`. -/
public def extractSqliteErrcode (message : String) : Option Nat :=
  match (message.splitOn "[SQLITE_ERRCODE ").drop 1 |>.getLast? with
  | some rest =>
    match rest.splitOn "]" with
    | code :: _ => code.toNat?
    | [] => none
  | none => none

/-- Classify a SQLite extended error code (`SQLITE_BUSY` = 5, `SQLITE_LOCKED` = 6,
`SQLITE_CONSTRAINT_PRIMARYKEY` = 1555, `SQLITE_CONSTRAINT_UNIQUE` = 2067). -/
public def classifySqliteErrcode (code : Nat) : Option SqlContentionKind :=
  let primary := code &&& 0xff
  if primary == 5 || primary == 6 then some .sqliteBusy
  else if code == 1555 || code == 2067 then some .uniqueViolation
  else none

/-- Classify an error message into a structured `SqlContentionKind`.
When an explicit SQLSTATE code or SQLite extended errcode is present, only the
structured classifier is consulted so permanent schema errors never fall through
to substring matching. -/
public def classifyContentionMessage (message : String) : Option SqlContentionKind :=
  if let some code := extractSqlState message then
    classifySqlState code
  else if let some errcode := extractSqliteErrcode message then
    classifySqliteErrcode errcode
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

/-- Application-level PostgreSQL SQLSTATE codes (`P0401`–`P0409`) raised by
control-plane triggers and guards for structured classification. -/
public inductive SqlAppCode where
  /-- `P0401`: activation barrier refused transition. -/
  | activationBarrierRefused
  /-- `P0402`: plain fleet required. -/
  | plainFleetRequired
  /-- `P0403`: fleet mismatch. -/
  | fleetMismatch
  /-- `P0404`: directory pin mismatch. -/
  | directoryPinMismatch
  /-- `P0405`: worker gate closed. -/
  | workerGateClosed
  /-- `P0406`: worker actor mismatch. -/
  | workerActorMismatch
  /-- `P0407`: directory role invalid. -/
  | directoryRoleInvalid
  /-- `P0408`: stale activation token. -/
  | staleActivationToken
  /-- `P0409`: grant generation mismatch. -/
  | grantGenerationMismatch
  deriving DecidableEq, BEq, Repr

/-- Canonical 5-character PostgreSQL SQLSTATE string for an application code. -/
public def SqlAppCode.code : SqlAppCode → String
  | .activationBarrierRefused => "P0401"
  | .plainFleetRequired => "P0402"
  | .fleetMismatch => "P0403"
  | .directoryPinMismatch => "P0404"
  | .workerGateClosed => "P0405"
  | .workerActorMismatch => "P0406"
  | .directoryRoleInvalid => "P0407"
  | .staleActivationToken => "P0408"
  | .grantGenerationMismatch => "P0409"

/-- Parse a 5-character PostgreSQL SQLSTATE string (case-insensitively) into a
`SqlAppCode` if it matches one of `P0401`–`P0409`. -/
public def SqlAppCode.ofCode? (code : String) : Option SqlAppCode :=
  match code.map Char.toUpper with
  | "P0401" => some .activationBarrierRefused
  | "P0402" => some .plainFleetRequired
  | "P0403" => some .fleetMismatch
  | "P0404" => some .directoryPinMismatch
  | "P0405" => some .workerGateClosed
  | "P0406" => some .workerActorMismatch
  | "P0407" => some .directoryRoleInvalid
  | "P0408" => some .staleActivationToken
  | "P0409" => some .grantGenerationMismatch
  | _ => none

/-- Extract a structured `SqlAppCode` from an error message containing a
`SQLSTATE` tag, reusing `extractSqlState`. -/
public def extractAppCode (message : String) : Option SqlAppCode :=
  extractSqlState message >>= SqlAppCode.ofCode?

/-- Whether an error message carries a SQL backend marker: a structured
`SQLSTATE` code, a `[SQLITE_ERRCODE N]` tag, or a PostgreSQL/libpq/SQLite
client label. Used to avoid misclassifying database failures as remote
evaluator transport errors. -/
public def hasSqlBackendMarker (message : String) : Bool :=
  (extractSqlState message).isSome ||
  (extractSqliteErrcode message).isSome ||
  let lower := message.map Char.toLower
  lower.contains "postgresql" || lower.contains "libpq" || lower.contains "sqlite"

end Hydra.Sql
