module

public import Hydra.Denotation.Completion
public import Hydra.Denotation.GrantRecovery
public import Init.System.IO

/-! Encoding and command execution shared by the local SQL CLI adapters. -/

namespace Hydra.Completion
namespace Sql

/-- The outcome vocabulary used by both SQL adapters. -/
public def outcomeName : Outcome → String
  | .succeeded => "succeeded"
  | .failed => "failed"
  | .cancelled => "cancelled"

/-- Decode the answer to a successful read of authoritative history. -/
public def parseObservation : String → IO Observation
  | "unknown" => pure .unknown
  | "pending" => pure .pending
  | "succeeded" => pure (.terminal .succeeded)
  | "failed" => pure (.terminal .failed)
  | "cancelled" => pure (.terminal .cancelled)
  | _ => throw (IO.userError "unexpected completion observation from SQL adapter")

/-- Decode the result emitted by a successful resolution transaction. -/
public def parseResolveResult : String → IO ResolveResult
  | "committed" => pure .committed
  | "already-committed" => pure .alreadyCommitted
  | "conflict" => pure .conflict
  | "unknown" => pure .unknown
  | _ => throw (IO.userError "unexpected completion resolution result from SQL adapter")

/-- Decode a committed authority entry, including a settled assignment. -/
public def parseAuthorityEntry (answer : String) : IO Authorized.Entry := do
  let invalid := IO.userError "unexpected authority entry from SQL adapter"
  match answer.splitOn ":" with
  | ["unknown"] => return .unknown
  | ["pending"] => return .pending none
  | [state, encoded] =>
    let some assignment := encoded.toNat? | throw invalid
    match ← parseObservation state with
    | .pending => return .pending (some assignment)
    | .terminal outcome => return .terminal assignment outcome
    | .unknown => throw invalid
  | _ => throw invalid

/-- Decode a guarded resolution once its SQL transaction completes. -/
public def parseAuthorizedResolveResult : String → IO Authorized.ResolveResult
  | "committed" => pure .committed
  | "already-committed" => pure .alreadyCommitted
  | "conflict" => pure .conflict
  | "unknown" => pure .unknown
  | "stale" => pure .stale
  | _ => throw (IO.userError "unexpected guarded completion resolution result from SQL adapter")

/-- A nullable assignment value in canonical decimal text. -/
public def assignmentLiteral (assignment : Option Authorized.Assignment) : String :=
  assignment.elim "NULL" fun value => s!"'{value}'"

private def hexDigit (digit : Nat) : Char :=
  if digit < 10 then Char.ofNat ('0'.toNat + digit) else Char.ofNat ('a'.toNat + (digit - 10))

private def readHexDigit (digit : Char) : Option Nat :=
  if digit.isDigit then some (digit.toNat - '0'.toNat)
  else if 'a' ≤ digit ∧ digit ≤ 'f' then some (10 + (digit.toNat - 'a'.toNat))
  else none

private def decodeHex : List Char → ByteArray → Option ByteArray
  | [], bytes => some bytes
  | high :: low :: rest, bytes => do
    let high ← readHexDigit high
    let low ← readHexDigit low
    decodeHex rest (bytes.push (UInt8.ofNat (16 * high + low)))
  | [_], _ => none

/-- Recover bytes from the lowercase hexadecimal representation emitted by SQL. -/
public def decodeBlob (encoded : String) : Option ByteArray :=
  decodeHex encoded.toList ByteArray.empty

/-- Encode bytes for use in a hexadecimal SQL blob literal. -/
public def encodeBlob (bytes : ByteArray) : String :=
  bytes.foldl (init := "") fun text byte =>
    (text.push (hexDigit (byte.toNat / 16))).push (hexDigit (byte.toNat % 16))

/-- Encode exact UTF-8 bytes, including embedded NUL, as a bounded SQL CLI argument. -/
public def encodeDispatchDescriptor (descriptor : String) : IO String := do
  let bytes := descriptor.toUTF8
  if bytes.size > 16384 then
    throw (IO.userError "SQL dispatch descriptor exceeds 16384 UTF-8 bytes")
  return encodeBlob bytes

/-- Decode the answer to a durable grant or receipt replay. -/
public def parseGrantResult : String → IO GrantRecovery.Result
  | "rejected" => pure (.recorded .rejected)
  | "claimant-mismatch" => pure .claimantMismatch
  | "conflict" => pure .conflict
  | digits =>
    match digits.toNat? with
    | some assignment => pure (.recorded (.granted assignment))
    | none => throw (IO.userError "unexpected recoverable grant result from SQL adapter")

/-- Decode a receipt observation, including a snapshot in which no receipt exists. -/
public def parseGrantReceiptLookup (answer : String) : IO (Option GrantRecovery.Result) := do
  if answer == "unrecorded" then return none
  return some (← parseGrantResult answer)

private def parseUInt64 (decimal : String) : Option UInt64 := do
  let value ← decimal.toNat?
  if value < UInt64.size then some value.toUInt64 else none

/-- Decode the keys emitted by one current-dispatch snapshot query. -/
public def parseDispatchKeys (answer : String) : IO (Array Key) := do
  if answer.isEmpty then return #[]
  (answer.splitOn "\n").toArray.mapM fun row => do
    let [request, generation] := row.splitOn ":"
      | throw (IO.userError "unexpected recoverable dispatch key from SQL adapter")
    let some request := parseUInt64 request
      | throw (IO.userError "invalid request identifier in SQL dispatch snapshot")
    let some generation := parseUInt64 generation
      | throw (IO.userError "invalid generation in SQL dispatch snapshot")
    return { request, generation }

private def decodeDispatch (answer : String) : Option (GrantRecovery.Dispatch UInt64 UInt64 String) :=
  match answer.splitOn ":" with
  | [operation, claimant, assignment, descriptor] => do
    let operation ← parseUInt64 operation
    let claimant ← parseUInt64 claimant
    let assignment ← assignment.toNat?
    let descriptor ← decodeBlob descriptor
    let descriptor ← String.fromUTF8? descriptor
    return { operation, claimant, assignment, descriptor }
  | _ => none

/-- Decode a SQL snapshot of the pending dispatch. -/
public def parseDispatch (answer : String) :
    IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)) := do
  if answer == "none" then
    return none
  match decodeDispatch answer with
  | some dispatch => return some dispatch
  | none => throw (IO.userError "unexpected recoverable dispatch from SQL adapter")

private def runBatch (args : IO.Process.SpawnArgs)
    (input : Option String) (rejectStderr : Bool) : IO String := do
  let result ← IO.Process.output args input
  if result.exitCode != 0 then
    throw (IO.userError s!"{args.cmd} exited with status {result.exitCode}\n{result.stderr}")
  if rejectStderr && !result.stderr.trimAscii.isEmpty then
    throw (IO.userError s!"{args.cmd} reported an uncertain SQL operation\n{result.stderr}")
  return result.stdout.trimAscii.toString

/-- Run a batch client with an explicit process configuration. -/
public def runConfigured (args : IO.Process.SpawnArgs) (rejectStderr : Bool := false) :
    IO String :=
  runBatch args none rejectStderr

/-- Send a batch to a configured client's standard input. -/
public def runConfiguredInput (args : IO.Process.SpawnArgs) (input : String)
    (rejectStderr : Bool := false) : IO String :=
  runBatch args (some input) rejectStderr

/-- Run a batch client and interpret output only after its successful exit.
Some backends also need to treat warnings as an uncertain operation outcome. -/
public def run (executable : System.FilePath) (args : Array String)
    (rejectStderr : Bool := false) : IO String :=
  runConfigured { cmd := executable.toString, args } rejectStderr

/-- Send the command to a batch client's standard input. Read its output and
errors while writing the command, and apply the same exit checks as `run`. -/
public def runInput (executable : System.FilePath) (args : Array String) (input : String)
    (rejectStderr : Bool := false) : IO String :=
  runConfiguredInput { cmd := executable.toString, args } input rejectStderr

end Sql
end Hydra.Completion
