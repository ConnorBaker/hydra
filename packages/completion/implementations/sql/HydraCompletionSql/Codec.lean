module

public import HydraCompletionApi.Completion
public import HydraCompletionApi.GrantRecovery
public import HydraSql.Batch
import HydraSql.Identifier
import all Init.System.ST

/-! Completion and grant codecs shared by the local SQL CLI adapters. -/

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

/-- The exact scalar expected from either basic completion table. -/
public def observationToken : Observation → String
  | .unknown => "unknown"
  | .pending => "pending"
  | .terminal d => outcomeName d

/-- The exact comparison token expected from either basic transaction. -/
public def resolutionToken : ResolveResult → String
  | .unknown => "unknown"
  | .committed => "committed"
  | .alreadyCommitted => "already-committed"
  | .conflict => "conflict"

local notation "World" => ST.Internal.Void IO.RealWorld

/-- A failed query propagates unchanged. Absence requires a successful
query returning the token for an unknown generation. -/
public theorem query_failed {α : Type} {action : IO α} {query : IO String}
    {parse : String → IO α} {s t : World} {err : IO.Error}
    (installed : action = (query >>= parse)) (failed : query s = .error err t) :
    action s = .error err t := by
  rw [installed]
  change EST.bind _ _ s = _
  unfold EST.bind
  rw [failed]

/-- Decode the observed status at the query's actual return boundary. -/
public theorem read_token {action : IO Observation} {query : IO String}
    {s t : World} {seen : Observation}
    (installed : action = (query >>= parseObservation))
    (returned : query s = .ok (observationToken seen) t) : action s = .ok seen t := by
  rw [installed]
  change EST.bind _ _ s = _
  unfold EST.bind
  rw [returned]
  cases seen with
  | terminal d => cases d <;> rfl
  | _ => rfl

/-- Decode the comparison made by the successful transaction. -/
public theorem resolve_token {action : IO ResolveResult} {query : IO String}
    {s t : World} {receipt : ResolveResult}
    (installed : action = (query >>= parseResolveResult))
    (returned : query s = .ok (resolutionToken receipt) t) : action s = .ok receipt t := by
  rw [installed]
  change EST.bind _ _ s = _
  unfold EST.bind
  rw [returned]
  cases receipt <;> rfl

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

end Sql
end Hydra.Completion
