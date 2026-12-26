module

public import HydraCompletionApi.Completion
public import HydraCompletionApi.Evidence
public import HydraCompletionApi.GrantRecovery
public import HydraCompletionApi.LaunchRecovery
public import HydraCompletionApi.Reserved
public import HydraCompletionApi.ResourceReservation
public import HydraCompletionApi.Store
public import HydraSqlApi.Batch
public import HydraSqlApi.ReplyPlain
import HydraSqlApi.Identifier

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

/-- Text required for each guarded resolution result from SQL adapters. -/
public def authorizedResolutionToken : Authorized.ResolveResult → String
  | .committed => "committed"
  | .alreadyCommitted => "already-committed"
  | .conflict => "conflict"
  | .stale => "stale"
  | .unknown => "unknown"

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

/-- Decode a reserved grant or quota-refusal reply. -/
public def parseReservedGrant (answer : String) : IO ReservedGrant.Result := do
  if answer == "reservation-refused" then return .reservationRefused
  return .grant (← parseGrantResult answer)

/-- Decode an evidenced observation reply (`state` or `succeeded:hex`). -/
public def parseEvidencedObservation (invalidMsg invalidRefMsg answer : String) :
    IO (Evidenced.Observation ByteArray) :=
  match answer.splitOn ":" with
  | ["unknown"] => pure .unknown
  | ["pending"] => pure .pending
  | ["failed"] => pure (.terminal .failed)
  | ["cancelled"] => pure (.terminal .cancelled)
  | ["succeeded", encoded] => do
    let some reference := decodeBlob encoded | throw (IO.userError invalidRefMsg)
    pure (.terminal (.succeeded reference))
  | _ => throw (IO.userError invalidMsg)

/-- Decode `request:generation:assignment` lines of held slots. -/
public def parseHeldSlots (invalidMsg reply : String) :
    IO (Array (Key × Authorized.Assignment)) :=
  Hydra.Sql.parseLines reply fun row => do
    let [request, generation, assignment] := row.splitOn ":" | throw (IO.userError invalidMsg)
    return (⟨← Hydra.Sql.decodeUInt64 request, ← Hydra.Sql.decodeUInt64 generation⟩,
      ← Hydra.Sql.parseNatIO invalidMsg assignment)

/-- Encode a bounded byte array as lowercase hexadecimal or raise `message`. -/
public def encodeBoundedBlob (limit : Nat) (message : String) (bytes : ByteArray) : IO String := do
  if bytes.size > limit then throw (IO.userError message)
  return encodeBlob bytes

/-- Parse a two-token boolean SQL reply or raise `message`. -/
public abbrev parseBoolIO := Hydra.Sql.parseBoolIO

/-- Encode a nonempty UTF-8 worker identity or evidence string (1–4096 bytes) as lowercase hex. -/
public def encodeLaunchPartHex (value : String) : IO String := do
  let bytes := value.toUTF8
  unless !bytes.isEmpty && bytes.size ≤ 4096 do
    throw (IO.userError "worker execution identity and evidence must contain 1 through 4096 UTF-8 bytes")
  return encodeBlob bytes

/-- Decode a lowercase hex-encoded UTF-8 worker identity or evidence string. -/
public def decodeLaunchPart? (encoded : String) : Option String :=
  (decodeBlob encoded).bind String.fromUTF8?

/-- Decode a lowercase hex-encoded UTF-8 worker identity or evidence string, raising `err` on failure. -/
public def decodeLaunchPartIO (err : IO.Error) (encoded : String) : IO String := do
  let some value := decodeLaunchPart? encoded | throw err
  return value

/-- Decode a SQL launch permission token. -/
public def parseLaunchPermission (msg : String) : String → IO String
  | "unknown" => pure "unknown"
  | "unrecorded" => pure "unrecorded"
  | "claimed" => pure "claimed"
  | "retired-unused" => pure "retired-unused"
  | "retired-claimed" => pure "retired-claimed"
  | _ => throw (IO.userError msg)

/-- Decode a launch permission observation from SQLite or PostgreSQL. -/
public def parsePermission (err : IO.Error) : String → IO Hydra.Agent.Recovery.Permission
  | "unknown" => pure .unknown
  | "unrecorded" => pure .unrecorded
  | "claimed" => pure .claimed
  | "retired-unused" => pure .retiredUnused
  | "retired-claimed" => pure .retiredClaimed
  | _ => throw err

/-- Decode a launch claim outcome from SQLite or PostgreSQL. -/
public def parseClaim (err : IO.Error) : String → IO Hydra.Agent.Recovery.Claim
  | "acquired" => pure .acquired
  | "claimed" => pure .alreadyClaimed
  | "unknown" | "unrecorded" | "retired-unused" | "retired-claimed" => pure .refused
  | _ => throw err

/-- Decode a launch retirement outcome from SQLite or PostgreSQL. -/
public def parseRetirement (err : IO.Error) : String → IO Hydra.Agent.Recovery.Retirement
  | "retired-unused" => pure .unused
  | "claimed" | "retired-claimed" => pure .claimed
  | "unknown" | "unrecorded" => pure .unavailable
  | _ => throw err

/-- Decode a `boundary:occurrence:quiet_evidence` managed permission row. -/
public def parseManagedPermission (err : IO.Error) (answer : String) :
    IO (Option Hydra.Agent.Recovery.ManagedPermission) := do
  if answer.isEmpty then return none
  let [boundary, occurrence, evidence] := answer.splitOn ":" | throw err
  let identity : Hydra.Agent.Recovery.ExecutionIdentity :=
    ⟨← decodeLaunchPartIO err boundary, ← decodeLaunchPartIO err occurrence⟩
  let quiet ← if evidence.isEmpty then pure none else some <$> decodeLaunchPartIO err evidence
  return some ⟨identity, quiet⟩

/-- Decode newline-separated `request:generation|dispatch|occurrence` managed binding rows. -/
public def parseManagedBindings (err : IO.Error) (answer : String) :
    IO (Array (Hydra.Agent.Recovery.ManagedBinding UInt64 UInt64 String)) :=
  Hydra.Sql.parseLines answer fun row => do
    let [key, dispatch, occurrence] := row.splitOn "|" | throw err
    let #[key] ← parseDispatchKeys key | throw err
    let some dispatch ← parseDispatch dispatch | throw err
    return ⟨key, dispatch, ← decodeLaunchPartIO err occurrence⟩

/-- Validate a named reservation pool and its limits, returning canonical sorted
limits whose maxima fit within `maximum` (default signed 64-bit max). -/
public def validateLimits (pool : String) (limits : Array ResourceReservation.Limit)
    (maximum : Nat := 9223372036854775807) : Except String ResourceReservation.CanonicalLimits := do
  unless !pool.trimAscii.isEmpty do
    throw "configure a named pool with distinct resources and signed 64-bit limits"
  let canonical ← ResourceReservation.CanonicalLimits.ofArray limits
  unless canonical.entries.all (·.maximum ≤ maximum) do
    throw "configure a named pool with distinct resources and signed 64-bit limits"
  return canonical

/-- Shared precondition comparing a charged grant and its proposed successor
for an exact same-claimant assignment turnover. -/
public def turnoverComparison (oldKey nextKey : Key) (oldOp nextOp : UInt64)
    (oldClaimant nextClaimant : UInt64) (nextExpected : Option Authorized.Assignment)
    (assignment : Authorized.Assignment) : Bool :=
  oldKey == nextKey && oldOp != nextOp && oldClaimant == nextClaimant &&
    nextExpected == some assignment

/-- Execute a basic observation query and decode its reply (JSON-free). -/
public def readObservationUsing (run : String → IO String) (query : String) : IO Observation :=
  run query >>= parseObservation

/-- Execute a basic resolution statement and decode its reply (JSON-free). -/
public def resolveBasicUsing (run : String → IO String) (query : String) : IO ResolveResult :=
  run query >>= parseResolveResult

/-- Execute an authorized resolution statement and decode its reply (JSON-free). -/
public def resolveAuthorizedUsing (run : String → IO String) (query : String) :
    IO Authorized.ResolveResult :=
  run query >>= parseAuthorizedResolveResult

/-- Execute an evidenced observation query and decode its reply (JSON-free). -/
public def readEvidencedUsing (invalidMsg invalidRefMsg : String)
    (run : String → IO String) (query : String) : IO (Evidenced.Observation ByteArray) :=
  run query >>= parseEvidencedObservation invalidMsg invalidRefMsg

/-- Build a basic `Store` from an engine's reserve hook and raw SQL runners (JSON-free). -/
@[expose] public def mkBasicStore (reserve : Key → IO Unit)
    (resolveRun : Key → Outcome → IO String) (readRun : Key → IO String) : Store := {
  reserve := reserve
  resolve := fun k d => resolveRun k d >>= parseResolveResult
  read := fun k => readRun k >>= parseObservation
}

/-- Build a `GuardedStore` from an engine's reserve/assign hooks and raw SQL runners (JSON-free). -/
@[expose] public def mkGuardedStore (reserve : Key → IO Unit)
    (assign : Key → Option Authorized.Assignment → IO (Option Authorized.Assignment))
    (resolveRun : Key → Authorized.Assignment → Outcome → IO String)
    (readRun : Key → IO String) : GuardedStore := {
  reserve := reserve
  assign := assign
  resolve := fun k a d => resolveRun k a d >>= parseAuthorizedResolveResult
  read := fun k => readRun k >>= parseObservation
}

end Sql

end Hydra.Completion
