module

public import HydraCompletionApi.Completion
public import HydraCompletionApi.GrantRecovery
public import HydraCompletionApi.LaunchRecovery
public import HydraCompletionApi.Reserved
public import HydraCompletionApi.ResourceReservation
public import HydraCompletionApi.Store
public import HydraSqlApi.Batch
public import HydraSqlApi.Reply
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

/-- Check the 16384-byte limit on the original UTF-8, before any provider-specific tag. -/
@[inline] public def dispatchBytes (descriptor : String) : IO ByteArray := do
  if descriptor.utf8ByteSize > 16384 then
    throw (IO.userError "SQL dispatch descriptor exceeds 16384 UTF-8 bytes")
  return descriptor.toUTF8

/-- Encode the bounded bytes, including embedded NUL, as lowercase hexadecimal. -/
public def encodeDispatchDescriptor (descriptor : String) : IO String :=
  encodeBlob <$> dispatchBytes descriptor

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

@[inline] private def parseDispatchKey (row : String) : IO Key := do
  let [request, generation] := row.splitOn ":"
    | throw (IO.userError "unexpected recoverable dispatch key from SQL adapter")
  let some request := parseUInt64 request
    | throw (IO.userError "invalid request identifier in SQL dispatch snapshot")
  let some generation := parseUInt64 generation
    | throw (IO.userError "invalid generation in SQL dispatch snapshot")
  return { request, generation }

/-- Decode every key of a nonempty snapshot, rejecting blank rows. -/
public def parseDispatchKeys (answer : String) : IO (Array Key) :=
  if answer.isEmpty then pure #[] else (answer.splitOn "\n").toArray.mapM parseDispatchKey

/-- Decode a SQL snapshot of the pending dispatch. -/
public def parseDispatch (answer : String) :
    IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)) := do
  if answer == "none" then return none
  let invalid := IO.userError "unexpected recoverable dispatch from SQL adapter"
  let [operation, claimant, assignment, descriptor] := answer.splitOn ":" | throw invalid
  let some operation := parseUInt64 operation | throw invalid
  let some claimant := parseUInt64 claimant | throw invalid
  let some assignment := assignment.toNat? | throw invalid
  let some descriptor := Hydra.Hex.decodeUtf8 descriptor | throw invalid
  return some { operation, claimant, assignment, descriptor }

/-- Decode a reserved grant or quota-refusal reply. -/
public def parseReservedGrant (answer : String) : IO ReservedGrant.Result := do
  if answer == "reservation-refused" then return .reservationRefused
  return .grant (← parseGrantResult answer)

/-- Decode an evidenced observation reply (`state` or `succeeded:hex`). -/
public def parseEvidencedObservation (invalidMsg invalidRefMsg answer : String) :
    IO (Observation (Evidenced.Decision ByteArray)) :=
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

/-- Parse a two-token boolean SQL reply or raise `message`. -/
public abbrev parseBoolIO := Hydra.Sql.parseBoolIO

/-- Launch identities and evidence are nonempty and bounded by UTF-8 byte count. -/
@[inline] public def launchPartBytes (value : String) : IO ByteArray := do
  unless !value.isEmpty && value.utf8ByteSize ≤ 4096 do
    throw (IO.userError "worker execution identity and evidence must contain 1 through 4096 UTF-8 bytes")
  return value.toUTF8

/-- Lowercase hexadecimal for the SQLite launch journal. -/
public def encodeLaunchPartHex (value : String) : IO String :=
  encodeBlob <$> launchPartBytes value

private def decodeLaunchPartIO (err : IO.Error) (encoded : String) : IO String :=
  (Hydra.Hex.decodeUtf8 encoded).getDM (throw err)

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
    -- An absent key is a malformed binding, not an empty dispatch snapshot.
    if key.isEmpty then throw err
    let key ← parseDispatchKey key
    let some dispatch ← parseDispatch dispatch | throw err
    return ⟨⟨key, dispatch⟩, ← decodeLaunchPartIO err occurrence⟩

/-- Validate a named reservation pool and its limits, returning canonical sorted
limits whose maxima fit within `maximum` (default signed 64-bit max). -/
public def validateLimits (pool : String) (limits : Array ResourceReservation.Limit)
    (maximum : Nat := 9223372036854775807) : Except String (ResourceReservation.Canonical ResourceReservation.Limit) := do
  unless !pool.trimAscii.isEmpty do
    throw "configure a named pool with distinct resources and signed 64-bit limits"
  let canonical ← ResourceReservation.Canonical.ofArray limits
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
