import Grpc
import HydraCompletionPostgres.Store
import HydraSqlPostgres.Transaction
import HydraCompletionSession
import Proto.Wire
import Std.Sync.Mutex
import HydraCompletionPostgresLaws.Store

namespace HydraCompletionTest

/-- Read a scalar protobuf field, using the last matching occurrence and the default zero. -/
private def fieldVarint (fields : Array Proto.Wire.Field) (number : Nat) : Except String UInt64 := do
  let mut result : UInt64 := 0
  for field in fields do
    if field.number == number && field.wireType == .varint then
      let (value, _) ← Proto.Wire.decodeVarint (Bytes.Slice.ofByteArray field.payload) 0
      result := value
  return result

private def decodeId (request : ByteArray) : Except String UInt64 := do
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray request)
  fieldVarint fields 1

private def decodeReport (request : ByteArray) : Except String (UInt64 × Outcome) := do
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray request)
  let id ← fieldVarint fields 1
  match (← fieldVarint fields 2).toNat with
  | 2 => return (id, .succeeded)
  | 3 => return (id, .failed)
  | _ => throw "completion requires a terminal outcome"

private def encodeAssignment (id : UInt64) : ByteArray :=
  if id == 0 then ByteArray.empty
  else Proto.Wire.encodeVarint (Proto.Wire.encodeKey ByteArray.empty 1 .varint) id

/-- Encode the `CompletionReply.state` enum from `lean-completion.proto`. -/
private def encodeReply (completion : Observation) : ByteArray :=
  match completion with
  | .unknown => ByteArray.empty
  | .pending => Proto.Wire.encodeUInt32 ByteArray.empty 1 1
  | .complete .succeeded => Proto.Wire.encodeUInt32 ByteArray.empty 1 2
  | .complete .failed => Proto.Wire.encodeUInt32 ByteArray.empty 1 3

private def service := "hydra.lean.test.v1.Completion"

def server (history : Std.Mutex History) : Grpc.Server :=
  let assigned := Grpc.Server.registerTyped Grpc.Server.empty service "Assign"
    decodeId encodeAssignment fun requestId => do
      match ← history.atomically (modifyGet (History.assign requestId)) with
      | none => pure (0, .resourceExhausted "assignment IDs exhausted")
      | some id => pure (id, .ok)
  let completed := Grpc.Server.registerTyped assigned service "Complete"
    decodeReport encodeReply fun (id, outcome) => do
      match ← history.atomically (modifyGet (History.complete id outcome)) with
      | .ok observed => pure (observed, .ok)
      | .error .unknownAssignment =>
        pure (.unknown, {code := .notFound, message := "unknown assignment"})
      | .error .conflictingOutcome =>
        pure (.unknown, {code := .failedPrecondition, message := "assignment already completed"})
  Grpc.Server.registerTyped completed service "GetCompletion" decodeId encodeReply fun id => do
    let observed ← history.atomically (History.observe id <$> get)
    return (observed, .ok)

end HydraCompletionTest

namespace HydraDurableCompletionTest

open Hydra.Completion
open Hydra.Protocol.CompletionSession (Message)

private abbrev Dispatch := GrantRecovery.Dispatch UInt64 UInt64 String

private def decodeKeyFields (fields : Array Proto.Wire.Field) : Except String Key := do
  return ⟨← HydraCompletionTest.fieldVarint fields 1, ← HydraCompletionTest.fieldVarint fields 2⟩

private def decodeKey (request : ByteArray) : Except String Key := do
  decodeKeyFields (← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray request))

/-- Read the last occurrence of an optional protobuf string. -/
private def fieldText? (fields : Array Proto.Wire.Field) (number : Nat) :
    Except String (Option String) := do
  let some field := fields.findRev? (fun field =>
    field.number == number && field.wireType == .lengthDelimited) | return none
  let some value := String.fromUTF8? field.payload | throw "string field must contain UTF-8"
  return some value

private def decimalAssignment (value : String) : Except String Authorized.Assignment := do
  let some assignment := value.toNat? | throw "assignment must be a decimal natural number"
  return assignment

private structure Grant where
  key : Key
  operation : UInt64
  request : GrantRecovery.Request UInt64 String

private def decodeGrant (request : ByteArray) : Except String Grant := do
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray request)
  let key ← decodeKeyFields fields
  let operation ← HydraCompletionTest.fieldVarint fields 3
  let claimant ← HydraCompletionTest.fieldVarint fields 4
  let expected ← (← fieldText? fields 5).mapM decimalAssignment
  let descriptor := (← fieldText? fields 6).getD ""
  return ⟨key, operation, ⟨claimant, expected, descriptor⟩⟩

private def encodeReceipt : GrantRecovery.Receipt → ByteArray
  | .granted assignment => Proto.Wire.encodeString ByteArray.empty 1 (toString assignment)
  | .rejected => ByteArray.empty

private def encodeDispatch : Option Dispatch → ByteArray
  | none => ByteArray.empty
  | some dispatch => ByteArray.empty
      |> (Proto.Wire.encodeKey · 1 .varint)
      |> (Proto.Wire.encodeVarint · dispatch.operation)
      |> (Proto.Wire.encodeKey · 2 .varint)
      |> (Proto.Wire.encodeVarint · dispatch.claimant)
      |> (Proto.Wire.encodeString · 3 (toString dispatch.assignment))
      |> (Proto.Wire.encodeString · 4 dispatch.descriptor)

private structure WorkerAssignment where
  key : Key
  claimant : UInt64
  assignment : Authorized.Assignment

private abbrev WorkerReport := (identity : WorkerAssignment) × (outcome : Outcome) ×
  Message (.assigned identity) (.completed identity outcome)

private def decodeWorkerReport (request : ByteArray) : Except String WorkerReport := do
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray request)
  let key ← decodeKeyFields fields
  let claimant ← HydraCompletionTest.fieldVarint fields 3
  let some raw ← fieldText? fields 4 | throw "worker report requires an assignment"
  let assignment ← decimalAssignment raw
  let outcome ← match (← HydraCompletionTest.fieldVarint fields 5).toNat with
    | 2 => pure Outcome.succeeded
    | 3 => pure Outcome.failed
    | _ => throw "worker report requires a success or failure outcome"
  let identity : WorkerAssignment := ⟨key, claimant, assignment⟩
  return ⟨identity, outcome, .complete identity outcome⟩

private def encodeObservation (observation : Observation) : ByteArray :=
  match observation with
  | .unknown => ByteArray.empty
  | .pending => Proto.Wire.encodeUInt32 ByteArray.empty 1 1
  | .terminal .succeeded => Proto.Wire.encodeUInt32 ByteArray.empty 1 2
  | .terminal .failed => Proto.Wire.encodeUInt32 ByteArray.empty 1 3
  | .terminal .cancelled => Proto.Wire.encodeUInt32 ByteArray.empty 1 4

private def encodeResolution (replayed : Bool) : ByteArray :=
  if replayed then Proto.Wire.encodeBool ByteArray.empty 1 true else ByteArray.empty

structure GrantFailpoint where
  operation : UInt64
  marker : System.FilePath
  gate : System.FilePath

/-- The adapter has returned a successful grant. Signal the fixture and block
before the response writes to the gRPC connection. -/
private def pauseAfterGrant (failpoint : Option GrantFailpoint) (operation : UInt64)
    (receipt : GrantRecovery.Receipt) : IO Unit := do
  let some point := failpoint | return ()
  let .granted _ := receipt | return ()
  if point.operation == operation then
    IO.FS.writeFile point.marker "committed\n"
    let gate ← IO.FS.Handle.mk point.gate .read
    discard <| gate.getLine

private def registerDurable (server : Grpc.Server) (method : String)
    (decode : ByteArray → Except String Request) (encode : Reply → ByteArray)
    (handle : Request → IO (Except Grpc.Status Reply)) : Grpc.Server :=
  server.registerTyped "hydra.lean.test.v1.DurableCompletion" method decode
    (fun response : Option Reply => response.elim ByteArray.empty encode) fun request => do
      let response ← try handle request catch _ =>
        pure (.error (.unavailable "durable completion operation left its outcome unconfirmed"))
      match response with
      | .ok reply => return (some reply, .ok)
      | .error status => return (none, status)

/-- A trusted fixture client supplies its identity as a request field. The store
checks their correspondence to durable grants and resolves current authority
atomically. These handlers share no process-local assignment or receipt state. -/
def register (base : Grpc.Server) (store : RecoverableStore)
    (failpoint : Option GrantFailpoint) : Grpc.Server :=
  let reserved := registerDurable base "Reserve" decodeKey (fun () => ByteArray.empty) fun key => do
    store.reserve key
    return .ok ()
  let granted := registerDurable reserved "Grant" decodeGrant encodeReceipt fun grant => do
    match ← store.grant grant.key grant.operation grant.request with
    | .recorded receipt =>
      pauseAfterGrant failpoint grant.operation receipt
      return .ok receipt
    | .conflict =>
      return .error { code := .failedPrecondition, message := "grant operation has different arguments" }
    | .claimantMismatch => return .error (.permissionDenied "grant operation belongs to another claimant")
  let dispatched := registerDurable granted "GetPendingDispatch" decodeKey encodeDispatch fun key =>
    return .ok (← store.dispatch key)
  let resolved := registerDurable dispatched "Resolve" decodeWorkerReport encodeResolution fun
      ⟨_, _, .complete identity outcome⟩ => do
    match ← store.resolve identity.key identity.claimant identity.assignment outcome with
    | .committed => return .ok false
    | .alreadyCommitted => return .ok true
    | .conflict => return .error { code := .alreadyExists, message := "assignment recorded a different outcome" }
    | .unknown => return .error { code := .notFound, message := "unknown request generation" }
    | .stale => return .error { code := .failedPrecondition, message := "assignment has no authority" }
  registerDurable resolved "Observe" decodeKey encodeObservation fun key => return .ok (← store.read key)

end HydraDurableCompletionTest

private def startServer (address : String) (psql : Option System.FilePath)
    (failpoint : Option HydraDurableCompletionTest.GrantFailpoint := none) : IO Unit := do
  let [host, rawPort] := address.splitOn ":" | throw (IO.userError "expected host:port")
  let some port := rawPort.toNat? | throw (IO.userError "expected a decimal port")
  if host.isEmpty || port == 0 || port > 65535 then
    throw (IO.userError "expected a host and a port in 1 through 65535")
  let history ← Std.Mutex.new (#[] : HydraCompletionTest.History)
  let legacy := HydraCompletionTest.server history
  let server ← match psql with
    | none => pure legacy
    | some executable => do
      let tx : Hydra.Sql.Postgres.Transaction := Hydra.Sql.Postgres.transactionOn { cmd := executable.toString }
      let store ← Hydra.Completion.Postgres.openRecoverableWith tx
      pure (HydraDurableCompletionTest.register legacy store failpoint)
  Grpc.Server.serveH2c server { host, port := port.toUInt16 }

def main : List String → IO Unit
  | [address] => startServer address none
  | [address, psql] => startServer address (some psql)
  | [address, psql, operation, marker, gate] => do
    let some op := operation.toNat? | throw (IO.userError "expected a decimal grant operation ID")
    if op ≥ UInt64.size then
      throw (IO.userError "grant operation ID does not fit uint64")
    startServer address (some psql) (some ⟨op.toUInt64, marker, gate⟩)
  | _ => throw (IO.userError "expected ADDRESS [PSQL [GRANT_OPERATION COMMITTED_MARKER REPLY_GATE]]")
