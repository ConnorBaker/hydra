module

public import HydraWorkerRpc.Grpc
public import HydraWorkerRpc.Grpc.Activities.Generated
public import HydraNixActivityApi.Activity.Types

/-! An optional read after a matching scoped result. This method has no
control command or access to launch, completion or settlement. -/

public section

namespace Hydra.Agent.Grpc.Activities

open Hydra.Agent.Control (DispatchHandle)
open hydra_activities_v1 (ActivityQuery ActivityReply)

/-- A request for observations of the exact successful dispatch. -/
structure Query where
  scope : String
  handle : DispatchHandle
  evidence : Evidence
  deriving DecidableEq

abbrev Rows := Array Store.Realization.Activity
abbrev Lookup := DispatchHandle → Evidence → IO (Option Rows)

private def service := "hydra.activities.v1.WorkerActivities"
private def method := "Read"

def encodeRequest (q : Query) : ByteArray :=
  ActivityQuery.encode ⟨q.scope, encodeHandle q.handle, encodeEvidence q.evidence⟩

/-- Pure domain and wire-size check guaranteeing `decodeRequest (encodeRequest q) = some q`. -/
def validQuery (q : Query) : Bool :=
  ReservationScope.valid q.scope && validHandle q.handle && validEvidence q.evidence &&
    (encodeRequest q).size ≤ 32768

def decodeRequest (bytes : ByteArray) : Option Query := do
  guard (bytes.size ≤ 32768)
  let wire ← (ActivityQuery.decode bytes).toOption
  guard (ReservationScope.valid wire.scope)
  let handle ← (decodeHandle wire.dispatch).toOption
  let evidence ← (decodeEvidence wire.evidence).toOption
  let q := Query.mk wire.scope handle evidence
  guard (encodeRequest q == bytes)
  return q

private def encodeRow (row : Store.Realization.Activity) : ByteArray :=
  let kind := match row.kind with
    | .build => "build"
    | .copy => "copy"
    | .substitute => "substitute"
  hydra_activities_v1.Activity.encode ⟨kind, row.subject, row.closed⟩

private def decodeRow (bytes : ByteArray) : Option Store.Realization.Activity := do
  let row ← (hydra_activities_v1.Activity.decode bytes).toOption
  let kind ← match row.kind with
    | "build" => some Store.Realization.ActivityKind.build
    | "copy" => some .copy
    | "substitute" => some .substitute
    | _ => none
  guard (!row.subject.isEmpty)
  return { kind, subject := row.subject, closed := row.closed }

/-- The explicit observed flag distinguishes an empty trace from absence.
The generated nested message uses the library's repeated-field codec. -/
def encodeReply (q : Query) (rows : Rows) : ByteArray :=
  ActivityReply.encode ⟨encodeRequest q, encodeRepeatedBytes rows encodeRow, true⟩

/-- Check the wire budget before retaining an observation. Every valid
scope has the same 64-byte width. The sizing value never leaves this check. -/
def fits (h : DispatchHandle) (e : Evidence) (rows : Rows) : Bool :=
  let q : Query := ⟨String.ofList (List.replicate 64 '0'), h, e⟩
  rows.size ≤ 4096 && (encodeRequest q).size ≤ 32768 &&
    (encodeReply q rows).size ≤ 2 * 1024 * 1024

def candidate (bytes : ByteArray) : Option (Query × Rows) := do
  guard (bytes.size ≤ 2 * 1024 * 1024)
  let wire ← (ActivityReply.decode bytes).toOption
  guard wire.observed
  let actual ← decodeRequest wire.query
  let entries ← (decodeRepeatedBytes wire.rows).toOption
  guard (entries.size ≤ 4096)
  let rows ← entries.mapM decodeRow
  guard (encodeReply actual rows == bytes)
  return (actual, rows)

def decodeReply (q : Query) (bytes : ByteArray) : Option Rows :=
  match candidate bytes with
  | some (actual, rows) => if actual = q then some rows else none
  | none => none

private def handleAuthorized (identity : Option String) (authority : RouteAuthority)
    (allowed : String → Bool) (lookup : Lookup) (q : Query) : OptionT IO ByteArray := do
  let .ok (history, activation) ← OptionT.lift authority.read.toBaseIO | failure
  guard (ReservationScope.permitsWorker identity (some history) activation authority.claimant
    q.handle.dispatch.claimant q.scope && allowed q.handle.dispatch.descriptor)
  let .ok (some rows) ← OptionT.lift (lookup q.handle q.evidence).toBaseIO | failure
  guard (rows.size ≤ 4096 && rows.all (fun row => row.provider.isNone && row.status.isNone &&
    row.elapsedMs.isNone && row.observedElapsedMs.isNone && !row.subject.isEmpty))
  let result := encodeReply q rows
  guard (result.size ≤ 2 * 1024 * 1024)
  return result

private def handlerSpec (identity : Option String) (authority : RouteAuthority)
    (allowed : String → Bool) (lookup : Lookup) :
    Hydra.Transport.Grpc.UnaryHandlerSpec Query ByteArray where
  decode bytes := (decodeRequest bytes).elim (.error "invalid worker activity query") .ok
  action q := do
    match ← (handleAuthorized identity authority allowed lookup q).run with
    | some result => return .ok result
    | none => return .error (_root_.Grpc.Status.unavailable "worker activities unavailable")
  encode := id

def handle (identity : Option String) (authority : RouteAuthority)
    (allowed : String → Bool) (lookup : Lookup) : _root_.Grpc.UnaryHandler :=
  (handlerSpec identity authority allowed lookup).handler

def register (server : _root_.Grpc.Server) (identity : Option String) (authority : RouteAuthority)
    (allowed : String → Bool) (lookup : Lookup) : _root_.Grpc.Server :=
  (handlerSpec identity authority allowed lookup).register server service method

def fetch (endpoint : Hydra.Transport.Grpc.Endpoint) (deadline : Nat) (request : ByteArray) : IO ByteArray :=
  Hydra.Transport.Grpc.UnaryEndpoint.callBodyBefore
    ⟨service, method, "worker activities", 2 * 1024 * 1024, 2 * 1024 * 1024 + 32768⟩
    endpoint deadline request

def read (query : Query) (call : ByteArray → IO ByteArray) : IO (Option Rows) := OptionT.run do
  let .ok bytes ← OptionT.lift (call (encodeRequest query)).toBaseIO | failure
  OptionT.mk (pure (decodeReply query bytes))

/-- Honor the supplemental deadline. A missing method or lost reply cannot
invalidate the already observed worker result. -/
def client (endpoint : Hydra.Transport.Grpc.Endpoint) (deadline : Nat) (q : Query) : IO (Option Rows) :=
  OptionT.run do
    guard ((← OptionT.lift IO.monoMsNow) < deadline)
    let rows ← OptionT.mk (read q (fetch endpoint deadline))
    guard ((← OptionT.lift IO.monoMsNow) < deadline)
    return rows

end Hydra.Agent.Grpc.Activities
