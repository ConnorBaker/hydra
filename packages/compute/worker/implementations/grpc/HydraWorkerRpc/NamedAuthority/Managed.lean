module

public import HydraWorkerRpc.NamedAuthority.Managed.Codec
public import HydraWorker.NamedAuthority.Worker

/-! One trusted managed worker per protected authority route. Expose the
ordinary exact dispatch checks, but never accept a direct claim. All
physical invocations have fresh challenges, including after reply loss. -/

public section

namespace Hydra.Agent.NamedAuthority.Managed

open Hydra.Completion Hydra.Agent.Recovery
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Transport.Grpc

private def pack (h : DispatchHandle) : Dispatch :=
  ⟨h.key.request, h.key.generation, h.dispatch.operation, h.dispatch.claimant,
    h.dispatch.assignment, h.dispatch.descriptor⟩

private def Dispatch.handle (h : Dispatch) : DispatchHandle :=
  ⟨⟨h.request, h.generation⟩, h.operation, h.claimant, h.assignment, h.descriptor⟩

private def service := "hydra.authority.v1.ManagedAuthority"

private def mismatch := IO.userError "unexpected managed authority reply"

private def call (endpoint : Endpoint) (route : Route) (command : Command) : IO Result := do
  let request := encodeRequest (← IO.getRandomBytes 32) route command
  let decoded ← IO.ofExcept (decodeRequest route request)
  unless decoded = command do throw mismatch
  let bytes ← endpoint.withConnectionBefore (← endpoint.deadline)
      (maxReceivedWireBytes := some (2 * maxReply)) fun connection => do
    let response ← boundedUnaryResponse connection (2 * maxReply) service "Invoke" endpoint.authority request
    unaryBody "managed authority" maxReply response
  IO.ofExcept (decodeReply route request bytes)

/-- Load the protected grant, retirement and any requested registration. -/
def winner (endpoint : Endpoint) (route : Route) (request : Query) : IO Answer := do
  let .winner result ← call endpoint route (.winner request) | throw mismatch
  return result

/-- The detached process reads the original managed launch identity. -/
def read (endpoint : Endpoint) (route : Route) (h : DispatchHandle) : IO (Option ManagedPermission) := do
  let .read claim ← call endpoint route (.read (pack h)) | throw mismatch
  return claim.map fun (b, o, q) => ⟨⟨b, o⟩, q⟩

private def managed (endpoint : Endpoint) (route : Route) :
    ManagedJournal UInt64 UInt64 String where
  read k d := read endpoint route ⟨k, d⟩
  claim k d i := do
    match ← call endpoint route (.claim (pack ⟨k, d⟩) i.boundary i.occurrence) with
    | .acquired => return .acquired
    | .alreadyClaimed => return .alreadyClaimed
    | .refused => return .refused
    | _ => throw mismatch
  recordQuiet k d q := do
    let .quiet ok ← call endpoint route (.quiet (pack ⟨k, d⟩) q.identity.boundary
      q.identity.occurrence q.evidence) | throw mismatch
    return ok
  retireUnsettled k d i := do
    let .retire ok ← call endpoint route (.retire (pack ⟨k, d⟩) i.boundary i.occurrence)
      | throw mismatch
    return ok
  unsettled b scan := do
    let cursor := scan.after.map fun a => (a.key.request, a.key.generation, a.assignment)
    let some size := scan.limit | throw (IO.userError "managed remote inventory requires a bounded page")
    let .scan rows ← call endpoint route (.scan b cursor size) | throw mismatch
    unless rows.size ≤ size && rows.all (·.1.claimant == route.claimant) do throw mismatch
    return rows.map fun (d, o) => ⟨d.handle.key, d.handle.dispatch, o⟩

/-- Managed claim and retirement share the same lineage as completion. -/
def openWorker (endpoint : Endpoint) (route : Route)
    (boundary : ExecutionAuthority.ManagedExecution UInt64 UInt64 String Output) :
    IO (ExecutionAuthority.Worker UInt64 UInt64 String Output) := do
  let common := Grpc.client endpoint
  let journal := { route.journal common with managed := some (managed endpoint route) }
  ExecutionAuthority.openManagedWorkerAt journal.lineage (route.execution common)
    (fun h => do
      let .release ok ← common route (.release h) | throw mismatch
      return ok) journal boundary

private def invoke (route : Route) (journal : ManagedJournal UInt64 UInt64 String)
    (lookup : Query → IO Answer) (command : Command) : IO Result := do
  let check := fun (d : Dispatch) => do
    unless d.claimant == route.claimant do throw (IO.userError "unexpected managed claimant")
    pure d.handle
  match command with
  | .read d =>
    let h ← check d
    return .read ((← journal.read h.key h.dispatch).map fun p =>
      (p.identity.boundary, p.identity.occurrence, p.quiescence))
  | .claim d b o =>
    let h ← check d
    match ← journal.claim h.key h.dispatch ⟨b, o⟩ with
    | .acquired => return .acquired
    | .alreadyClaimed => return .alreadyClaimed
    | .refused => return .refused
  | .quiet d b o e =>
    let h ← check d
    return .quiet (← journal.recordQuiet h.key h.dispatch ⟨⟨b, o⟩, e⟩)
  | .retire d b o =>
    let h ← check d
    return .retire (← journal.retireUnsettled h.key h.dispatch ⟨b, o⟩)
  | .scan b cursor size =>
    unless 0 < size && size ≤ 32 do throw (IO.userError "invalid managed page size")
    let after := cursor.map fun (r, g, a) => ManagedCursor.mk ⟨r, g⟩ a
    let rows ← journal.unsettled b { after, limit := some size }
    unless rows.all (·.dispatch.claimant == route.claimant) do
      throw (IO.userError "execution boundary shared by multiple claimants")
    return .scan (rows.map fun row => (pack ⟨row.key, row.dispatch⟩, row.occurrence))
  | .winner request => return .winner (← lookup request)

/-- Register common control operations separately from managed journal
operations. The authority checks a retired, drained claim before projecting
a release to a key and assignment. -/
def serve (host : String) (port : UInt16) (route : Route) (verify : IO Unit)
    (store : ReservedStore) (launches : Journal UInt64 UInt64 String) (lookup : Query → IO Answer) :
    IO Unit := do
  let some journal := launches.managed | throw (IO.userError "missing managed authority journal")
  let common : Call := fun submitted command => do
    unless submitted == route do throw (IO.userError "unexpected authority route")
    verify
    let check := fun (h : DispatchHandle) => do
      unless h.dispatch.claimant == route.claimant do throw (IO.userError "unexpected claimant")
    match command with
    | .verify => return .verified
    | .permission h =>
      check h
      return .permission (← launches.read h.key h.dispatch)
    | .current h =>
      check h
      return .current (decide ((← store.dispatch h.key) = some h.dispatch))
    | .retire h =>
      check h
      return .retire (← launches.retire h.key h.dispatch)
    | .resolve h outcome =>
      check h
      unless (← journal.read h.key h.dispatch).isSome do throw (IO.userError "missing managed claim")
      return .resolve (← store.resolve h.key route.claimant h.dispatch.assignment outcome)
    | .release h =>
      check h
      match ← launches.read h.key h.dispatch with
      | .retiredUnused => pure ()
      | .retiredClaimed =>
        unless (← journal.read h.key h.dispatch).any (·.quiescence.isSome) do
          throw (IO.userError "managed execution has not drained")
      | _ => throw (IO.userError "launch has not retired")
      return .release (← store.release h.key h.dispatch.assignment)
    | .claim .. | .claimAt .. => throw (IO.userError "direct launch disabled")
  let server := Grpc.register { _root_.Grpc.Server.empty with maxMsgSize := maxRequest } common
  let server := registerUnary server service "Invoke" fun bytes => do
    let .ok command := decodeRequest route bytes | return (ByteArray.empty, .invalidArgument "invalid managed request")
    let .ok result ← (verify *> invoke route journal lookup command).toBaseIO
      | return (ByteArray.empty, .unavailable "managed authority outcome unconfirmed")
    unless command.accepts route result do
      return (ByteArray.empty, .unavailable "unexpected managed result")
    let response := encodeReply bytes result
    unless response.size ≤ maxReply do return (ByteArray.empty, .unavailable "oversized managed result")
    return (response, .ok)
  let handler : H2.StreamHandler := server.handlerFor
  Hydra.Transport.Grpc.listenH2c { host, port } <|
    Hydra.Transport.Grpc.limitUnaryRequest maxRequest fun stream headers data ended sent => do
      if ended then
        let frame := Bytes.Slice.ofByteArray data
        unless (Bytes.BE.readU32 frame 1).any (fun size => size.toNat + 5 == data.size) &&
            frame.get! 0 == 0 do
          let status := _root_.Grpc.Status.invalidArgument "expected one uncompressed authority request"
          return { headers := _root_.Grpc.Metadata.trailersOnly status }
      handler stream headers data ended sent

end Hydra.Agent.NamedAuthority.Managed
