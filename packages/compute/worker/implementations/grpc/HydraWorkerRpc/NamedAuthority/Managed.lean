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

private def service := "hydra.authority.v1.ManagedAuthority"

private def call (endpoint : Endpoint) (route : Route) (command : Command) : IO (Response command) :=
  ChallengeEchoSpec.call
    { endpoint := ⟨service, "Invoke", "managed authority", maxReply, 2 * maxReply⟩
      maxRequestBytes := maxRequest
      encodeRequest := fun nonce => encodeRequest nonce route command
      validRequest := fun _ => validRequest route command
      decodeReply := decodeReplyFor route command }
    endpoint

/-- Load the protected grant, retirement and any requested registration. -/
def winner (endpoint : Endpoint) (route : Route) (request : Query) : IO (Answer request) :=
  call endpoint route (.winner request)

/-- The detached process reads the original managed launch identity. -/
def read (endpoint : Endpoint) (route : Route) (h : DispatchHandle) : IO (Option ManagedPermission) :=
  call endpoint route (.read h)

private def managed (endpoint : Endpoint) (route : Route) :
    ManagedJournal UInt64 UInt64 String where
  read := read endpoint route
  claim h i := call endpoint route (.claim h i.boundary i.occurrence)
  recordQuiet h q := call endpoint route (.quiet h q.identity.boundary q.identity.occurrence q.evidence)
  retireUnsettled h i := call endpoint route (.retire h i.boundary i.occurrence)
  unsettled b scan := do
    let some size := scan.limit | throw (IO.userError "managed remote inventory requires a bounded page")
    call endpoint route (.scan b scan.after size)

/-- Managed claim and retirement share the same lineage as completion. -/
def openWorker (endpoint : Endpoint) (route : Route)
    (boundary : ExecutionAuthority.ManagedExecution UInt64 UInt64 String Output) :
    IO (ExecutionAuthority.Worker UInt64 UInt64 String Output) := do
  let common := Grpc.client endpoint
  let journal := { route.journal common with managed := some (managed endpoint route) }
  ExecutionAuthority.openManagedWorkerAt journal.lineage (route.execution common)
    (fun h => common route (.release h)) journal boundary

private def invoke (route : Route) (journal : ManagedJournal UInt64 UInt64 String)
    (lookup : (q : Query) → IO (Answer q)) (command : Command) : IO (Response command) := do
  let check := fun (d : DispatchHandle) => do
    unless d.claimant == route.claimant do throw (IO.userError "unexpected managed claimant")
  match (dependent := true) command with
  | .read h =>
    check h
    journal.read h
  | .claim h b o =>
    check h
    journal.claim h ⟨b, o⟩
  | .quiet h b o e =>
    check h
    journal.recordQuiet h ⟨⟨b, o⟩, e⟩
  | .retire h b o =>
    check h
    journal.retireUnsettled h ⟨b, o⟩
  | .scan b cursor size =>
    unless 0 < size && size ≤ 32 do throw (IO.userError "invalid managed page size")
    let rows ← journal.unsettled b { after := cursor, limit := some size }
    unless rows.all (·.dispatch.claimant == route.claimant) do
      throw (IO.userError "execution boundary shared by multiple claimants")
    return rows
  | .winner request => lookup request

/-- Register common control operations separately from managed journal
operations. The authority checks a retired, drained claim before projecting
a release to a key and assignment. -/
def serve (host : String) (port : UInt16) (route : Route) (verify : IO Unit)
    (store : ReservedStore) (launches : Journal UInt64 UInt64 String) (lookup : (q : Query) → IO (Answer q)) :
    IO Unit := do
  let some journal := launches.managed | throw (IO.userError "missing managed authority journal")
  let common : Call := fun submitted command => do
    unless submitted == route do throw (IO.userError "unexpected authority route")
    verify
    let check := fun (h : DispatchHandle) => do
      unless h.dispatch.claimant == route.claimant do throw (IO.userError "unexpected claimant")
    match (dependent := true) command with
    | .verify => pure ()
    | .permission h =>
      check h
      launches.read h
    | .current h =>
      check h
      return decide ((← store.dispatch h.key) = some h.dispatch)
    | .retire h =>
      check h
      launches.retire h
    | .resolve h outcome =>
      check h
      unless (← journal.read h).isSome do throw (IO.userError "missing managed claim")
      store.resolve h.key route.claimant h.dispatch.assignment outcome
    | .release h =>
      check h
      match ← launches.read h with
      | .retiredUnused => pure ()
      | .retiredClaimed =>
        unless (← journal.read h).any (·.quiescence.isSome) do
          throw (IO.userError "managed execution has not drained")
      | _ => throw (IO.userError "launch has not retired")
      store.release h.key h.dispatch.assignment
    | .claim .. => throw (IO.userError "direct launch disabled")
  let server := Grpc.register { _root_.Grpc.Server.empty with maxMsgSize := maxRequest } common
  let managedSpec : UnaryHandlerSpec (ByteArray × Command) ByteArray := {
    decode bytes :=
      ((decodeRequest route bytes).mapError fun _ => "invalid managed request").map (bytes, ·)
    action := fun (bytes, command) => do
      let .ok result ← (verify *> invoke route journal lookup command).toBaseIO
        | return .error (.unavailable "managed authority outcome unconfirmed")
      unless command.accepts route result do
        return .error (.unavailable "unexpected managed result")
      let response := encodeReply bytes command result
      unless response.size ≤ maxReply do return .error (.unavailable "oversized managed result")
      return .ok response
    encode := id
  }
  let server := managedSpec.register server service "Invoke"
  Hydra.Agent.Grpc.serveUncompressedUnary host port maxRequest
    "expected one uncompressed authority request" server

end Hydra.Agent.NamedAuthority.Managed
