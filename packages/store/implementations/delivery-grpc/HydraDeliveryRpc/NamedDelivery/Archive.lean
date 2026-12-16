import HydraDelivery.NamedDelivery.Acknowledgement
import HydraDeliveryRpc.NamedDelivery.Grpc

/-! Read the issuer and sender's protected pair over a separately
authenticated channel. This peer never receives a path from the caller.
A response is historical evidence, never a current receiver observation. -/

namespace Hydra.Controller.NamedDelivery.Archive

open Lean Publication

private def service := "hydra.delivery.v1.PublicationArchive"
private def method := "Lookup"

/-- A single read of one issued output at one logical receiver. -/
structure Request where
  /-- Original trigger and occurrence in the retained registration history. -/
  selection : Issuance.Selection
  /-- Operator-authorized destination of this publication. -/
  receiver : String
  /-- Fresh 32-byte value supplied by the reader. -/
  challenge : ByteArray
  deriving DecidableEq

private def bytes [ToJson α] (a : α) := (toJson a).compress.toUTF8

private def parse [FromJson α] (b : ByteArray) : Option α := do
  (Json.parse (← String.fromUTF8? b) >>= fromJson?).toOption

def encodeRequest (q : Request) : ByteArray :=
  hydra_delivery_v1.ArchiveRequest.encode ⟨bytes q.selection, q.receiver, q.challenge⟩

def decodeRequest (limit : Nat) (payload : ByteArray) : Option Request := do
  guard (payload.size ≤ limit)
  let m ← (hydra_delivery_v1.ArchiveRequest.decode payload).toOption
  guard (m.challenge.size == 32 && !m.receiver.trimAscii.isEmpty)
  let q : Request := ⟨← parse m.selection, m.receiver, m.challenge⟩
  guard (payload == encodeRequest q)
  return q

def encodeReply (q : Request) (event : Option Entry) : ByteArray :=
  hydra_delivery_v1.ArchiveReply.encode ⟨encodeRequest q, bytes event⟩

private def matchesRequest (q : Request) (event : Option Entry) : Bool :=
  event.all fun e => decide (e.issued.request.selection = q.selection ∧
    e.issued.request.receiver = q.receiver)

private def event? (limit : Nat) (payload : ByteArray) : Option (Option Entry) := do
  guard (payload.size ≤ limit)
  let m ← (hydra_delivery_v1.ArchiveReply.decode payload).toOption
  parse m.event

/-- Require an explicit absence or the original entry and a canonical
echo of this entire request, including the caller's new challenge. -/
def decodeReply (limit : Nat) (q : Request) (payload : ByteArray) : Option (Option Entry) :=
  (event? limit payload).filter fun event =>
    payload == encodeReply q event && matchesRequest q event

theorem decodeReply_exact {limit q payload e}
    (accepted : decodeReply limit q payload = some (some e)) :
    payload = encodeReply q (some e) ∧ e.issued.request.selection = q.selection ∧
      e.issued.request.receiver = q.receiver := by
  obtain ⟨_, checked⟩ := Option.filter_eq_some_iff.mp accepted
  simpa [matchesRequest, Option.all] using checked

/-- The operator resolves selections to preconfigured local paths. The
full protected occurrence is compared before disclosing the entry. -/
def handle (limit : Nat) (resolve : Issuance.Selection → String → Option System.FilePath) :
    _root_.Grpc.UnaryHandler := fun payload => do
  let some q := decodeRequest limit payload
    | return (.empty, .invalidArgument "invalid archive request")
  let some path := resolve q.selection q.receiver
    | return (.empty, .permissionDenied "unconfigured publication")
  let .ok event ← (loadAck path).toBaseIO
    | return (.empty, .unavailable "unconfirmed publication")
  unless matchesRequest q event do return (.empty, .unavailable "changed publication")
  let reply := encodeReply q event
  if reply.size > limit then return (.empty, .resourceExhausted "archive reply exceeds limit")
  return (reply, .ok)

def serve (host : String) (port : UInt16) (limit : Nat)
    (resolve : Issuance.Selection → String → Option System.FilePath) : IO Unit := do
  unless port != 0 && 0 < limit && limit < UInt32.size do
    throw (IO.userError "invalid publication archive port or limit")
  Hydra.Transport.Grpc.listenH2c {host, port}
    (Grpc.unaryHandler service method limit (handle limit resolve))

/-- Resolve a single historical association. The receiving call must
share the caller's absolute deadline and authenticate a separate peer. -/
def lookup (endpoint : Hydra.Transport.Grpc.Endpoint) (limit deadline : Nat)
    (query : Query) : IO (Option Entry) := do
  let stop := min deadline (← endpoint.deadline)
  let q : Request := ⟨query.selection, query.receiver, ← IO.getRandomBytes 32⟩
  let request := encodeRequest q
  unless limit < UInt32.size && decide (decodeRequest limit request = some q) do
    throw (IO.userError "invalid or oversized archive request")
  let budget := 2 * limit + 65536
  let result ← endpoint.withConnectionBefore stop
      (maxReceivedWireBytes := some budget) fun connection => do
    let response ← Hydra.Transport.Grpc.boundedUnaryResponse connection budget
      service method endpoint.authority request
    Hydra.Transport.Grpc.unaryBody "publication archive" limit response
  let some event := decodeReply limit q result
    | throw (IO.userError "unconfirmed archive reply")
  if (← IO.monoMsNow) ≥ stop then throw (IO.userError "publication deadline expired")
  return event

end Hydra.Controller.NamedDelivery.Archive
