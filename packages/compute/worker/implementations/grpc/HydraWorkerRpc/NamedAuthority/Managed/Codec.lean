module

public import HydraWorkerRpc.NamedAuthority.Grpc
public import HydraWorkerRpc.NamedAuthority.Managed.Generated
import HydraTransport.Proto.Strict

/-! Canonical managed authority invocations. The configured route is an
input to both decoders. Authentication and nonce freshness remain external. -/

public section

namespace Hydra.Agent.NamedAuthority.Managed

open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.Recovery (Claim ManagedPermission ManagedCursor ManagedBinding Quiescence ExecutionIdentity)
open Hydra.Agent.Grpc (decodeRepeatedBytes encodeHandle encodeRepeatedBytes maxIdentityBytes nonEmptyBounded validDescriptor)
open Hydra.Transport.Proto.Strict (canonicalNat canonicalUInt64)
open hydra_authority_v1 (ManagedRequest ManagedReply ManagedRow ManagedOffer)

/-- Grant coordinates queried against the managed authority winner index. -/
structure Grant where
  /-- Request identifier within the reservation ledger. -/
  request : UInt64
  /-- Generation number for the request key. -/
  generation : UInt64
  /-- Operation identifier for this grant attempt. -/
  operation : UInt64
  /-- Canonical decimal representation of the granted assignment. -/
  assignment : String
  deriving DecidableEq

/-- Read-only winner query variants against the managed authority. -/
inductive Query where
  /-- Look up the current winning dispatch for `(request, generation)`. -/
  | dispatch (request generation : UInt64)
  /-- Look up a retired grant record. -/
  | retired (grant : Grant)
  /-- Look up an approved registration matching the grant and publication coordinates. -/
  | approved (grant : Grant) (authority token build receiver directory : String)
  deriving DecidableEq

/-- Only a dispatch query admits absence. A retirement identifies its
winning descriptor, assignment and quiescence; approval returns the
assignment, hold, eligible offers and registration. -/
@[expose, reducible] def Answer : Query → Type
  | .dispatch .. => Option (UInt64 × Nat × String)
  | .retired _ => String × Nat × Quiescence
  | .approved .. => Nat × Bool × Array (UInt64 × UInt64 × String) × String

/-- Operations accepted by the managed authority service. -/
inductive Command where
  /-- Read the managed permission and quiescence state for `dispatch`. -/
  | read (dispatch : DispatchHandle)
  /-- Claim execution permission for `dispatch` under `boundary` and `occurrence`. -/
  | claim (dispatch : DispatchHandle) (boundary occurrence : String)
  /-- Record quiescence `evidence` for a claimed `dispatch`. -/
  | quiet (dispatch : DispatchHandle) (boundary occurrence evidence : String)
  /-- Retire an unsettled claim for `dispatch`. -/
  | retire (dispatch : DispatchHandle) (boundary occurrence : String)
  /-- Scan held dispatches for `boundary` after optional `cursor`, up to `limit`. -/
  | scan (boundary : String) (after : Option ManagedCursor) (limit : Nat)
  /-- Query the winning or retired grant state. -/
  | winner (request : Query)
  deriving DecidableEq

/-- Return the journal's own observations, or the selected winner answer.
Assignment, claimant and cursor checks still concern the returned values. -/
@[expose, reducible] def Response : Command → Type
  | .read _ => Option ManagedPermission
  | .claim .. => Claim
  | .quiet .. | .retire .. => Bool
  | .scan .. => Array (ManagedBinding UInt64 UInt64 String)
  | .winner query => Answer query

def maxRequest := 131072

def maxReply := 2097152

private def assignment (s : String) : Except String Nat :=
  canonicalNat s "managed assignment"

private def number (s : String) : Except String UInt64 :=
  canonicalUInt64 s "managed identifier"

private def identityPart (s : String) : Except String String :=
  nonEmptyBounded maxIdentityBytes "managed identity or evidence" s

private def descriptor (s : String) : Except String String := do
  unless validDescriptor s do
    throw "invalid managed descriptor"
  return s

private def grantFields (w : ManagedRequest) (g : Grant) : ManagedRequest :=
  { w with
    request := toString g.request, generation := toString g.generation,
    operation := toString g.operation, assignment := g.assignment }

def encodeRequest (nonce : ByteArray) (route : Route) (command : Command) : ByteArray :=
  let w : ManagedRequest := {
    invocation := nonce, history := route.history, scope := route.scope,
    claimant := toString route.claimant }
  ManagedRequest.encode <| match command with
  | .read d => { w with kind := 1, dispatch := encodeHandle d }
  | .claim d b o => { w with kind := 2, dispatch := encodeHandle d, boundary := b, occurrence := o }
  | .quiet d b o e =>
    { w with kind := 3, dispatch := encodeHandle d, boundary := b, occurrence := o, evidence := e }
  | .retire d b o => { w with kind := 4, dispatch := encodeHandle d, boundary := b, occurrence := o }
  | .scan b cursor limit =>
    let page := { w with kind := 5, boundary := b, limit := if limit ≤ 32 then limit.toUInt32 else 0 }
    cursor.elim page fun c =>
      { page with
        request := toString c.key.request, generation := toString c.key.generation,
        assignment := toString c.assignment }
  | .winner (.dispatch r g) => { w with kind := 6, request := toString r, generation := toString g }
  | .winner (.retired grant) => { grantFields w grant with kind := 7 }
  | .winner (.approved grant a t b r d) =>
    { grantFields w grant with
      kind := 8, authority := a, token := t, build := b,
      receiver := r, directory := d }

private def grant (w : ManagedRequest) : Except String Grant := do
  return ⟨← number w.request, ← number w.generation, ← number w.operation,
    toString (← assignment w.assignment)⟩

private def parseCommand (route : Route) (w : ManagedRequest) : Except String Command := do
  let dispatch := Grpc.decodeDispatch w.dispatch route.claimant "unexpected managed claimant"
  match w.kind with
  | 1 => return .read (← dispatch)
  | 2 => return .claim (← dispatch) (← identityPart w.boundary) (← identityPart w.occurrence)
  | 3 => return .quiet (← dispatch) (← identityPart w.boundary) (← identityPart w.occurrence) (← identityPart w.evidence)
  | 4 => return .retire (← dispatch) (← identityPart w.boundary) (← identityPart w.occurrence)
  | 5 =>
    unless 0 < w.limit && w.limit ≤ 32 do throw "invalid managed page size"
    let cursor ← if w.request.isEmpty then pure none else do
      pure (some ⟨⟨← number w.request, ← number w.generation⟩, ← assignment w.assignment⟩)
    return .scan (← identityPart w.boundary) cursor w.limit.toNat
  | 6 => return .winner (.dispatch (← number w.request) (← number w.generation))
  | 7 => return .winner (.retired (← grant w))
  | 8 =>
    unless [w.authority, w.token, w.build, w.receiver, w.directory].all (!·.isEmpty) do
      throw "missing managed approval fields"
    return .winner (.approved (← grant w) w.authority w.token w.build w.receiver w.directory)
  | _ => throw "unknown managed operation"

private def candidate (route : Route) (bytes : ByteArray) : Except String (ByteArray × Command) := do
  unless bytes.size ≤ maxRequest do throw "oversized managed request"
  unless ReservationScope.valid route.history && ReservationScope.valid route.scope do
    throw "invalid managed route"
  let w ← ManagedRequest.decode bytes
  return (w.invocation, ← parseCommand route w)

def decodeRequest (route : Route) (bytes : ByteArray) : Except String Command :=
  match candidate route bytes with
  | .ok (nonce, command) =>
    if nonce.size = 32 ∧ bytes = encodeRequest nonce route command then .ok command
    else .error "noncanonical managed request or wrong route"
  | .error e => .error e

def encodeReply (request : ByteArray) (command : Command) (result : Response command) : ByteArray :=
  let w : ManagedReply := { echo := request }
  ManagedReply.encode <| match command, result with
  | .read _, none => { w with outcome := 1 }
  | .read _, some ⟨⟨b, o⟩, none⟩ => { w with outcome := 2, boundary := b, occurrence := o }
  | .read _, some ⟨⟨b, o⟩, some e⟩ =>
    { w with outcome := 3, boundary := b, occurrence := o, evidence := e }
  | .claim .., .acquired => { w with outcome := 4 }
  | .claim .., .alreadyClaimed => { w with outcome := 5 }
  | .claim .., .refused => { w with outcome := 6 }
  | .quiet .., ok => { w with outcome := 7, accepted := ok }
  | .retire .., ok => { w with outcome := 8, accepted := ok }
  | .scan .., entries =>
    { w with outcome := 9, rows := encodeRepeatedBytes entries fun row =>
        ManagedRow.encode ⟨encodeHandle row.handle, row.occurrence⟩ }
  | .winner (.dispatch ..), none => { w with outcome := 10 }
  | .winner (.dispatch ..), some (op, a, d) =>
    { w with outcome := 11, operation := toString op, assignment := toString a, descriptor := d }
  | .winner (.retired _), (d, a, ⟨⟨b, o⟩, e⟩) =>
    { w with
      outcome := 12, descriptor := d, assignment := toString a
      boundary := b, occurrence := o, evidence := e }
  | .winner (.approved ..), (a, held, offers, registration) =>
    { w with
      outcome := 13, assignment := toString a, held, registration
      offers := encodeRepeatedBytes offers fun (op, c, d) => ManagedOffer.encode ⟨toString op, toString c, d⟩ }

-- Parse the supplied tag's payload before testing its operation. Malformed
-- data is an invalid exchange even under a crossed command; `none` means
-- well-formed data of the wrong kind, not a negative observation.
private def parseReply (route : Route) (command : Command) (bytes : ByteArray) :
    Except String (Option (Response command)) := do
  unless bytes.size ≤ maxReply do throw "oversized managed reply"
  let w ← ManagedReply.decode bytes
  match w.outcome with
  | 1 => return match command with | .read _ => some none | _ => none
  | 2 | 3 =>
    let identity : ExecutionIdentity := ⟨← identityPart w.boundary, ← identityPart w.occurrence⟩
    let evidence ← if w.outcome == 2 then pure none else some <$> identityPart w.evidence
    return match command with
      | .read _ => some (some ⟨identity, evidence⟩)
      | _ => none
  | 4 | 5 | 6 =>
    let claim : Claim := if w.outcome == 4 then .acquired else if w.outcome == 5 then .alreadyClaimed else .refused
    return match command with | .claim .. => some claim | _ => none
  | 7 => return match command with | .quiet .. => some w.accepted | _ => none
  | 8 => return match command with | .retire .. => some w.accepted | _ => none
  | 9 =>
    let encoded ← decodeRepeatedBytes w.rows
    unless encoded.size ≤ 32 do throw "oversized managed page"
    let rows : Array (ManagedBinding UInt64 UInt64 String) ← encoded.mapM fun row => do
      let entry ← ManagedRow.decode row
      return ⟨← Grpc.decodeDispatch entry.dispatch route.claimant "unexpected managed claimant",
        ← identityPart entry.occurrence⟩
    return match command with | .scan .. => some rows | _ => none
  | 10 => return match command with | .winner (.dispatch ..) => some none | _ => none
  | 11 =>
    let dispatch := (← number w.operation, ← assignment w.assignment, ← descriptor w.descriptor)
    return match command with | .winner (.dispatch ..) => some (some dispatch) | _ => none
  | 12 =>
    let d ← descriptor w.descriptor
    let a ← assignment w.assignment
    let quiet : Quiescence := ⟨⟨← identityPart w.boundary, ← identityPart w.occurrence⟩, ← identityPart w.evidence⟩
    return match command with | .winner (.retired _) => some (d, a, quiet) | _ => none
  | 13 =>
    if w.registration.isEmpty then throw "missing managed registration"
    let offers ← (← decodeRepeatedBytes w.offers).mapM fun row => do
      let entry ← ManagedOffer.decode row
      return (← number entry.operation, ← number entry.claimant, ← descriptor entry.descriptor)
    let a ← assignment w.assignment
    return match command with
      | .winner (.approved ..) => some (a, w.held, offers, w.registration)
      | _ => none
  | _ => throw "unknown managed result"

-- The named SQLite authority orders each column numerically (UInt64 request/generation, Nat assignment).

private def positionLt (a b : ManagedCursor) : Bool :=
  (compare a.key.request b.key.request |>.then (compare a.key.generation b.key.generation)
    |>.then (compare a.assignment b.assignment)) == .lt

private def advances (route : Route) (cursor : Option ManagedCursor)
    (page : Array (ManagedBinding UInt64 UInt64 String)) : Bool := Id.run do
  let mut previous := cursor
  for row in page do
    unless row.claimant == route.claimant && previous.all (positionLt · row.cursor) do return false
    previous := some row.cursor
  return true

def Command.accepts (command : Command) (route : Route) (result : Response command) : Bool :=
  match command, result with
  | .winner (.retired g), (_, a, _) => g.assignment == toString a
  | .winner (.approved g ..), (a, _, offers, _) =>
    -- Registration assigns each operation to exactly one eligible offer.
    g.assignment == toString a && match offers.filter (·.1 == g.operation) with
      | #[(_, claimant, _)] => claimant == route.claimant
      | _ => false
  | .scan _ cursor limit, page => page.size ≤ limit && advances route cursor page
  | .read _, _ | .claim .., _ | .quiet .., _ | .retire .., _ | .winner (.dispatch ..), _ => true

private def validDispatch (route : Route) (d : DispatchHandle) : Bool :=
  d.claimant == route.claimant && Hydra.Agent.Grpc.validHandle d

private def validIdentity (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ maxIdentityBytes

private def validCommand (route : Route) : Command → Bool
  | .read d => validDispatch route d
  | .claim d b o | .retire d b o => validDispatch route d && validIdentity b && validIdentity o
  | .quiet d b o e => validDispatch route d && validIdentity b && validIdentity o && validIdentity e
  | .scan b _ limit => validIdentity b && 0 < limit && limit ≤ 32
  | .winner (.dispatch ..) => true
  | .winner (.retired g) => (assignment g.assignment).isOk
  | .winner (.approved g a t b r d) =>
    (assignment g.assignment).isOk && [a, t, b, r, d].all (!·.isEmpty)

/-- Pure domain check guaranteeing `decodeRequest route (encodeRequest nonce route command) = .ok command`
whenever `nonce.size = 32` and the encoded request fits in `maxRequest`. -/
def validRequest (route : Route) (command : Command) : Bool :=
  ReservationScope.valid route.history && ReservationScope.valid route.scope &&
    validCommand route command

/-- Validate a reply against the caller's already-validated command and exact
encoded request bytes without re-decoding the request. -/
def decodeReplyFor (route : Route) (command : Command) (request bytes : ByteArray) :
    Except String (Response command) :=
  match parseReply route command bytes with
  | .error _ => .error "invalid managed exchange"
  | .ok result => do
    let mismatch := "managed receipt did not match invocation or operation"
    let some reply := result | throw mismatch
    unless command.accepts route reply = true ∧ bytes = encodeReply request command reply do throw mismatch
    return reply

def decodeReply (route : Route) (request bytes : ByteArray) : Except String (Σ c, Response c) :=
  match decodeRequest route request with
  | .ok command => (decodeReplyFor route command request bytes).map (⟨command, ·⟩)
  | .error _ => .error "invalid managed exchange"

end Hydra.Agent.NamedAuthority.Managed
