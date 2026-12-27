module

public import HydraWorkerRpc.NamedAuthority.Grpc
public import HydraWorkerRpc.NamedAuthority.Managed.Generated
import HydraTransport.Proto.Strict

/-! Canonical managed authority invocations. The configured route is an
input to both decoders. Authentication and nonce freshness remain external. -/

public section

namespace Hydra.Agent.NamedAuthority.Managed

open Hydra.Agent.Grpc (decodeHandle decodeRepeatedBytes encodeHandle encodeRepeatedBytes maxIdentityBytes nonEmptyBounded validDescriptor)
open Hydra.Transport.Proto.Strict (canonicalNat canonicalUInt64)
open hydra_authority_v1 (ManagedRequest ManagedReply ManagedRow ManagedOffer)

/-- Managed dispatch record carried across managed authority requests and scan pages. -/
structure Dispatch where
  /-- Request identifier within the reservation ledger. -/
  request : UInt64
  /-- Generation number for the request key. -/
  generation : UInt64
  /-- Operation identifier for this grant attempt. -/
  operation : UInt64
  /-- Authorized claimant identifier. -/
  claimant : UInt64
  /-- Ledger-assigned slot number. -/
  assignment : Nat
  /-- Launch descriptor or profile string. -/
  descriptor : String
  deriving DecidableEq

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

/-- Answers returned by a managed winner query. -/
inductive Answer where
  /-- No matching winner or registration record was found. -/
  | absent
  /-- Active winning dispatch coordinates. -/
  | dispatch (operation : UInt64) (assignment : Nat) (descriptor : String)
  /-- Retired grant coordinates with boundary, occurrence, and quiescence evidence. -/
  | retired (descriptor : String) (assignment : Nat) (boundary occurrence evidence : String)
  /-- Approved grant registration with held status and candidate offers. -/
  | approved (assignment : Nat) (held : Bool) (offers : Array (UInt64 × UInt64 × String))
      (registration : String)
  deriving DecidableEq

/-- Operations accepted by the managed authority service. -/
inductive Command where
  /-- Read the managed permission and quiescence state for `dispatch`. -/
  | read (dispatch : Dispatch)
  /-- Claim execution permission for `dispatch` under `boundary` and `occurrence`. -/
  | claim (dispatch : Dispatch) (boundary occurrence : String)
  /-- Record quiescence `evidence` for a claimed `dispatch`. -/
  | quiet (dispatch : Dispatch) (boundary occurrence evidence : String)
  /-- Retire an unsettled claim for `dispatch`. -/
  | retire (dispatch : Dispatch) (boundary occurrence : String)
  /-- Scan held dispatches for `boundary` after optional `cursor`, up to `limit`. -/
  | scan (boundary : String) (after : Option (UInt64 × UInt64 × Nat)) (limit : Nat)
  /-- Query the winning or retired grant state. -/
  | winner (request : Query)
  deriving DecidableEq

/-- Typed responses emitted by the managed authority service. -/
inductive Result where
  /-- Result of reading an optional `(boundary, occurrence, quiescence)` claim. -/
  | read (claim : Option (String × String × Option String))
  /-- Claim acquired exclusively. -/
  | acquired
  /-- Dispatch was already claimed under this route. -/
  | alreadyClaimed
  /-- Claim refused because of a conflict or invalid grant state. -/
  | refused
  /-- Whether the quiescence record was accepted. -/
  | quiet (recorded : Bool)
  /-- Whether the unsettled claim was retired. -/
  | retire (retired : Bool)
  /-- Page of `(dispatch, occurrence)` pairs returned by `scan`. -/
  | scan (held : Array (Dispatch × String))
  /-- Typed answer to a `winner` query. -/
  | winner (result : Answer)
  deriving DecidableEq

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

private def Dispatch.encode (d : Dispatch) : ByteArray :=
  encodeHandle ⟨⟨d.request, d.generation⟩, d.operation, d.claimant, d.assignment, d.descriptor⟩

private def decodeDispatch (bytes : ByteArray) (route : Route) : Except String Dispatch := do
  let h ← decodeHandle bytes
  unless h.dispatch.claimant == route.claimant do throw "unexpected managed claimant"
  return ⟨h.key.request, h.key.generation, h.dispatch.operation, h.dispatch.claimant,
    h.dispatch.assignment, h.dispatch.descriptor⟩

private def grantFields (w : ManagedRequest) (g : Grant) : ManagedRequest :=
  { w with
    request := toString g.request, generation := toString g.generation,
    operation := toString g.operation, assignment := g.assignment }

def encodeRequest (nonce : ByteArray) (route : Route) (command : Command) : ByteArray :=
  let w : ManagedRequest := {
    invocation := nonce, history := route.history, scope := route.scope,
    claimant := toString route.claimant }
  ManagedRequest.encode <| match command with
  | .read d => { w with kind := 1, dispatch := d.encode }
  | .claim d b o => { w with kind := 2, dispatch := d.encode, boundary := b, occurrence := o }
  | .quiet d b o e =>
    { w with kind := 3, dispatch := d.encode, boundary := b, occurrence := o, evidence := e }
  | .retire d b o => { w with kind := 4, dispatch := d.encode, boundary := b, occurrence := o }
  | .scan b cursor limit =>
    let page := { w with kind := 5, boundary := b, limit := if limit ≤ 32 then limit.toUInt32 else 0 }
    cursor.elim page fun (r, g, a) =>
      { page with request := toString r, generation := toString g, assignment := toString a }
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
  let dispatch := decodeDispatch w.dispatch route
  match w.kind with
  | 1 => return .read (← dispatch)
  | 2 => return .claim (← dispatch) (← identityPart w.boundary) (← identityPart w.occurrence)
  | 3 => return .quiet (← dispatch) (← identityPart w.boundary) (← identityPart w.occurrence) (← identityPart w.evidence)
  | 4 => return .retire (← dispatch) (← identityPart w.boundary) (← identityPart w.occurrence)
  | 5 =>
    unless 0 < w.limit && w.limit ≤ 32 do throw "invalid managed page size"
    let cursor ← if w.request.isEmpty then pure none else do
      pure (some (← number w.request, ← number w.generation, ← assignment w.assignment))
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

def encodeReply (request : ByteArray) (result : Result) : ByteArray :=
  let w : ManagedReply := { echo := request }
  ManagedReply.encode <| match result with
  | .read none => { w with outcome := 1 }
  | .read (some (b, o, none)) => { w with outcome := 2, boundary := b, occurrence := o }
  | .read (some (b, o, some e)) =>
    { w with outcome := 3, boundary := b, occurrence := o, evidence := e }
  | .acquired => { w with outcome := 4 }
  | .alreadyClaimed => { w with outcome := 5 }
  | .refused => { w with outcome := 6 }
  | .quiet ok => { w with outcome := 7, accepted := ok }
  | .retire ok => { w with outcome := 8, accepted := ok }
  | .scan entries =>
    { w with outcome := 9, rows := encodeRepeatedBytes entries fun (d, o) => ManagedRow.encode ⟨d.encode, o⟩ }
  | .winner .absent => { w with outcome := 10 }
  | .winner (.dispatch op a d) =>
    { w with outcome := 11, operation := toString op, assignment := toString a, descriptor := d }
  | .winner (.retired d a b o e) =>
    { w with
      outcome := 12, descriptor := d, assignment := toString a
      boundary := b, occurrence := o, evidence := e }
  | .winner (.approved a held offers registration) =>
    { w with
      outcome := 13, assignment := toString a, held, registration
      offers := encodeRepeatedBytes offers fun (op, c, d) => ManagedOffer.encode ⟨toString op, toString c, d⟩ }

private def parseReply (route : Route) (bytes : ByteArray) : Except String Result := do
  unless bytes.size ≤ maxReply do throw "oversized managed reply"
  let w ← ManagedReply.decode bytes
  match w.outcome with
  | 1 => return .read none
  | 2 => return .read (some (← identityPart w.boundary, ← identityPart w.occurrence, none))
  | 3 => return .read (some (← identityPart w.boundary, ← identityPart w.occurrence, some (← identityPart w.evidence)))
  | 4 => return .acquired
  | 5 => return .alreadyClaimed
  | 6 => return .refused
  | 7 => return .quiet w.accepted
  | 8 => return .retire w.accepted
  | 9 =>
    let encoded ← decodeRepeatedBytes w.rows
    unless encoded.size ≤ 32 do throw "oversized managed page"
    let page ← encoded.mapM fun row => do
      let entry ← ManagedRow.decode row
      return (← decodeDispatch entry.dispatch route, ← identityPart entry.occurrence)
    return .scan page
  | 10 => return .winner .absent
  | 11 => return .winner (.dispatch (← number w.operation) (← assignment w.assignment)
      (← descriptor w.descriptor))
  | 12 => return .winner (.retired (← descriptor w.descriptor) (← assignment w.assignment)
      (← identityPart w.boundary) (← identityPart w.occurrence) (← identityPart w.evidence))
  | 13 =>
    if w.registration.isEmpty then throw "missing managed registration"
    let offers ← (← decodeRepeatedBytes w.offers).mapM fun row => do
      let entry ← ManagedOffer.decode row
      return (← number entry.operation, ← number entry.claimant, ← descriptor entry.descriptor)
    return .winner (.approved (← assignment w.assignment) w.held offers w.registration)
  | _ => throw "unknown managed result"

-- The named SQLite authority orders each column numerically (UInt64 request/generation, Nat assignment).

private def positionLt (a b : UInt64 × UInt64 × Nat) : Bool :=
  (compare a.1 b.1 |>.then (compare a.2.1 b.2.1) |>.then (compare a.2.2 b.2.2)) == .lt

private def advances (route : Route) (cursor : Option (UInt64 × UInt64 × Nat))
    (page : Array (Dispatch × String)) : Bool := Id.run do
  let mut previous := cursor
  for (d, _) in page do
    let current := (d.request, d.generation, d.assignment)
    unless d.claimant == route.claimant && previous.all (fun p => positionLt p current) do
      return false
    previous := some current
  return true

def Command.accepts (command : Command) (route : Route) (result : Result) : Bool :=
  match command, result with
  | .read _, .read _ | .claim .., .acquired | .claim .., .alreadyClaimed | .claim .., .refused
  | .quiet .., .quiet _ | .retire .., .retire _
  | .winner (.dispatch ..), .winner .absent | .winner (.dispatch ..), .winner (.dispatch ..) => true
  | .winner (.retired g), .winner (.retired _ a ..) => g.assignment == toString a
  | .winner (.approved g ..), .winner (.approved a _ offers _) =>
    -- Registration assigns each operation to exactly one eligible offer.
    g.assignment == toString a && match offers.filter (·.1 == g.operation) with
      | #[(_, claimant, _)] => claimant == route.claimant
      | _ => false
  | .scan _ cursor limit, .scan page => page.size ≤ limit && advances route cursor page
  | _, _ => false

private def validDispatch (route : Route) (d : Dispatch) : Bool :=
  d.claimant == route.claimant &&
    Hydra.Agent.Grpc.validHandle ⟨⟨d.request, d.generation⟩, d.operation, d.claimant, d.assignment, d.descriptor⟩

private def validIdentity (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ maxIdentityBytes

private def validCommand (route : Route) : Command → Bool
  | .read d => validDispatch route d
  | .claim d b o => validDispatch route d && validIdentity b && validIdentity o
  | .quiet d b o e => validDispatch route d && validIdentity b && validIdentity o && validIdentity e
  | .retire d b o => validDispatch route d && validIdentity b && validIdentity o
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
    Except String Result :=
  match parseReply route bytes with
  | .ok result =>
    if command.accepts route result = true ∧ bytes = encodeReply request result then .ok result
    else .error "managed receipt did not match invocation or operation"
  | .error _ => .error "invalid managed exchange"

def decodeReply (route : Route) (request bytes : ByteArray) : Except String Result :=
  match decodeRequest route request with
  | .ok command => decodeReplyFor route command request bytes
  | .error _ => .error "invalid managed exchange"

end Hydra.Agent.NamedAuthority.Managed
