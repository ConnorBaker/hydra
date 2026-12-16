import HydraWorkerRpc.NamedAuthority.Grpc
import HydraWorkerRpc.NamedAuthority.Managed.Generated
import HydraTransport.Grpc.Reply

/-! Canonical managed authority invocations. The configured route is an
input to both decoders. Authentication and nonce freshness remain external. -/

namespace Hydra.Agent.NamedAuthority.Managed

open hydra_worker_v1 (HeldDispatch)
open hydra_authority_v1 (ManagedRequest ManagedReply ManagedRow ManagedOffer)

structure Dispatch where
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  assignment : Nat
  descriptor : String
  deriving DecidableEq

structure Grant where
  request : UInt64
  generation : UInt64
  operation : UInt64
  assignment : String
  deriving DecidableEq

inductive Query where
  | dispatch (request generation : UInt64)
  | retired (grant : Grant)
  | approved (grant : Grant) (authority token build receiver directory : String)
  deriving DecidableEq

inductive Answer where
  | absent
  | dispatch (operation : UInt64) (assignment : Nat) (descriptor : String)
  | retired (descriptor : String) (assignment : Nat) (boundary occurrence evidence : String)
  | approved (assignment : Nat) (held : Bool) (offers : Array (UInt64 × UInt64 × String))
      (registration : String)
  deriving DecidableEq

inductive Command where
  | read (dispatch : Dispatch)
  | claim (dispatch : Dispatch) (boundary occurrence : String)
  | quiet (dispatch : Dispatch) (boundary occurrence evidence : String)
  | retire (dispatch : Dispatch) (boundary occurrence : String)
  | scan (boundary : String) (after : Option (UInt64 × UInt64 × Nat)) (limit : Nat)
  | winner (request : Query)
  deriving DecidableEq

inductive Result where
  | read (claim : Option (String × String × Option String))
  | acquired
  | alreadyClaimed
  | refused
  | quiet (recorded : Bool)
  | retire (retired : Bool)
  | scan (held : Array (Dispatch × String))
  | winner (result : Answer)
  deriving DecidableEq

def maxRequest := 131072
def maxReply := 2097152

private def assignment (s : String) : Except String Nat := do
  let some n := s.toNat? | throw "invalid managed assignment"
  return n

private def number (s : String) : Except String UInt64 := do
  let some n := s.toNat? | throw "invalid managed identifier"
  unless n < UInt64.size do throw "managed identifier exceeds uint64"
  return n.toUInt64

private def identityPart (s : String) : Except String String := do
  unless !s.isEmpty && s.utf8ByteSize ≤ 4096 do throw "invalid managed identity or evidence"
  return s

private def descriptor (s : String) : Except String String := do
  unless !s.trimAscii.isEmpty && s.utf8ByteSize ≤ 16384 do throw "invalid managed descriptor"
  return s

private def Dispatch.encode (d : Dispatch) : ByteArray :=
  HeldDispatch.encode ⟨toString d.request, toString d.generation, toString d.operation,
    toString d.claimant, toString d.assignment, d.descriptor⟩

private def decodeDispatch (bytes : ByteArray) (route : Route) : Except String Dispatch := do
  let w ← HeldDispatch.decode bytes
  -- Re-encoding checks the supplied claimant against the configured route.
  return ⟨← number w.request, ← number w.generation, ← number w.operation, route.claimant,
    ← assignment w.assignment, ← descriptor w.profile⟩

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

theorem decodeRequest_exact {route : Route} {bytes : ByteArray} {command : Command}
    (h : decodeRequest route bytes = .ok command) :
    ∃ nonce, nonce.size = 32 ∧ bytes = encodeRequest nonce route command := by
  unfold decodeRequest at h
  split at h
  · split at h
    · cases h
      exact ⟨_, by assumption⟩
    · contradiction
  · contradiction

private def rows (entries : Array α) (encode : α → ByteArray) : ByteArray :=
  entries.foldl (init := ByteArray.empty) fun acc entry =>
    Proto.Wire.encodeBytes acc 1 (encode entry)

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
    { w with outcome := 9, rows := rows entries fun (d, o) => ManagedRow.encode ⟨d.encode, o⟩ }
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
      offers := rows offers fun (op, c, d) => ManagedOffer.encode ⟨toString op, toString c, d⟩ }

private def entries (bytes : ByteArray) : Except String (Array ByteArray) := do
  return Proto.Wire.fieldBytesMany (← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray bytes)) 1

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
    let encoded ← entries w.rows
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
    let offers ← (← entries w.offers).mapM fun row => do
      let entry ← ManagedOffer.decode row
      return (← number entry.operation, ← number entry.claimant, ← descriptor entry.descriptor)
    return .winner (.approved (← assignment w.assignment) w.held offers w.registration)
  | _ => throw "unknown managed result"

-- The named SQLite authority orders each column by its canonical decimal text.
private def position (p : UInt64 × UInt64 × Nat) :=
  [toString p.1, toString p.2.1, toString p.2.2]

private def advances (route : Route) (cursor : Option (UInt64 × UInt64 × Nat))
    (page : Array (Dispatch × String)) : Bool := Id.run do
  let mut previous := cursor.map position
  for (d, _) in page do
    let current := position (d.request, d.generation, d.assignment)
    unless d.claimant == route.claimant && previous.all (fun p => compare p current == .lt) do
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

def decodeReply (route : Route) (request bytes : ByteArray) : Except String Result :=
  match decodeRequest route request, parseReply route bytes with
  | .ok command, .ok result =>
    if command.accepts route result = true ∧ bytes = encodeReply request result then .ok result
    else .error "managed receipt did not match invocation or operation"
  | _, _ => .error "invalid managed exchange"

/-- The echoed invocation includes the full route and dispatch, even on retry. -/
theorem decodeReply_exact {route : Route} {request bytes : ByteArray} {result : Result}
    (h : decodeReply route request bytes = .ok result) :
    ∃ nonce command, nonce.size = 32 ∧ request = encodeRequest nonce route command ∧
      decodeRequest route request = .ok command ∧ command.accepts route result = true ∧
      bytes = encodeReply request result := by
  unfold decodeReply at h
  split at h
  · split at h
    · cases h
      obtain ⟨nonce, size, encoded⟩ := decodeRequest_exact (by assumption :
        decodeRequest route request = .ok _)
      exact ⟨nonce, _, size, encoded, by assumption, by assumption⟩
    · contradiction
  · contradiction

open Hydra.Protocol.AuthorityCall

/-- One accepted physical exchange realizes the projected client and service
steps with the retained request and its permitted canonical response. -/
theorem decodeReply_answered {route : Route} {request bytes : ByteArray} {result : Result}
    (h : decodeReply route request bytes = .ok result) (old : Value ByteArray ByteArray) :
    Answered (fun req response => ∃ command, decodeRequest route req = .ok command ∧
      command.accepts route result = true ∧ response = encodeReply req result)
      request old [bytes] bytes := by
  obtain ⟨_, command, _, _, decoded, permitted, exactBytes⟩ := decodeReply_exact h
  exact answered_iff.mpr ⟨rfl, command, decoded, permitted, exactBytes⟩

end Hydra.Agent.NamedAuthority.Managed
