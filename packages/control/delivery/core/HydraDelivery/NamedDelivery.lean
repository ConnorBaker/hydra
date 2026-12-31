module

public import HydraDeliveryApi.NamedDelivery.Core
public import HydraFoundation.Hex
public import HydraStoreApi.NamedReceipt.Report
public import HydraWorker.LaunchDescriptor.Core
import HydraSqlApi.Identifier
import HydraSqlApi.Reply
public import HydraWorker.LaunchDescriptor.NamedCapacity

/-! One protected order, provisioned independently at both endpoints.
The issuer authenticates the complete source report and the join from
the winner, assignment and selected output to that report. The source
key alone covers only history, request and generation. Received fields
never supply store clients, a registry to open or a publishing command. -/

public section

namespace Hydra.Controller.NamedDelivery

open Lean Store.NamedReceipt

/-- Wire-format boundary data for a single delivery across JSON and gRPC.
Keep the original immutable report across attempts, even when a newer
observation is available. -/
structure Order where
  /-- Logical receiving authority, independent of its address. -/
  receiver : String
  /-- Expected remote directory for checking confirmations. -/
  directory : String
  /-- Pinned worker journal lineage. -/
  history : String
  /-- Launch scope on that history. -/
  scope : String
  /-- Canonical decimal request number. -/
  request : String
  /-- Grant generation. -/
  generation : String
  /-- Winning operation. -/
  operation : String
  /-- Assignment of that winner. -/
  assignment : String
  /-- Authorized claimant. -/
  claimant : String
  /-- Complete named reservation including exact selected work. -/
  descriptor : String
  /-- Separately pinned source handle. -/
  source : String
  /-- Authenticated worker retention report. -/
  receipt : Json
  deriving ToJson, FromJson, BEq

/-- Only observation carries a known receiver reference. -/
inductive Action where
  | probe
  | install
  | observe (reference : String)
  deriving ToJson, FromJson, BEq, ReflBEq, LawfulBEq, DecidableEq

/-- A correlated call. The receiving service compares the whole order
with its own provisioned copy before performing any operation. -/
structure Request where
  /-- Exact order including both authorities. -/
  order : Order
  /-- Per-call challenge. -/
  nonce : String
  /-- Requested operation. -/
  action : Action
  deriving ToJson, FromJson, BEq

/-- Untrusted reply payload. Transport failures never imply need. -/
inductive Outcome where
  | need
  | confirmed (report : Json)
  | refused
  deriving ToJson, FromJson, BEq

/-- An echoed call and its answer. -/
structure Reply where
  /-- The call this reply purports to answer. -/
  request : Request
  /-- Claimed outcome. -/
  outcome : Outcome
  deriving ToJson, FromJson, BEq

private def parseDecimalNat (text : String) : Option Nat :=
  (Hydra.Sql.parseNat "invalid" text).toOption

/-- Validated delivery order with parsed numeric identifiers, exact launch
selection and decoded source retention claim. -/
structure CheckedOrder (order : Order) where
  private mk ::
  history : Hydra.Hex.HexDigest 32
  scope : Hydra.Hex.HexDigest 32
  handle : Agent.Control.DispatchHandle
  /-- Inner launch selection, not the outer resource demand in the dispatch. -/
  launch : String
  work : Agent.LaunchDescriptor.Expected
  bound : handle.descriptor = order.descriptor
  interpreted : Agent.LaunchDescriptor.NamedCapacity.interpret handle.descriptor = .ok (launch, work)
  claim : Claim

/-- Validate the wire order and return its parsed typed fields, exact launch
selection and decoded source retention claim. -/
def Order.validate (order : Order) : Except String (CheckedOrder order) := do
  unless !order.receiver.trimAscii.isEmpty && !order.receiver.contains '\x00' &&
      order.directory.startsWith "/" && !order.directory.contains '\x00' do
    throw "invalid named delivery identity"
  if h : Hydra.Hex.isLowerHex 64 order.history = true ∧
      Hydra.Hex.isLowerHex 64 order.scope = true then
    let (some request, some generation, some operation, some claimant, some assignment) :=
        (Hydra.Sql.parseCanonicalUInt64 order.request, Hydra.Sql.parseCanonicalUInt64 order.generation,
         Hydra.Sql.parseCanonicalUInt64 order.operation, Hydra.Sql.parseCanonicalUInt64 order.claimant,
         parseDecimalNat order.assignment)
      | throw "invalid named delivery identity"
    let claim ← decode order.receipt order.source
    unless claim.source.key == s!"named-{order.history}-{order.request}-{order.generation}" do
      throw "delivery source does not match the named grant"
    match interpreted : Agent.LaunchDescriptor.NamedCapacity.interpret order.descriptor with
    | .error e => throw e
    | .ok (launch, work) =>
      unless work.originStore.isSome && work.targetStore.isSome && work.storeDir.isSome &&
          work.outputPath.all (· == claim.root.path) do
        throw "expected an exact named selection for the retained output"
      return ⟨⟨order.history, h.1⟩, ⟨order.scope, h.2⟩,
        ⟨⟨request, generation⟩, operation, claimant, assignment, order.descriptor⟩, launch, work, rfl, interpreted, claim⟩
  else
    throw "invalid named delivery identity"

/-- Validate the declared identity, recover the named claim and reject a
known output mismatch. Floating selections still require issuer evidence. -/
def Order.check (order : Order) : Except String Claim :=
  (order.validate).map (·.claim)

/-- Validate a receiver report independently of any transport. -/
def Order.checkReport (order : Order) (report : Json) : Except String String := do
  Receiver.checkReport (← order.check) order.directory report

private def checkReference (claim : Claim) (directory reference : String) : Except String Unit := do
  let h ← Store.Retention.Handle.decodeReference reference.toUTF8
  unless h.reference == reference.toUTF8 && h.key == claim.key &&
      h.directory == directory && h.destination == claim.destination do
    throw "unexpected destination retention reference"

/-- Check a call before allowing any adapter effect. -/
def Request.check (q : Request) : Except String Claim := do
  let claim ← q.order.check
  unless Hydra.Hex.isLowerHex 64 q.nonce do throw "invalid delivery challenge"
  if let .observe reference := q.action then
    checkReference claim q.order.directory reference
  return claim

/-- One correlated request. Failures, including lost replies, propagate. -/
abbrev Call := Request → IO Reply

/-- Publish only from previously configured local resources. -/
abbrev Publish := Order → IO Unit

/-- A single checked order, optionally bound to a previous confirmation. -/
structure Session where
  private mk ::
  /-- The complete immutable boundary value. -/
  order : Order
  /-- Known receiving reference, if any. -/
  expected : Option String
  /-- Decoded source evidence. -/
  claim : Claim
  /-- The order validates with exactly this claim. -/
  checked : order.check = .ok claim

/-- Establish local preconditions before contacting either party. -/
def prepare (order : Order) (expected : Option String)
    (validation : { r // r = order.check } := ⟨_, rfl⟩) : Except String Session := do
  match checked : validation.val with
  | .error e => throw e
  | .ok claim =>
    if let some ref := expected then checkReference claim order.directory ref
    return ⟨order, expected, claim, validation.property.symm.trans checked⟩

/-- A checked answer for this session. Authenticity and liveness depend
on the actual respondent and the deployment's channel. -/
structure Ack (s : Session) where
  /-- Complete destination observation. -/
  json : Json
  /-- Canonical receiving reference. -/
  reference : String
  /-- The remote answer covers the worker's exact selected closure. -/
  valid : Receiver.checkReport s.claim s.order.directory json = .ok reference
  /-- Previously known references cannot be exchanged for new ones. -/
  pinned : s.expected.all (· == reference) = true

private def Session.confirm (s : Session) (json : Json) : Except String (Ack s) := do
  match valid : Receiver.checkReport s.claim s.order.directory json with
  | .error e => throw e
  | .ok reference =>
    if pinned : s.expected.all (· == reference) = true then
      return ⟨json, reference, valid, pinned⟩
    else throw "destination retention reference changed"

private def Session.action (s : Session) (p : Phase) : Except String Action :=
  match p, s.expected with
  | .probe, none => .ok .probe
  | .install, none => .ok .install
  | .observe, some ref => .ok (.observe ref)
  | _, _ => .error "wrong phase for delivery reference"

private def Session.decodeReply (s : Session) (p : Phase) (nonce : String)
    (reply : Reply) : Except String (Response (Ack s) p) := do
  let action ← s.action p
  unless Hydra.Hex.isLowerHex 64 nonce && reply.request == ⟨s.order, nonce, action⟩ do
    throw "delivery reply does not match request"
  match reply.outcome with
  | .refused => return .refused
  | .confirmed json => return .confirmed (← s.confirm json)
  | .need =>
    if h : p = .probe then return h.symm ▸ Response.need (Ack := Ack s)
    else throw "unexpected publication request"

/-- Recheck a boundary reply, including phase, challenge and prior reference. -/
def Request.accept (q : Request) (reply : Reply) : Except String Outcome := do
  let (phase, expected) : Phase × Option String := match q.action with
    | .probe => (.probe, none)
    | .install => (.install, none)
    | .observe ref => (.observe, some ref)
  let s ← prepare q.order expected
  discard <| s.decodeReply phase q.nonce reply
  return reply.outcome

/-- Challenge one receiving operation and retain only a typed response. -/
def Session.send (s : Session) (call : Call) (p : Phase) : IO (Response (Ack s) p) := do
  let action ← IO.ofExcept (s.action p)
  let bytes ← IO.getRandomBytes 32
  let nonce := String.ofList (bytes.toList.flatMap fun byte =>
    [Nat.digitChar (byte.toNat / 16), Nat.digitChar (byte.toNat % 16)])
  unless Hydra.Hex.isLowerHex 64 nonce do throw (IO.userError "invalid delivery challenge")
  let reply ← call ⟨s.order, nonce, action⟩
  IO.ofExcept (s.decodeReply p nonce reply)

/-- The controller observes a previously confirmed reference without
invoking the publisher. A refusal is distinct from an exceptional return. -/
def Session.run (s : Session) (call : Call) (publish : Publish) : IO (Option (Ack s)) :=
  perform (s.send call) (publish s.order) s.expected.isSome

/-- Boundary for one attempt. On a lost answer retry the same protected
order. Persist the confirmation and supply its reference on later checks. -/
def deliver (order : Order) (expected : Option String) (call : Call)
    (publish : Publish) : IO Json := do
  let s ← IO.ofExcept (prepare order expected)
  let some ack ← s.run call publish | throw (IO.userError "named delivery refused")
  return ack.json

end Hydra.Controller.NamedDelivery
