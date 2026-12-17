import HydraPlacementRpcLaws.Grpc.Routes

/-! Attribution of Plan replies on a caller-owned connection. The state read
by the channel determines the expected stream. Check the allocation and await
that stream. The listener observation still requires independent evidence. -/

namespace Hydra.Scheduler.Grpc.Channel

open Hydra.Protocol
open Hydra.Transport.Grpc (UnaryChannel startUnary unaryResult Decoded unaryResult_session status_ok_iff)
open Envelope (Limits)

local notation "World" => ST.Internal.Void IO.RealWorld

/-- A connection occurrence at a particular installation of the listener. -/
structure Connection where
  /-- Listener installation that accepted the connection. -/
  registration : Nat
  /-- Connection occurrence within the installation. -/
  connection : Nat
  deriving DecidableEq

/-- The stream expected at the channel's check for GOAWAY. -/
def expected (channel : UnaryChannel) (before : World) : UInt32 :=
  ((channel.connection.state.get : BaseIO H2.ConnState) before).val.nextClientStreamId

variable {channel : UnaryChannel} {s : Snapshot} {p : Snapshot.Plan} {before after : World}

/-- The channel submitted the encoded snapshot and awaited the same stream
returned by the send. Its complete successful response passed the shared decoder. -/
theorem checked (ok : planOn channel s before = .ok (.ok p) after) :
    ∃ result state mid,
      channel.call "hydra.scheduler.v1.Scheduler" "Plan" (encodeRequest s) before = .ok result after ∧
      (channel.connection.state.get : BaseIO H2.ConnState) before = ⟨state, mid⟩ ∧
      state.wentAway = false ∧ expected channel before = state.nextClientStreamId ∧
      (encodeRequest s).size ≤ _root_.Grpc.Message.defaultMaxMsgSize ∧
      let stream := expected channel before
      stream.toNat < 2^31 ∧ stream.toNat % 2 = 1 ∧ state.getStream stream = none ∧
      ∃ timeout sent response received,
        (startUnary channel.connection "hydra.scheduler.v1.Scheduler" "Plan" channel.authority
          (encodeRequest s)).block .default mid = .ok (stream, timeout) sent ∧
        H2.Client.awaitUnary channel.connection stream timeout sent = .ok response received ∧
        unaryResult _root_.Grpc.Message.defaultMaxMsgSize response received = .ok result after ∧
        Decoded _root_.Grpc.Message.defaultMaxMsgSize response result.message received after := by
  obtain ⟨_, bound, result, returned, status, _⟩ := Unary.channel_success_iff.mp ok
  have fits := Nat.le_trans bound
    (show Limits.default.requestBytes ≤ _root_.Grpc.Message.defaultMaxMsgSize by decide)
  have run : channel.call "hydra.scheduler.v1.Scheduler" "Plan" (encodeRequest s) before =
      .ok result after := by
    change EST.bind _ _ _ = _ at returned
    unfold EST.bind at returned
    split at returned
    · cases returned
      assumption
    · contradiction
  have original := run
  unfold UnaryChannel.call at run
  simp only [Nat.not_lt.mpr fits, ↓reduceIte] at run
  obtain ⟨state, mid, read, run⟩ := EST.bind_ok.mp run
  change EST.Out.ok (ε := IO.Error)
    ((channel.connection.state.get : BaseIO H2.ConnState) before).val
    ((channel.connection.state.get : BaseIO H2.ConnState) before).state = _ at read
  cases read
  split at run
  · obtain ⟨_, _, bad, _⟩ := EST.bind_ok.mp run
    cases bad
  rename_i openConnection
  refine ⟨result, _, _, original, rfl, Bool.eq_false_iff.mpr openConnection, rfl, fits, ?_⟩
  split at run
  case isFalse =>
    obtain ⟨_, _, bad, _⟩ := EST.bind_ok.mp run
    cases bad
  rename_i valid
  obtain ⟨⟨stream, timeout⟩, sent, started, next⟩ := EST.bind_ok.mp run
  dsimp only at next
  split at next
  case isFalse =>
    obtain ⟨_, _, bad, _⟩ := EST.bind_ok.mp next
    cases bad
  rename_i allocated
  subst stream
  obtain ⟨response, received, waited, decoded⟩ := EST.bind_ok.mp next
  refine ⟨valid.1, valid.2.1, Option.isNone_iff_eq_none.mp valid.2.2, timeout, sent, response,
    received, started, waited, decoded, ?_⟩
  exact ((unaryResult_session decoded).resolve_right fun bad =>
    bad.1 ((status_ok_iff _).mp status)).2

/-- A stream number is local to one connection. -/
abbrev Key := Connection × UInt32

/-- Registered invocation observed at the server. Keep the whole request
batch so that successful service execution enforces cardinality. -/
structure Visit where
  /-- Fully qualified path observed at dispatch. -/
  path : String
  /-- Complete decoded input batch. -/
  messages : Array ByteArray
  /-- Payload produced at the observed handler. -/
  payload : ByteArray
  /-- Handler entry. -/
  entered : World
  /-- Handler return. -/
  exited : World

/-- The transport attributes the returned payload to an invocation. A
successful application decode alone cannot supply this origin. -/
structure Receipt where
  /-- Invocation that produced the delivered bytes. -/
  origin : Key
  /-- Payload received by the caller. -/
  payload : ByteArray
  /-- Caller state at entry. -/
  sent : World
  /-- Caller state at return. -/
  received : World

/-- Independent evidence for one serialized channel lifetime. Keep the
registration and connection assignment stable, with no stream reuse. -/
structure Log where
  /-- Associate all wrappers of the same physical connection with one identity. -/
  connection : H2.ClientConn → Connection
  /-- Registered server at each observed installation. -/
  listener : Nat → Option _root_.Grpc.Server
  /-- Invocation observed at a particular stream. -/
  dispatch : Key → Option Visit
  /-- Receipt observed for the caller's expected stream. -/
  returned : Key → Option Receipt

/-- Determine the expected key before considering any server reply. -/
def Log.selected (log : Log) (channel : UnaryChannel) (before : World) : Key :=
  (log.connection channel.connection, expected channel before)

/-- Match a caller result to a registered Plan visit. The client has checked
the allocation. Transport evidence must still identify the peer and visit. -/
def Log.Paired (log : Log) (channel : UnaryChannel) (s : Snapshot) (before after : World)
    (server : _root_.Grpc.Server) (visit : Visit) : Prop :=
  let key := log.selected channel before
  log.listener key.1.registration = some server ∧ log.dispatch key = some visit ∧
  visit.path = "/hydra.scheduler.v1.Scheduler/Plan" ∧
  visit.messages[0]? = some (encodeRequest s) ∧
  log.returned key = some ⟨key, visit.payload, before, after⟩ ∧
  (∀ result, channel.call "hydra.scheduler.v1.Scheduler" "Plan" (encodeRequest s) before =
    .ok result after → result.message = visit.payload) ∧
  ∃ status, Routes.Ran server visit.path visit.messages visit.payload status visit.entered visit.exited ∧
    status.code = .ok

variable {log : Log} {server : _root_.Grpc.Server} {visit : Visit}

/-- Identical requests and replies cannot justify a crossed stream,
connection or listener registration. -/
theorem Log.stale {receipt : Receipt}
    (recorded : log.returned (log.selected channel before) = some receipt)
    (wrong : receipt.origin ≠ log.selected channel before) :
    ¬ log.Paired channel s before after server visit := by
  rintro ⟨_, _, _, _, heard, _⟩
  cases recorded.symm.trans heard
  exact wrong rfl

/-- Reconnection can repeat the stream number, input and reply. A receipt
from the previous connection still cannot complete the new exchange. -/
theorem Log.reconnected {previous : UnaryChannel} {first : World} {receipt : Receipt}
    (replaced : log.connection previous.connection ≠ log.connection channel.connection)
    (recorded : log.returned (log.selected channel before) = some receipt)
    (earlier : receipt.origin = log.selected previous first) :
    ¬ log.Paired channel s before after server visit := by
  apply stale recorded
  rw [earlier]
  exact fun same => replaced (congrArg Prod.fst same)

/-- With a nonwrapping advance, an answer from the preceding call cannot
serve the second, even on the same channel with identical request bytes. -/
theorem Log.previous {first : World} {receipt : Receipt}
    (advanced : (expected channel before).toNat = (expected channel first).toNat + 2)
    (recorded : log.returned (log.selected channel before) = some receipt)
    (earlier : receipt.origin = log.selected channel first) :
    ¬ log.Paired channel s before after server visit := by
  apply stale recorded
  rw [earlier]
  intro same
  have eq : expected channel first = expected channel before := congrArg Prod.snd same
  rw [eq] at advanced
  omega

/-- A matched successful call to the registered listener projects to the
service exchange for the entire snapshot at this precise planner visit. -/
theorem Log.delivered {planner : Snapshot → IO (Except _root_.Grpc.Status Snapshot.Plan)}
    {limits : Limits}
    (ok : planOn channel s before = .ok (.ok p) after)
    (registered : server = nativeServer planner limits ∨
      ∃ policy u v, Upload.register (nativeServer planner limits) policy limits planner u = .ok server v)
    (paired : log.Paired channel s before after server visit)
    (codec : Unary.Faithful planner s) :
    visit.messages = #[encodeRequest s] ∧
      planner s visit.entered = .ok (.ok p) visit.exited ∧
      Placement.Service.Delivered
        (fun input answer => planner input visit.entered = .ok (.ok answer) visit.exited) s p := by
  obtain ⟨_, _, path, sent, _, payload, status, ran, good⟩ := paired
  obtain ⟨result, _, _, called, _⟩ := checked ok
  rw [path, ← payload result called] at ran
  refine Routes.delivered registered (call := fun bytes =>
    .ok <$> channel.call "hydra.scheduler.v1.Scheduler" "Plan" bytes)
    (clientLimits := .default) ok (reply := result) ?_ sent ran good codec
  change EST.bind _ _ _ = _
  unfold EST.bind
  simp only [called]
  rfl

end Hydra.Scheduler.Grpc.Channel
