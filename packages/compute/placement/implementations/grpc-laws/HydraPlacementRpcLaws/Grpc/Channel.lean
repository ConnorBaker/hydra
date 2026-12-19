module

import HydraFoundationProof.WP
public import HydraPlacementRpcLaws.Grpc.Routes
public import HydraTransportLaws.Grpc.Channel
import all HydraPlacementRpc.Grpc
import all HydraPlacementRpcLaws.Grpc

/-! Attribution of Plan replies on a caller-owned connection. The state read
by the channel determines the expected stream. Check the allocation and await
that stream. The listener observation still requires independent evidence. -/

namespace Hydra.Scheduler.Grpc.Channel

open Hydra.Protocol
open Hydra.Transport.Grpc (UnaryChannel unaryResult Decoded status_ok_iff)
open Envelope (Limits)

local notation "World" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Hydra.WP.World} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u =>
      rw [Hydra.WP.EIO.bind_of_ok _ hx] at h
      exact ⟨a, u, rfl, h⟩
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ hx] at h
      cases h
  · rintro ⟨a, u, hx, hk⟩
    exact (Hydra.WP.EIO.bind_of_ok _ hx).trans hk

private theorem eio_pure_refl {ε α : Type} (a : α) (s : Hydra.WP.World) :
    (Pure.pure a : EIO ε α) s = .ok a s :=
  Hydra.WP.Triple.ok_of (by vcgen)

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

end

/-- A connection occurrence at a particular installation of the listener. -/
public structure Connection where
  /-- Listener installation that accepted the connection. -/
  registration : Nat
  /-- Connection occurrence within the installation. -/
  connection : Nat
  deriving DecidableEq

/-- The stream expected at the channel's check for GOAWAY. -/
public abbrev expected : UnaryChannel → World → UInt32 :=
  Hydra.Transport.Grpc.Channel.expected

variable {channel : UnaryChannel} {s : Snapshot} {p : Snapshot.Plan} {before after : World}

/-- The channel submitted the encoded snapshot and awaited the same stream
returned by the send. Its complete successful response passed the shared decoder. -/
public theorem checked (ok : planOn channel s before = .ok (.ok p) after) :
    ∃ result state mid,
      channel.call "hydra.scheduler.v1.Scheduler" "Plan" (encodeRequest s) before = .ok result after ∧
      (channel.connection.state.get : BaseIO H2.ConnState) before = ⟨state, mid⟩ ∧
      state.wentAway = false ∧ expected channel before = state.nextClientStreamId ∧
      (encodeRequest s).size ≤ _root_.Grpc.Message.defaultMaxMsgSize ∧
      let stream := expected channel before
      stream.toNat < 2^31 ∧ stream.toNat % 2 = 1 ∧ state.getStream stream = none ∧
      ∃ response received,
        Hydra.Transport.Grpc.Channel.Exchanged channel "hydra.scheduler.v1.Scheduler" "Plan"
          (encodeRequest s) stream response mid received ∧
        unaryResult _root_.Grpc.Message.defaultMaxMsgSize response received = .ok result after ∧
        Decoded _root_.Grpc.Message.defaultMaxMsgSize response result.message received after := by
  obtain ⟨_, _, result, returned, status, _⟩ := Unary.channel_success_iff.mp ok
  have run : channel.call "hydra.scheduler.v1.Scheduler" "Plan" (encodeRequest s) before =
      .ok result after := by
    change (channel.call "hydra.scheduler.v1.Scheduler" "Plan" (encodeRequest s) >>=
      fun r => (pure (Except.ok r) : IO (Except String _root_.Grpc.CallResult))) before =
      EST.Out.ok (Except.ok result) after at returned
    obtain ⟨r, _, called, ret⟩ := io_bind_ok.mp returned
    obtain ⟨hr, rfl⟩ := eio_pure_ok ret
    cases hr
    exact called
  obtain ⟨fits, state, mid, read, openConnection, exp, s1, s2, s3, response, received, exch,
    unary, dec⟩ := Hydra.Transport.Grpc.Channel.call_checked run ((status_ok_iff _).mp status)
  exact ⟨result, state, mid, run, read, openConnection, exp, fits, s1, s2, s3, response,
    received, exch, unary, dec⟩

/-- A stream number is local to one connection. -/
public abbrev Key := Connection × UInt32

/-- Registered invocation observed at the server. Keep the whole request
batch so that successful service execution enforces cardinality. -/
public structure Visit where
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
public structure Receipt where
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
public structure Log where
  /-- Associate all wrappers of the same physical connection with one identity. -/
  connection : H2.ClientConn → Connection
  /-- Registered server at each observed installation. -/
  listener : Nat → Option _root_.Grpc.Server
  /-- Invocation observed at a particular stream. -/
  dispatch : Key → Option Visit
  /-- Receipt observed for the caller's expected stream. -/
  returned : Key → Option Receipt

/-- Determine the expected key before considering any server reply. -/
public def Log.selected (log : Log) (channel : UnaryChannel) (before : World) : Key :=
  (log.connection channel.connection, expected channel before)

/-- Match a caller result to a registered Plan visit. The client has checked
the allocation. Transport evidence must still identify the peer and visit. -/
public def Log.Paired (log : Log) (channel : UnaryChannel) (s : Snapshot) (before after : World)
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
public theorem Log.stale {receipt : Receipt}
    (recorded : log.returned (log.selected channel before) = some receipt)
    (wrong : receipt.origin ≠ log.selected channel before) :
    ¬ log.Paired channel s before after server visit := by
  rintro ⟨_, _, _, _, heard, _⟩
  cases recorded.symm.trans heard
  exact wrong rfl

/-- Reconnection can repeat the stream number, input and reply. A receipt
from the previous connection still cannot complete the new exchange. -/
public theorem Log.reconnected {previous : UnaryChannel} {first : World} {receipt : Receipt}
    (replaced : log.connection previous.connection ≠ log.connection channel.connection)
    (recorded : log.returned (log.selected channel before) = some receipt)
    (earlier : receipt.origin = log.selected previous first) :
    ¬ log.Paired channel s before after server visit := by
  apply stale recorded
  rw [earlier]
  exact fun same => replaced (congrArg Prod.fst same)

/-- With a nonwrapping advance, an answer from the preceding call cannot
serve the second, even on the same channel with identical request bytes. -/
public theorem Log.previous {first : World} {receipt : Receipt}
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
public theorem Log.delivered {planner : Snapshot → IO (Except _root_.Grpc.Status Snapshot.Plan)}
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
  change (channel.call "hydra.scheduler.v1.Scheduler" "Plan" (encodeRequest s) >>=
    fun r => (pure (Except.ok r) : IO (Except String _root_.Grpc.CallResult))) before =
    EST.Out.ok (Except.ok result) after
  exact io_bind_ok.mpr ⟨result, after, called, eio_pure_refl _ _⟩

end Hydra.Scheduler.Grpc.Channel
