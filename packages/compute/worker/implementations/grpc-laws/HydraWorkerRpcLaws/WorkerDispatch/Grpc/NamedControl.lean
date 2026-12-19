module

public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraWorkerRpcLaws.Grpc.Routes
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Refusal
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Reply
public import HydraWorkerServer.Grpc
public import HydraTransport.Grpc.Routes
public import HydraTransportLaws.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
public import HydraWorkerServerLaws.Grpc
import all HydraWorker.ReservationScope.Core
import all HydraWorker.WorkerDispatch
import all HydraWorkerRpc.Grpc
import all HydraWorkerRpc.WorkerDispatch.Grpc
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.Refusal
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.Reply
import all HydraWorkerRpcLaws.Grpc.Routes
import all HydraWorkerServer.Grpc
import all HydraWorkerServerLaws.Grpc
import HydraFoundationProof.WP

/-! Pair Control replies at an ordinary or managed named realization worker.
Continuity across replacements still requires a shared authority history. -/

namespace Hydra.Controller.WorkerDispatch.Client.NamedControl

open Hydra.Agent Hydra.Completion
open Hydra.Agent.Control (Command DispatchHandle Reply Snapshot)
open Hydra.Agent.ExecutionAuthority (Worker BindResult Settlement)
open Hydra.Agent.Grpc (Request RouteAuthority)
open Hydra.Protocol.AuthorityCall (Answered Value answered_iff)
open Hydra.WorkerExecution (StartResult)
open Hydra.Agent.Grpc (encodeRequest checkedReply serviceName methodName)
open Hydra.WP hiding World
open Std.WP

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : ST.Internal.Void IO.RealWorld} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} {a b : α} {s t : ST.Internal.Void IO.RealWorld}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem eio_map_ok {α β : Type} {f : α → β} {x : IO α} {b : β}
    {s t : ST.Internal.Void IO.RealWorld} (ok : (f <$> x) s = .ok b t) :
    ∃ a, x s = .ok a t ∧ f a = b := by
  rw [map_eq_pure_bind] at ok
  obtain ⟨a, u, hx, hp⟩ := eio_bind_ok ok
  obtain ⟨rfl, rfl⟩ := eio_pure_ok hp
  exact ⟨a, hx, rfl⟩
open Hydra.Agent.Grpc (interpret)

local notation "World" => ST.Internal.Void IO.RealWorld
local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult

/-- The selected worker interpreter and the optional managed winner read. -/
public structure Listener where
  /-- The worker handling this occurrence. -/
  worker : Native
  /-- The current reservation authority and authorized claimant. -/
  route : RouteAuthority
  /-- Approval of the submitted launch descriptor. -/
  allowed : String → Bool
  /-- A managed listener can recover a retired result on a live miss. -/
  winner : Option (String → Key → IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)))

/-- The actual named variants share the same Control method. -/
public def Listener.control (l : Listener) (scope : String) (request : Request) : IO Reply :=
  match l.winner with
  | none => Agent.Grpc.ordinaryControl l.worker request
  | some winner => Agent.Grpc.managedControl l.worker winner scope request

/-- Register the ordinary or managed named worker over a base table. -/
public def Listener.register (l : Listener) (base : _root_.Grpc.Server) : _root_.Grpc.Server :=
  match l.winner with
  | none => Agent.Grpc.register base l.worker l.allowed (some l.route)
  | some winner => Agent.Grpc.registerScopedControl base l.worker.ledgerIdentity
      (Agent.Grpc.managedControl l.worker winner) l.allowed (some l.route)

private theorem register_scoped (l : Listener) (base : _root_.Grpc.Server) :
    l.register base = Agent.Grpc.registerScopedControl base l.worker.ledgerIdentity
      l.control l.allowed (some l.route) := by
  cases l
  next _ _ _ winner => cases winner <;> rfl

/-- Invoke the listener's selected Control callback with one message. -/
public def atControl (server : _root_.Grpc.Server) (bytes : ByteArray) : IO (ByteArray × _root_.Grpc.Status) :=
  match Transport.Grpc.Routes.lookup server "/hydra.worker.v1.RealizationWorker/Control" with
  | some (.clientStream f) => f #[bytes]
  | _ => throw (IO.userError "Control callback missing")

/-- The installed table preserves the ordinary or managed callback. -/
public def Listener.Installed (l : Listener) (server : _root_.Grpc.Server) : Prop :=
  ∀ bytes, atControl server bytes = atControl (l.register _root_.Grpc.Server.empty) bytes

/-- Health, footprint probes, route checking and the optional direct
activity reader preserve the installed Control callback. -/
public theorem Listener.installed (l : Listener) (probes check : Bool) (scope : String)
    (scalar : String → IO (Option Nat)) (batch : Array String → IO (Option Nat))
    (read : Option Agent.Grpc.Activities.Lookup) :
    let control := l.register (Agent.Grpc.Routes.base probes l.route.claimant scope scalar batch)
    let checked := if check then
      Agent.Grpc.RouteCheck.register control l.worker.ledgerIdentity l.route else control
    let table := match read with
      | none => checked
      | some fetch => Agent.Grpc.Activities.register checked l.worker.ledgerIdentity l.route l.allowed fetch
    l.Installed table := by
  intro control checked table bytes
  unfold table checked control
  rw [register_scoped, register_scoped]
  cases probes <;> cases check <;> cases read <;> rfl

variable {l : Listener} {q : Request} {scope : String} {a b s t : World}

/-- The route read agreed with the worker pin, scope and claimant and the
descriptor policy approved this command. -/
public def Permitted (l : Listener) (q : Request) (scope : String) (s u : World) : Prop :=
  ∃ history, l.route.read s = .ok (history, some scope) u ∧
    l.worker.ledgerIdentity = some history ∧
    l.route.claimant = q.handle.dispatch.claimant ∧ l.allowed q.handle.dispatch.descriptor = true

private theorem at_register (f : _root_.Grpc.UnaryHandler) (bytes : ByteArray) :
    atControl (Transport.Grpc.registerUnary _root_.Grpc.Server.empty serviceName methodName f) bytes =
      f bytes := by
  unfold atControl
  have hpath : s!"/{serviceName}/{methodName}" = "/hydra.worker.v1.RealizationWorker/Control" := rfl
  rw [← hpath, Transport.Grpc.Routes.lookup_registerUnary_empty]
  exact Transport.Grpc.oneRequest_singleton f bytes

private theorem invoked {body : ByteArray} {status : _root_.Grpc.Status}
    (codec : Refusal.RoundTrip q scope) (active : scope.isEmpty = false)
    (ran : atControl (l.register _root_.Grpc.Server.empty) (encodeRequest q scope) s =
      .ok (body, status) t)
    (good : status.code = .ok) :
    ∃ u reply, Permitted l q scope s u ∧ l.control scope q u = .ok reply t ∧
      checkedReply q reply scope = .ok body := by
  unfold Refusal.RoundTrip at codec
  simp only [register_scoped, Agent.Grpc.registerScopedControl, at_register, codec] at ran
  cases seen : l.route.read s with
  | error =>
    simp only [Refusal.caught_bind, seen] at ran
    obtain ⟨hpair, _⟩ := eio_pure_ok ran
    cases hpair
    cases good
  | ok pair u =>
    obtain ⟨history, activation⟩ := pair
    simp only [Refusal.caught_bind, Refusal.pure_step, seen] at ran
    split at ran
    · next permit =>
      split at ran
      · next allowed =>
        simp only [Refusal.caught_bind] at ran
        split at ran
        · rename_i reply v applied
          cases encoded : checkedReply q reply scope <;> rw [encoded] at ran
          · obtain ⟨hpair, _⟩ := eio_pure_ok ran
            cases hpair
            cases good
          · obtain ⟨hpair, rfl⟩ := eio_pure_ok ran
            cases hpair
            obtain ⟨pin, checked⟩ := ReservationScope.permitsWorker_iff.mp permit
            cases activation with
            | none => simp [ReservationScope.permits, active] at checked
            | some enabled =>
              obtain ⟨rfl, claimant⟩ := ReservationScope.permits_scoped_iff.mp checked
              exact ⟨u, reply, ⟨history, seen, pin, claimant, allowed⟩, applied, encoded⟩
        · obtain ⟨hpair, _⟩ := eio_pure_ok ran
          cases hpair
          cases good
      · obtain ⟨hpair, _⟩ := eio_pure_ok ran
        cases hpair
        cases good
    · obtain ⟨hpair, _⟩ := eio_pure_ok ran
      cases hpair
      cases good

/-- This callback response was emitted by this specific Control invocation.
Satisfying the echoed fields alone is insufficient. -/
public def Paired (server : _root_.Grpc.Server) (call : Call) (q : Request) (scope : String)
    (a b s t : World) : Prop :=
  ∀ response, call serviceName methodName (encodeRequest q scope) a = .ok response b →
    ∃ status, atControl server (encodeRequest q scope) s = .ok (response.message, status) t ∧
      status.code = response.status.code

variable {server : _root_.Grpc.Server} {call : Call} {reply : Reply}

/-- The successful typed reply identifies the scoped interpreter return
and a terminating request/reply session with that response. -/
public theorem Paired.control (pair : Paired server call q scope a b s t)
    (installed : l.Installed server) (active : scope.isEmpty = false)
    (received : (ScopedTransport.viaGrpc call).send scope q.handle q.command a = ⟨.ok reply, b⟩) :
    ∃ u, Permitted l q scope s u ∧ l.control scope q u = .ok reply t ∧
      ∀ old : Value Request Reply,
        Answered (fun cmd answer => cmd = q ∧ l.control scope cmd u = .ok answer t)
          q old [reply] reply := by
  obtain ⟨response, sent, good, accepted, _⟩ := viaGrpc_answered received
  have pairedUnary :
      Transport.Grpc.PairedUnary (call serviceName methodName)
        (fun bytes => atControl (l.register _root_.Grpc.Server.empty) bytes)
        (encodeRequest q scope) a b s t := by
    intro resp hresp
    obtain ⟨status, run, code⟩ := pair resp hresp
    rw [installed, ← Transport.Grpc.oneRequest_singleton (atControl (l.register _root_.Grpc.Server.empty))] at run
    exact ⟨status, run, code⟩
  obtain ⟨status, run, code⟩ := pairedUnary.handler_ok sent good
  obtain ⟨u, actual, permitted, action, encoded⟩ :=
    invoked (viaGrpc_request received) active run code
  have checked := (Client.checked_reply encoded).2
  unfold Accepts at checked accepted
  cases Except.ok.inj (checked.symm.trans accepted)
  exact ⟨u, permitted, action, fun _ => answered_iff.mpr ⟨rfl, rfl, action⟩⟩

private theorem io_pure {X : Type} (f : IO X) : (f >>= pure) = f := by
  exact bind_pure f

private theorem nonobserve {q : Request} (other : q.command ≠ .observe) :
    l.control scope q = Agent.Grpc.ordinaryControl l.worker q := by
  unfold Listener.control
  cases l.winner with
  | none => rfl
  | some winner =>
    unfold Agent.Grpc.managedControl
    cases q with
    | mk h c => cases c <;> first | (exact (other rfl).elim) | simp

variable {h : DispatchHandle}

/-- A served Bind belongs to the named worker and the original dispatch. -/
public theorem Paired.bind (pair : Paired server call ⟨h, .bind⟩ scope a b s t)
    (installed : l.Installed server) (active : scope.isEmpty = false) {result : BindResult}
    (received : (ScopedTransport.viaGrpc call).send scope h .bind a = ⟨.ok (.binding result), b⟩) :
    ∃ u, Permitted l ⟨h, .bind⟩ scope s u ∧ l.worker.bind h u = .ok result t ∧
      (result = .bound → ∃ inserted phase, l.worker.Attachment h u t inserted phase) := by
  obtain ⟨u, permit, action, _⟩ := pair.control installed active received
  rw [nonobserve (q := ⟨h, .bind⟩) (by simp)] at action
  unfold Agent.Grpc.ordinaryControl Agent.Grpc.interpret at action
  dsimp only at action
  obtain ⟨boundRes, bound, hrep⟩ := eio_map_ok action
  cases hrep
  exact ⟨u, permit, bound, fun eq => Worker.bind_attachment (eq ▸ bound)⟩

/-- A served Start belongs to that worker's dispatch. Fresh success on a
journaled worker also records the acquisition and handoff boundaries. -/
public theorem Paired.start (pair : Paired server call ⟨h, .start⟩ scope a b s t)
    (installed : l.Installed server) (active : scope.isEmpty = false) {result : StartResult}
    (received : (ScopedTransport.viaGrpc call).send scope h .start a = ⟨.ok (.start result), b⟩) :
    ∃ u, Permitted l ⟨h, .start⟩ scope s u ∧ l.worker.start h u = .ok result t ∧
      (result = .started → l.worker.Journaled → ∃ acquired submitted,
        l.worker.Acquired h acquired submitted ∧ l.worker.Handoff h u acquired submitted t) := by
  obtain ⟨u, permit, action, _⟩ := pair.control installed active received
  rw [nonobserve (q := ⟨h, .start⟩) (by simp)] at action
  unfold Agent.Grpc.ordinaryControl Agent.Grpc.interpret at action
  dsimp only at action
  obtain ⟨startedRes, started, hrep⟩ := eio_map_ok action
  cases hrep
  exact ⟨u, permit, started, fun eq journal => Worker.start_handoff (eq ▸ started) journal⟩

/-- An attributed snapshot comes from the existing cache entry, or from
a retired managed result after a clean miss. A cache hit can itself recover
a result through its attached execution boundary. -/
public theorem Paired.observe (pair : Paired server call ⟨h, .observe⟩ scope a b s t)
    (installed : l.Installed server) (active : scope.isEmpty = false) {snap : Snapshot}
    (received : (ScopedTransport.viaGrpc call).send scope h .observe a =
      ⟨.ok (.observation (some snap)), b⟩) :
    ∃ u, Permitted l ⟨h, .observe⟩ scope s u ∧
      ((Agent.Grpc.Interpreted l.worker h snap u t ∧
          ∃ rows, l.worker.CacheRead u rows ∧ (h, snap.phase) ∈ rows) ∨
        ∃ winner v value bundle evidence, l.winner = some winner ∧
          Agent.Grpc.ordinaryControl l.worker ⟨h, .observe⟩ u = .ok (.observation none) v ∧
          l.worker.RetiredRead (winner scope) h value v t ∧
          value.reply = some (.ok bundle) ∧ NativeResult.evidenceOf bundle = some evidence ∧
          snap = ⟨value.phase, some (.ok evidence)⟩) := by
  obtain ⟨u, permit, action, _⟩ := pair.control installed active received
  refine ⟨u, permit, ?_⟩
  have cached (actual : Agent.Grpc.ordinaryControl l.worker ⟨h, .observe⟩ u =
      .ok (.observation (some snap)) t) : Agent.Grpc.Interpreted l.worker h snap u t ∧
      ∃ rows, l.worker.CacheRead u rows ∧ (h, snap.phase) ∈ rows := by
    have interpreted : Agent.Grpc.Interpreted l.worker h snap u t := ⟨_, actual⟩
    obtain ⟨value, observed, eq, _⟩ := Agent.Grpc.interpreted_observation interpreted
    exact ⟨interpreted, eq ▸ Worker.observe_cache observed⟩
  cases mode : l.winner with
  | none => exact .inl (cached (by simpa [Listener.control, mode] using action))
  | some winner =>
    have served : Agent.Grpc.managedControl l.worker winner scope ⟨h, .observe⟩ u =
        .ok (.observation (some snap)) t := by
      simpa [Listener.control, mode] using action
    have unfolded := served
    unfold Agent.Grpc.managedControl at unfolded
    obtain ⟨initial, v, first, done⟩ := eio_bind_ok unfolded
    cases initial <;> try exact False.elim (by cases (eio_pure_ok done).1)
    case observation seen =>
      cases seen with
      | some sample =>
        obtain ⟨heq, rfl⟩ := eio_pure_ok done
        cases heq
        exact .inl (cached first)
      | none =>
        obtain ⟨value, bundle, evidence, got, result, check, eq⟩ :=
          Agent.Grpc.managed_after_miss first served
        exact .inr ⟨winner, v, value, bundle, evidence, rfl,
          first, (Worker.observeRetired_source got).1, result, check, eq⟩

/-- An attributed settlement reply requires that exact worker call. The
settlement law must still justify any release and physical quiescence. -/
public theorem Paired.settle (pair : Paired server call ⟨h, .settle⟩ scope a b s t)
    (installed : l.Installed server) (active : scope.isEmpty = false) {result : Settlement}
    (received : (ScopedTransport.viaGrpc call).send scope h .settle a =
      ⟨.ok (.settlement result), b⟩) :
    ∃ u, Permitted l ⟨h, .settle⟩ scope s u ∧ l.worker.settle h u = .ok result t := by
  obtain ⟨u, permit, action, _⟩ := pair.control installed active received
  rw [nonobserve (q := ⟨h, .settle⟩) (by simp)] at action
  unfold Agent.Grpc.ordinaryControl Agent.Grpc.interpret at action
  dsimp only at action
  obtain ⟨settledRes, settled, hrep⟩ := eio_map_ok action
  cases hrep
  exact ⟨u, permit, settled⟩

/-- The client-side protocol alone allows a transport with no worker
invocation to supply a plausible succession of retirement replies. -/
public theorem settlement_without_pairing (grant : Grant) (scope : String) (s : World) :
    ∃ reply : Command → Reply,
      let transport : ScopedTransport := ⟨fun _ _ c => pure (.ok (reply c))⟩
      let client : Client := ⟨transport.send scope⟩
      client.retire grant s = .ok (.ok (.settlement (.settled true))) s := by
  refine ⟨fun
    | .bind => .binding .bound
    | .revoke => .phase (some .active)
    | .confirmQuiescence => .phase (some .quiescent)
    | .settle => .settlement (.settled true)
    | _ => .observation none, ?_⟩
  have eio_pure : ∀ {α : Type} (a : α) (u : World), (pure a : IO α) u = .ok a u := fun a u =>
    Triple.ok_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)
  have lift_pure : ∀ {α : Type} (a : α) (u : World),
      (liftM (pure a : BaseIO α) : IO α) u = .ok a u := fun a u =>
    Triple.ok_of (Triple.intro fun w hw => hw ▸
      (Spec.monadLift_BaseIO_EIO (ε := IO.Error) (pure a)
        (fun r' v' => r' = a ∧ v' = u) (fun _ _ => False)).le_wp u
        ((Triple.pure (m := BaseIO) a (fun _ hs => hs ▸ ⟨rfl, rfl⟩)).le_wp u rfl))
  have call_ok : ∀ (c : Command) (r : Reply) (u : World),
      (liftM (pure (.ok r) : BaseIO (Except Hydra.Agent.Control.Failure Reply)) >>= fun __do_lift =>
        (pure (Except.mapError (Error.command c) __do_lift) : IO (Except Error Reply))) u =
      .ok (.ok r) u := fun c r u => by
    rw [EIO.bind_of_ok _ (lift_pure _ _)]
    exact eio_pure _ _
  dsimp only [Client.retire, Client.bind, Client.call]
  rw [ExceptT.run_bind, EIO.bind_of_ok _ (by
    rw [ExceptT.run_bind, EIO.bind_of_ok _ (by rw [ExceptT.run_mk]; exact call_ok _ _ _)]
    dsimp only
    exact eio_pure _ _)]
  dsimp only
  simp only [↓reduceIte]
  rw [ExceptT.run_bind, EIO.bind_of_ok _ (by rw [ExceptT.run_mk]; exact call_ok _ _ _)]
  dsimp only
  simp only [Option.isSome_some, ↓reduceIte]
  rw [ExceptT.run_bind, EIO.bind_of_ok _ (by rw [ExceptT.run_mk]; exact call_ok _ _ _)]
  dsimp only
  rw [ExceptT.run_bind, EIO.bind_of_ok _ (by rw [ExceptT.run_mk]; exact call_ok _ _ _)]
  dsimp only
  rw [ExceptT.run_pure]
  exact eio_pure _ _

end Hydra.Controller.WorkerDispatch.Client.NamedControl
