module

public import HydraWorkerRpc.WorkerDispatch.Grpc
public import HydraTransport.Grpc.Routes
public import HydraTransportLaws.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
import all HydraWorker.ReservationScope.Core
import all HydraWorkerRpc.Grpc
import all HydraWorkerRpc.WorkerDispatch.Grpc
public import HydraFoundationProof.WP

/-! Worker refusals have no command echo. Pair the callback with the intended
Control invocation before interpreting either refusal as a failed guard. -/

namespace Hydra.Controller.WorkerDispatch.Client.Refusal

open Hydra.Agent.Control (Failure)
open Hydra.Agent.Grpc (Request Reply RouteAuthority)
open Hydra.Transport.Grpc (registerUnary)
open Hydra.Agent.Grpc (encodeRequest decodeRequest decodeReply checkedReply serviceName methodName)
open _root_.Grpc (Status StatusCode CallResult)
open Hydra.WP Std.WP

public abbrev Call := String → String → ByteArray → IO CallResult
public abbrev Handler := Request → IO Reply

/-- The two refusal branches of the registered worker. -/
public inductive Guard where
  /-- Reservation scope or claimant verification failed. -/
  | scope
  /-- Launch descriptor or profile was rejected by worker policy. -/
  | launch

public def Guard.code : Guard → StatusCode
  | .scope => .failedPrecondition
  | .launch => .notFound

public def Guard.refusal : Guard → Failure
  | .scope => .scopeRejected
  | .launch => .launchRejected

/-- Exact request decoding for this submission. -/
public def RoundTrip (q : Request) (scope : String) : Prop :=
  decodeRequest (encodeRequest q scope) = .ok (q, scope)

/-- Apply the callback selected by the production Control registration.
Delivery must select this registration on the intended listener. -/
public def serve (pinned : Option String) (allowed : String → Bool) (route : Option RouteAuthority)
    (handle : Handler) (bytes : ByteArray) : IO (ByteArray × Status) :=
  let server := Agent.Grpc.registerControl _root_.Grpc.Server.empty pinned handle allowed route
  match Transport.Grpc.Routes.lookup server "/hydra.worker.v1.RealizationWorker/Control" with
  | some (.clientStream f) => f #[bytes]
  | _ => throw (IO.userError "Control callback missing")

private theorem serve_register (f : _root_.Grpc.UnaryHandler) (bytes : ByteArray) :
    (match Transport.Grpc.Routes.lookup (registerUnary _root_.Grpc.Server.empty serviceName methodName f)
        "/hydra.worker.v1.RealizationWorker/Control" with
      | some (.clientStream g) => g #[bytes]
      | _ => throw (IO.userError "Control callback missing")) = f bytes := by
  have hpath : s!"/{serviceName}/{methodName}" = "/hydra.worker.v1.RealizationWorker/Control" := rfl
  rw [← hpath, Transport.Grpc.Routes.lookup_registerUnary_empty]
  exact Transport.Grpc.oneRequest_singleton f bytes

variable {pinned : Option String} {allowed : String → Bool} {route : Option RouteAuthority}
  {handle : Handler} {q : Request} {scope : String} {s t : World} {guard : Guard}

/-- The exact read of the configured route, or the unchanged state for a
legacy listener without an authority reader. -/
public def Read (pinned : Option String) (route : Option RouteAuthority) (s t : World)
    (observed retained : Option String) : Prop :=
  match route with
  | none => s = t ∧ observed = pinned ∧ retained = none
  | some authority => ∃ identity, observed = some identity ∧
      authority.read s = .ok (identity, retained) t

/-- The scope guard runs before the descriptor check. -/
public def Guard.declined (guard : Guard) (permitted launch : Bool) : Prop :=
  match guard with
  | .scope => permitted = false
  | .launch => permitted = true ∧ launch = false

/-- A refusal leaves only the route read at the server IO boundaries.
Every substitution of the command handler yields the identical refusal. -/
public def Declined (guard : Guard) (pinned : Option String) (allowed : String → Bool)
    (route : Option RouteAuthority) (q : Request) (scope : String)
    (body : ByteArray) (status : Status) (s t : World) : Prop :=
  ∃ observed retained, body = ByteArray.empty ∧ Read pinned route s t observed retained ∧
      guard.declined (Agent.ReservationScope.permitsWorker pinned observed retained
        (route.elim 0 (·.claimant)) q.handle.dispatch.claimant scope)
        (allowed q.handle.dispatch.descriptor) ∧
      ∀ other, serve pinned allowed route other (encodeRequest q scope) s = .ok (body, status) t

section
set_option experimental.vcgen true

/-- Neither a failed route read nor an executed command can return
one of the two pre-execution codes from this registration. -/
public theorem served {body : ByteArray} {status : Status}
    (codec : RoundTrip q scope)
    (run : serve pinned allowed route handle (encodeRequest q scope) s = .ok (body, status) t)
    (code : status.code = guard.code) :
    Declined guard pinned allowed route q scope body status s t := by
  unfold RoundTrip at codec
  simp only [serve, Agent.Grpc.registerControl, Agent.Grpc.registerScopedControl, serve_register] at run
  apply Triple.of_ok (P := id (Declined guard pinned allowed route q scope body status s t)) run
  rw [codec]
  dsimp only
  vcgen
  all_goals dsimp only [id]
  all_goals simp only [Prod.mk.injEq] at *
  all_goals obtain ⟨rfl, rfl⟩ := ‹_ = body ∧ _ = status›
  all_goals subst_vars
  all_goals cases guard <;> cases code
  all_goals first
    | refine ⟨pinned, none, rfl, ⟨rfl, rfl, rfl⟩, ?_, fun other => ?_⟩
    | refine ⟨some _, _, rfl, ⟨_, rfl, ‹_›⟩, ?_, fun other => ?_⟩
  all_goals first
    | (simp_all [Guard.declined]; done)
    | (simp_all [serve, Agent.Grpc.registerControl, Agent.Grpc.registerScopedControl, serve_register]; done)
    | (simp_all [serve, Agent.Grpc.registerControl, Agent.Grpc.registerScopedControl, serve_register]
       rw [EIO.bind_of_ok _ (by
         rw [EIO.lift_BaseIO_eq, EIO.toBaseIO_eq_ok.mpr ‹_ = EST.Out.ok (_ : String × Option String) _›])]
       simp_all [EIO.pure_eq])

private theorem classified {err : Agent.Grpc.Error}
    (eq : Hydra.Controller.WorkerDispatch.failure err = guard.refusal) :
    ∃ status : Status, err = .status status ∧ status.code = guard.code := by
  cases err with
  | status status =>
    refine ⟨_, rfl, ?_⟩
    simp only [Hydra.Controller.WorkerDispatch.failure] at eq
    cases guard <;> cases h : status.code <;> rw [h] at eq <;> first | rfl | cases eq
  | _ => cases guard <;> cases eq

variable {call : Call}

/-- A refusal fixes the status returned by the callback on the exact encoded
command. The status itself carries no dispatch or scope. -/
public theorem refused
    (run : (viaGrpc call scope).send q.handle q.command s = ⟨.error guard.refusal, t⟩) :
    RoundTrip q scope ∧
    ∃ result, call serviceName methodName (encodeRequest q scope) s = .ok result t ∧
      result.status.code = guard.code := by
  apply Triple.of_BaseIO (P := id (RoundTrip q scope ∧
      ∃ result, call serviceName methodName (encodeRequest q scope) s = .ok result t ∧
        result.status.code = guard.code)) run
  unfold viaGrpc Agent.Grpc.callVia
  vcgen
  all_goals dsimp only [id]
  all_goals simp only [Except.mapError, Except.error.injEq] at *
  all_goals try {
    cases hdec : decodeReply { handle := q.handle, command := q.command } (‹_root_.Grpc.CallResult›).message scope
    · simp [hdec] at *
      obtain ⟨_, hc, _⟩ := classified ‹Hydra.Controller.WorkerDispatch.failure _ = guard.refusal›
      cases hc
    · simp [hdec] at *
  }
  all_goals
    obtain ⟨status, hstatus, code⟩ := classified ‹Hydra.Controller.WorkerDispatch.failure _ = guard.refusal›
    try (cases hstatus; done)
  cases hstatus; subst_vars
  exact ⟨by unfold RoundTrip; rw [‹decodeRequest _ = .ok _›]; congr 1, _, ‹_›, code⟩

end

/-- A designated server invocation, with IO states independent of the
client. The listener must select this worker and its Control registration. -/
public structure Invocation where
  /-- Pinned ledger identity of the worker listener. -/
  pinned : Option String
  /-- Launch descriptor approval predicate configured on the listener. -/
  allowed : String → Bool
  /-- Optional reservation route authority checked before invoking `handle`. -/
  route : Option RouteAuthority
  /-- Command handler executed after passing the route and launch guards. -/
  handle : Handler
  /-- Initial world token of the server invocation. -/
  initial : World
  /-- Final world token of the server invocation. -/
  final : World

/-- Assume delivery of this exact command as a singleton to the designated
invocation and attribution of its returned status code to this callback.
The bare code cannot identify the worker or distinguish a retry. -/
public def Paired (i : Invocation) (call : Call) (q : Request) (scope : String) (s t : World) : Prop :=
  ∀ result, call serviceName methodName (encodeRequest q scope) s = .ok result t →
    ∃ body status, serve i.pinned i.allowed i.route i.handle (encodeRequest q scope) i.initial =
      .ok (body, status) i.final ∧ status.code = result.status.code

/-- Given delivery, the reported refusal
identifies the failed guard at this worker. Other attempts, including
earlier executions of the same command, remain unconstrained. -/
public theorem paired_refusal {i : Invocation}
    (run : (viaGrpc call scope).send q.handle q.command s = ⟨.error guard.refusal, t⟩)
    (paired : Paired i call q scope s t) :
    ∃ result body status,
      call serviceName methodName (encodeRequest q scope) s = .ok result t ∧
      result.status.code = guard.code ∧ status.code = guard.code ∧
      Declined guard i.pinned i.allowed i.route q scope body status i.initial i.final := by
  obtain ⟨codec, result, called, code⟩ := refused (q := q) (guard := guard) run
  have pairedStatus :
      Transport.Grpc.PairedUnaryStatus (call serviceName methodName)
        (serve i.pinned i.allowed i.route i.handle) (encodeRequest q scope) s t i.initial i.final := by
    intro res hres _
    obtain ⟨body, status, ran, same⟩ := paired res hres
    rw [Transport.Grpc.oneRequest_singleton]
    exact ⟨body, status, ran, same⟩
  obtain ⟨body, status, ran, same⟩ := pairedStatus.refusal called (by
    rw [code]; cases guard <;> simp [Guard.code])
  exact ⟨result, body, status, called, code, same.trans code,
    served codec ran (same.trans code)⟩

section
set_option experimental.vcgen true

/-- Shared inversion for any OK `registerScopedControl` invocation over an
explicit `RouteAuthority` and non-empty scope. -/
public theorem scoped_ok {pinned : Option String} {handle : String → Request → IO Reply}
    {allowed : String → Bool} {authority : RouteAuthority} {q : Request} {scope : String}
    {body : ByteArray} {status : Status} {s t : World}
    (codec : RoundTrip q scope) (active : scope.isEmpty = false)
    (ran : Transport.Grpc.Routes.Ran
      (Agent.Grpc.registerScopedControl _root_.Grpc.Server.empty pinned handle allowed (some authority))
      "/hydra.worker.v1.RealizationWorker/Control" #[encodeRequest q scope] body status s t)
    (good : status.code = .ok) :
    ∃ u reply history, authority.read s = .ok (history, some scope) u ∧
      pinned = some history ∧ authority.claimant = q.handle.dispatch.claimant ∧
      allowed q.handle.dispatch.descriptor = true ∧
      handle scope q u = .ok reply t ∧ checkedReply q reply scope = .ok body := by
  unfold RoundTrip at codec
  obtain ⟨f, found, ran⟩ := ran
  have hpath : s!"/{serviceName}/{methodName}" = "/hydra.worker.v1.RealizationWorker/Control" := rfl
  simp only [Agent.Grpc.registerScopedControl] at found
  rw [← hpath, Transport.Grpc.Routes.lookup_registerUnary_empty] at found
  cases Option.some.inj found
  rw [Transport.Grpc.oneRequest_singleton] at ran
  apply Triple.of_ok (P := id (∃ u reply history, authority.read s = .ok (history, some scope) u ∧
      pinned = some history ∧ authority.claimant = q.handle.dispatch.claimant ∧
      allowed q.handle.dispatch.descriptor = true ∧
      handle scope q u = .ok reply t ∧ checkedReply q reply scope = .ok body)) ran
  rw [codec]
  dsimp only
  vcgen
  all_goals dsimp only [id]
  all_goals simp only [Prod.mk.injEq] at *
  all_goals obtain ⟨rfl, rfl⟩ := ‹_ = body ∧ _ = status›
  all_goals try (cases good; done)
  subst_vars
  obtain ⟨pin, checked⟩ := Agent.ReservationScope.permitsWorker_iff.mp ‹Agent.ReservationScope.permitsWorker _ _ _ _ _ _ = true›
  cases ‹Option String› with
  | none => simp [Agent.ReservationScope.permits, active] at checked
  | some enabled =>
    obtain ⟨rfl, claimant⟩ := Agent.ReservationScope.permits_scoped_iff.mp checked
    exact ⟨_, _, _, ‹_›, pin, claimant, ‹_›, ‹_›, ‹_›⟩

end

/-- Route-lookup wrapper around `scoped_ok` for registered Control handlers. -/
public theorem control_ok {pinned : Option String} {handle : String → Request → IO Reply}
    {allowed : String → Bool} {authority : RouteAuthority} {q : Request} {scope : String}
    {body : ByteArray} {status : Status} {s t : World}
    (codec : RoundTrip q scope) (active : scope.isEmpty = false)
    (ran : (match Transport.Grpc.Routes.lookup
        (Agent.Grpc.registerScopedControl _root_.Grpc.Server.empty pinned handle allowed (some authority))
        "/hydra.worker.v1.RealizationWorker/Control" with
      | some (.clientStream f) => f #[encodeRequest q scope]
      | _ => throw (IO.userError "Control callback missing")) s = .ok (body, status) t)
    (good : status.code = .ok) :
    ∃ u reply history, authority.read s = .ok (history, some scope) u ∧
      pinned = some history ∧ authority.claimant = q.handle.dispatch.claimant ∧
      allowed q.handle.dispatch.descriptor = true ∧
      handle scope q u = .ok reply t ∧ checkedReply q reply scope = .ok body := by
  have hpath : s!"/{serviceName}/{methodName}" = "/hydra.worker.v1.RealizationWorker/Control" := rfl
  simp only [Agent.Grpc.registerScopedControl] at ran ⊢
  rw [← hpath, Transport.Grpc.Routes.lookup_registerUnary_empty] at ran
  exact scoped_ok codec active ⟨_, hpath ▸ Transport.Grpc.Routes.lookup_registerUnary_empty .., ran⟩ good

end Hydra.Controller.WorkerDispatch.Client.Refusal
