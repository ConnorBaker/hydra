module

public import HydraWorkerRpc.WorkerDispatch.Grpc
public import HydraTransport.Grpc.Routes
public import HydraTransportLaws.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc
import all HydraWorkerRpc.Grpc
import all HydraWorkerRpc.WorkerDispatch.Grpc
import HydraFoundationProof.WP

/-! Worker refusals have no command echo. Pair the callback with the intended
Control invocation before interpreting either refusal as a failed guard. -/

namespace Hydra.Controller.WorkerDispatch.Client.Refusal

open Hydra.Agent.Control (Failure)
open Hydra.Agent.Grpc (Request Reply RouteAuthority)
open Hydra.Transport.Grpc (registerUnary)
open Hydra.Agent.Grpc (encodeRequest decodeRequest decodeReply checkedReply serviceName methodName)
open _root_.Grpc (Status StatusCode CallResult)
open Hydra.WP Std.WP

public abbrev Token := ST.Internal.Void IO.RealWorld
public abbrev Call := String → String → ByteArray → IO CallResult
public abbrev Handler := Request → IO Reply

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem eio_pure {α : Type} (a : α) (s : Token) :
    (pure a : IO α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

private theorem baseio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : BaseIO α) s = ⟨b, t⟩) : a = b ∧ s = t :=
  Triple.of_BaseIO ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem lift_toBaseIO {α : Type} (x : IO α) (s : Token) :
    (liftM x.toBaseIO : IO (Except IO.Error α)) s = match x s with
      | .ok a u => .ok (.ok a) u
      | .error e u => .ok (.error e) u := by
  cases hx : x s with
  | ok a u =>
    apply Triple.ok_of (Triple.intro fun w hw => ?_)
    rw [hw]
    exact (Spec.monadLift_BaseIO_EIO (ε := IO.Error) x.toBaseIO
      (fun r v => r = .ok a ∧ v = u) (fun _ _ => False)).le_wp s
      ((Spec.toBaseIO_EIO x (fun r v => r = .ok a ∧ v = u) estack⟨⟩).le_wp s
        (by rw [EIO.wp_apply_eq, hx]; exact ⟨rfl, rfl⟩))
  | error e u =>
    apply Triple.ok_of (Triple.intro fun w hw => ?_)
    rw [hw]
    exact (Spec.monadLift_BaseIO_EIO (ε := IO.Error) x.toBaseIO
      (fun r v => r = .error e ∧ v = u) (fun _ _ => False)).le_wp s
      ((Spec.toBaseIO_EIO x (fun r v => r = .error e ∧ v = u) estack⟨⟩).le_wp s
        (by rw [EIO.wp_apply_eq, hx]; exact ⟨rfl, rfl⟩))

/-- The two refusal branches of the registered worker. -/
public inductive Guard where
  | scope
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
  {handle : Handler} {q : Request} {scope : String} {s t : Token} {guard : Guard}

/-- The exact read of the configured route, or the unchanged state for a
legacy listener without an authority reader. -/
public def Read (pinned : Option String) (route : Option RouteAuthority) (s t : Token)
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

private theorem pure_step {α β : Type} (a : α) (f : α → IO β) :
    ((pure a : IO α) >>= f) s = f a s := by
  rw [pure_bind]

private theorem caught_bind {α β : Type} (x : IO α) (f : Except IO.Error α → IO β) :
    ((liftM x.toBaseIO : IO _) >>= f) s = match x s with
      | .ok a u => f (.ok a) u
      | .error e u => f (.error e) u := by
  cases hx : x s with
  | ok a u =>
    have hl := lift_toBaseIO x s
    rw [hx] at hl
    exact EIO.bind_of_ok f hl
  | error e u =>
    have hl := lift_toBaseIO x s
    rw [hx] at hl
    exact EIO.bind_of_ok f hl

/-- A refusal leaves only the route read at the server IO boundaries.
Every substitution of the command handler yields the identical refusal. -/
public def Declined (guard : Guard) (pinned : Option String) (allowed : String → Bool)
    (route : Option RouteAuthority) (q : Request) (scope : String)
    (body : ByteArray) (status : Status) (s t : Token) : Prop :=
  ∃ observed retained, body = ByteArray.empty ∧ Read pinned route s t observed retained ∧
      guard.declined (Agent.ReservationScope.permitsWorker pinned observed retained
        (route.elim 0 (·.claimant)) q.handle.dispatch.claimant scope)
        (allowed q.handle.dispatch.descriptor) ∧
      ∀ other, serve pinned allowed route other (encodeRequest q scope) s = .ok (body, status) t

/-- Neither a failed route read nor an executed command can return
one of the two pre-execution codes from this registration. -/
public theorem served {body : ByteArray} {status : Status}
    (codec : RoundTrip q scope)
    (run : serve pinned allowed route handle (encodeRequest q scope) s = .ok (body, status) t)
    (code : status.code = guard.code) :
    Declined guard pinned allowed route q scope body status s t := by
  unfold Declined
  unfold RoundTrip at codec
  simp only [serve, Agent.Grpc.registerControl, Agent.Grpc.registerScopedControl,
    serve_register, codec] at run ⊢
  cases route
  case' none =>
    simp only [pure_step] at run ⊢
    refine ⟨pinned, none, ?_⟩
  case' some a =>
    cases read : a.read s
    case error e u =>
      simp only [caught_bind, read] at run
      obtain ⟨heq, _⟩ := eio_pure_ok run
      cases heq
      cases guard <;> cases code
    case' ok pair u =>
      obtain ⟨id, active⟩ := pair
      simp only [caught_bind, read, pure_step] at run ⊢
      refine ⟨some id, active, ?_⟩
  all_goals
    split at run
    · next permitted =>
      split at run
      · simp only [caught_bind] at run
        split at run
        · rename_i reply _ _
          cases encoded : checkedReply q reply scope <;> rw [encoded] at run
          · obtain ⟨heq, _⟩ := eio_pure_ok run
            cases heq
            cases guard <;> cases code
          · obtain ⟨heq, _⟩ := eio_pure_ok run
            cases heq
            cases guard <;> cases code
        · obtain ⟨heq, _⟩ := eio_pure_ok run
          cases heq
          cases guard <;> cases code
      · next denied =>
        obtain ⟨heq, rfl⟩ := eio_pure_ok run
        cases heq
        cases guard <;> cases code
        refine ⟨rfl, ?_, ⟨permitted, Bool.eq_false_iff.mpr denied⟩, ?_⟩
        · first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨_, rfl, read⟩
        · intro other; rw [ite_eq_left permitted, ite_eq_right denied]; exact eio_pure _ _
    · next denied =>
      obtain ⟨heq, rfl⟩ := eio_pure_ok run
      cases heq
      cases guard <;> cases code
      refine ⟨rfl, ?_, Bool.eq_false_iff.mpr denied, ?_⟩
      · first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨_, rfl, read⟩
      · intro other; rw [ite_eq_right denied]; exact eio_pure _ _

private theorem classified {err : Agent.Grpc.Error}
    (eq : Hydra.Controller.WorkerDispatch.failure err = guard.refusal) :
    ∃ status : Status, err = .status status ∧ status.code = guard.code := by
  cases err with
  | status status =>
    refine ⟨_, rfl, ?_⟩
    simp only [Hydra.Controller.WorkerDispatch.failure] at eq
    cases guard <;> cases h : status.code <;> rw [h] at eq <;> first | rfl | cases eq
  | _ => cases guard <;> cases eq

private theorem base_bind {α β : Type} (act : IO α) (f : Except IO.Error α → BaseIO β) :
    (act.toBaseIO >>= f) s = match act s with
      | .ok a u => f (.ok a) u
      | .error e u => f (.error e) u := by
  cases hx : act s with
  | ok a u =>
    cases hres : f (.ok a) u with
    | mk b v =>
      apply Triple.BaseIO_of
      refine Triple.bind act.toBaseIO f (fun r w => r = .ok a ∧ w = u) ?_ ?_
      · refine Triple.intro fun w hw => ?_
        rw [hw]
        exact (Spec.toBaseIO_EIO act (fun r w => r = .ok a ∧ w = u) estack⟨⟩).le_wp s
          (by rw [EIO.wp_apply_eq, hx]; exact ⟨rfl, rfl⟩)
      · intro r
        refine Triple.intro fun w ⟨hr, hw⟩ => ?_
        subst hr hw
        rw [BaseIO.wp_apply_eq, hres]
        exact ⟨rfl, rfl⟩
  | error e u =>
    cases hres : f (.error e) u with
    | mk b v =>
      apply Triple.BaseIO_of
      refine Triple.bind act.toBaseIO f (fun r w => r = .error e ∧ w = u) ?_ ?_
      · refine Triple.intro fun w hw => ?_
        rw [hw]
        exact (Spec.toBaseIO_EIO act (fun r w => r = .error e ∧ w = u) estack⟨⟩).le_wp s
          (by rw [EIO.wp_apply_eq, hx]; exact ⟨rfl, rfl⟩)
      · intro r
        refine Triple.intro fun w ⟨hr, hw⟩ => ?_
        subst hr hw
        rw [BaseIO.wp_apply_eq, hres]
        exact ⟨rfl, rfl⟩

variable {call : Call}

/-- A refusal fixes the status returned by the callback on the exact encoded
command. The status itself carries no dispatch or scope. -/
public theorem refused
    (run : (viaGrpc call scope).send q.handle q.command s = ⟨.error guard.refusal, t⟩) :
    RoundTrip q scope ∧
    ∃ result, call serviceName methodName (encodeRequest q scope) s = .ok result t ∧
      result.status.code = guard.code := by
  simp only [viaGrpc, base_bind] at run
  cases h : Agent.Grpc.callVia call q scope s with
  | error e u =>
    rw [h] at run
    obtain ⟨heq, _⟩ := baseio_pure_ok run
    cases guard <;> cases heq
  | ok reply u =>
    rw [h] at run
    cases reply with
    | ok => cases (baseio_pure_ok run).1
    | error err =>
      obtain ⟨eq, state⟩ := baseio_pure_ok run
      injection eq with refusal
      obtain ⟨status, rfl, code⟩ := classified refusal
      subst u
      simp only [Agent.Grpc.callVia] at h
      cases valid : decodeRequest (encodeRequest q scope) <;> rw [valid] at h <;>
        [cases (eio_pure_ok h).1; skip]
      simp only at h
      split at h <;> [skip; cases (eio_pure_ok h).1]
      refine ⟨?_, ?_⟩
      · unfold RoundTrip; rw [valid]; congr 1
      simp only [caught_bind] at h
      split at h
      · next result _ called =>
        split at h
        · split at h
          · cases decoded : decodeReply q result.message scope <;> rw [decoded] at h <;>
              cases (eio_pure_ok h).1
          · obtain ⟨heq, rfl⟩ := eio_pure_ok h
            cases heq
        · obtain ⟨heq, rfl⟩ := eio_pure_ok h
          cases heq
          exact ⟨_, called, code⟩
      · obtain ⟨heq, _⟩ := eio_pure_ok h
        cases heq

/-- A designated server invocation, with IO states independent of the
client. The listener must select this worker and its Control registration. -/
public structure Invocation where
  pinned : Option String
  allowed : String → Bool
  route : Option RouteAuthority
  handle : Handler
  initial : Token
  final : Token

/-- Assume delivery of this exact command as a singleton to the designated
invocation and attribution of its returned status code to this callback.
The bare code cannot identify the worker or distinguish a retry. -/
public def Paired (i : Invocation) (call : Call) (q : Request) (scope : String) (s t : Token) : Prop :=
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
  obtain ⟨body, status, ran, same⟩ := paired result called
  exact ⟨result, body, status, called, code, same.trans code,
    served codec ran (same.trans code)⟩

end Hydra.Controller.WorkerDispatch.Client.Refusal
