module

public import HydraWorkerRpc.Grpc.Footprint
public import HydraWorkerRpc.Grpc.Joint
public import HydraWorkerRpc.Grpc.RouteCheck
public import HydraWorkerRpc.Grpc.Activities
public import HydraWorkerRpc.Grpc.Footprint.Group
public import HydraWorkerServer.Grpc
public import HydraWorkerServerLaws.Grpc
public import HydraWorkerSession.Protocol.WorkerControl.Joint
public import HydraNixExecution.ActivityCache
public import HydraSessions.AuthorityCall.Projection
public import HydraSessions.JointObservation
public import HydraTransport.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
public import Grpc.Health
public import HydraFoundationProof.WP
import all HydraNixExecution.ActivityCache
import all HydraWorker.ReservationScope.Core
import all HydraWorkerRpc.Grpc
import all HydraWorkerRpc.Grpc.Footprint
import all HydraWorkerRpc.Grpc.Footprint.Generated
import all HydraWorkerRpc.Grpc.Footprint.Group
import all HydraWorkerRpc.Grpc.Joint
import all HydraWorkerRpc.Grpc.RouteCheck
import all HydraWorkerRpc.Grpc.Activities
import all HydraWorkerRpc.Grpc.Activities.Generated
import all HydraWorkerRpc.Grpc.Wire
import all HydraWorkerRpc.NamedAuthority.Generated
import all HydraWorkerServer.Grpc
import all HydraWorkerServerLaws.Grpc
import all Grpc.Health
import all Grpc.Server
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Routes

/-! Worker listener registration, route check laws, footprint/joint/activity
exchange laws, and evidenced Revoke projection. -/

private theorem toBaseIO_ok {α : Type} {act : IO α} {a : α} {s t : Hydra.WP.World}
    (h1 : (EIO.toBaseIO act s).1 = .ok a) (h2 : (EIO.toBaseIO act s).2 = t) : act s = .ok a t :=
  Hydra.WP.EIO.toBaseIO_eq_ok.mp (by cases heq : EIO.toBaseIO act s; simp_all)

namespace Hydra.Agent.Grpc.Footprint

/-- Acceptance fixes the canonical number and digest of the submitted request.
Digest collision resistance, trusted delivery and freshness remain assumptions. -/
public theorem decodeReply_exact {request bytes : ByteArray} {missing : Nat}
    (accepted : decodeReply request bytes = some missing) :
    bytes = encodeReply request missing := by
  unfold decodeReply at accepted; repeat' (split at accepted <;> try contradiction)
  cases accepted; assumption

end Hydra.Agent.Grpc.Footprint

namespace Hydra.Agent.Grpc.Joint

open Hydra.Protocol.WorkerControl.Joint (accepts)

/-- A checked answer carries the requested grant and command, including any
expected terminal reference. Unknown fields and duplicate echoes fail. -/
public theorem check_exact {policy q sent bytes reply} (ok : check policy q sent bytes = some reply) :
    bytes = answer sent reply ∧ decode sent = some q ∧
      accepts (fun req r => fits r && policy.valid req r) policy.retained q reply = true := by
  unfold check at ok; repeat' (split at ok <;> try contradiction)
  cases ok; assumption

end Hydra.Agent.Grpc.Joint

namespace Hydra.Agent.Grpc

open Hydra.Completion
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Agent.Control (DispatchHandle Reply)
open Hydra.WP Std.WP

/-- Project one evidenced Revoke to this exact worker invocation, even if
the server's reply never arrives. Delivery and scope checks are separate. -/
public theorem InterpretedCommand.revoke
    {worker : Worker UInt64 UInt64 String Store.Realization.Bundle (Evidenced.Decision ByteArray)}
    {read : Key → IO (Evidenced.Observation ByteArray)} {nix : System.FilePath}
    {handle : DispatchHandle} {s t : World} {result}
    (call : InterpretedCommand worker read nix handle .revoke (.phase result) s t) :
    worker.revoke handle s = .ok result t := by
  unfold InterpretedCommand at call; apply Triple.of_ok call; unfold interpret
  set_option experimental.vcgen true in (vcgen; simp_all)

end Hydra.Agent.Grpc

namespace Hydra.Agent.Grpc.RouteCheck

open Hydra.Protocol
open AuthorityCall (Projected Value)
open hydra_authority_v1 (AuthorityRequest)
open Hydra.WP Std.WP

public theorem matchesRoute_iff {route pinned allowed seen} :
    matchesRoute route pinned allowed seen = true ↔
      pinned = some route.history ∧ allowed = route.claimant ∧ seen = (route.history, some route.scope) := by
  simp [matchesRoute, and_assoc]

public theorem instanceCheck_bound {actor request plain}
    (ok : instanceCheck actor request = some plain) :
    ∃ wire, AuthorityRequest.decode request = .ok wire ∧ wire.instance = actor.text ∧
      AuthorityRequest.encode wire = request ∧
      plain = AuthorityRequest.encode {wire with «instance» := ""} ∧ validCheck plain = true := by
  unfold instanceCheck at ok
  cases h : AuthorityRequest.decode request <;>
    simp [h, Except.toOption, Bind.bind, Option.bind_eq_some_iff, guard] at ok
  rcases ok with ⟨_, ⟨hinst, henc⟩, hcheck, rfl⟩; exact ⟨_, rfl, hinst, henc, rfl, hcheck⟩

variable {q other bytes : ByteArray} {route : NamedAuthority.Route}
  {pinned : Option String} {authority : RouteAuthority} {s t : World}

/-- Even on the same route, a different encoded attempt cannot reuse the receipt. -/
public theorem accepted_unique (first : accepts q bytes) (second : accepts other bytes) : q = other := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at first second
  exact Option.some.inj (first.1.1.2.symm.trans second.1.1.2)

/-- The successful service actions of the registered handler. -/
public def Answers (pinned : Option String) (authority : RouteAuthority) (s t : World)
    (request reply : ByteArray) : Prop :=
  ∃ status, handle pinned authority request s = .ok (reply, status) t ∧ status.code = .ok

section
set_option experimental.vcgen true

private theorem handleAuthorized_ok {pinned authority route q body} {s t : World}
    (h : (handleAuthorized pinned authority route q).run s = .ok (some body) t) :
    pinned = some route.history ∧ authority.claimant = route.claimant ∧
    authority.read s = .ok (route.history, some route.scope) t ∧ body = receipt q := by
  change id _; apply Triple.of_OptionT_some h; unfold handleAuthorized; vcgen
  all_goals try (exfalso; exact OptionT.fail_EIO_some_absurd ‹_›)
  repeat cases ‹Unit›
  simp only [OptionT.guard_some_iff, OptionT.lift_some_iff, EIO.lift_BaseIO_eq, EST.Out.ok.injEq] at *
  subst_vars; rename_i hmatch hpin hread; rw [← hpin.2] at hread
  obtain ⟨pin, claimant, hpair⟩ := matchesRoute_iff.mp hmatch.1; cases hpair
  exact ⟨pin, claimant, toBaseIO_ok hread.1 (hread.2.trans hmatch.2), rfl⟩

private theorem observed (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
    (answer : Answers pinned authority s t q bytes) :
    q.size ≤ 256 ∧ pinned = some route.history ∧ authority.claimant = route.claimant ∧
    authority.read s = .ok (route.history, some route.scope) t ∧ bytes = receipt q := by
  obtain ⟨_, handled, ok⟩ := answer; unfold handle at handled; split at handled
  case isFalse => cases (EIO.pure_ok handled).1; cases ok
  rw [decoded] at handled; obtain ⟨_ | _, _, hAuth, rest⟩ := EIO.bind_ok handled
  · cases (EIO.pure_ok rest).1; cases ok
  obtain ⟨heq, rfl⟩ := EIO.pure_ok rest; cases heq; exact ⟨by assumption, handleAuthorized_ok hAuth⟩

end

variable {old : Value ByteArray ByteArray}
  {events : List (RequestReply.Event ByteArray ByteArray)}

/-- The caller's receipt check and the handler projection concern the same
events. A matching echo alone supplies no evidence of a worker read. -/
public theorem projected_read (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
    (caller : (RequestReply.caller q (fun request reply => accepts request reply = true)).MTr
      .ready events (.accepted bytes))
    (service : Projected (Answers pinned authority s t) q old events) :
    events = [.request q, .response bytes] ∧ accepts q bytes = true ∧
    pinned = some route.history ∧ authority.claimant = route.claimant ∧
    authority.read s = .ok (route.history, some route.scope) t ∧ bytes = receipt q := by
  obtain ⟨rfl, accepted⟩ := RequestReply.accepted_trace caller
  obtain ⟨_, trace⟩ := AuthorityCall.projected_iff.mp service
  obtain ⟨eq, answer⟩ := RequestReply.accepted_trace trace; cases eq
  exact ⟨rfl, accepted, (observed decoded answer).2⟩

/-- A still valid echo can be replayed locally after the worker loses
contact with its authority, or after the read switches to another history.
Keep the original cache pin and claimant in both cases. -/
public theorem stale_echo (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
    (accepted : accepts q bytes) {history : String} (different : history ≠ route.history)
    (failure : IO.Error) (old : Value ByteArray ByteArray) :
    let trace := [RequestReply.Event.request q, .response bytes]
    let paired := fun read => Projected (Answers (some route.history) ⟨read, route.claimant⟩ s t) q old trace
    (RequestReply.caller q (fun request reply => accepts request reply = true)).MTr .ready trace (.accepted bytes) ∧
    ¬ paired (pure (history, some route.scope)) ∧ ¬ paired (throw failure) := by
  have caller := RequestReply.response_trace (accepts := fun r b => accepts r b = true) accepted
  refine ⟨caller, fun service => ?_, fun service => EIO.throw_ok_absurd (projected_read decoded caller service).2.2.2.2.1⟩
  obtain ⟨heq, _⟩ := EIO.pure_ok (projected_read decoded caller service).2.2.2.2.1; cases heq; exact different rfl

/-- A matching read can realize the accepted trace from any service cell. -/
public theorem matching_read (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
    (small : q.size ≤ 256) (accepted : accepts q bytes) (claimant : authority.claimant = route.claimant)
    (read : authority.read s = .ok (route.history, some route.scope) t) (old : Value ByteArray ByteArray) :
    Projected (Answers (some route.history) authority s t) q old [.request q, .response bytes] := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at accepted; obtain rfl := accepted.1.2
  refine AuthorityCall.projected_iff.mpr ⟨_, RequestReply.response_trace ⟨.ok, ?_, rfl⟩⟩
  unfold handle; rw [ite_eq_left (by exact small), decoded]; dsimp only
  rw [EIO.bind_of_ok _ (a := some (receipt q)) ?_]; · exact EIO.pure_eq _ t
  exact OptionT.bind_some_iff.mpr ⟨(), s, OptionT.guard_some_iff.mpr ⟨by simp [claimant], rfl⟩,
    OptionT.bind_some_iff.mpr ⟨.ok (route.history, some route.scope), t,
      OptionT.lift_some_iff.mpr (by rw [EIO.lift_BaseIO_eq, EIO.toBaseIO_eq_ok.mpr read]),
      OptionT.bind_some_iff.mpr ⟨(), t, OptionT.guard_some_iff.mpr ⟨matchesRoute_iff.mpr ⟨rfl, claimant, rfl⟩, rfl⟩,
        OptionT.pure_some_iff.mpr ⟨rfl, rfl⟩⟩⟩⟩

private theorem runBoolCheck_ok {action : OptionT IO Unit} (ok : runBoolCheck action s = .ok true t) :
    action.run s = .ok (some ()) t := by
  unfold runBoolCheck at ok
  have hwp := (Spec.tryCatch_MonadExcept_EIO (action.run >>= fun r => pure r.isSome) (fun _ => pure false)
    (fun r v => r = true → v = t → action.run s = .ok (some ()) t) (fun _ _ => True)).le_wp s (by
      rw [EIO.wp_apply_eq]; cases ha : action.run s with
      | error => rw [EIO.bind_of_error _ ha]; simp [EIO.wp_apply_eq, EIO.pure_eq]
      | ok res => cases res <;> simp [EIO.bind_of_ok _ ha, EIO.pure_eq])
  rw [EIO.wp_apply_eq, ok] at hwp; exact hwp rfl rfl

section
set_option experimental.vcgen true

private theorem checkChallenge_ok {endpoint : Transport.Grpc.Endpoint} {deadline : Nat}
    {route : NamedAuthority.Route} {label : String} {limit : Nat}
    {plain request : ByteArray} {accept : ByteArray → Bool} {v t : World}
    (run : (checkChallenge endpoint deadline route label limit plain request accept).run v = .ok (some ()) t) :
    ∃ bytes w now, NamedAuthority.Grpc.decodeRequest plain = .ok (route, .verify) ∧
      (endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some 32768)
        fun connection => do
          let response ← Transport.Grpc.boundedUnaryResponse connection 32768 service method endpoint.authority request
          Transport.Grpc.unaryBody label limit response) v = .ok bytes w ∧
      accept bytes = true ∧ (liftM IO.monoMsNow : IO Nat) w = .ok now t ∧ now < deadline := by
  change id _; apply Triple.of_OptionT_some run; unfold checkChallenge callUnary
  rw [Transport.Grpc.UnaryEndpoint.callBodyBefore_eq]
  cases hdec : NamedAuthority.Grpc.decodeRequest plain with
  | error => dsimp only; vcgen; simp_all [OptionT.run_failure, EIO.pure_ok_iff]
  | ok pair =>
    obtain ⟨decoded, cmd⟩ := pair; cases cmd <;> dsimp only
    · vcgen; repeat cases ‹Unit›
      simp only [OptionT.guard_some_iff, OptionT.lift_some_iff] at *; subst_vars
      obtain ⟨rfl, rfl⟩ := ‹decoded = route ∧ _›; obtain ⟨hacc, rfl⟩ := ‹accept _ = true ∧ _›
      obtain ⟨htim, rfl⟩ := ‹_ < deadline ∧ _›; exact ⟨_, _, _, rfl, ‹_›, hacc, ‹_›, htim⟩
    all_goals vcgen; exact (OptionT.fail_EIO_some_absurd ‹_›).elim

/-- A positive check retained this challenge throughout the call and
accepted its exact response before the deadline. The draw need not be
unique, and the caller alone cannot establish who answered. -/
public theorem client_trace {endpoint : Transport.Grpc.Endpoint} (ok : client endpoint route s = .ok true t) :
    ∃ deadline u nonce v bytes w now,
      let request := NamedAuthority.Grpc.encodeRequest nonce route .verify
      (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧ IO.getRandomBytes 32 u = .ok nonce v ∧
      NamedAuthority.Grpc.decodeRequest request = .ok (route, .verify) ∧
      (endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some 32768)
        fun connection => do
          let response ← Transport.Grpc.boundedUnaryResponse connection 32768 service method endpoint.authority request
          Transport.Grpc.unaryBody "worker route" 256 response) v = .ok bytes w ∧
      (liftM IO.monoMsNow : IO Nat) w = .ok now t ∧ now < deadline ∧
      (RequestReply.caller request (fun q b => accepts q b = true)).MTr .ready [.request request, .response bytes] (.accepted bytes) := by
  apply Triple.of_OptionT_some (runBoolCheck_ok ok); vcgen; repeat cases ‹Unit›
  simp only [OptionT.lift_some_iff] at *; subst_vars
  obtain ⟨bytes, w, now, checked, sent, accepted, clock, timely⟩ := checkChallenge_ok ‹_›
  exact ⟨_, _, _, _, _, _, _, ‹_›, ‹_›, checked, sent, clock, timely, RequestReply.response_trace accepted⟩

end

/-- Given the caller's trace, the precise additional conditions for a
synchronous explanation by this worker. The read concerns the worker's
own IO tokens, independently of the client's clock. -/
public theorem paired_iff (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
    (caller : (RequestReply.caller q (fun request reply => accepts request reply = true)).MTr .ready events (.accepted bytes)) :
    Projected (Answers pinned authority s t) q old events ↔
      q.size ≤ 256 ∧ pinned = some route.history ∧ authority.claimant = route.claimant ∧
        authority.read s = .ok (route.history, some route.scope) t := by
  constructor
  · intro service; obtain ⟨_, trace⟩ := AuthorityCall.projected_iff.mp service
    obtain ⟨small, pin, claimant, read, _⟩ := observed decoded (RequestReply.accepted_trace trace).2
    exact ⟨small, pin, claimant, read⟩
  · rintro ⟨small, rfl, claimant, read⟩; obtain ⟨rfl, accepted⟩ := RequestReply.accepted_trace caller
    exact matching_read decoded small accepted claimant read old

/-- A receipt accepted in one trace cannot close a retry with a
different encoded challenge, even if the route is unchanged. -/
public theorem changed_challenge (different : other ≠ q)
    (caller : (RequestReply.caller q (fun request reply => accepts request reply = true)).MTr .ready events (.accepted bytes)) :
    ¬ (RequestReply.caller other (fun request reply => accepts request reply = true)).MTr
      .ready [.request other, .response bytes] (.accepted bytes) := fun retry =>
  different (accepted_unique (RequestReply.accepted_trace retry).2 (RequestReply.accepted_trace caller).2)

/-- The registered instance-aware service, including the original route-only requests. -/
public def InstanceAnswers (pinned : Option String) (authority : RouteAuthority)
    (actor : WorkerInstance) (s t : World) (request reply : ByteArray) : Prop :=
  ∃ status, handleInstance pinned authority actor request s = .ok (reply, status) t ∧ status.code = .ok

section
set_option experimental.vcgen true

/-- Only the paired worker projection identifies the actor on an extended check. -/
public theorem instance_observed {expected actor : WorkerInstance} {plain : ByteArray}
    (extended : validCheck q = false) (sent : instanceCheck expected q = some plain)
    (decoded : NamedAuthority.Grpc.decodeRequest plain = .ok (route, .verify))
    (service : Projected (InstanceAnswers pinned authority actor s t) q old events) :
    expected = actor ∧ pinned = some route.history ∧ authority.claimant = route.claimant ∧
      authority.read s = .ok (route.history, some route.scope) t := by
  obtain ⟨_, trace⟩ := AuthorityCall.projected_iff.mp service
  obtain ⟨status, handled, ok⟩ := (RequestReply.accepted_trace trace).2
  unfold handleInstance at handled; simp only [extended, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at handled
  cases got : instanceCheck actor q <;> rw [got] at handled
  · cases (EIO.pure_ok handled).1; cases ok
  obtain ⟨_, hw, want, _⟩ := instanceCheck_bound sent; obtain ⟨_, ha, actual, _⟩ := instanceCheck_bound got
  cases hw.symm.trans ha
  have eq : expected = actor := by have := want.symm.trans actual; cases expected; cases actor; congr
  subst actor; rw [sent] at got; cases got; change id _; apply Triple.of_ok handled; vcgen
  simp only [Prod.mk.injEq] at *; subst_vars; rename_i _ _ _ hres
  obtain ⟨_, pin, claimant, read, _⟩ := observed decoded ⟨_, ‹_›, hres.2 ▸ ok⟩; exact ⟨pin, claimant, read⟩

/-- The positive caller projection supplies the exact extended request
checked by the paired service law. -/
public theorem instance_trace {endpoint : Transport.Grpc.Endpoint} {expected : WorkerInstance}
    (ok : clientInstance endpoint route expected s = .ok true t) :
    ∃ deadline u nonce v bytes w now,
      let request := instanceRequest nonce route expected
      let plain := NamedAuthority.Grpc.encodeRequest nonce route .verify
      (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧ IO.getRandomBytes 32 u = .ok nonce v ∧
      validCheck request = false ∧ instanceCheck expected request = some plain ∧
      NamedAuthority.Grpc.decodeRequest plain = .ok (route, .verify) ∧
      (endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some 32768)
        fun connection => do
          let response ← Transport.Grpc.boundedUnaryResponse connection 32768 service method endpoint.authority request
          Transport.Grpc.unaryBody "worker instance" 400 response) v = .ok bytes w ∧
      (liftM IO.monoMsNow : IO Nat) w = .ok now t ∧ now < deadline ∧
      (RequestReply.caller request (fun q b => b = receipt q)).MTr .ready [.request request, .response bytes] (.accepted bytes) := by
  apply Triple.of_OptionT_some (runBoolCheck_ok ok); vcgen; repeat cases ‹Unit›
  simp only [OptionT.guard_some_iff, OptionT.lift_some_iff] at *; subst_vars
  obtain ⟨bytes, w, now, checkedPlain, sent, echo, clock, timely⟩ := checkChallenge_ok ‹_›
  obtain ⟨⟨hvalid, hinst⟩, rfl⟩ := ‹(validCheck _ = false ∧ _) ∧ _›
  exact ⟨_, _, _, _, _, _, _, ‹_›, ‹_›, hvalid, hinst, checkedPlain, sent, clock, timely, RequestReply.response_trace (eq_of_beq echo)⟩

end

end Hydra.Agent.Grpc.RouteCheck

namespace Hydra.Agent.Grpc.Routes

open _root_.Grpc (Server)
open Hydra.Transport.Grpc.Routes
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Completion (Key)

/-- The two possible initial tables in the worker executable. -/
public def base (enabled : Bool) (claimant : UInt64) (scope : String)
    (scalar : String → IO (Option Nat)) (batch : Array String → IO (Option Nat)) : Server :=
  let health := _root_.Grpc.Health.register _root_.Grpc.Server.empty
  if enabled then
    Footprint.Group.register (Footprint.register health claimant scope scalar) claimant scope batch
  else health

variable (enabled : Bool) (claimant : UInt64) (scope : String)
  (scalar : String → IO (Option Nat)) (batch : Array String → IO (Option Nat))

/-- Lookup at each enabled probe returns its own guarded callback. -/
public def Probes (server : Server) : Prop :=
  lookup server "/hydra.footprint.v1.WorkerFootprint/Observe" =
    some (.clientStream (Transport.Grpc.oneRequest (Footprint.handle claimant scope scalar))) ∧
  lookup server "/hydra.footprint.v1.WorkerFootprint/ObserveGroup" =
    some (.clientStream (Transport.Grpc.oneRequest (Footprint.Group.handle claimant scope batch)))

local macro "unique_routes" : tactic =>
  `(tactic| (
    simp only [Hydra.Transport.Grpc.Routes.Unique, path, register, registerEvidenced,
      registerControl, registerScopedControl, Activities.register, RouteCheck.register,
      Footprint.register, Footprint.Group.register, base, _root_.Grpc.Health.register,
      Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream,
      _root_.Grpc.Server.register, _root_.Grpc.Server.registerWithContext,
      _root_.Grpc.Server.empty, Array.toList_push, Array.toList_empty, List.map_append,
      List.map_cons, List.map_nil, List.nil_append, List.cons_append, Bool.false_eq_true,
      ↓reduceIte, Footprint.service, Footprint.method, Footprint.Group.method, serviceName,
      methodName, RouteCheck.service, RouteCheck.method, Activities.service, Activities.method]
    decide))

private theorem control_routes (pinned : Option String) (handle : Request → IO Reply)
    (allowed : String → Bool) (authority : Option RouteAuthority) :
    let server := registerControl (base enabled claimant scope scalar batch) pinned handle allowed authority
    Unique server ∧ (enabled → Probes claimant scope scalar batch server) := by
  cases enabled <;> refine ⟨by unique_routes, ?_⟩ <;> first | exact fun _ => ⟨rfl, rfl⟩ | (intro h; cases h)

/-- Ordinary control cannot shadow health or either optional probe. -/
public theorem ordinary (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (allowed : String → Bool) (authority : Option RouteAuthority) :
    let server := register (base enabled claimant scope scalar batch) worker allowed authority
    Unique server ∧ (enabled → Probes claimant scope scalar batch server) :=
  control_routes enabled claimant scope scalar batch worker.ledgerIdentity _ allowed authority

/-- The direct named worker can install one optional activity reader
after Control. The extra method leaves each configured footprint probe
in place and resolves to the scoped lookup. -/
public theorem activities (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (allowed : String → Bool) (authority : RouteAuthority) (read : Activities.Lookup) :
    let control := register (base enabled claimant scope scalar batch) worker allowed (some authority)
    let server := Activities.register control worker.ledgerIdentity authority allowed read
    Unique server ∧ (enabled → Probes claimant scope scalar batch server) ∧
      lookup server "/hydra.worker.v1.RealizationWorker/Control" = lookup control "/hydra.worker.v1.RealizationWorker/Control" ∧
      lookup server "/hydra.activities.v1.WorkerActivities/Read" =
        some (.clientStream (Transport.Grpc.oneRequest (Activities.handle worker.ledgerIdentity authority allowed read))) := by
  cases enabled <;> refine ⟨by unique_routes, ?_, rfl, rfl⟩ <;> first | exact fun _ => ⟨rfl, rfl⟩ | (intro h; cases h)

/-- Evidenced control installs the same paths but a different callback. -/
public theorem evidenced
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle (Completion.Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Evidenced.Observation ByteArray)) (nix : System.FilePath)
    (allowed : String → Bool) (authority : Option RouteAuthority) :
    let server := registerEvidenced (base enabled claimant scope scalar batch) worker read nix allowed authority
    Unique server ∧ (enabled → Probes claimant scope scalar batch server) :=
  control_routes enabled claimant scope scalar batch worker.ledgerIdentity _ allowed authority

/-- Check resolves to this authority and this worker's history pin. -/
public def Checks (server : Server) (pinned : Option String) (authority : RouteAuthority) : Prop :=
  lookup server "/hydra.authority.v1.WorkerRoute/Check" =
    some (.clientStream (Transport.Grpc.oneRequest (RouteCheck.handle pinned authority)))

set_option maxHeartbeats 400000 in
/-- Direct named workers install Control, then an enabled Check, then
the optional activity reader. The control callback and probes survive. -/
public theorem direct_checked (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (allowed : String → Bool) (authority : RouteAuthority) (read : Option Activities.Lookup) :
    let control := register (base enabled claimant scope scalar batch) worker allowed (some authority)
    let checked := RouteCheck.register control worker.ledgerIdentity authority
    let server := match read with
      | none => checked
      | some fetch => Activities.register checked worker.ledgerIdentity authority allowed fetch
    Unique server ∧ (enabled → Probes claimant scope scalar batch server) ∧
      lookup server "/hydra.worker.v1.RealizationWorker/Control" = lookup control "/hydra.worker.v1.RealizationWorker/Control" ∧
      Checks server worker.ledgerIdentity authority ∧
      lookup server "/hydra.activities.v1.WorkerActivities/Read" =
        read.map (fun fetch => .clientStream (Transport.Grpc.oneRequest (Activities.handle worker.ledgerIdentity authority allowed fetch))) := by
  cases enabled <;> cases read <;> refine ⟨by unique_routes, ?_, rfl, rfl, rfl⟩ <;>
    first | (dsimp only; exact fun _ => ⟨rfl, rfl⟩) | (intro h; cases h)

open Hydra.Protocol Hydra.WP

/-- An OK handler equation at the rendered worker route. Matching the first
message to the caller’s challenge is a separate premise. -/
public def CheckRan (server : Server) (messages : Array ByteArray) (reply : ByteArray) (a b : World) : Prop :=
  ∃ status : _root_.Grpc.Status, Ran server "/hydra.authority.v1.WorkerRoute/Check" messages reply status a b ∧ status.code = .ok

/-- A positive native call supplies a checked challenge and a local
trace. Pairing this call to the registered invocation additionally
projects a service trace and the worker's own read of that route. -/
public theorem checked_exchange {endpoint : Transport.Grpc.Endpoint} {route : NamedAuthority.Route}
    {s t : World} (ok : RouteCheck.client endpoint route s = .ok true t) :
    ∃ deadline u nonce v bytes w now,
      let request := NamedAuthority.Grpc.encodeRequest nonce route .verify
      let events := [RequestReply.Event.request request, .response bytes]
      (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧ IO.getRandomBytes 32 u = .ok nonce v ∧
      NamedAuthority.Grpc.decodeRequest request = .ok (route, .verify) ∧
      (endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some 32768)
        fun connection => do
          let response ← Transport.Grpc.boundedUnaryResponse connection 32768 RouteCheck.service RouteCheck.method endpoint.authority request
          Transport.Grpc.unaryBody "worker route" 256 response) v = .ok bytes w ∧
      (liftM IO.monoMsNow : IO Nat) w = .ok now t ∧ now < deadline ∧
      (RequestReply.caller request (fun q b => RouteCheck.accepts q b = true)).MTr .ready events (.accepted bytes) ∧
      ∀ {server pinned authority} {messages : Array ByteArray} {a b},
        Checks server pinned authority → messages[0]? = some request → CheckRan server messages bytes a b →
        messages = #[request] ∧ pinned = some route.history ∧ authority.claimant = route.claimant ∧
          authority.read a = .ok (route.history, some route.scope) b ∧ bytes = RouteCheck.receipt request ∧
          ∀ old, AuthorityCall.Projected (RouteCheck.Answers pinned authority a b) request old events := by
  obtain ⟨_, _, nonce, _, _, _, _, start, draw, decoded, sent, clock, timely, caller⟩ := RouteCheck.client_trace ok
  refine ⟨_, _, _, _, _, _, _, start, draw, decoded, sent, clock, timely, caller, ?_⟩
  intro server pinned authority messages a b installed first ran
  obtain ⟨status, ⟨_, found, invoked⟩, good⟩ := ran; unfold Checks at installed; cases installed.symm.trans found
  obtain ⟨input, rfl, handled⟩ := Transport.Grpc.oneRequest_ok invoked good
  cases Option.some.inj (show some input = _ from first)
  have answer : RouteCheck.Answers pinned authority a b _ _ := ⟨status, handled, good⟩
  have projected := fun old => (AuthorityCall.projected_iff (old := old)).mpr ⟨_, RequestReply.response_trace answer⟩
  obtain ⟨_, _, pin, claimant, read, receipt⟩ :=
    RouteCheck.projected_read decoded caller (projected (.request (NamedAuthority.Grpc.encodeRequest nonce route .verify)))
  exact ⟨rfl, pin, claimant, read, receipt, projected⟩

/-- The worker control decoder rejected this single message. -/
public def Malformed (bytes : ByteArray) : Prop := ∃ reason, decodeRequest bytes = .error reason

/-- At the resolved Control path the full action is a pure rejection,
before any route read or worker effect. -/
public def Rejects (server : Server) (bytes : ByteArray) : Prop :=
  ∃ handle, lookup server "/hydra.worker.v1.RealizationWorker/Control" = some (.clientStream (Transport.Grpc.oneRequest handle)) ∧
    Transport.Grpc.oneRequest handle #[bytes] = pure (ByteArray.empty, .invalidArgument "invalid worker control request")

public theorem rejects (pinned : Option String) (handle : Request → IO Reply)
    (allowed : String → Bool) (authority : Option RouteAuthority) {bytes : ByteArray} (bad : Malformed bytes) :
    Rejects (registerControl (base enabled claimant scope scalar batch) pinned handle allowed authority) bytes := by
  obtain ⟨_, failed⟩ := bad; cases enabled <;> refine ⟨_, rfl, ?_⟩ <;> simp only [Transport.Grpc.oneRequest_singleton, failed]

/-- An ordinary worker rejects malformed messages before commanding work. -/
public theorem ordinary_rejects (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (allowed : String → Bool) (authority : Option RouteAuthority) {bytes : ByteArray} (bad : Malformed bytes) :
    Rejects (register (base enabled claimant scope scalar batch) worker allowed authority) bytes :=
  rejects enabled claimant scope scalar batch worker.ledgerIdentity _ allowed authority bad

/-- An evidenced worker also rejects before reading completion history. -/
public theorem evidenced_rejects
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle (Completion.Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Evidenced.Observation ByteArray)) (nix : System.FilePath)
    (allowed : String → Bool) (authority : Option RouteAuthority) {bytes : ByteArray} (bad : Malformed bytes) :
    Rejects (registerEvidenced (base enabled claimant scope scalar batch) worker read nix allowed authority) bytes :=
  rejects enabled claimant scope scalar batch worker.ledgerIdentity _ allowed authority bad

end Hydra.Agent.Grpc.Routes

namespace Hydra.Agent.Grpc.Activities.Exchange
open Hydra.Agent.ActivityCache (Cache Entry)
open Hydra.Protocol
open AuthorityCall (Value serviceLts initial)
open Hydra.WP Std.WP
variable {s t : World} {cache : Cache}
section
set_option experimental.vcgen true
/-- A successful lookup returns the first exact dispatch and evidence
match. An earlier match shadows every later one, even an empty trace. -/
public theorem lookup_iff {h : DispatchHandle} {e : Evidence} {rows : Array Store.Realization.Activity} :
    cache.lookup h e s = .ok (some rows) t ↔
      ∃ before after, cache.snapshot s = .ok (before ++ ⟨h, e, rows⟩ :: after) t ∧
        ∀ a ∈ before, ¬ (a.handle = h ∧ a.evidence = e) := by
  unfold Cache.lookup; constructor
  · intro run; apply Triple.of_ok run; vcgen; subst_vars; unfold ActivityCache.find at *
    obtain ⟨⟨_, _, _⟩, first, heq⟩ := Option.map_eq_some_iff.mp (by assumption : Option.map _ _ = some rows)
    cases heq; obtain ⟨same, pre, post, rfl, earlier⟩ := List.find?_eq_some_iff_append.mp first
    obtain ⟨rfl, rfl⟩ := decide_eq_true_eq.mp same
    exact ⟨pre, post, ‹_›, by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using earlier⟩
  · rintro ⟨pre, post, snap, earlier⟩; apply Triple.ok_of
    have found : ActivityCache.find (pre ++ ⟨h, e, rows⟩ :: post) h e = some rows :=
      Option.map_eq_some_iff.mpr ⟨_, List.find?_eq_some_iff_append.mpr
        ⟨by simp, pre, post, rfl, by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using earlier⟩, rfl⟩
    vcgen <;> simp_all
end
variable {q : Query} {rows : Rows} {bytes : ByteArray}
/-- The caller accepts precisely the candidate for this entire request. -/
public theorem decode_iff : decodeReply q bytes = some rows ↔ candidate bytes = some (q, rows) := by
  unfold decodeReply; cases candidate bytes with
  | none => simp
  | some pair => obtain ⟨other, _⟩ := pair; by_cases eq : other = q <;> simp [eq]
private theorem nonempty_scope {request : ByteArray} (ok : decodeRequest request = some q) : q.scope ≠ "" := by
  unfold decodeRequest at ok; simp [Option.bind_eq_some_iff, Bind.bind, guard, pure] at ok
  obtain ⟨_, _, _, valid, _, _, _, _, _, rfl⟩ := ok
  exact fun h => by dsimp only at h; simp [ReservationScope.valid, h] at valid
section
set_option experimental.vcgen true
private theorem client_ok {endpoint : Transport.Grpc.Endpoint} {deadline : Nat}
    (ok : client endpoint deadline q s = .ok (some rows) t) :
    ∃ before u reply v after, (liftM IO.monoMsNow : IO Nat) s = .ok before u ∧ before < deadline ∧
      fetch endpoint deadline (encodeRequest q) u = .ok reply v ∧ candidate reply = some (q, rows) ∧
      (liftM IO.monoMsNow : IO Nat) v = .ok after t ∧ after < deadline := by
  unfold client read at ok; change id _; apply Triple.of_OptionT_some ok; vcgen; repeat cases ‹Unit›
  simp only [OptionT.guard_some_iff, OptionT.lift_some_iff] at *; subst_vars
  rename_i hread _ _ _ clk1 clk2 hlast hfirst
  cases hfirst.2; cases hlast.2; dsimp only [OptionT.mk, OptionT.run] at hread
  obtain ⟨_ | reply, _, hRaw, heard⟩ := OptionT.bind_some hread
  · cases (OptionT.pure_some heard).1
  obtain ⟨accepted, rfl⟩ := OptionT.pure_some heard
  exact ⟨_, _, reply, _, _, clk1, hfirst.1, EIO.toBaseIO_eq_ok.mp (EIO.lift_BaseIO_ok (OptionT.lift_some hRaw)),
    decode_iff.mp accepted, clk2, hlast.1⟩
end
variable {identity : Option String} {authority : RouteAuthority} {allowed : String → Bool}
/-- Positive authorization followed by this worker's actual cache read. -/
public def Answers (identity : Option String) (authority : RouteAuthority) (allowed : String → Bool)
    (cache : Cache) (s t : World) (q : Query) (rows : Rows) : Prop :=
  ∃ history u, identity = some history ∧ authority.read s = .ok (history, some q.scope) u ∧
    authority.claimant = q.handle.dispatch.claimant ∧ allowed q.handle.dispatch.descriptor = true ∧
    cache.lookup q.handle q.evidence u = .ok (some rows) t
section
set_option experimental.vcgen true
private theorem handleAuthorized_ok {identity authority allowed q body} (cache : Cache) {s t : World}
    (h : (handleAuthorized identity authority allowed cache.lookup q).run s = .ok (some body) t) :
    ∃ history activation u items,
      identity = some history ∧ authority.read s = .ok (history, activation) u ∧
      ReservationScope.permitsWorker identity (some history) activation authority.claimant q.handle.dispatch.claimant q.scope = true ∧
      allowed q.handle.dispatch.descriptor = true ∧ cache.lookup q.handle q.evidence u = .ok (some items) t ∧
      body = encodeReply q items ∧
      items.all (fun row => row.provider.isNone && row.status.isNone &&
        row.elapsedMs.isNone && row.observedElapsedMs.isNone && !row.subject.isEmpty) = true := by
  change id _; apply Triple.of_OptionT_some h; unfold handleAuthorized; vcgen
  all_goals try (exfalso; exact OptionT.fail_EIO_some_absurd ‹_›)
  repeat cases ‹Unit›
  simp only [OptionT.guard_some_iff, OptionT.lift_some_iff, EIO.lift_BaseIO_eq, EST.Out.ok.injEq] at *
  subst_vars; rename_i hlim henc hperm hraw hcall; rw [← hperm.2] at hcall
  have hval := Bool.and_eq_true_iff.mp hperm.1
  exact ⟨_, _, _, _, (ReservationScope.permitsWorker_iff.mp hval.1).1, toBaseIO_ok hraw.1 hraw.2, hval.1, hval.2,
    hlim.2 ▸ henc.2 ▸ toBaseIO_ok hcall.1 hcall.2, rfl, (Bool.and_eq_true_iff.mp henc.1).2⟩

private theorem handler_ok {request : ByteArray} {status : _root_.Grpc.Status}
    (handled : handle identity authority allowed cache.lookup request s = .ok (bytes, status) t)
    (ok : status.code = .ok) :
    ∃ q items, Answers identity authority allowed cache s t q items ∧ bytes = encodeReply q items ∧
      items.all (fun row => row.provider.isNone && row.status.isNone &&
        row.elapsedMs.isNone && row.observedElapsedMs.isNone && !row.subject.isEmpty) = true := by
  unfold handle at handled; cases decoded : decodeRequest request <;> rw [decoded] at handled
  case none => cases (EIO.pure_ok handled).1; cases ok
  rename_i q; obtain ⟨_ | body, _, hAuth, rest⟩ := EIO.bind_ok handled
  · cases (EIO.pure_ok rest).1; cases ok
  obtain ⟨heq, rfl⟩ := EIO.pure_ok rest; cases heq
  obtain ⟨_, activation, u, items, pin, hraw, permit, profile, hcall, rfl, valid⟩ := handleAuthorized_ok cache hAuth
  have access := (ReservationScope.permitsWorker_iff.mp permit).2
  cases activation with
  | none => exact absurd (by simpa [ReservationScope.permits] using access) (nonempty_scope decoded)
  | some _ => obtain ⟨rfl, claimant⟩ := ReservationScope.permits_scoped_iff.mp access; exact ⟨q, items, ⟨_, _, pin, hraw, claimant, profile, hcall⟩, rfl, valid⟩

end

/-- The reply codec preserves the fields carried by the protocol on a
successful decode. Unsupported metadata is excluded by the handler. -/
public def Faithful (heard : Query) (result : Rows) : Prop :=
  ∀ (sent : Query) (items : Rows),
    items.all (fun row => row.provider.isNone && row.status.isNone &&
      row.elapsedMs.isNone && row.observedElapsedMs.isNone && !row.subject.isEmpty) = true →
    candidate (encodeReply sent items) = some (heard, result) → sent = heard ∧ items = result

/-- Successful transport on this invocation is attributed to this worker
running the method on the same request and returning the same bytes. -/
public def Paired (endpoint : Transport.Grpc.Endpoint) (deadline : Nat) (query : Query)
    (identity : Option String) (authority : RouteAuthority) (allowed : String → Bool)
    (cache : Cache) (s t a b : World) : Prop :=
  ∀ u v before after reply,
    (liftM IO.monoMsNow : IO Nat) s = .ok before u → fetch endpoint deadline (encodeRequest query) u = .ok reply v →
    (liftM IO.monoMsNow : IO Nat) v = .ok after t →
    ∃ status, handle identity authority allowed cache.lookup (encodeRequest query) a = .ok (reply, status) b ∧ status.code = .ok

/-- Logical test for the caller's actual decoder. -/
public noncomputable def checks (reply : ByteArray) (query : Query) (result : Rows) : Bool := by
  classical exact decide (decodeReply query reply = some result)

/-- Both projected roles terminate on the same query as the accepting caller.
The service relation uses the observed worker calls rather than a reply script. -/
public def Delivered (identity : Option String) (authority : RouteAuthority) (allowed : String → Bool)
    (cache : Cache) (a b : World) (reply : ByteArray) (sent heard : Query) (result : Rows) : Prop :=
  ∀ old : Value Query Rows,
    (∃ final, (serviceLts (Request := Query) (Reply := Rows)).MTr
        (initial (Answers identity authority allowed cache a b) sent old)
        [.com .client .service (.request sent : Value Query Rows), .com .service .client (.response heard result : Value Query Rows)] final ∧
      (∀ role, final.net role = .nil) ∧ final.store .client () = .response heard result) ∧
    (RequestReply.caller sent (JointObservation.Accepts (checks reply))).MTr .ready [.request sent, .response (heard, result)] (.accepted (heard, result))

/-- An answer to a different dispatch, scope or output cannot complete this read.
Even a delivered empty list needs a positive lookup. -/
public theorem delivered_iff {heard : Query} :
    Delivered identity authority allowed cache s t bytes q heard rows ↔
      heard = q ∧ Answers identity authority allowed cache s t q rows ∧ candidate bytes = some (q, rows) := by
  classical
  constructor
  · intro ok; obtain ⟨_, _, same, answer, checked⟩ := JointObservation.exchange_iff.mp (ok (.request q))
    exact ⟨same, answer, decode_iff.mp (of_decide_eq_true checked)⟩
  · rintro ⟨rfl, answer, checked⟩ old
    exact JointObservation.exchange_iff.mpr ⟨rfl, rfl, rfl, answer, by unfold checks; exact decide_eq_true (decode_iff.mpr checked)⟩

/-- An optional list actually accepted within the deadline has a projected
exchange for that very list at the paired worker. -/
public theorem attributed {endpoint : Transport.Grpc.Endpoint} {deadline : Nat} {a b : World}
    (codec : Faithful q rows) (paired : Paired endpoint deadline q identity authority allowed cache s t a b)
    (ok : client endpoint deadline q s = .ok (some rows) t) :
    ∃ before u reply v after,
      (liftM IO.monoMsNow : IO Nat) s = .ok before u ∧ before < deadline ∧
      fetch endpoint deadline (encodeRequest q) u = .ok reply v ∧
      (liftM IO.monoMsNow : IO Nat) v = .ok after t ∧ after < deadline ∧
      Delivered identity authority allowed cache a b reply q q rows := by
  obtain ⟨_, _, reply, _, _, first, early, call, accepted, last, timely⟩ := client_ok ok
  obtain ⟨_, handled, status⟩ := paired _ _ _ _ reply first call last
  obtain ⟨sent, items, answer, rfl, valid⟩ := handler_ok handled status
  obtain ⟨rfl, rfl⟩ := codec sent items valid accepted
  exact ⟨_, _, _, _, _, first, early, call, last, timely, delivered_iff.mpr ⟨rfl, answer, accepted⟩⟩

end Hydra.Agent.Grpc.Activities.Exchange
