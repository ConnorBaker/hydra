module

public import HydraWorkerRpc.Grpc.Footprint
public import HydraWorkerRpc.Grpc.Joint
public import HydraWorkerRpc.Grpc.RouteCheck
public import HydraWorkerRpcLaws.NamedAuthority.Roundtrip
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
public import HydraTransportLaws.Grpc.TypedUnary
public import Grpc.Health
public import HydraFoundationProof.WP
import all HydraNixExecution.ActivityCache
import all HydraWorker.ReservationScope.Core
import all HydraWorkerRpc.Grpc
import all HydraWorkerRpc.Grpc.Footprint
import all HydraWorkerRpc.Grpc.Footprint.Generated
import all HydraWorkerRpc.Grpc.Footprint.Group
import all HydraWorkerRpc.Grpc.Joint
import all HydraWorkerRpc.NamedAuthority.Grpc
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

namespace Hydra.Agent.Grpc.RouteCheck

open Hydra.Protocol
open AuthorityCall (Projected Value)
open hydra_authority_v1 (AuthorityRequest)
open Hydra.WP Std.WP

public theorem matchesRoute_iff {route pinned allowed seen} :
    matchesRoute route pinned allowed seen = true ↔
      pinned = some route.history ∧ allowed = route.claimant ∧ seen = (route.history, some route.scope) := by
  simp [matchesRoute, and_assoc]

variable {q other bytes : ByteArray} {route : NamedAuthority.Route}
  {pinned : Option String} {authority : RouteAuthority} {s t : World}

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
  repeat cases ‹Unit›
  simp only [OptionT.guard_some_iff, OptionT.lift_some_iff, EIO.lift_BaseIO_eq, EST.Out.ok.injEq] at *
  subst_vars; rename_i hmatch hpin hread; rw [← hpin.2] at hread
  obtain ⟨pin, claimant, hpair⟩ := matchesRoute_iff.mp hmatch.1; cases hpair
  exact ⟨pin, claimant, Hydra.WP.EIO.toBaseIO_ok hread.1 (hread.2.trans hmatch.2), rfl⟩

private theorem observed (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
    (answer : Answers pinned authority s t q bytes) :
    q.size ≤ 256 ∧ pinned = some route.history ∧ authority.claimant = route.claimant ∧
    authority.read s = .ok (route.history, some route.scope) t ∧ bytes = receipt q := by
  obtain ⟨_, handled, ok⟩ := answer
  obtain ⟨_, ⟨req, r⟩, resp, hmsg, hdec, hact, hbytes, _⟩ :=
    Transport.Grpc.UnaryHandlerSpec.handler_ok (spec := handlerSpec pinned authority)
      (messages := #[q]) (by rw [Transport.Grpc.oneRequest_singleton]; exact handled) ok
  cases hmsg
  dsimp only [handlerSpec] at hdec hact hbytes
  by_cases hle : q.size ≤ maxMessage
  · simp only [hle, ↓reduceIte, decoded, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hdec
    obtain ⟨rfl, rfl⟩ := hdec
    obtain ⟨_ | body, _, hAuth, rest⟩ := EIO.bind_ok hact
    · cases (EIO.pure_ok rest).1
    obtain ⟨hresp, rfl⟩ := EIO.pure_ok rest; cases hresp
    subst hbytes
    exact ⟨hle, handleAuthorized_ok hAuth⟩
  · simp only [hle, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hdec
    cases hdec

end

variable {old : Value ByteArray (fun _ => ByteArray)}
  {events : List (RequestReply.Event ByteArray ByteArray)}

/-- The caller's receipt check and the handler projection concern the same
events. A matching echo alone supplies no evidence of a worker read. -/
private theorem projected_read (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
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

private theorem tryCall_ok {α : Type} (spec : Transport.Grpc.ChallengeEchoSpec α)
    {endpoint : Transport.Grpc.Endpoint} {deadline? : Option Nat}
    {answer : α} {s t : World}
    (ok : spec.tryCall endpoint deadline? Transport.Grpc.systemResolve s = .ok (some answer) t) :
    spec.call endpoint deadline? Transport.Grpc.systemResolve s = .ok answer t := by
  unfold Transport.Grpc.ChallengeEchoSpec.tryCall at ok
  apply Triple.of_ok ok
  set_option experimental.vcgen true in vcgen
  · rename_i hcall _ _ hth _ _ hrec heq ht
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok (show (pure (Except.error (some _)) : IO _) _ = .ok _ _ from hth)
    obtain ⟨h1, h2⟩ := EIO.pure_ok (show (pure (some _) : IO _) _ = .ok _ _ from hrec)
    rw [← Option.some.inj (h1.trans heq), ← h2.trans ht]; exact hcall
  · rename_i hth _ _ _ _ _ _ _ _
    change (pure (Except.error (some _)) : IO _) _ = EST.Out.error _ _ at hth
    rw [EIO.pure_eq] at hth; cases hth
  · rename_i _ _ _ hth _ _ hrec heq _
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok (show (pure (Except.error none) : IO _) _ = .ok _ _ from hth)
    exact absurd ((EIO.pure_ok (show (pure none : IO _) _ = .ok _ _ from hrec)).1.trans heq) (by simp)

section
set_option experimental.vcgen true

private theorem challengeCheck_ok {endpoint : Transport.Grpc.Endpoint} {route : NamedAuthority.Route}
    {label : String} {limit : Nat} {encode : ByteArray → ByteArray}
    {accept : ByteArray → ByteArray → Bool} {s t : World}
    (ok : challengeCheck endpoint route label limit encode accept s = .ok true t) :
    ∃ deadline u nonce v bytes w now,
      (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      IO.getRandomBytes 32 u = .ok nonce v ∧
      nonce.size = 32 ∧
      ReservationScope.valid route.history = true ∧
      ReservationScope.valid route.scope = true ∧
      (encode nonce).size ≤ limit ∧
      (endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some 32768)
        fun connection => do
          let response ← Transport.Grpc.boundedUnaryResponse connection 32768 service method endpoint.authority (encode nonce)
          Transport.Grpc.unaryBody label limit response) v = .ok bytes w ∧
      accept (encode nonce) bytes = true ∧
      (liftM IO.monoMsNow : IO Nat) w = .ok now t ∧ now < deadline := by
  unfold challengeCheck at ok
  obtain ⟨dl, u, hdl, rest⟩ := EIO.bind_ok ok
  obtain ⟨_ | ⟨⟩, w, htry, rest⟩ := EIO.bind_ok rest
  · cases (EIO.pure_ok rest).1
  have hcall := tryCall_ok _ htry
  obtain ⟨now, _, hclk, hret⟩ := EIO.bind_ok rest
  obtain ⟨hlt, hw⟩ := EIO.pure_ok hret
  subst hw
  have hlt' : now < dl := of_decide_eq_true hlt
  obtain ⟨nonce, d, bytes, v, v', w', hrand, htok, hsz, hval, ⟨rfl, rfl⟩, hbody, hdec, rfl⟩ :=
    Transport.Grpc.ChallengeEchoSpec.call_ok _ hcall
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  obtain ⟨⟨hhist, hscope⟩, _⟩ := hval
  have hacc : accept (encode nonce) bytes = true := by
    dsimp only at hdec; split at hdec <;> cases hdec; assumption
  rw [Transport.Grpc.UnaryEndpoint.callBodyBefore_eq] at hbody
  exact ⟨dl, u, nonce, v, bytes, w', now, hdl, hrand, htok, hhist, hscope, hsz, hbody, hacc, hclk, hlt'⟩

/-- A positive check retained this challenge throughout the call and
accepted its exact response before the deadline. The draw need not be
unique, and the caller alone cannot establish who answered. -/
private theorem client_trace {endpoint : Transport.Grpc.Endpoint} (ok : client endpoint route s = .ok true t) :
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
  obtain ⟨dl, u, nonce, v, bytes, w, now, hdl, hrand, htok, hhist, hscope, hsz, hbody, hacc, hclk, hlt⟩ :=
    challengeCheck_ok ok
  have hszMax : (NamedAuthority.Grpc.encodeRequest nonce route .verify).size ≤ 32768 := by
    unfold maxMessage at hsz; omega
  have checked := Hydra.WorkerRpcLaws.Roundtrip.namedAuthority_decodeRequest_encodeRequest htok
    (by simp [NamedAuthority.Grpc.validRequest, NamedAuthority.Grpc.validCommand, hhist, hscope]) hszMax
  have accepted : accepts (NamedAuthority.Grpc.encodeRequest nonce route .verify) bytes = true := by
    unfold accepts validCheck; rw [checked]; simpa using hacc
  exact ⟨dl, u, nonce, v, bytes, w, now, hdl, hrand, checked, hbody, hclk, hlt, RequestReply.response_trace accepted⟩

end

end Hydra.Agent.Grpc.RouteCheck

namespace Hydra.Agent.Grpc.Routes

open _root_.Grpc (Server)
open Hydra.Transport.Grpc.Routes
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Completion (Key)

/-- The two possible initial tables in the worker executable. -/
public def base (enabled : Bool) (claimant : UInt64) (scope : String)
    (scalar batch : Array LaunchDescriptor.NamedCapacity.Selection → IO (Option Nat)) : Server :=
  let health := _root_.Grpc.Health.register _root_.Grpc.Server.empty
  if enabled then
    Footprint.Group.register (Footprint.register health claimant scope scalar) claimant scope batch
  else health

variable (enabled : Bool) (claimant : UInt64) (scope : String)
  (scalar batch : Array LaunchDescriptor.NamedCapacity.Selection → IO (Option Nat))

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
      Transport.Grpc.registerUnary, Transport.Grpc.UnaryHandlerSpec.register,
      _root_.Grpc.Server.registerClientStream,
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

/-- Evidenced control installs the same paths but a different callback. -/
public theorem evidenced
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle (Completion.Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Observation (Completion.Evidenced.Decision ByteArray))) (nix : System.FilePath)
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

end Hydra.Agent.Grpc.Routes

namespace Hydra.Agent.Grpc.Activities.Exchange
open Hydra.Agent.ActivityCache (Cache Entry)
open Hydra.Protocol
open AuthorityCall (Value serviceLts initial)
open Hydra.WP Std.WP
variable {s t : World} {cache : Cache}
section
set_option experimental.vcgen true
end
variable {q : Query} {rows : Rows} {bytes : ByteArray}
/-- The caller accepts precisely the candidate for this entire request. -/
private theorem decode_iff : decodeReply q bytes = some rows ↔ candidate bytes = some (q, rows) := by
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
  repeat cases ‹Unit›
  simp only [OptionT.guard_some_iff, OptionT.lift_some_iff, EIO.lift_BaseIO_eq, EST.Out.ok.injEq] at *
  subst_vars; rename_i hlim henc hperm hraw hcall; rw [← hperm.2] at hcall
  have hval := Bool.and_eq_true_iff.mp hperm.1
  exact ⟨_, _, _, _, (ReservationScope.permitsWorker_iff.mp hval.1).1, Hydra.WP.EIO.toBaseIO_ok hraw.1 hraw.2, hval.1, hval.2,
    hlim.2 ▸ henc.2 ▸ Hydra.WP.EIO.toBaseIO_ok hcall.1 hcall.2, rfl, (Bool.and_eq_true_iff.mp henc.1).2⟩

private theorem handler_ok {request : ByteArray} {status : _root_.Grpc.Status}
    (handled : handle identity authority allowed cache.lookup request s = .ok (bytes, status) t)
    (ok : status.code = .ok) :
    ∃ q items, Answers identity authority allowed cache s t q items ∧ bytes = encodeReply q items ∧
      items.all (fun row => row.provider.isNone && row.status.isNone &&
        row.elapsedMs.isNone && row.observedElapsedMs.isNone && !row.subject.isEmpty) = true := by
  obtain ⟨_, q, resp, hmsg, hdec, hact, hbytes, _⟩ :=
    Transport.Grpc.UnaryHandlerSpec.handler_ok (spec := handlerSpec identity authority allowed cache.lookup)
      (messages := #[request]) (by rw [Transport.Grpc.oneRequest_singleton]; exact handled) ok
  cases hmsg
  dsimp only [handlerSpec] at hdec hact hbytes
  cases decoded : decodeRequest request <;> rw [decoded] at hdec
  case none => cases hdec
  cases hdec
  obtain ⟨_ | body, _, hAuth, rest⟩ := EIO.bind_ok hact
  · cases (EIO.pure_ok rest).1
  obtain ⟨hresp, rfl⟩ := EIO.pure_ok rest; cases hresp
  subst hbytes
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
  ∀ old : Value Query (fun _ => Rows),
    (∃ final, (serviceLts (Request := Query) (Reply := fun _ => Rows)).MTr
        (initial (Answers identity authority allowed cache a b) sent old)
        [.com .client .service (.request sent : Value Query (fun _ => Rows)),
         .com .service .client (.response heard result : Value Query (fun _ => Rows))] final ∧
      (∀ role, final.net role = .nil) ∧ final.store .client () = .response heard result) ∧
    (RequestReply.caller sent (JointObservation.Accepts (checks reply))).MTr .ready [.request sent, .response (heard, result)] (.accepted (heard, result))

/-- An answer to a different dispatch, scope or output cannot complete this read.
Even a delivered empty list needs a positive lookup. -/
private theorem delivered_iff {heard : Query} :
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
