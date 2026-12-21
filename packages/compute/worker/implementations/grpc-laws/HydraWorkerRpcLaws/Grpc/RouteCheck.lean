module

public import HydraFoundationProof.WP
public import HydraSessions.AuthorityCall.Projection
public import HydraTransportLaws.Grpc.Unary
public import HydraWorkerRpc.Grpc.RouteCheck
import all HydraWorkerRpc.Grpc.RouteCheck

/-! A worker route receipt identifies one request. Only a paired worker
exchange supplies an observation of the route at that call. -/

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
  simp only [Bind.bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, w, decoded, _, same, _, checked, eq⟩ := ok
  cases h : AuthorityRequest.decode request <;> simp [h, Except.toOption] at decoded
  subst w
  simp [guard] at same checked
  cases eq
  exact ⟨_, rfl, same.1, same.2, rfl, checked⟩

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
  simp only [OptionT.guard_some_iff, OptionT.lift_some_iff, EIO.lift_BaseIO_eq] at *
  subst_vars; rename_i hmatch hpin hread
  simp only [EST.Out.ok.injEq] at hread; rw [← hpin.2] at hread
  cases hbase : EIO.toBaseIO authority.read s; rw [hbase] at hread
  obtain ⟨pin, claimant, hpair⟩ := matchesRoute_iff.mp hmatch.1; cases hpair
  exact ⟨pin, claimant, hmatch.2 ▸ EIO.toBaseIO_eq_ok.mp (hbase ▸ congrArg₂ ST.Out.mk hread.1 hread.2), rfl⟩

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
    let paired := fun read => Projected
      (Answers (some route.history) ⟨read, route.claimant⟩ s t) q old trace
    (RequestReply.caller q (fun request reply => accepts request reply = true)).MTr
      .ready trace (.accepted bytes) ∧
    ¬ paired (pure (history, some route.scope)) ∧ ¬ paired (throw failure) := by
  have caller := RequestReply.response_trace (accepts := fun r b => accepts r b = true) accepted
  refine ⟨caller, fun service => ?_, fun service => EIO.throw_ok_absurd (projected_read decoded caller service).2.2.2.2.1⟩
  obtain ⟨heq, _⟩ := EIO.pure_ok (projected_read decoded caller service).2.2.2.2.1
  cases heq; exact different rfl

/-- A matching read can realize the accepted trace from any service cell. -/
public theorem matching_read (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
    (small : q.size ≤ 256) (accepted : accepts q bytes)
    (claimant : authority.claimant = route.claimant)
    (read : authority.read s = .ok (route.history, some route.scope) t)
    (old : Value ByteArray ByteArray) :
    Projected (Answers (some route.history) authority s t) q old [.request q, .response bytes] := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at accepted; obtain rfl := accepted.1.2
  refine AuthorityCall.projected_iff.mpr ⟨_, RequestReply.response_trace ⟨.ok, ?_, rfl⟩⟩
  unfold handle; rw [ite_eq_left (by exact small), decoded]; dsimp only
  rw [EIO.bind_of_ok _ (a := some (receipt q)) ?_]
  · exact EIO.pure_eq _ t
  refine OptionT.bind_some_iff.mpr ⟨(), s, OptionT.guard_some_iff.mpr ⟨by simp [claimant], rfl⟩,
    OptionT.bind_some_iff.mpr ⟨.ok (route.history, some route.scope), t,
      OptionT.lift_some_iff.mpr (by rw [EIO.lift_BaseIO_eq, EIO.toBaseIO_eq_ok.mpr read]),
      OptionT.bind_some_iff.mpr ⟨(), t, OptionT.guard_some_iff.mpr ⟨matchesRoute_iff.mpr ⟨rfl, claimant, rfl⟩, rfl⟩,
        OptionT.pure_some_iff.mpr ⟨rfl, rfl⟩⟩⟩⟩

private theorem runBoolCheck_ok {action : OptionT IO Unit}
    (ok : runBoolCheck action s = .ok true t) :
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
    ∃ bytes w now,
      NamedAuthority.Grpc.decodeRequest plain = .ok (route, .verify) ∧
      (endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some 32768)
        fun connection => do
          let response ← Transport.Grpc.boundedUnaryResponse connection 32768
            service method endpoint.authority request
          Transport.Grpc.unaryBody label limit response) v = .ok bytes w ∧
      accept bytes = true ∧ (liftM IO.monoMsNow : IO Nat) w = .ok now t ∧ now < deadline := by
  change id _; apply Triple.of_OptionT_some run; unfold checkChallenge callUnary
  rw [Transport.Grpc.UnaryEndpoint.callBodyBefore_eq]
  cases hdec : NamedAuthority.Grpc.decodeRequest plain with
  | error => dsimp only; vcgen; simp_all [OptionT.run_failure, EIO.pure_ok_iff]
  | ok pair =>
    obtain ⟨decoded, cmd⟩ := pair; cases cmd <;> dsimp only
    · vcgen
      · repeat cases ‹Unit›
        simp only [OptionT.guard_some_iff, OptionT.lift_some_iff] at *; subst_vars
        obtain ⟨rfl, rfl⟩ := ‹decoded = route ∧ _›; obtain ⟨hacc, rfl⟩ := ‹accept _ = true ∧ _›
        obtain ⟨htim, rfl⟩ := ‹_ < deadline ∧ _›; exact ⟨_, _, _, rfl, ‹_›, hacc, ‹_›, htim⟩
    all_goals vcgen; exact (OptionT.fail_EIO_some_absurd ‹_›).elim

/-- A positive check retained this challenge throughout the call and
accepted its exact response before the deadline. The draw need not be
unique, and the caller alone cannot establish who answered. -/
public theorem client_trace {endpoint : Transport.Grpc.Endpoint}
    (ok : client endpoint route s = .ok true t) :
    ∃ deadline u nonce v bytes w now,
      let request := NamedAuthority.Grpc.encodeRequest nonce route .verify
      (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      IO.getRandomBytes 32 u = .ok nonce v ∧
      NamedAuthority.Grpc.decodeRequest request = .ok (route, .verify) ∧
      (endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some 32768)
        fun connection => do
          let response ← Transport.Grpc.boundedUnaryResponse connection 32768
            service method endpoint.authority request
          Transport.Grpc.unaryBody "worker route" 256 response) v = .ok bytes w ∧
      (liftM IO.monoMsNow : IO Nat) w = .ok now t ∧ now < deadline ∧
      (RequestReply.caller request (fun q b => accepts q b = true)).MTr
        .ready [.request request, .response bytes] (.accepted bytes) := by
  apply Triple.of_OptionT_some (runBoolCheck_ok ok); vcgen; repeat cases ‹Unit›
  simp only [OptionT.lift_some_iff] at *; subst_vars
  obtain ⟨bytes, w, now, checked, sent, accepted, clock, timely⟩ := checkChallenge_ok ‹_›
  exact ⟨_, _, _, _, _, _, _, ‹_›, ‹_›, checked, sent, clock, timely, RequestReply.response_trace accepted⟩

end

/-- Given the caller's trace, the precise additional conditions for a
synchronous explanation by this worker. The read concerns the worker's
own IO tokens, independently of the client's clock. -/
public theorem paired_iff (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
    (caller : (RequestReply.caller q (fun request reply => accepts request reply = true)).MTr
      .ready events (.accepted bytes)) :
    Projected (Answers pinned authority s t) q old events ↔
      q.size ≤ 256 ∧ pinned = some route.history ∧ authority.claimant = route.claimant ∧
        authority.read s = .ok (route.history, some route.scope) t := by
  constructor
  · intro service
    obtain ⟨_, trace⟩ := AuthorityCall.projected_iff.mp service
    obtain ⟨small, pin, claimant, read, _⟩ := observed decoded (RequestReply.accepted_trace trace).2
    exact ⟨small, pin, claimant, read⟩
  · rintro ⟨small, rfl, claimant, read⟩
    obtain ⟨rfl, accepted⟩ := RequestReply.accepted_trace caller
    exact matching_read decoded small accepted claimant read old

/-- A receipt accepted in one trace cannot close a retry with a
different encoded challenge, even if the route is unchanged. -/
public theorem changed_challenge (different : other ≠ q)
    (caller : (RequestReply.caller q (fun request reply => accepts request reply = true)).MTr
      .ready events (.accepted bytes)) :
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
    (extended : validCheck q = false)
    (sent : instanceCheck expected q = some plain)
    (decoded : NamedAuthority.Grpc.decodeRequest plain = .ok (route, .verify))
    (service : Projected (InstanceAnswers pinned authority actor s t) q old events) :
    expected = actor ∧ pinned = some route.history ∧ authority.claimant = route.claimant ∧
      authority.read s = .ok (route.history, some route.scope) t := by
  obtain ⟨_, trace⟩ := AuthorityCall.projected_iff.mp service
  obtain ⟨status, handled, ok⟩ := (RequestReply.accepted_trace trace).2
  unfold handleInstance at handled; simp only [extended, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at handled
  cases got : instanceCheck actor q <;> rw [got] at handled
  · cases (EIO.pure_ok handled).1; cases ok
  obtain ⟨w, hw, want, _⟩ := instanceCheck_bound sent; obtain ⟨a, ha, actual, _⟩ := instanceCheck_bound got
  cases hw.symm.trans ha
  have eq : expected = actor := by have := want.symm.trans actual; cases expected; cases actor; congr
  subst actor; rw [sent] at got; cases got
  change id _; apply Triple.of_ok handled; vcgen
  simp only [Prod.mk.injEq] at *; subst_vars; rename_i res _ _ hres
  obtain ⟨_, pin, claimant, read, _⟩ := observed decoded ⟨_, ‹_›, hres.2 ▸ ok⟩
  exact ⟨pin, claimant, read⟩

/-- The positive caller projection supplies the exact extended request
checked by the paired service law. -/
public theorem instance_trace {endpoint : Transport.Grpc.Endpoint} {expected : WorkerInstance}
    (ok : clientInstance endpoint route expected s = .ok true t) :
    ∃ deadline u nonce v bytes w now,
      let request := instanceRequest nonce route expected
      let plain := NamedAuthority.Grpc.encodeRequest nonce route .verify
      (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      IO.getRandomBytes 32 u = .ok nonce v ∧
      validCheck request = false ∧ instanceCheck expected request = some plain ∧
      NamedAuthority.Grpc.decodeRequest plain = .ok (route, .verify) ∧
      (endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some 32768)
        fun connection => do
          let response ← Transport.Grpc.boundedUnaryResponse connection 32768
            service method endpoint.authority request
          Transport.Grpc.unaryBody "worker instance" 400 response) v = .ok bytes w ∧
      (liftM IO.monoMsNow : IO Nat) w = .ok now t ∧ now < deadline ∧
      (RequestReply.caller request (fun q b => b = receipt q)).MTr
        .ready [.request request, .response bytes] (.accepted bytes) := by
  apply Triple.of_OptionT_some (runBoolCheck_ok ok); vcgen; repeat cases ‹Unit›
  simp only [OptionT.guard_some_iff, OptionT.lift_some_iff] at *; subst_vars
  obtain ⟨bytes, w, now, checkedPlain, sent, echo, clock, timely⟩ := checkChallenge_ok ‹_›
  obtain ⟨⟨hvalid, hinst⟩, rfl⟩ := ‹(validCheck _ = false ∧ _) ∧ _›
  exact ⟨_, _, _, _, _, _, _, ‹_›, ‹_›, hvalid, hinst, checkedPlain, sent, clock, timely,
    RequestReply.response_trace (eq_of_beq echo)⟩

end

end Hydra.Agent.Grpc.RouteCheck
