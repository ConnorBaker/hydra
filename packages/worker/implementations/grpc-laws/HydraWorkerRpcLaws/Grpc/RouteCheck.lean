import HydraFoundation.EST
import HydraSessions.AuthorityCall.Projection
import HydraWorkerRpc.Grpc.RouteCheck

/-! A worker route receipt identifies one request. Only a paired worker
exchange supplies an observation of the route at that call. -/

namespace Hydra.Agent.Grpc.RouteCheck

open Hydra.Protocol
open AuthorityCall (Projected Value)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {q other bytes : ByteArray} {route : NamedAuthority.Route}
  {pinned : Option String} {authority : RouteAuthority} {s t : Token}

/-- Even on the same route, a different encoded attempt cannot reuse the receipt. -/
theorem accepted_unique (first : accepts q bytes) (second : accepts other bytes) : q = other := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at first second
  exact Option.some.inj (first.1.1.2.symm.trans second.1.1.2)

/-- The successful service actions of the registered handler. -/
def Answers (pinned : Option String) (authority : RouteAuthority) (s t : Token)
    (request reply : ByteArray) : Prop :=
  ∃ status, handle pinned authority request s = .ok (reply, status) t ∧ status.code = .ok

private theorem observed (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
    (answer : Answers pinned authority s t q bytes) :
    q.size ≤ 256 ∧ pinned = some route.history ∧ authority.claimant = route.claimant ∧
    authority.read s = .ok (route.history, some route.scope) t ∧ bytes = receipt q := by
  obtain ⟨status, handled, ok⟩ := answer
  unfold handle at handled
  split at handled
  case isFalse => cases handled; cases ok
  refine ⟨by assumption, ?_⟩
  rw [decoded] at handled
  dsimp only at handled
  split at handled
  case isFalse => cases handled; cases ok
  obtain ⟨out, u, raw, rest⟩ := Hydra.EST.bind_ok.mp handled
  change EST.Out.ok (authority.read.toBaseIO s).val (authority.read.toBaseIO s).state = _ at raw
  cases seen : authority.read s with
  | error => simp [EIO.toBaseIO, seen] at raw; cases raw.1; cases rest; cases ok
  | ok state =>
    simp [EIO.toBaseIO, seen] at raw
    cases raw.1
    cases raw.2
    dsimp only at rest
    split at rest
    case isFalse => cases rest; cases ok
    rename_i valid
    obtain ⟨pin, claimant, rfl⟩ := matchesRoute_iff.mp valid
    cases rest
    exact ⟨pin, claimant, rfl, rfl⟩

variable {old : Value ByteArray ByteArray}
  {events : List (RequestReply.Event ByteArray ByteArray)}

/-- The caller's receipt check and the handler projection concern the same
events. A matching echo alone supplies no evidence of a worker read. -/
theorem projected_read (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
    (caller : (RequestReply.caller q (fun request reply => accepts request reply = true)).MTr
      .ready events (.accepted bytes))
    (service : Projected (Answers pinned authority s t) q old events) :
    events = [.request q, .response bytes] ∧ accepts q bytes = true ∧
    pinned = some route.history ∧ authority.claimant = route.claimant ∧
    authority.read s = .ok (route.history, some route.scope) t ∧ bytes = receipt q := by
  obtain ⟨rfl, accepted⟩ := RequestReply.accepted_trace caller
  obtain ⟨reply, trace⟩ := AuthorityCall.projected_iff.mp service
  obtain ⟨eq, answer⟩ := RequestReply.accepted_trace trace
  cases eq
  exact ⟨rfl, accepted, (observed decoded answer).2⟩

/-- A still valid echo can be replayed locally after the worker loses
contact with its authority, or after the read switches to another history.
Keep the original cache pin and claimant in both cases. -/
theorem stale_echo (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
    (accepted : accepts q bytes) {history : String} (different : history ≠ route.history)
    (failure : IO.Error) (old : Value ByteArray ByteArray) :
    let trace := [RequestReply.Event.request q, .response bytes]
    let paired := fun read => Projected
      (Answers (some route.history) ⟨read, route.claimant⟩ s t) q old trace
    (RequestReply.caller q (fun request reply => accepts request reply = true)).MTr
      .ready trace (.accepted bytes) ∧
    ¬ paired (pure (history, some route.scope)) ∧ ¬ paired (throw failure) := by
  have caller := RequestReply.response_trace
    (accepts := fun request reply => accepts request reply = true) accepted
  refine ⟨caller, ?_, ?_⟩
  · intro service
    have read := (projected_read decoded caller service).2.2.2.2.1
    cases read
    exact different rfl
  · intro service
    cases (projected_read decoded caller service).2.2.2.2.1

/-- A matching read can realize the accepted trace from any service cell. -/
theorem matching_read (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
    (small : q.size ≤ 256) (accepted : accepts q bytes)
    (claimant : authority.claimant = route.claimant)
    (read : authority.read s = .ok (route.history, some route.scope) t)
    (old : Value ByteArray ByteArray) :
    Projected (Answers (some route.history) authority s t) q old [.request q, .response bytes] := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at accepted
  obtain rfl := accepted.1.2
  apply AuthorityCall.projected_iff.mpr
  refine ⟨_, RequestReply.response_trace ⟨.ok, ?_, rfl⟩⟩
  unfold handle
  split
  case isFalse => exact absurd small (by assumption)
  simp only [↓reduceIte, decoded, claimant, beq_self_eq_true, Bool.and_self]
  apply Hydra.EST.bind_ok.mpr
  refine ⟨.ok (route.history, some route.scope), t, ?_, ?_⟩
  · change EST.Out.ok (authority.read.toBaseIO s).val (authority.read.toBaseIO s).state = _
    simp [EIO.toBaseIO, read]
  · simp [matchesRoute]
    rfl

private theorem caught {action : EarlyReturnT Bool IO Bool}
    (ok : ((tryCatchThe IO.Error action fun _ => EarlyReturnT.return false) >>= fun e =>
      EarlyReturn.runK e pure pure : IO Bool) s = .ok true t) :
    ∃ v, action s = .ok v t ∧ EarlyReturn.runK v id id = true := by
  obtain ⟨r, u, h, out⟩ := Hydra.EST.bind_ok.mp ok
  change EST.tryCatch action (fun _ => pure (.error false)) s = _ at h
  unfold EST.tryCatch at h
  cases e : action s with
  | error => rw [e] at h; cases h; cases out
  | ok v =>
    rw [e] at h
    cases h
    cases r <;> cases out <;> exact ⟨_, rfl, rfl⟩

/-- A positive check retained this challenge throughout the call and
accepted its exact response before the deadline. The draw need not be
unique, and the caller alone cannot establish who answered. -/
theorem client_trace {endpoint : Transport.Grpc.Endpoint}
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
  unfold client at ok
  obtain ⟨value, run, out⟩ := caught ok
  obtain ⟨deadline, u, start, run⟩ := Hydra.EST.bind_ok.mp run
  obtain ⟨nonce, v, draw, run⟩ := Hydra.EST.bind_ok.mp run
  let q := NamedAuthority.Grpc.encodeRequest nonce route .verify
  cases checked : NamedAuthority.Grpc.decodeRequest q with
  | error => rw [checked] at run; cases run; cases out
  | ok pair =>
    obtain ⟨decoded, command⟩ := pair
    rw [checked] at run
    cases command <;> try (cases run; cases out)
    dsimp only at run
    split at run
    case isFalse => cases run; cases out
    subst decoded
    obtain ⟨bytes, w, sent, run⟩ := Hydra.EST.bind_ok.mp run
    split at run
    case isFalse => cases run; cases out
    rename_i accepted
    obtain ⟨now, _, clock, run⟩ := Hydra.EST.bind_ok.mp run
    cases run
    exact ⟨_, _, _, _, _, _, _, start, draw, checked, sent, clock, of_decide_eq_true out,
      RequestReply.response_trace accepted⟩

/-- Given the caller's trace, the precise additional conditions for a
synchronous explanation by this worker. The read concerns the worker's
own IO tokens, independently of the client's clock. -/
theorem paired_iff (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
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
theorem changed_challenge (different : other ≠ q)
    (caller : (RequestReply.caller q (fun request reply => accepts request reply = true)).MTr
      .ready events (.accepted bytes)) :
    ¬ (RequestReply.caller other (fun request reply => accepts request reply = true)).MTr
      .ready [.request other, .response bytes] (.accepted bytes) := by
  intro retry
  exact different (accepted_unique (RequestReply.accepted_trace retry).2
    (RequestReply.accepted_trace caller).2)

/-- The registered instance-aware service, including the original route-only requests. -/
def InstanceAnswers (pinned : Option String) (authority : RouteAuthority)
    (actor : WorkerInstance) (s t : Token) (request reply : ByteArray) : Prop :=
  ∃ status, handleInstance pinned authority actor request s = .ok (reply, status) t ∧ status.code = .ok

/-- Only the paired worker projection identifies the actor on an extended check. -/
theorem instance_observed {expected actor : WorkerInstance} {plain : ByteArray}
    (extended : validCheck q = false)
    (sent : instanceCheck expected q = some plain)
    (decoded : NamedAuthority.Grpc.decodeRequest plain = .ok (route, .verify))
    (service : Projected (InstanceAnswers pinned authority actor s t) q old events) :
    expected = actor ∧ pinned = some route.history ∧ authority.claimant = route.claimant ∧
      authority.read s = .ok (route.history, some route.scope) t := by
  obtain ⟨_, trace⟩ := AuthorityCall.projected_iff.mp service
  obtain ⟨status, handled, ok⟩ := (RequestReply.accepted_trace trace).2
  unfold handleInstance at handled
  simp only [extended, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at handled
  cases got : instanceCheck actor q <;> rw [got] at handled
  · cases handled; cases ok
  obtain ⟨w, hw, want, _⟩ := instanceCheck_bound sent
  obtain ⟨a, ha, actual, _⟩ := instanceCheck_bound got
  rw [hw] at ha
  cases ha
  have eq : expected = actor := by
    have same := want.symm.trans actual
    cases expected
    cases actor
    congr
  subst actor
  rw [sent] at got
  cases got
  dsimp only at handled
  obtain ⟨⟨bytes, status'⟩, _, original, step⟩ := Hydra.EST.bind_ok.mp handled
  cases step
  obtain ⟨_, pin, claimant, read, _⟩ := observed decoded ⟨_, original, ok⟩
  exact ⟨rfl, pin, claimant, read⟩

/-- The positive caller projection supplies the exact extended request
checked by the paired service law. -/
theorem instance_trace {endpoint : Transport.Grpc.Endpoint} {expected : WorkerInstance}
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
  unfold clientInstance at ok
  obtain ⟨value, run, out⟩ := caught ok
  obtain ⟨deadline, u, start, run⟩ := Hydra.EST.bind_ok.mp run
  obtain ⟨nonce, v, draw, run⟩ := Hydra.EST.bind_ok.mp run
  split at run
  case isFalse => cases run; cases out
  rename_i checked
  obtain ⟨bytes, w, sent, run⟩ := Hydra.EST.bind_ok.mp run
  obtain ⟨now, _, clock, run⟩ := Hydra.EST.bind_ok.mp run
  cases run
  change (_ == _) && decide (now < deadline) = true at out
  obtain ⟨echo, timely⟩ := Bool.and_eq_true _ _ |>.mp out
  exact ⟨_, _, _, _, _, _, _, start, draw, checked.1, checked.2.1, checked.2.2,
    sent, clock, of_decide_eq_true timely, RequestReply.response_trace (eq_of_beq echo)⟩

end Hydra.Agent.Grpc.RouteCheck
