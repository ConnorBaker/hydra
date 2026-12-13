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
    pinned = some route.history ∧ authority.claimant = route.claimant ∧
    authority.read s = .ok (route.history, some route.scope) t ∧ bytes = receipt q := by
  obtain ⟨status, handled, ok⟩ := answer
  unfold handle at handled
  split at handled
  case isFalse => cases handled; cases ok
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
  exact ⟨rfl, accepted, observed decoded answer⟩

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

end Hydra.Agent.Grpc.RouteCheck
