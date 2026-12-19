module

public import HydraQueueRpc.Planning.WorkerLocality
public import HydraSystemLaws.Queue.Planning.WorkerLocality.Alignment
public import HydraSessions.AuthorityCall
public import HydraTransportLaws.Grpc.Unary
import all HydraQueueRpc.Planning.WorkerLocality
import all HydraWorkerRpc.Grpc.Footprint
import all HydraSessions.AuthorityCall
import all HydraSystemLaws.Queue.Planning.WorkerLocality.Alignment
import all HydraQueueNixLaws.Planning.WorkerLocality
import HydraFoundationProof.WP

/-! Match successful worker footprint calls to the two endpoint projections
of a single authority exchange. The observer is the one used by the
scheduler command. Its routing and the worker callback remain external.
The wire and clock details apply only to this adapter. -/

namespace Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange

open Hydra.Agent.Grpc.Footprint
open Hydra.Agent.LaunchScope.Preparation (ProvisionedScope footprint)
open Hydra.Protocol.AuthorityCall
open Hydra.Controller.NamedRealizationConsumer (Route)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : Token} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro; apply Exists.intro; constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_pure_eq {ε α : Type} (a : α) (s : Token) :
    (pure a : EIO ε α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen

private theorem tryCatch_ok {ε α : Type} {x : EIO ε α} {handle : ε → EIO ε α}
    {a : α} {s t : Token} (h : tryCatch x handle s = .ok a t) :
    x s = .ok a t ∨ ∃ e u, x s = .error e u ∧ handle e u = .ok a t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> subst_vars
  · left; assumption
  · right; exact ⟨_, _, by assumption, by assumption⟩

private theorem liftM_toBaseIO_ok {α : Type} {x : IO α} {s u : Token} {r : Except IO.Error α}
    (h : (liftM x.toBaseIO : IO (Except IO.Error α)) s = .ok r u) :
    (∃ a, r = .ok a ∧ x s = .ok a u) ∨ (∃ e, r = .error e ∧ x s = .error e u) := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  · subst_vars; exact .inl ⟨_, rfl, by assumption⟩
  · subst_vars; exact .inr ⟨_, rfl, by assumption⟩

private abbrev Trial := EarlyReturnT (Option Nat) IO

private theorem caught {x : Trial (Option Nat)} {s t : Token} {n : Nat}
    (ok : ((tryCatchThe IO.Error x fun _ => EarlyReturnT.return none) >>= fun e =>
      EarlyReturn.runK e pure pure : IO (Option Nat)) s = .ok (some n) t) :
    ∃ v, x s = .ok v t ∧ EarlyReturn.runK v id id = some n := by
  obtain ⟨r, u, h, out⟩ := eio_bind_ok ok
  rcases tryCatch_ok h with hx | ⟨e, w, _, hHandle⟩
  · cases r with
    | ok a =>
      obtain ⟨hEq, rfl⟩ := eio_pure_ok out
      subst hEq
      exact ⟨_, hx, rfl⟩
    | error a =>
      obtain ⟨hEq, rfl⟩ := eio_pure_ok out
      subst hEq
      exact ⟨_, hx, rfl⟩
  · have hEq := (eio_pure_ok hHandle).1
    subst hEq
    cases (eio_pure_ok out).1

/-- Client returns of a count include an exact request self-check, a successful
fetch, and two readings strictly before both deadlines. -/
public theorem client_ok {e : Hydra.Transport.Grpc.Endpoint} {k : UInt64} {sc : String} {c : Call}
    {d : Nat} {s t : Token} {n : Nat} (ok : client e k sc c d s = .ok (some n) t) :
    ∃ limit u now z nonce w bytes y after,
      (liftM e.deadline : IO Nat) s = .ok limit u ∧
      (liftM IO.monoMsNow : IO Nat) u = .ok now z ∧ c.request.claimant = k ∧
      now < min d limit ∧ IO.getRandomBytes 32 z = .ok nonce w ∧
      decodeRequest k sc (encodeRequest nonce sc c) = .ok c ∧
      fetch e (min d limit) (encodeRequest nonce sc c) w = .ok bytes y ∧
      (liftM IO.monoMsNow : IO Nat) y = .ok after t ∧ after < min d limit ∧
      decodeReply (encodeRequest nonce sc c) bytes = some n := by
  unfold client at ok
  obtain ⟨v, h, out⟩ := caught ok
  obtain ⟨limit, u, pre, h⟩ := eio_bind_ok h
  dsimp only at h
  obtain ⟨now, z, first, h⟩ := eio_bind_ok h
  split at h
  case isFalse => have heq := (eio_pure_ok h).1; subst heq; cases out
  rename_i early
  obtain ⟨nonce, w, draw, h⟩ := eio_bind_ok h
  cases dec : decodeRequest k sc (encodeRequest nonce sc c) with
  | error => rw [dec] at h; have heq := (eio_pure_ok h).1; subst heq; cases out
  | ok decoded =>
    rw [dec] at h
    dsimp only at h
    split at h
    case isFalse => have heq := (eio_pure_ok h).1; subst heq; cases out
    obtain ⟨bytes, y, sent, h⟩ := eio_bind_ok h
    obtain ⟨after, r, last, h⟩ := eio_bind_ok h
    split at h
    case isTrue => have heq := (eio_pure_ok h).1; subst heq; cases out
    rename_i timely
    obtain ⟨hEq, rfl⟩ := eio_pure_ok h
    subst hEq
    subst decoded
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at early
    exact ⟨limit, u, now, z, nonce, w, bytes, y, after, pre, first, early.1, early.2, draw,
      dec, sent, last,Nat.lt_of_not_ge timely, out⟩

/-- Invert an OK handler on the very request checked by the caller. Even
zero requires an explicit count from the worker-side callback. -/
public theorem handler_ok {k : UInt64} {scope : String} {obs : String → IO (Option Nat)}
    {request reply : ByteArray} {status : _root_.Grpc.Status} {s t : Token} {c : Call}
    (dec : decodeRequest k scope request = .ok c)
    (run : handle k scope obs request s = .ok (reply, status) t)
    (good : status.code = .ok) :
    ∃ measured, obs c.request.descriptor s = .ok (some measured) t ∧
      (toString measured).utf8ByteSize ≤ 64 ∧ reply = encodeReply request measured := by
  unfold handle at run
  rw [dec] at run
  dsimp only at run
  obtain ⟨out, u, raw, rest⟩ := eio_bind_ok run
  let act := obs c.request.descriptor
  rcases liftM_toBaseIO_ok raw with ⟨answer, rfl, measured⟩ | ⟨e, rfl, _⟩
  · cases answer with
    | none =>
      obtain ⟨hEq, _⟩ := eio_pure_ok rest
      cases (Prod.mk.inj hEq).2
      cases good
    | some value =>
      dsimp only at rest
      split at rest
      · obtain ⟨hEq, rfl⟩ := eio_pure_ok rest
        cases (Prod.mk.inj hEq).1
        exact ⟨value, measured, by assumption, rfl⟩
      · obtain ⟨hEq, _⟩ := eio_pure_ok rest
        cases (Prod.mk.inj hEq).2
        cases good
  · obtain ⟨hEq, _⟩ := eio_pure_ok rest
    cases (Prod.mk.inj hEq).2
    cases good

/-- At the decoded message boundary, an OK response requires exactly
one request and a count returned by the observer on its descriptor. -/
public theorem dispatch_ok {k : UInt64} {scope : String} {obs : String → IO (Option Nat)}
    {s t : Token}
    {messages : Array ByteArray} {reply : ByteArray} {status : _root_.Grpc.Status}
    (run : Hydra.Transport.Grpc.oneRequest (handle k scope obs) messages s = .ok (reply, status) t)
    (good : status.code = .ok) :
    ∃ request call measured, messages = #[request] ∧
      decodeRequest k scope request = .ok call ∧
      obs call.request.descriptor s = .ok (some measured) t ∧
      (toString measured).utf8ByteSize ≤ 64 ∧ reply = encodeReply request measured := by
  obtain ⟨request, rfl, handled⟩ := Hydra.Transport.Grpc.oneRequest_ok run good
  cases decoded : decodeRequest k scope request with
  | error =>
    unfold handle at handled
    rw [decoded] at handled
    cases (eio_pure_ok handled).1
    cases good
  | ok call =>
    obtain ⟨measured, observed⟩ := handler_ok decoded handled good
    exact ⟨request, call, measured, rfl, decoded, observed⟩

/-- The exact logical request for one physical probe. -/
public structure Query where
  /-- Challenge supplied by the caller. -/
  nonce : ByteArray
  /-- Expected store incarnation on the route. -/
  scope : String
  /-- Entire captured grant proposal, including its claimant. -/
  proposal : Call

/-- A successful reply must come from the callback on the received
descriptor and fit the reply limit. This relation fixes both worker
world tokens independently of any previously stored endpoint value. -/
public def answers (obs : String → IO (Option Nat)) (s t : Token) (q : Query) (n : Nat) : Prop :=
  decodeRequest q.proposal.request.claimant q.scope (encodeRequest q.nonce q.scope q.proposal) =
    .ok q.proposal ∧ obs q.proposal.request.descriptor s = .ok (some n) t ∧
  (toString n).utf8ByteSize ≤ 64

/-- A completed exchange of the two projected endpoints receives the
correlated reply, irrespective of the worker's previous message cell. -/
public def Delivered (obs : String → IO (Option Nat)) (s t : Token) (q : Query) (n : Nat) : Prop :=
  ∀ old : Value Query Nat, ∃ events final,
    serviceLts.MTr (initial (answers obs s t) q old) events final ∧
    (∀ role, final.net role = .nil) ∧ final.store .client () = .response q n

/-- Completion enforces a callback returning a count on this request. Conversely
the worker can reply to the caller whenever that return is available. -/
public theorem exchange_iff (obs : String → IO (Option Nat)) (s t : Token) (q : Query) (n : Nat) :
    Delivered obs s t q n ↔ answers obs s t q n := by
  constructor
  · intro delivered
    obtain ⟨_, _, path, done, read⟩ := delivered (.request q)
    obtain ⟨_, _, stored, _, measured⟩ := service_completed_trace path done
    cases stored.symm.trans read
    exact measured
  · intro measured old
    obtain ⟨final, path, heard, done⟩ := service_trace measured old
    exact ⟨_, final, path, done, heard⟩

/-- The caller session consumes just the correlated response. -/
public theorem caller_trace {obs : String → IO (Option Nat)} {s t : Token} {q : Query} {n : Nat}
    (done : Delivered obs s t q n) :
    (caller q (answers obs s t q)).MTr .ready [.call q, .response q n] (.answered n) :=
  .stepL ⟨.request, rfl⟩
    (.stepL ⟨.response n ((exchange_iff ..).mp done), rfl⟩ .refl)

/-- Absence cannot be read as a measured zero in any complete exchange
for this callback step. -/
public theorem absent {obs : String → IO (Option Nat)} {s t : Token} {q : Query}
    (missing : obs q.proposal.request.descriptor s = .ok none t) :
    ¬ Delivered obs s t q 0 := by
  intro heard
  have positive := ((exchange_iff ..).mp heard).2.1
  rw [missing] at positive
  cases positive

/-- Network correspondence at a provisioned route. Every successful
response body on a checked request has an OK execution of the pinned handler on those very
request bytes. Client and service world tokens are separate. -/
public def Paired (route : Route) (scope : String) (obs : String → IO (Option Nat)) : Prop :=
  ∀ limit request s t reply call, decodeRequest route.claimant scope request = .ok call →
    fetch (endpoint route) limit request s = .ok reply t →
    ∃ u v status, handle route.claimant scope obs request u = .ok (reply, status) v ∧
      status.code = .ok

/-- Bounded reply codec obligation, independent of message delivery. -/
public def Roundtrip : Prop :=
  ∀ request n, (toString n).utf8ByteSize ≤ 64 →
    decodeReply request (encodeReply request n) = some n

/-- For a captured worker target the caller and the worker can perform
the two-message exchange for the observed amount, even if zero. -/
public theorem observed {route : Route} {scope : String} {obs : String → IO (Option Nat)}
    {c : Call} {d n : Nat} {s t : Token} (codec : Roundtrip)
    (paired : Paired route scope obs)
    (ok : observe route scope c d s = .ok (some n) t) :
    ∃ nonce u v, Delivered obs u v ⟨nonce, scope, c⟩ n := by
  unfold observe at ok
  split at ok
  case isFalse => cases (eio_pure_ok ok).1
  obtain ⟨limit, _, _, _, nonce, _, _, _, _, _, _, same, _, _, dec, sent, _, _, accepted⟩ :=
    client_ok ok
  obtain ⟨u, v, _, run, status⟩ := paired _ _ _ _ _ _ dec sent
  obtain ⟨measured, read, size, wire⟩ := handler_ok dec run status
  rw [wire, codec _ _ size] at accepted
  cases accepted
  refine ⟨nonce, u, v, (exchange_iff ..).mpr ⟨?_, read, size⟩⟩
  dsimp only
  rw [same]
  exact dec

/-- Every successful estimate lookup in a controller batch can be
projected at the captured claimant and store scope. -/
public theorem score {offers policy} {clock : IO Nat} {deadline last : Nat}
    {batch : List (Target offers policy)} {s t : Token} {cut : Nat}
    {estimate : Hydra.Scheduler.Locality.Estimate} {choice} {bytes : Nat}
    (obs : Route → String → String → IO (Option Nat))
    (codec : Roundtrip)
    (paired : ∀ x : Target offers policy, Paired x.route x.scope (obs x.route x.scope))
    (ok : probe clock observe deadline last batch s = .ok (some (cut, estimate)) t)
    (hit : estimate choice = some bytes) :
    ∃ x : Target offers policy, choice = x.choice ∧
      ∃ nonce u v, Delivered (obs x.route x.scope) u v ⟨nonce, x.scope, x.grant.val⟩ bytes := by
  obtain ⟨x, choice, _, _, seen⟩ := probe_observed clock observe deadline last batch s t ok hit
  exact ⟨x, choice, observed codec (paired x) seen⟩

/-- A footprint observation under the paired worker adapter recovers
both the projected exchange and the measurement for the captured offer.
The route and store pin select the provisioned worker configuration. -/
public theorem measured {offers policy deadline choice bytes}
    (nix : Route → String → System.FilePath)
    (profiles : Route → String → Std.HashMap String ProvisionedScope)
    (codec : Roundtrip)
    (paired : ∀ x : Target offers policy, Paired x.route x.scope
      (footprint (nix x.route x.scope) (profiles x.route x.scope)))
    (seen : Observed offers policy observe deadline choice bytes) :
    ∃ x : Target offers policy, choice = x.choice ∧
      ∃ nonce s t worker,
        Delivered (footprint
          (nix x.route x.scope) (profiles x.route x.scope)) s t ⟨nonce, x.scope, x.grant.val⟩ bytes ∧
        x.Measured (nix x.route x.scope) (profiles x.route x.scope) worker bytes s t := by
  obtain ⟨x, chosen, _, _, ok⟩ := seen
  obtain ⟨nonce, s, t, delivered⟩ := observed codec (paired x) ok
  obtain ⟨worker, result⟩ := Target.measured (x := x) ((exchange_iff ..).mp delivered).2.1
  exact ⟨x, chosen, nonce, s, t, worker, delivered, result⟩

/-- Once the post-fetch reading reaches either deadline, even an otherwise
acceptable measured zero cannot escape from this client as an estimate. -/
public theorem stale {e : Hydra.Transport.Grpc.Endpoint} {k : UInt64} {sc : String} {c : Call}
    {d limit now after : Nat} {s t u z w y : Token} {nonce bytes : ByteArray}
    (pre : (liftM e.deadline : IO Nat) s = .ok limit u)
    (first : (liftM IO.monoMsNow : IO Nat) u = .ok now z)
    (draw : IO.getRandomBytes 32 z = .ok nonce w)
    (sent : fetch e (min d limit) (encodeRequest nonce sc c) w = .ok bytes y)
    (last : (liftM IO.monoMsNow : IO Nat) y = .ok after t)
    (expired : min d limit ≤ after) :
    ∀ n v, client e k sc c d s ≠ .ok (some n) v := by
  intro n v ok
  obtain ⟨_, _, _, _, _, _, _, _, _, a, b, _, _, g, _, f, l, fresh, _⟩ := client_ok ok
  rw [pre] at a
  cases a
  rw [first] at b
  cases b
  rw [draw] at g
  cases g
  rw [sent] at f
  cases f
  rw [last] at l
  cases l
  exact (Nat.not_lt_of_le expired) fresh

/-- A prior canonical reply alone, however well formed, supplies no
measurement at a new worker step with an unavailable observer. -/
public theorem old_zero (codec : Roundtrip) (q : Query) (s : Token)
    (checked : decodeRequest q.proposal.request.claimant q.scope
      (encodeRequest q.nonce q.scope q.proposal) = .ok q.proposal) :
    let req := encodeRequest q.nonce q.scope q.proposal
    Delivered (fun _ => pure (some 0)) s s q 0 ∧
    decodeReply req (encodeReply req 0) = some 0 ∧
    ¬ Delivered (fun _ => pure none) s s q 0 := by
  have fits : (toString (0 : Nat)).utf8ByteSize ≤ 64 := by
    rw [Nat.toString_eq_repr, Nat.repr_of_lt (by decide), String.utf8ByteSize_singleton]
    exact Nat.le_trans (Char.utf8Size_le_four _) (by decide)
  exact ⟨(exchange_iff ..).mpr ⟨checked, eio_pure_eq (some 0) s, fits⟩, codec _ _ fits, absent (eio_pure_eq none s)⟩

end Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange
