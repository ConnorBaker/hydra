module

public import HydraQueueRpc.Planning.WorkerLocality
public import HydraSystemLaws.Queue.Planning.WorkerLocality.Alignment
public import HydraSessions.AuthorityCall
public import HydraTransportLaws.Grpc.Unary
public import HydraWorkerRpc.Grpc.Footprint.Group
public import HydraNixExecution.LaunchScope.Footprint
public import HydraFoundationProof.WP
import all HydraWorkerRpc.Grpc.Footprint
import all HydraWorkerRpc.Grpc.Footprint.Group
import all HydraSessions.AuthorityCall
import all HydraSystemLaws.Queue.Planning.WorkerLocality.Alignment
import all HydraQueueNixLaws.Planning.WorkerLocality
import all HydraNixExecution.LaunchScope.Footprint

/-! Match successful worker footprint calls to the two endpoint projections
of a single authority exchange, for single proposals and grouped proposals.
The wire and clock details apply only to these adapters. -/

namespace Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange

open Hydra.Agent.Grpc.Footprint
open Hydra.Agent.LaunchScope.Preparation (ProvisionedScope footprint)
open Hydra.Protocol.AuthorityCall
open Hydra.Controller.NamedRealizationConsumer (Route)
open Hydra.WP Std.WP

private abbrev Trial := EarlyReturnT (Option Nat) IO

private theorem caught {x : Trial (Option Nat)} {s t : World} {n : Nat}
    (ok : ((tryCatchThe IO.Error x fun _ => EarlyReturnT.return none) >>= fun e =>
      EarlyReturn.runK e pure pure : IO (Option Nat)) s = .ok (some n) t) :
    ∃ v, x s = .ok v t ∧ EarlyReturn.runK v id id = some n := by
  apply Triple.of_ok ok
  set_option experimental.vcgen true in vcgen <;> subst_vars
  · rename_i hx _ hret
    cases ‹Except (Option Nat) (Option Nat)› <;>
      obtain ⟨h1, rfl⟩ := EIO.pure_ok hret <;> exact ⟨_, hx, h1⟩
  · obtain ⟨rfl, _⟩ := EIO.pure_ok (by assumption : (throw none : Trial (Option Nat)) _ = _)
    rename_i hret; cases (EIO.pure_ok hret).1

/-- Client returns of a count include an exact request self-check, a successful
fetch, and two readings strictly before both deadlines. -/
public theorem client_ok {e : Hydra.Transport.Grpc.Endpoint} {k : UInt64} {sc : String} {c : Call}
    {d : Nat} {s t : World} {n : Nat} (ok : client e k sc c d s = .ok (some n) t) :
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
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> subst_vars
  all_goals
    first
    | (obtain ⟨rfl, _⟩ := EIO.pure_ok (by assumption : (throw none : Trial (Option Nat)) _ = _); cases out)
    | (have hchk := ‹(_ == k && decide (_ < _)) = true›
       simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
       have htimely := ‹¬min d _ ≤ _›
       obtain ⟨hret, rfl⟩ := EIO.pure_ok (by assumption : (throw (decodeReply _ _) : Trial (Option Nat)) _ = _)
       cases hret
       exact ⟨_, _, _, _, _, _, _, _, _, BaseIO.toEIO_eq_ok.mpr (by assumption),
         BaseIO.toEIO_eq_ok.mpr (by assumption), hchk.1, hchk.2, by assumption, by assumption,
         by assumption, BaseIO.toEIO_eq_ok.mpr (by assumption), Nat.lt_of_not_ge htimely, out⟩)

/-- Invert an OK handler on the very request checked by the caller. Even
zero requires an explicit count from the worker-side callback. -/
public theorem handler_ok {k : UInt64} {scope : String} {obs : String → IO (Option Nat)}
    {request reply : ByteArray} {status : _root_.Grpc.Status} {s t : World} {c : Call}
    (dec : decodeRequest k scope request = .ok c)
    (run : handle k scope obs request s = .ok (reply, status) t)
    (good : status.code = .ok) :
    ∃ measured, obs c.request.descriptor s = .ok (some measured) t ∧
      (toString measured).utf8ByteSize ≤ 64 ∧ reply = encodeReply request measured := by
  unfold handle at run; rw [dec] at run
  apply Triple.of_ok run
  set_option experimental.vcgen true in vcgen <;> subst_vars
  all_goals first
    | (cases ‹(ByteArray.empty, _) = (reply, status)›; cases good)
    | (cases ‹Except.ok _ = Except.ok (some _)›
       cases ‹(encodeReply request _, _) = (reply, status)›
       exact ⟨_, by assumption, by assumption, rfl⟩)

/-- At the decoded message boundary, an OK response requires exactly
one request and a count returned by the observer on its descriptor. -/
public theorem dispatch_ok {k : UInt64} {scope : String} {obs : String → IO (Option Nat)}
    {s t : World}
    {messages : Array ByteArray} {reply : ByteArray} {status : _root_.Grpc.Status}
    (run : Hydra.Transport.Grpc.oneRequest (handle k scope obs) messages s = .ok (reply, status) t)
    (good : status.code = .ok) :
    ∃ request call measured, messages = #[request] ∧
      decodeRequest k scope request = .ok call ∧
      obs call.request.descriptor s = .ok (some measured) t ∧
      (toString measured).utf8ByteSize ≤ 64 ∧ reply = encodeReply request measured := by
  obtain ⟨request, rfl, handled⟩ := Hydra.Transport.Grpc.oneRequest_ok run good
  cases decoded : decodeRequest k scope request with
  | error => unfold handle at handled; rw [decoded] at handled; cases (EIO.pure_ok handled).1; cases good
  | ok call => obtain ⟨measured, observed⟩ := handler_ok decoded handled good; exact ⟨request, call, measured, rfl, decoded, observed⟩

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
public def answers (obs : String → IO (Option Nat)) (s t : World) (q : Query) (n : Nat) : Prop :=
  decodeRequest q.proposal.request.claimant q.scope (encodeRequest q.nonce q.scope q.proposal) =
    .ok q.proposal ∧ obs q.proposal.request.descriptor s = .ok (some n) t ∧
  (toString n).utf8ByteSize ≤ 64

/-- A completed exchange of the two projected endpoints receives the
correlated reply, irrespective of the worker's previous message cell. -/
public abbrev Delivered (obs : String → IO (Option Nat)) (s t : World) : Query → Nat → Prop :=
  Hydra.Protocol.AuthorityCall.Delivered (answers obs s t)

/-- Completion enforces a callback returning a count on this request. Conversely
the worker can reply to the caller whenever that return is available. -/
public theorem exchange_iff (obs : String → IO (Option Nat)) (s t : World) (q : Query) (n : Nat) :
    Delivered obs s t q n ↔ answers obs s t q n :=
  Hydra.Protocol.AuthorityCall.delivered_iff

/-- The caller session consumes just the correlated response. -/
public theorem caller_trace {obs : String → IO (Option Nat)} {s t : World} {q : Query} {n : Nat}
    (done : Delivered obs s t q n) :
    (caller q (answers obs s t q)).MTr .ready [.call q, .response q n] (.answered n) :=
  Hydra.Protocol.AuthorityCall.delivered_caller_trace done

/-- Absence cannot be read as a measured zero in any complete exchange
for this callback step. -/
public theorem absent {obs : String → IO (Option Nat)} {s t : World} {q : Query}
    (missing : obs q.proposal.request.descriptor s = .ok none t) :
    ¬ Delivered obs s t q 0 := fun heard => by
  have positive := ((exchange_iff ..).mp heard).2.1
  rw [missing] at positive; cases positive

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
    {c : Call} {d n : Nat} {s t : World} (codec : Roundtrip)
    (paired : Paired route scope obs)
    (ok : observe route scope c d s = .ok (some n) t) :
    ∃ nonce u v, Delivered obs u v ⟨nonce, scope, c⟩ n := by
  unfold observe at ok; split at ok; case isFalse => cases (EIO.pure_ok ok).1
  obtain ⟨limit, _, _, _, nonce, _, _, _, _, _, _, same, _, _, dec, sent, _, _, accepted⟩ := client_ok ok
  obtain ⟨u, v, _, run, status⟩ := paired _ _ _ _ _ _ dec sent
  obtain ⟨measured, read, size, wire⟩ := handler_ok dec run status
  rw [wire, codec _ _ size] at accepted; cases accepted
  refine ⟨nonce, u, v, (exchange_iff ..).mpr ⟨?_, read, size⟩⟩; dsimp only; rwa [same]

/-- Every successful estimate lookup in a controller batch can be
projected at the captured claimant and store scope. -/
public theorem score {offers policy} {clock : IO Nat} {deadline last : Nat}
    {batch : List (Target offers policy)} {s t : World} {cut : Nat}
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
    {d limit now after : Nat} {s t u z w y : World} {nonce bytes : ByteArray}
    (pre : (liftM e.deadline : IO Nat) s = .ok limit u)
    (first : (liftM IO.monoMsNow : IO Nat) u = .ok now z)
    (draw : IO.getRandomBytes 32 z = .ok nonce w)
    (sent : fetch e (min d limit) (encodeRequest nonce sc c) w = .ok bytes y)
    (last : (liftM IO.monoMsNow : IO Nat) y = .ok after t)
    (expired : min d limit ≤ after) :
    ∀ n v, client e k sc c d s ≠ .ok (some n) v := fun n v ok => by
  obtain ⟨_, _, _, _, _, _, _, _, _, a, b, _, _, g, _, f, l, fresh, _⟩ := client_ok ok; simp_all; omega

/-- A prior canonical reply alone, however well formed, supplies no
measurement at a new worker step with an unavailable observer. -/
public theorem old_zero (codec : Roundtrip) (q : Query) (s : World)
    (checked : decodeRequest q.proposal.request.claimant q.scope
      (encodeRequest q.nonce q.scope q.proposal) = .ok q.proposal) :
    let req := encodeRequest q.nonce q.scope q.proposal
    Delivered (fun _ => pure (some 0)) s s q 0 ∧
    decodeReply req (encodeReply req 0) = some 0 ∧
    ¬ Delivered (fun _ => pure none) s s q 0 := by
  have fits : (toString (0 : Nat)).utf8ByteSize ≤ 64 := by
    rw [Nat.toString_eq_repr, Nat.repr_of_lt (by decide), String.utf8ByteSize_singleton]
    exact Nat.le_trans (Char.utf8Size_le_four _) (by decide)
  exact ⟨(exchange_iff ..).mpr ⟨checked, EIO.pure_eq (some 0) s, fits⟩,
    codec _ _ fits, absent (EIO.pure_eq none s)⟩

end Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange

namespace Hydra.Controller.Planning.WorkerLocality.Grpc.Group

open Hydra.Agent.Grpc.Footprint (Call decodeReply encodeReply)
open Hydra.Agent.Grpc.Footprint.Group
open Hydra.Agent.LaunchScope.Preparation
open Hydra.Controller.NamedRealizationConsumer (Route)
open Hydra.Protocol.AuthorityCall
open Hydra.WP Std.WP

local notation "Observer" => Array String → IO (Option Nat)

variable {route : Route} {scope : String} {calls : Array Call}
  {obs : Observer} {s t : World} {n deadline : Nat}

/-- Recover the ordered batch, actual fetch, and surrounding clock reads.
The route and comparison deadlines both apply. -/
public theorem client_ok (ok : observeGroup route scope calls deadline s = .ok (some n) t) :
    0 < route.port ∧ route.port < UInt16.size ∧
    2 ≤ calls.size ∧ calls.size ≤ 256 ∧ (∀ c ∈ calls, c.request.claimant = route.claimant) ∧
    ∃ limit u now z nonce w bytes y after,
      (liftM (endpoint route).deadline : IO Nat) s = .ok limit u ∧
      (liftM IO.monoMsNow : IO Nat) u = .ok now z ∧ now < min deadline limit ∧
      IO.getRandomBytes 32 z = .ok nonce w ∧
      decodeRequest route.claimant scope (encodeRequest nonce scope calls) = .ok calls ∧
      fetch (endpoint route) (min deadline limit) (encodeRequest nonce scope calls) w = .ok bytes y ∧
      (liftM IO.monoMsNow : IO Nat) y = .ok after t ∧ after < min deadline limit ∧
      decodeReply (encodeRequest nonce scope calls) bytes = some n := by
  unfold observeGroup client at ok; apply Triple.of_ok ok
  set_option experimental.vcgen true in vcgen <;> subst_vars
  all_goals first | contradiction | (rename_i h; cases h) |
    (have hport := ‹0 < route.port ∧ route.port < UInt16.size›
     rename_i htimely hearly hdec hsent hmiss
     simp only [Array.all_eq_true_iff_forall_mem, beq_iff_eq] at hearly
     first | exact hport.1 | exact hport.2 | exact hearly.1 | exact hearly.2.1 |
       exact ⟨_, _, _, _, _, _, _, _, _, BaseIO.toEIO_eq_ok.mpr (by assumption),
         BaseIO.toEIO_eq_ok.mpr (by assumption), hearly.2.2.1, by assumption, hdec, hsent,
         BaseIO.toEIO_eq_ok.mpr (by assumption), htimely, hmiss⟩)
  · rename_i h _ _ _ hmem; exact beq_iff_eq.mp (Array.all_eq_true_iff_forall_mem.mp h.2.2.2 _ ⟨hmem⟩)

/-- An unsupported method or consistently failing transport leaves the
group unknown. The client does not substitute a numeric answer. -/
public theorem unsupported
    (missing : ∀ limit nonce u bytes v,
      fetch (endpoint route) limit (encodeRequest nonce scope calls) u ≠ .ok bytes v) :
    ∃ finish, observeGroup route scope calls deadline s = .ok none finish := by
  cases result : observeGroup route scope calls deadline s with
  | ok answer finish =>
    cases answer with
    | none => exact ⟨finish, rfl⟩
    | some => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sent, _⟩ := client_ok result; exact (missing _ _ _ _ _ sent).elim
  | error =>
    unfold observeGroup at result; split at result
    case isFalse => exfalso; apply Triple.of_error result; set_option experimental.vcgen true in vcgen
    unfold client at result; change (tryCatch _ _ : IO (Option Nat)) s = _ at result
    exfalso; apply Triple.of_error result; set_option experimental.vcgen true in vcgen

/-- Invert an OK handler on the very request checked by the caller. Even
zero requires an explicit count from the worker-side callback. -/
public theorem handler_ok {k : UInt64} {scope : String} {obs : Observer}
    {request reply : ByteArray} {status : _root_.Grpc.Status} {s t : World} {c : Array Call}
    (dec : decodeRequest k scope request = .ok c)
    (run : handle k scope obs request s = .ok (reply, status) t)
    (good : status.code = .ok) :
    ∃ measured, obs (c.map (·.request.descriptor)) s = .ok (some measured) t ∧
      (toString measured).utf8ByteSize ≤ 64 ∧ reply = encodeReply request measured := by
  unfold handle at run; rw [dec] at run
  apply Triple.of_ok run
  set_option experimental.vcgen true in vcgen <;> subst_vars
  all_goals first
    | (cases ‹(ByteArray.empty, _) = (reply, status)›; cases good)
    | (cases ‹Except.ok _ = Except.ok (some _)›
       cases ‹(encodeReply request _, _) = (reply, status)›
       exact ⟨_, by assumption, by assumption, rfl⟩)

/-- At the decoded message boundary, an OK response requires exactly
one request and a count returned by the observer on its descriptors. -/
public theorem dispatch_ok {k : UInt64} {scope : String}
    {messages : Array ByteArray} {reply : ByteArray} {status : _root_.Grpc.Status}
    (run : Hydra.Transport.Grpc.oneRequest (handle k scope obs) messages s = .ok (reply, status) t)
    (good : status.code = .ok) :
    ∃ request calls measured, messages = #[request] ∧
      decodeRequest k scope request = .ok calls ∧
      obs (calls.map (·.request.descriptor)) s = .ok (some measured) t ∧
      (toString measured).utf8ByteSize ≤ 64 ∧ reply = encodeReply request measured := by
  obtain ⟨request, rfl, handled⟩ := Hydra.Transport.Grpc.oneRequest_ok run good
  cases decoded : decodeRequest k scope request with
  | error => unfold handle at handled; rw [decoded] at handled; cases (EIO.pure_ok handled).1; cases good
  | ok calls => obtain ⟨measured, observed⟩ := handler_ok decoded handled good; exact ⟨request, calls, measured, rfl, decoded, observed⟩

/-- Retain every proposal even when several map to one derivation. -/
public structure Query where
  /-- Worker provisioned on the route. -/
  claimant : UInt64
  /-- Store incarnation expected by the caller. -/
  scope : String
  /-- Challenge drawn for this invocation. -/
  nonce : ByteArray
  /-- Complete ordered grant proposals. -/
  calls : Array Call

/-- The observer is invoked on the exact descriptor projection. -/
public def answers (obs : Observer) (s t : World) (q : Query) (n : Nat) : Prop :=
  decodeRequest q.claimant q.scope (encodeRequest q.nonce q.scope q.calls) = .ok q.calls ∧
  obs (q.calls.map (·.request.descriptor)) s = .ok (some n) t ∧ (toString n).utf8ByteSize ≤ 64

/-- Complete the projected endpoints, leaving a response attributed to
the supplied query, independently of the previous service cell. -/
public def Delivered (obs : Observer) (s t : World) (sent heard : Query) (n : Nat) : Prop :=
  sent = heard ∧ Hydra.Protocol.AuthorityCall.Delivered (answers obs s t) sent n

/-- No change to proposal order is possible, even if every descriptor
and the reported number would be unchanged. -/
public theorem exchange_iff {sent heard : Query} :
    Delivered obs s t sent heard n ↔ sent = heard ∧ answers obs s t sent n :=
  and_congr_right fun _ => Hydra.Protocol.AuthorityCall.delivered_iff

/-- A failed or absent callback cannot support even a zero answer. -/
public theorem unavailable {sent heard : Query}
    (missing : ∀ value, obs (sent.calls.map (·.request.descriptor)) s ≠ .ok (some value) t) :
    ¬ Delivered obs s t sent heard n :=
  fun ok => missing n (exchange_iff.mp ok).2.2.1

/-- For each successful body the pinned service ran the grouped handler
on these exact bytes. This is a deployment assumption about delivery. -/
public def Paired (route : Route) (scope : String) (obs : Observer) : Prop :=
  ∀ limit request u v reply batch, decodeRequest route.claimant scope request = .ok batch →
    fetch (endpoint route) limit request u = .ok reply v →
    ∃ p q status, handle route.claimant scope obs request p = .ok (reply, status) q ∧
      status.code = .ok

/-- The ordered descriptors select a single profile before the worker
queries its configured source and target for the group of roots. -/
public theorem measured {nix : System.FilePath} {profiles : Std.HashMap String ProvisionedScope}
    (codec : Exchange.Roundtrip) (paired : Paired route scope (footprintGroup nix profiles))
    (ok : observeGroup route scope calls deadline s = .ok (some n) t) :
    ∃ nonce u v selected worker first,
      (let q : Query := ⟨route.claimant, scope, nonce, calls⟩
       Delivered (footprintGroup nix profiles) u v q q n) ∧
      (calls.map (·.request.descriptor)).mapM (footprintSelection profiles) = some selected ∧
      selected[0]? = some (worker, first) ∧
      (∀ x ∈ selected, x.2.profile = first.profile) ∧
      Hydra.Store.DerivationFootprint.estimateGroup nix (worker.cache.getD worker.launch.origin)
        worker.launch.target worker.launch.storeDir (selected.map (·.2.derivationPath)) u =
          .ok (some n) v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, nonce, _, _, _, _, _, _, _, _, dec, sent, _, _, accepted⟩ := client_ok ok
  obtain ⟨u, v, _, run, status⟩ := paired _ _ _ _ _ _ dec sent
  obtain ⟨value, read, size, wire⟩ := handler_ok dec run status
  rw [wire, codec _ _ size] at accepted; cases accepted
  have invoked := read; unfold footprintGroup at read; apply Triple.of_ok read
  set_option experimental.vcgen true in vcgen <;> subst_vars
  all_goals first | contradiction |
    (rename_i hsame _ hest; simp only [Array.all_eq_true_iff_forall_mem, beq_iff_eq] at hsame
     exact ⟨nonce, _, _, _, _, _, exchange_iff.mpr ⟨rfl, dec, invoked, size⟩, by assumption, by assumption, hsame, hest⟩)

end Hydra.Controller.Planning.WorkerLocality.Grpc.Group
