module

public import HydraSystemLaws.Queue.Planning.WorkerLocality.Grpc.Exchange
public import HydraWorkerRpc.Grpc.Footprint.Group
public import HydraNixExecution.LaunchScope.Footprint
import all HydraWorkerRpc.Grpc.Footprint.Group
import all HydraSystemLaws.Queue.Planning.WorkerLocality.Grpc.Exchange
import all HydraNixExecution.LaunchScope.Footprint
public import HydraFoundationProof.WP

/-! One grouped footprint exchange. The wire carries the ordered proposals.
Only the worker projects these to descriptors and then to derivation roots.
Service delivery and the bounded reply codec are independent hypotheses. -/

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
  unfold observeGroup client at ok
  apply Triple.of_ok ok
  set_option experimental.vcgen true in vcgen <;> subst_vars
  all_goals
    first
    | contradiction
    | (rename_i h; cases h)
    | (have hport := ‹0 < route.port ∧ route.port < UInt16.size›
       rename_i htimely hearly hdec hsent hmiss
       simp only [Array.all_eq_true_iff_forall_mem, beq_iff_eq] at hearly
       first
       | exact hport.1
       | exact hport.2
       | exact hearly.1
       | exact hearly.2.1
       | exact ⟨_, _, _, _, _, _, _, _, _, BaseIO.toEIO_eq_ok.mpr (by assumption),
           BaseIO.toEIO_eq_ok.mpr (by assumption), hearly.2.2.1, by assumption, hdec, hsent,
           BaseIO.toEIO_eq_ok.mpr (by assumption), htimely, hmiss⟩)
  · rename_i h _ _ _ hmem
    exact beq_iff_eq.mp (Array.all_eq_true_iff_forall_mem.mp h.2.2.2 _ ⟨hmem⟩)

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
    | some n =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sent, _⟩ := client_ok result
      exact (missing _ _ _ _ _ sent).elim
  | error =>
    unfold observeGroup at result
    split at result
    case isFalse =>
      exfalso
      apply Triple.of_error result
      set_option experimental.vcgen true in vcgen
    unfold client at result
    change (tryCatch _ _ : IO (Option Nat)) s = _ at result
    exfalso
    apply Triple.of_error result
    set_option experimental.vcgen true in vcgen

/-- Invert an OK handler on the very request checked by the caller. Even
zero requires an explicit count from the worker-side callback. -/
public theorem handler_ok {k : UInt64} {scope : String} {obs : Observer}
    {request reply : ByteArray} {status : _root_.Grpc.Status} {s t : World} {c : Array Call}
    (dec : decodeRequest k scope request = .ok c)
    (run : handle k scope obs request s = .ok (reply, status) t)
    (good : status.code = .ok) :
    ∃ measured, obs (c.map (·.request.descriptor)) s = .ok (some measured) t ∧
      (toString measured).utf8ByteSize ≤ 64 ∧ reply = encodeReply request measured := by
  unfold handle at run
  rw [dec] at run
  apply Triple.of_ok run
  set_option experimental.vcgen true in vcgen <;> subst_vars
  · cases ‹Except.ok _ = Except.ok (some _)›
    cases ‹(encodeReply request _, _) = (reply, status)›
    exact ⟨_, by assumption, by assumption, rfl⟩
  · cases ‹(ByteArray.empty, _) = (reply, status)›; cases good
  · cases ‹(ByteArray.empty, _) = (reply, status)›; cases good
  · cases ‹(ByteArray.empty, _) = (reply, status)›; cases good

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
  | error =>
    unfold handle at handled
    rw [decoded] at handled
    cases (EIO.pure_ok handled).1
    cases good
  | ok calls =>
    obtain ⟨measured, observed⟩ := handler_ok decoded handled good
    exact ⟨request, calls, measured, rfl, decoded, observed⟩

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
  obtain ⟨_, _, _, _, _, _, _, _, _, nonce, _, _, _, _, _, _, _, _, dec, sent, _, _, accepted⟩ :=
    client_ok ok
  obtain ⟨u, v, _, run, status⟩ := paired _ _ _ _ _ _ dec sent
  obtain ⟨value, read, size, wire⟩ := handler_ok dec run status
  rw [wire, codec _ _ size] at accepted
  cases accepted
  have invoked := read
  unfold footprintGroup at read
  apply Triple.of_ok read
  set_option experimental.vcgen true in vcgen <;> subst_vars
  all_goals
    first
    | contradiction
    | (rename_i hsame _ hest
       simp only [Array.all_eq_true_iff_forall_mem, beq_iff_eq] at hsame
       exact ⟨nonce, _, _, _, _, _, exchange_iff.mpr ⟨rfl, dec, invoked, size⟩,
         by assumption, by assumption, hsame, hest⟩)

end Hydra.Controller.Planning.WorkerLocality.Grpc.Group
