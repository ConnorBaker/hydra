module

public import HydraSystemLaws.Queue.Planning.WorkerLocality.Grpc.Exchange
public import HydraWorkerRpc.Grpc.Footprint.Group
public import HydraNixExecution.LaunchScope.Footprint
import all HydraWorkerRpc.Grpc.Footprint.Group
import all HydraQueueRpc.Planning.WorkerLocality
import all HydraSystemLaws.Queue.Planning.WorkerLocality.Grpc.Exchange
import all HydraNixExecution.LaunchScope.Footprint
import HydraFoundationProof.WP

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

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Observer" => Array String → IO (Option Nat)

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

variable {route : Route} {scope : String} {calls : Array Call}
  {obs : Observer} {s t : Token} {n deadline : Nat}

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
  unfold observeGroup at ok
  split at ok
  case isFalse => cases (eio_pure_ok ok).1
  rename_i port
  unfold client at ok
  change (tryCatch _ _ : IO (Option Nat)) s = _ at ok
  rcases tryCatch_ok ok with raw | ⟨_, _, _, hCatch⟩
  swap
  · cases (eio_pure_ok hCatch).1
  obtain ⟨limit, u, pre, h⟩ := eio_bind_ok raw
  dsimp only at h
  obtain ⟨now, z, first, h⟩ := eio_bind_ok h
  split at h
  case isFalse => cases (eio_pure_ok h).1
  rename_i early
  obtain ⟨nonce, w, draw, h⟩ := eio_bind_ok h
  cases dec : decodeRequest route.claimant scope (encodeRequest nonce scope calls) with
  | error => rw [dec] at h; cases (eio_pure_ok h).1
  | ok decoded =>
    rw [dec] at h
    dsimp only at h
    split at h
    case isFalse => cases (eio_pure_ok h).1
    subst decoded
    obtain ⟨bytes, y, sent, h⟩ := eio_bind_ok h
    obtain ⟨after, r, last, h⟩ := eio_bind_ok h
    split at h
    case isFalse => cases (eio_pure_ok h).1
    rename_i timely
    simp only [Array.all_eq_true_iff_forall_mem, beq_iff_eq] at early
    obtain ⟨accepted, rfl⟩ := eio_pure_ok h
    exact ⟨port.1, port.2, early.1, early.2.1, early.2.2.2, limit, u, now, z, nonce,
      w, bytes, y, after, pre, first, early.2.2.1, draw, dec, sent, last, timely, accepted⟩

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
    {request reply : ByteArray} {status : _root_.Grpc.Status} {s t : Token} {c : Array Call}
    (dec : decodeRequest k scope request = .ok c)
    (run : handle k scope obs request s = .ok (reply, status) t)
    (good : status.code = .ok) :
    ∃ measured, obs (c.map (·.request.descriptor)) s = .ok (some measured) t ∧
      (toString measured).utf8ByteSize ≤ 64 ∧ reply = encodeReply request measured := by
  unfold handle at run
  rw [dec] at run
  dsimp only at run
  obtain ⟨out, u, raw, rest⟩ := eio_bind_ok run
  let act := obs (c.map (·.request.descriptor))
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
    cases (eio_pure_ok handled).1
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
public def answers (obs : Observer) (s t : Token) (q : Query) (n : Nat) : Prop :=
  decodeRequest q.claimant q.scope (encodeRequest q.nonce q.scope q.calls) = .ok q.calls ∧
  obs (q.calls.map (·.request.descriptor)) s = .ok (some n) t ∧ (toString n).utf8ByteSize ≤ 64

/-- Complete the projected endpoints, leaving a response attributed to
the supplied query, independently of the previous service cell. -/
public def Delivered (obs : Observer) (s t : Token) (sent heard : Query) (n : Nat) : Prop :=
  ∀ old : Value Query Nat, ∃ events final,
    serviceLts.MTr (initial (answers obs s t) sent old) events final ∧
    (∀ role, final.net role = .nil) ∧ final.store .client () = .response heard n

/-- No change to proposal order is possible, even if every descriptor
and the reported number would be unchanged. -/
public theorem exchange_iff {sent heard : Query} :
    Delivered obs s t sent heard n ↔ sent = heard ∧ answers obs s t sent n := by
  constructor
  · intro delivered
    obtain ⟨_, _, path, done, read⟩ := delivered (.request sent)
    obtain ⟨_, _, stored, _, measured⟩ := service_completed_trace path done
    cases stored.symm.trans read
    exact ⟨rfl, measured⟩
  · rintro ⟨rfl, measured⟩ old
    obtain ⟨final, path, heard, done⟩ := service_trace measured old
    exact ⟨_, final, path, done, heard⟩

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
  split at read
  case isFalse => cases (eio_pure_ok read).1
  cases found : (calls.map (·.request.descriptor)).mapM (footprintSelection profiles) with
  | none => rw [found] at read; cases (eio_pure_ok read).1
  | some selected =>
    rw [found] at read
    dsimp only at read
    cases head : selected[0]? with
    | none => rw [head] at read; cases (eio_pure_ok read).1
    | some row =>
      obtain ⟨worker, first⟩ := row
      rw [head] at read
      dsimp only at read
      split at read
      case isFalse => cases (eio_pure_ok read).1
      rename_i same
      simp only [Array.all_eq_true_iff_forall_mem, beq_iff_eq] at same
      exact ⟨nonce, u, v, selected, worker, first, exchange_iff.mpr ⟨rfl, dec, invoked, size⟩,
        rfl, head, same, read⟩

end Hydra.Controller.Planning.WorkerLocality.Grpc.Group
