module

public import HydraWorkerSession.Protocol.WorkerControl.Joint
import HydraFoundationProof.WP
public import HydraNixExecution.ActivityCache
public import HydraWorkerRpc.Grpc.Activities
public import HydraSessions.JointObservation
import all HydraNixExecution.ActivityCache
import all HydraWorker.ReservationScope.Core
import all HydraWorkerRpc.Grpc.Activities

/-! One optional read at an identified worker. The service answers from its
local snapshot. Neither the query nor the snapshot certifies execution. -/

namespace Hydra.Agent.Grpc.Activities.Exchange

open Hydra.Agent.ActivityCache (Cache Entry)
open Hydra.Protocol
open AuthorityCall (Value serviceLts initial)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem eio_pure {α : Type} (a : α) (s : Token) :
    (pure a : IO α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

private theorem lift_toBaseIO_inv {α : Type} {x : IO α} {r : Except IO.Error α} {s t : Token}
    (h : (liftM x.toBaseIO : IO (Except IO.Error α)) s = .ok r t) :
    match r with
    | .ok a => x s = .ok a t
    | .error e => x s = .error e t := by
  cases r with
  | ok a =>
    have hwp := (Spec.monadLift_BaseIO_EIO (ε := IO.Error) x.toBaseIO
      (fun r' u => r' = .ok a → u = t → x s = .ok a t) (fun _ _ => True)).le_wp s
      ((Spec.toBaseIO_EIO x (fun r' u => r' = .ok a → u = t → x s = .ok a t) estack⟨⟩).le_wp s
        (by
          rw [EIO.wp_apply_eq]
          cases x s with
          | ok _ _ => intro h1 h2; cases h1; subst h2; rfl
          | error _ _ => intro h1; cases h1))
    change (MonadLift.monadLift x.toBaseIO : IO (Except IO.Error α)) s = .ok (.ok a) t at h
    rw [EIO.wp_apply_eq, h] at hwp
    exact hwp rfl rfl
  | error e =>
    have hwp := (Spec.monadLift_BaseIO_EIO (ε := IO.Error) x.toBaseIO
      (fun r' u => r' = .error e → u = t → x s = .error e t) (fun _ _ => True)).le_wp s
      ((Spec.toBaseIO_EIO x (fun r' u => r' = .error e → u = t → x s = .error e t) estack⟨⟩).le_wp s
        (by
          rw [EIO.wp_apply_eq]
          cases x s with
          | ok _ _ => intro h1; cases h1
          | error _ _ => intro h1 h2; cases h1; subst h2; rfl))
    change (MonadLift.monadLift x.toBaseIO : IO (Except IO.Error α)) s = .ok (.error e) t at h
    rw [EIO.wp_apply_eq, h] at hwp
    exact hwp rfl rfl

variable {s t : Token} {cache : Cache}

/-- A successful lookup returns the first exact dispatch and evidence
match. An earlier match shadows every later one, even an empty trace. -/
public theorem lookup_iff {h : DispatchHandle} {e : Evidence} {rows : Array Store.Realization.Activity} :
    cache.lookup h e s = .ok (some rows) t ↔
      ∃ before after, cache.snapshot s = .ok (before ++ ⟨h, e, rows⟩ :: after) t ∧
        ∀ a ∈ before, ¬ (a.handle = h ∧ a.evidence = e) := by
  unfold Cache.lookup
  constructor
  · intro run
    obtain ⟨entries, u, snap, returned⟩ := eio_bind_ok run
    obtain ⟨found, rfl⟩ := eio_pure_ok returned
    unfold ActivityCache.find at found
    obtain ⟨⟨handle, evidence, result⟩, first, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨same, pre, post, rfl, earlier⟩ := List.find?_eq_some_iff_append.mp first
    simp only [decide_eq_true_eq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨pre, post, snap, by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using earlier⟩
  · rintro ⟨pre, post, snap, earlier⟩
    rw [EIO.bind_of_ok _ snap]
    have found : ActivityCache.find (pre ++ ⟨h, e, rows⟩ :: post) h e = some rows := by
      unfold ActivityCache.find
      refine Option.map_eq_some_iff.mpr ⟨⟨h, e, rows⟩, ?_, rfl⟩
      exact List.find?_eq_some_iff_append.mpr
        ⟨by simp, pre, post, rfl, by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using earlier⟩
    rw [found]
    exact eio_pure (some rows) t

variable {q : Query} {rows : Rows} {bytes : ByteArray}

/-- The caller accepts precisely the candidate for this entire request. -/
public theorem decode_iff :
    decodeReply q bytes = some rows ↔ candidate bytes = some (q, rows) := by
  unfold decodeReply
  cases candidate bytes with
  | none => simp
  | some pair =>
    obtain ⟨other, result⟩ := pair
    by_cases eq : other = q <;> simp [eq]

private theorem nonempty_scope {request : ByteArray} (ok : decodeRequest request = some q) :
    q.scope ≠ "" := by
  unfold decodeRequest at ok
  simp [Option.bind_eq_some_iff, Bind.bind, guard, pure] at ok
  obtain ⟨_, wire, _, valid, _, _, _, _, _, rfl⟩ := ok
  change wire.scope ≠ ""
  intro h
  simp [ReservationScope.valid, h] at valid

private theorem optionT_bind_some {α β : Type} {x : OptionT IO α} {k : α → OptionT IO β}
    {v : β} {s t : Token}
    (ok : (x >>= k).run s = .ok (some v) t) :
    ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t := by
  obtain ⟨res, m, hx, hk⟩ := eio_bind_ok ok
  cases res with
  | none => cases (eio_pure_ok hk).1
  | some a => exact ⟨a, m, hx, hk⟩

private theorem optionT_lift_some {α : Type} {x : IO α} {a : α} {s t : Token}
    (ok : (OptionT.lift x).run s = .ok (some a) t) : x s = .ok a t := by
  obtain ⟨val, m, hx, hp⟩ := eio_bind_ok ok
  obtain ⟨hsome, rfl⟩ := eio_pure_ok hp
  cases hsome
  exact hx

private theorem optionT_guard_some {p : Prop} [Decidable p] {s t : Token}
    (ok : (guard p : OptionT IO Unit).run s = .ok (some ()) t) : p ∧ s = t := by
  by_cases hp : p
  · simp only [guard, hp, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run] at ok
    change (pure (some ()) : IO (Option Unit)) s = .ok (some ()) t at ok
    obtain ⟨_, rfl⟩ := eio_pure_ok ok
    exact ⟨hp, rfl⟩
  · simp only [guard, hp, ↓reduceIte, failure, OptionT.fail, OptionT.mk, OptionT.run] at ok
    change (pure none : IO (Option Unit)) s = .ok (some ()) t at ok
    cases (eio_pure_ok ok).1

private theorem optionT_pure_some {α : Type} {o : Option α} {a : α} {s t : Token}
    (ok : (OptionT.mk (pure o) : OptionT IO α).run s = .ok (some a) t) :
    o = some a ∧ s = t := by
  obtain ⟨hsome, rfl⟩ := eio_pure_ok ok
  exact ⟨hsome, rfl⟩

private theorem client_ok {endpoint : Transport.Grpc.Endpoint} {deadline : Nat}
    (ok : client endpoint deadline q s = .ok (some rows) t) :
    ∃ before u reply v after,
      (liftM IO.monoMsNow : IO Nat) s = .ok before u ∧ before < deadline ∧
      fetch endpoint deadline (encodeRequest q) u = .ok reply v ∧
      candidate reply = some (q, rows) ∧
      (liftM IO.monoMsNow : IO Nat) v = .ok after t ∧ after < deadline := by
  unfold client at ok
  obtain ⟨before, u, hFirst, ok⟩ := optionT_bind_some ok
  have first := optionT_lift_some hFirst
  obtain ⟨_, u', g1, ok⟩ := optionT_bind_some ok
  obtain ⟨early, rfl⟩ := optionT_guard_some g1
  obtain ⟨answer, v, delivered, ok⟩ := optionT_bind_some ok
  obtain ⟨after, z, hLast, ok⟩ := optionT_bind_some ok
  have last := optionT_lift_some hLast
  obtain ⟨_, z', g2, ok⟩ := optionT_bind_some ok
  obtain ⟨timely, rfl⟩ := optionT_guard_some g2
  obtain ⟨hrow, rfl⟩ := eio_pure_ok ok
  cases Option.some.inj hrow
  unfold read at delivered
  obtain ⟨out, a, hRaw, heard⟩ := optionT_bind_some delivered
  have raw := lift_toBaseIO_inv (optionT_lift_some hRaw)
  cases out with
  | error => cases (optionT_pure_some heard).1
  | ok reply =>
    obtain ⟨accepted, rfl⟩ := optionT_pure_some heard
    exact ⟨_, _, _, _, _, first, early, raw, decode_iff.mp accepted, last, timely⟩

variable {identity : Option String} {authority : RouteAuthority} {allowed : String → Bool}

/-- Positive authorization followed by this worker's actual cache read. -/
public def Answers (identity : Option String) (authority : RouteAuthority) (allowed : String → Bool)
    (cache : Cache) (s t : Token) (q : Query) (rows : Rows) : Prop :=
  ∃ history u, identity = some history ∧ authority.read s = .ok (history, some q.scope) u ∧
    authority.claimant = q.handle.dispatch.claimant ∧ allowed q.handle.dispatch.descriptor = true ∧
    cache.lookup q.handle q.evidence u = .ok (some rows) t

private theorem handler_ok {request : ByteArray} {status : _root_.Grpc.Status}
    (handled : handle identity authority allowed cache.lookup request s = .ok (bytes, status) t)
    (ok : status.code = .ok) :
    ∃ q items, Answers identity authority allowed cache s t q items ∧
      bytes = encodeReply q items ∧
      items.all (fun row => row.provider.isNone && row.status.isNone &&
        row.elapsedMs.isNone && row.observedElapsedMs.isNone && !row.subject.isEmpty) = true := by
  unfold handle at handled
  cases decoded : decodeRequest request <;> rw [decoded] at handled
  case none =>
    obtain ⟨heq, _⟩ := eio_pure_ok handled
    cases heq
    cases ok
  rename_i q
  dsimp only at handled
  obtain ⟨res, t', hAuth, rest⟩ := eio_bind_ok handled
  cases res with
  | none =>
    obtain ⟨heq, _⟩ := eio_pure_ok rest
    cases heq
    cases ok
  | some body =>
    obtain ⟨heq, rfl⟩ := eio_pure_ok rest
    cases heq
    unfold handleAuthorized at hAuth
    obtain ⟨out, u, hRaw, rest0⟩ := optionT_bind_some hAuth
    have observed := lift_toBaseIO_inv (optionT_lift_some hRaw)
    cases out with
    | error => cases (optionT_pure_some rest0).1
    | ok state =>
      obtain ⟨history, activation⟩ := state
      dsimp only at rest0
      obtain ⟨_, u', g1, rest1⟩ := optionT_bind_some rest0
      obtain ⟨valid, rfl⟩ := optionT_guard_some g1
      obtain ⟨permit, profile⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨pin, access⟩ := ReservationScope.permitsWorker_iff.mp permit
      cases activation with
      | none => exact absurd (by simpa [ReservationScope.permits] using access) (nonempty_scope decoded)
      | some scope =>
        obtain ⟨rfl, claimant⟩ := ReservationScope.permits_scoped_iff.mp access
        obtain ⟨answer, v, hCall, tail⟩ := optionT_bind_some rest1
        have lookup := lift_toBaseIO_inv (optionT_lift_some hCall)
        cases answer with
        | error => cases (optionT_pure_some tail).1
        | ok found =>
          cases found with
          | none => cases (optionT_pure_some tail).1
          | some items =>
            obtain ⟨_, v', g2, tail⟩ := optionT_bind_some tail
            obtain ⟨encodable, rfl⟩ := optionT_guard_some g2
            obtain ⟨_, v'', g3, tail⟩ := optionT_bind_some tail
            obtain ⟨_, rfl⟩ := optionT_guard_some g3
            obtain ⟨heq1, rfl⟩ := eio_pure_ok tail
            have hbody := Option.some.inj heq1
            exact ⟨q, items, ⟨_, _, pin, observed, claimant, profile, lookup⟩, hbody.symm,
              (Bool.and_eq_true_iff.mp encodable).2⟩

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
    (cache : Cache) (s t a b : Token) : Prop :=
  ∀ u v before after reply,
    (liftM IO.monoMsNow : IO Nat) s = .ok before u →
    fetch endpoint deadline (encodeRequest query) u = .ok reply v →
    (liftM IO.monoMsNow : IO Nat) v = .ok after t →
    ∃ status, handle identity authority allowed cache.lookup (encodeRequest query) a =
      .ok (reply, status) b ∧ status.code = .ok

/-- Logical test for the caller's actual decoder. -/
public noncomputable def checks (reply : ByteArray) (query : Query) (result : Rows) : Bool := by
  classical exact decide (decodeReply query reply = some result)

/-- Both projected roles terminate on the same query as the accepting caller.
The service relation uses the observed worker calls rather than a reply script. -/
public def Delivered (identity : Option String) (authority : RouteAuthority) (allowed : String → Bool)
    (cache : Cache) (a b : Token) (reply : ByteArray) (sent heard : Query) (result : Rows) : Prop :=
  ∀ old : Value Query Rows,
    (∃ final, (serviceLts (Request := Query) (Reply := Rows)).MTr
        (initial (Answers identity authority allowed cache a b) sent old)
        [.com .client .service (.request sent : Value Query Rows),
         .com .service .client (.response heard result : Value Query Rows)] final ∧
      (∀ role, final.net role = .nil) ∧ final.store .client () = .response heard result) ∧
    (RequestReply.caller sent (JointObservation.Accepts (checks reply))).MTr .ready
      [.request sent, .response (heard, result)] (.accepted (heard, result))

/-- An answer to a different dispatch, scope or output cannot complete this read.
Even a delivered empty list needs a positive lookup. -/
public theorem delivered_iff {heard : Query} :
    Delivered identity authority allowed cache s t bytes q heard rows ↔
      heard = q ∧ Answers identity authority allowed cache s t q rows ∧
        candidate bytes = some (q, rows) := by
  classical
  constructor
  · intro ok
    obtain ⟨_, _, same, answer, checked⟩ := JointObservation.exchange_iff.mp (ok (.request q))
    exact ⟨same, answer, decode_iff.mp (of_decide_eq_true checked)⟩
  · rintro ⟨rfl, answer, checked⟩ old
    exact JointObservation.exchange_iff.mpr ⟨rfl, rfl, rfl, answer, by
      unfold checks; exact decide_eq_true (decode_iff.mpr checked)⟩

/-- An optional list actually accepted within the deadline has a projected
exchange for that very list at the paired worker. -/
public theorem attributed {endpoint : Transport.Grpc.Endpoint} {deadline : Nat}
    {a b : Token} (codec : Faithful q rows)
    (paired : Paired endpoint deadline q identity authority allowed cache s t a b)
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
  exact ⟨_, _, _, _, _, first, early, call, last, timely,
    delivered_iff.mpr ⟨rfl, answer, accepted⟩⟩

end Hydra.Agent.Grpc.Activities.Exchange
