module

import HydraFoundationProof.WP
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

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {q other bytes : ByteArray} {route : NamedAuthority.Route}
  {pinned : Option String} {authority : RouteAuthority} {s t : Token}

/-- Even on the same route, a different encoded attempt cannot reuse the receipt. -/
public theorem accepted_unique (first : accepts q bytes) (second : accepts other bytes) : q = other := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at first second
  exact Option.some.inj (first.1.1.2.symm.trans second.1.1.2)

/-- The successful service actions of the registered handler. -/
public def Answers (pinned : Option String) (authority : RouteAuthority) (s t : Token)
    (request reply : ByteArray) : Prop :=
  ∃ status, handle pinned authority request s = .ok (reply, status) t ∧ status.code = .ok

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

private theorem eio_throw_absurd {α : Type} {e : IO.Error} {a : α} {s t : Token}
    (h : (throw e : IO α) s = .ok a t) : False :=
  Triple.of_ok (show (MonadExceptOf.throw e : EIO IO.Error α) s = .ok a t from h)
    (Triple.intro fun u _ =>
      (Spec.throw_EIO (ε := IO.Error) (α := α) e
        (fun r v => r = a → v = t → False) (fun _ _ => True)).le_wp u trivial)

private theorem lift_toBaseIO_of_ok {α : Type} {x : IO α} {a : α} {s t : Token}
    (hx : x s = .ok a t) :
    (liftM x.toBaseIO : IO (Except IO.Error α)) s = .ok (.ok a) t := by
  apply Triple.ok_of (Triple.intro fun w hw => ?_)
  rw [hw]
  exact (Spec.monadLift_BaseIO_EIO (ε := IO.Error) x.toBaseIO
    (fun r u => r = .ok a ∧ u = t) (fun _ _ => False)).le_wp s
    ((Spec.toBaseIO_EIO x (fun r u => r = .ok a ∧ u = t) estack⟨⟩).le_wp s
      (by rw [EIO.wp_apply_eq, hx]; exact ⟨rfl, rfl⟩))

private theorem eio_tryCatch_ok {α : Type} {x : IO α} {h : IO.Error → IO α}
    {a : α} {s t : Token} (ok : tryCatch x h s = .ok a t) :
    x s = .ok a t ∨ ∃ e u, x s = .error e u ∧ h e u = .ok a t := by
  have hwp := (Spec.tryCatch_MonadExcept_EIO x h
    (fun r v => r = a → v = t → x s = .ok a t ∨ ∃ e u, x s = .error e u ∧ h e u = .ok a t)
    (fun _ _ => True)).le_wp s (by
      rw [EIO.wp_apply_eq]
      cases hx : x s with
      | ok r v => intro hr hv; subst hr hv; exact .inl rfl
      | error e u =>
        dsimp only
        rw [EIO.wp_apply_eq]
        cases hh : h e u with
        | ok r v => intro hr hv; subst hr hv; exact .inr ⟨e, u, rfl, hh⟩
        | error => trivial)
  rw [EIO.wp_apply_eq, ok] at hwp
  exact hwp rfl rfl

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

private theorem observed (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
    (answer : Answers pinned authority s t q bytes) :
    q.size ≤ 256 ∧ pinned = some route.history ∧ authority.claimant = route.claimant ∧
    authority.read s = .ok (route.history, some route.scope) t ∧ bytes = receipt q := by
  obtain ⟨status, handled, ok⟩ := answer
  unfold handle at handled
  split at handled
  case isFalse => cases (eio_pure_ok handled).1; cases ok
  refine ⟨by assumption, ?_⟩
  rw [decoded] at handled
  dsimp only at handled
  obtain ⟨res, t', hAuth, rest⟩ := eio_bind_ok handled
  cases res with
  | none => cases (eio_pure_ok rest).1; cases ok
  | some body =>
    obtain ⟨heq, rfl⟩ := eio_pure_ok rest
    cases heq
    unfold handleAuthorized at hAuth
    obtain ⟨_, s', g1, hAuth⟩ := optionT_bind_some hAuth
    obtain ⟨_, rfl⟩ := optionT_guard_some g1
    obtain ⟨out, u, hRaw, rest0⟩ := optionT_bind_some hAuth
    have seen := lift_toBaseIO_inv (optionT_lift_some hRaw)
    cases out with
    | error => cases (eio_pure_ok rest0).1
    | ok state =>
      dsimp only at rest0
      obtain ⟨_, u', g2, rest1⟩ := optionT_bind_some rest0
      obtain ⟨valid, rfl⟩ := optionT_guard_some g2
      obtain ⟨pin, claimant, rfl⟩ := matchesRoute_iff.mp valid
      obtain ⟨heq1, rfl⟩ := eio_pure_ok rest1
      cases heq1
      exact ⟨pin, claimant, seen, rfl⟩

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
  obtain ⟨reply, trace⟩ := AuthorityCall.projected_iff.mp service
  obtain ⟨eq, answer⟩ := RequestReply.accepted_trace trace
  cases eq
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
  have caller := RequestReply.response_trace
    (accepts := fun request reply => accepts request reply = true) accepted
  refine ⟨caller, ?_, ?_⟩
  · intro service
    have read := (projected_read decoded caller service).2.2.2.2.1
    obtain ⟨heq, _⟩ := eio_pure_ok read
    cases heq
    exact different rfl
  · intro service
    exact False.elim (eio_throw_absurd (projected_read decoded caller service).2.2.2.2.1)

private theorem optionT_bind_of_some {α β : Type} (x : OptionT IO α) (k : α → OptionT IO β)
    {a : α} {s m : Token} (hx : x.run s = .ok (some a) m) :
    (x >>= k).run s = (k a).run m :=
  EIO.bind_of_ok _ hx

private theorem optionT_lift_of_ok {α : Type} {x : IO α} {a : α} {s t : Token}
    (h : x s = .ok a t) : (OptionT.lift x).run s = .ok (some a) t := by
  rw [show (OptionT.lift x).run s = (x >>= fun a => pure (some a)) s from rfl, EIO.bind_of_ok _ h]
  exact eio_pure (some a) t

/-- A matching read can realize the accepted trace from any service cell. -/
public theorem matching_read (decoded : NamedAuthority.Grpc.decodeRequest q = .ok (route, .verify))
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
  simp only [decoded]
  rw [EIO.bind_of_ok _ (x := (handleAuthorized (some route.history) authority route q).run) (a := some (receipt q)) ?_]
  · exact eio_pure _ t
  unfold handleAuthorized
  rw [optionT_bind_of_some _ _ (by simp only [guard, claimant, BEq.rfl, Bool.true_and, ↓reduceIte]; exact eio_pure (some ()) s)]
  rw [optionT_bind_of_some _ _ (optionT_lift_of_ok (lift_toBaseIO_of_ok read))]
  dsimp only
  rw [optionT_bind_of_some _ _ (by simp only [guard, matchesRoute, claimant, BEq.rfl, Bool.true_and, ↓reduceIte]; exact eio_pure (some ()) t)]
  exact eio_pure (some (receipt q)) t

private theorem runBoolCheck_ok {action : OptionT IO Unit}
    (ok : runBoolCheck action s = .ok true t) :
    action.run s = .ok (some ()) t := by
  unfold runBoolCheck at ok
  rcases eio_tryCatch_ok ok with hok | ⟨_, _, _, hcatch⟩
  · obtain ⟨res, u, ha, hp⟩ := eio_bind_ok hok
    cases res with
    | none => cases (eio_pure_ok hp).1
    | some u' =>
      obtain ⟨_, rfl⟩ := eio_pure_ok hp
      exact ha
  · cases (eio_pure_ok hcatch).1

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
  unfold client at ok
  have run := runBoolCheck_ok ok
  obtain ⟨deadline, u, hStart, run⟩ := optionT_bind_some run
  have start := optionT_lift_some hStart
  obtain ⟨nonce, v, hDraw, run⟩ := optionT_bind_some run
  have draw := optionT_lift_some hDraw
  unfold checkChallenge at run
  let q := NamedAuthority.Grpc.encodeRequest nonce route .verify
  cases checked : NamedAuthority.Grpc.decodeRequest q with
  | error =>
    rw [checked] at run
    change (pure none : IO (Option Unit)) v = .ok (some ()) t at run
    cases (eio_pure_ok run).1
  | ok pair =>
    obtain ⟨decoded, command⟩ := pair
    rw [checked] at run
    cases command <;> try (change (pure none : IO (Option Unit)) v = .ok (some ()) t at run; cases (eio_pure_ok run).1)
    dsimp only at run
    obtain ⟨_, v', g1, run1⟩ := optionT_bind_some run
    obtain ⟨eqRoute, rfl⟩ := optionT_guard_some g1
    subst decoded
    obtain ⟨bytes, w, hSent, run2⟩ := optionT_bind_some run1
    have sent := optionT_lift_some hSent
    unfold callUnary at sent
    rw [Transport.Grpc.UnaryEndpoint.callBodyBefore_eq] at sent
    obtain ⟨_, w', g2, run3⟩ := optionT_bind_some run2
    obtain ⟨accepted, rfl⟩ := optionT_guard_some g2
    obtain ⟨now, t', hClock, run4⟩ := optionT_bind_some run3
    have clock := optionT_lift_some hClock
    obtain ⟨timely, rfl⟩ := optionT_guard_some run4
    exact ⟨_, _, _, _, _, _, _, start, draw, checked, sent, clock, timely,
      RequestReply.response_trace accepted⟩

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
      .ready [.request other, .response bytes] (.accepted bytes) := by
  intro retry
  exact different (accepted_unique (RequestReply.accepted_trace retry).2
    (RequestReply.accepted_trace caller).2)

/-- The registered instance-aware service, including the original route-only requests. -/
public def InstanceAnswers (pinned : Option String) (authority : RouteAuthority)
    (actor : WorkerInstance) (s t : Token) (request reply : ByteArray) : Prop :=
  ∃ status, handleInstance pinned authority actor request s = .ok (reply, status) t ∧ status.code = .ok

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
  unfold handleInstance at handled
  simp only [extended, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at handled
  cases got : instanceCheck actor q <;> rw [got] at handled
  · cases (eio_pure_ok handled).1; cases ok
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
  obtain ⟨⟨bytes, status'⟩, _, original, step⟩ := eio_bind_ok handled
  obtain ⟨heq, rfl⟩ := eio_pure_ok step
  cases heq
  obtain ⟨_, pin, claimant, read, _⟩ := observed decoded ⟨_, original, ok⟩
  exact ⟨rfl, pin, claimant, read⟩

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
  unfold clientInstance at ok
  have run := runBoolCheck_ok ok
  obtain ⟨deadline, u, hStart, run⟩ := optionT_bind_some run
  have start := optionT_lift_some hStart
  obtain ⟨nonce, v, hDraw, run⟩ := optionT_bind_some run
  have draw := optionT_lift_some hDraw
  obtain ⟨_, v', g1, run⟩ := optionT_bind_some run
  obtain ⟨checked, rfl⟩ := optionT_guard_some g1
  let plain := NamedAuthority.Grpc.encodeRequest nonce route .verify
  cases checkedPlain : NamedAuthority.Grpc.decodeRequest plain with
  | error =>
    rw [checkedPlain] at run
    change (pure none : IO (Option Unit)) v = .ok (some ()) t at run
    cases (eio_pure_ok run).1
  | ok pair =>
    obtain ⟨decoded, command⟩ := pair
    rw [checkedPlain] at run
    cases command <;> try (change (pure none : IO (Option Unit)) v = .ok (some ()) t at run; cases (eio_pure_ok run).1)
    dsimp only at run
    obtain ⟨_, v'', g1', run1⟩ := optionT_bind_some run
    obtain ⟨eqRoute, rfl⟩ := optionT_guard_some g1'
    subst decoded
    obtain ⟨bytes, w, hSent, run2⟩ := optionT_bind_some run1
    have sent := optionT_lift_some hSent
    unfold callUnary at sent
    rw [Transport.Grpc.UnaryEndpoint.callBodyBefore_eq] at sent
    obtain ⟨_, w', g2, run3⟩ := optionT_bind_some run2
    obtain ⟨echo, rfl⟩ := optionT_guard_some g2
    obtain ⟨now, t', hClock, run4⟩ := optionT_bind_some run3
    have clock := optionT_lift_some hClock
    obtain ⟨timely, rfl⟩ := optionT_guard_some run4
    exact ⟨_, _, _, _, _, _, _, start, draw, checked.1, checked.2, checkedPlain,
      sent, clock, timely, RequestReply.response_trace (eq_of_beq echo)⟩

end Hydra.Agent.Grpc.RouteCheck
