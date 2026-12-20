module

public import HydraWorkerSession.Protocol.WorkerControl.Joint
public import HydraFoundationProof.WP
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

variable {s t : World} {cache : Cache}

/-- A successful lookup returns the first exact dispatch and evidence
match. An earlier match shadows every later one, even an empty trace. -/
public theorem lookup_iff {h : DispatchHandle} {e : Evidence} {rows : Array Store.Realization.Activity} :
    cache.lookup h e s = .ok (some rows) t ↔
      ∃ before after, cache.snapshot s = .ok (before ++ ⟨h, e, rows⟩ :: after) t ∧
        ∀ a ∈ before, ¬ (a.handle = h ∧ a.evidence = e) := by
  unfold Cache.lookup
  constructor
  · intro run
    obtain ⟨entries, u, snap, returned⟩ := EIO.bind_ok run
    obtain ⟨found, rfl⟩ := EIO.pure_ok returned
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
    exact EIO.pure_eq (some rows) t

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

private theorem client_ok {endpoint : Transport.Grpc.Endpoint} {deadline : Nat}
    (ok : client endpoint deadline q s = .ok (some rows) t) :
    ∃ before u reply v after,
      (liftM IO.monoMsNow : IO Nat) s = .ok before u ∧ before < deadline ∧
      fetch endpoint deadline (encodeRequest q) u = .ok reply v ∧
      candidate reply = some (q, rows) ∧
      (liftM IO.monoMsNow : IO Nat) v = .ok after t ∧ after < deadline := by
  unfold client at ok
  obtain ⟨before, u, hFirst, ok⟩ := OptionT.bind_some ok
  have first := OptionT.lift_some hFirst
  obtain ⟨_, u', g1, ok⟩ := OptionT.bind_some ok
  obtain ⟨early, rfl⟩ := OptionT.guard_some g1
  obtain ⟨answer, v, delivered, ok⟩ := OptionT.bind_some ok
  obtain ⟨after, z, hLast, ok⟩ := OptionT.bind_some ok
  have last := OptionT.lift_some hLast
  obtain ⟨_, z', g2, ok⟩ := OptionT.bind_some ok
  obtain ⟨timely, rfl⟩ := OptionT.guard_some g2
  obtain ⟨hrow, rfl⟩ := EIO.pure_ok ok
  cases Option.some.inj hrow
  unfold read at delivered
  obtain ⟨out, a, hRaw, heard⟩ := OptionT.bind_some delivered
  have raw := EIO.lift_BaseIO_ok (OptionT.lift_some hRaw)
  cases out with
  | error => cases (OptionT.pure_some heard).1
  | ok reply =>
    obtain ⟨accepted, rfl⟩ := OptionT.pure_some heard
    exact ⟨_, _, _, _, _, first, early, EIO.toBaseIO_eq_ok.mp raw, decode_iff.mp accepted, last, timely⟩

variable {identity : Option String} {authority : RouteAuthority} {allowed : String → Bool}

/-- Positive authorization followed by this worker's actual cache read. -/
public def Answers (identity : Option String) (authority : RouteAuthority) (allowed : String → Bool)
    (cache : Cache) (s t : World) (q : Query) (rows : Rows) : Prop :=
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
    obtain ⟨heq, _⟩ := EIO.pure_ok handled
    cases heq
    cases ok
  rename_i q
  dsimp only at handled
  obtain ⟨res, t', hAuth, rest⟩ := EIO.bind_ok handled
  cases res with
  | none =>
    obtain ⟨heq, _⟩ := EIO.pure_ok rest
    cases heq
    cases ok
  | some body =>
    obtain ⟨heq, rfl⟩ := EIO.pure_ok rest
    cases heq
    unfold handleAuthorized at hAuth
    obtain ⟨out, u, hRaw, rest0⟩ := OptionT.bind_some hAuth
    have observed := EIO.lift_BaseIO_ok (OptionT.lift_some hRaw)
    cases out with
    | error => cases (OptionT.pure_some rest0).1
    | ok state =>
      have observed := EIO.toBaseIO_eq_ok.mp observed
      obtain ⟨history, activation⟩ := state
      dsimp only at rest0
      obtain ⟨_, u', g1, rest1⟩ := OptionT.bind_some rest0
      obtain ⟨valid, rfl⟩ := OptionT.guard_some g1
      obtain ⟨permit, profile⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨pin, access⟩ := ReservationScope.permitsWorker_iff.mp permit
      cases activation with
      | none => exact absurd (by simpa [ReservationScope.permits] using access) (nonempty_scope decoded)
      | some scope =>
        obtain ⟨rfl, claimant⟩ := ReservationScope.permits_scoped_iff.mp access
        obtain ⟨answer, v, hCall, tail⟩ := OptionT.bind_some rest1
        have lookup := EIO.lift_BaseIO_ok (OptionT.lift_some hCall)
        cases answer with
        | error => cases (OptionT.pure_some tail).1
        | ok found =>
          have lookup := EIO.toBaseIO_eq_ok.mp lookup
          cases found with
          | none => cases (EIO.pure_ok tail).1
          | some items =>
            obtain ⟨_, v', g2, tail⟩ := OptionT.bind_some tail
            obtain ⟨encodable, rfl⟩ := OptionT.guard_some g2
            obtain ⟨_, v'', g3, tail⟩ := OptionT.bind_some tail
            obtain ⟨_, rfl⟩ := OptionT.guard_some g3
            obtain ⟨heq1, rfl⟩ := EIO.pure_ok tail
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
    (cache : Cache) (s t a b : World) : Prop :=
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
    (cache : Cache) (a b : World) (reply : ByteArray) (sent heard : Query) (result : Rows) : Prop :=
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
    {a b : World} (codec : Faithful q rows)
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
