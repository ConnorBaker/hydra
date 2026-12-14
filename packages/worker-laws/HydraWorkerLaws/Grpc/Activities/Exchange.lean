import HydraFoundation.EST
import HydraNixExecution.ActivityCache
import HydraWorkerRpc.Grpc.Activities
import HydraSessions.JointObservation

/-! One optional read at an identified worker. The service answers from its
local snapshot. Neither the query nor the snapshot certifies execution. -/

namespace Hydra.Agent.Grpc.Activities.Exchange

open Hydra.Agent.ActivityCache (Cache Entry)
open Hydra.Protocol
open AuthorityCall (Value serviceLts initial)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {s t : Token} {cache : Cache}

/-- A successful lookup returns the first exact dispatch and evidence
match. An earlier match shadows every later one, even an empty trace. -/
theorem lookup_iff {h : DispatchHandle} {e : Evidence} {rows : Array Store.Realization.Activity} :
    cache.lookup h e s = .ok (some rows) t ↔
      ∃ before after, cache.snapshot s = .ok (before ++ ⟨h, e, rows⟩ :: after) t ∧
        ∀ a ∈ before, ¬ (a.handle = h ∧ a.evidence = e) := by
  unfold Cache.lookup
  constructor
  · intro run
    obtain ⟨entries, u, snap, returned⟩ := Hydra.EST.bind_ok.mp run
    change EST.Out.ok _ _ = _ at returned
    obtain ⟨found, rfl⟩ := EST.Out.ok.inj returned
    unfold ActivityCache.find at found
    obtain ⟨⟨handle, evidence, result⟩, first, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨same, pre, post, rfl, earlier⟩ := List.find?_eq_some_iff_append.mp first
    simp only [decide_eq_true_eq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨pre, post, snap, by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using earlier⟩
  · rintro ⟨pre, post, snap, earlier⟩
    refine Hydra.EST.bind_ok.mpr ⟨_, _, snap, ?_⟩
    change EST.Out.ok _ _ = _
    refine congrArg (fun x => EST.Out.ok x t) (Option.map_eq_some_iff.mpr ⟨⟨h, e, rows⟩, ?_, rfl⟩)
    exact List.find?_eq_some_iff_append.mpr ⟨by simp, pre, post, rfl, by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using earlier⟩

variable {q : Query} {rows : Rows} {bytes : ByteArray}

/-- The caller accepts precisely the candidate for this entire request. -/
theorem decode_iff :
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
  obtain ⟨before, u, first, next⟩ := Hydra.EST.bind_ok.mp ok
  split at next
  · cases next
  rename_i early
  obtain ⟨answer, v, delivered, tail⟩ := Hydra.EST.bind_ok.mp next
  obtain ⟨after, z, last, done⟩ := Hydra.EST.bind_ok.mp tail
  split at done
  · cases done
  rename_i timely
  cases done
  unfold read at delivered
  obtain ⟨out, a, raw, heard⟩ := Hydra.EST.bind_ok.mp delivered
  let act := fetch endpoint deadline (encodeRequest q)
  change EST.Out.ok (act.toBaseIO u).val (act.toBaseIO u).state = _ at raw
  cases sent : act u with
  | error => simp [EIO.toBaseIO, sent] at raw; cases raw.1; cases heard
  | ok reply =>
    simp [EIO.toBaseIO, sent] at raw
    cases raw.1
    cases raw.2
    obtain ⟨accepted, rfl⟩ := EST.Out.ok.inj heard
    exact ⟨_, _, _, _, _, first, Nat.lt_of_not_ge early, sent, decode_iff.mp accepted,
      last, Nat.lt_of_not_ge timely⟩

variable {identity : Option String} {authority : RouteAuthority} {allowed : String → Bool}

/-- Positive authorization followed by this worker's actual cache read. -/
def Answers (identity : Option String) (authority : RouteAuthority) (allowed : String → Bool)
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
  case none => cases handled; cases ok
  rename_i q
  dsimp only at handled
  obtain ⟨out, u, raw, rest⟩ := Hydra.EST.bind_ok.mp handled
  change EST.Out.ok (authority.read.toBaseIO s).val (authority.read.toBaseIO s).state = _ at raw
  cases observed : authority.read s with
  | error => simp [EIO.toBaseIO, observed] at raw; cases raw.1; cases rest; cases ok
  | ok state =>
    simp [EIO.toBaseIO, observed] at raw
    cases raw.1
    cases raw.2
    obtain ⟨history, activation⟩ := state
    dsimp only at rest
    split at rest
    case isFalse => cases rest; cases ok
    rename_i valid
    obtain ⟨permit, profile⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨pin, access⟩ := ReservationScope.permitsWorker_iff.mp permit
    cases activation with
    | none => exact absurd (by simpa [ReservationScope.permits] using access) (nonempty_scope decoded)
    | some scope =>
      obtain ⟨rfl, claimant⟩ := ReservationScope.permits_scoped_iff.mp access
      obtain ⟨answer, v, call, tail⟩ := Hydra.EST.bind_ok.mp rest
      let act := cache.lookup q.handle q.evidence
      change EST.Out.ok (act.toBaseIO u).val (act.toBaseIO u).state = _ at call
      cases lookup : act u with
      | error => simp [EIO.toBaseIO, lookup] at call; cases call.1; cases tail; cases ok
      | ok found =>
        simp [EIO.toBaseIO, lookup] at call
        cases call.1
        cases call.2
        cases found with
        | none => cases tail; cases ok
        | some items =>
          dsimp only at tail
          split at tail
          case isFalse => cases tail; cases ok
          rename_i encodable
          split at tail
          · cases tail; cases ok
          cases tail
          exact ⟨q, items, ⟨_, _, pin, observed, claimant, profile, lookup⟩, rfl,
            (Bool.and_eq_true_iff.mp encodable).2⟩

/-- The reply codec preserves the fields carried by the protocol on a
successful decode. Unsupported metadata is excluded by the handler. -/
def Faithful (heard : Query) (result : Rows) : Prop :=
  ∀ (sent : Query) (items : Rows),
    items.all (fun row => row.provider.isNone && row.status.isNone &&
      row.elapsedMs.isNone && row.observedElapsedMs.isNone && !row.subject.isEmpty) = true →
    candidate (encodeReply sent items) = some (heard, result) → sent = heard ∧ items = result

/-- Successful transport on this invocation is attributed to this worker
running the method on the same request and returning the same bytes. -/
def Paired (endpoint : Transport.Grpc.Endpoint) (deadline : Nat) (query : Query)
    (identity : Option String) (authority : RouteAuthority) (allowed : String → Bool)
    (cache : Cache) (s t a b : Token) : Prop :=
  ∀ u v before after reply,
    (liftM IO.monoMsNow : IO Nat) s = .ok before u →
    fetch endpoint deadline (encodeRequest query) u = .ok reply v →
    (liftM IO.monoMsNow : IO Nat) v = .ok after t →
    ∃ status, handle identity authority allowed cache.lookup (encodeRequest query) a =
      .ok (reply, status) b ∧ status.code = .ok

/-- Logical test for the caller's actual decoder. -/
noncomputable def checks (reply : ByteArray) (query : Query) (result : Rows) : Bool := by
  classical exact decide (decodeReply query reply = some result)

/-- Both projected roles terminate on the same query as the accepting caller.
The service relation uses the observed worker calls rather than a reply script. -/
def Delivered (identity : Option String) (authority : RouteAuthority) (allowed : String → Bool)
    (cache : Cache) (a b : Token) (reply : ByteArray) (sent heard : Query) (result : Rows) : Prop :=
  ∀ old : Value Query Rows,
    (∃ final, (serviceLts (Answers identity authority allowed cache a b)).MTr (initial sent old)
        [.com .client .service (.request sent), .com .service .client (.response heard result)] final ∧
      (∀ role, final.net role = .nil) ∧ final.store .client () = .response heard result) ∧
    (RequestReply.caller sent (JointObservation.Accepts (checks reply))).MTr .ready
      [.request sent, .response (heard, result)] (.accepted (heard, result))

/-- An answer to a different dispatch, scope or output cannot complete this read.
Even a delivered empty list needs a positive lookup. -/
theorem delivered_iff {heard : Query} :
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
theorem attributed {endpoint : Transport.Grpc.Endpoint} {deadline : Nat}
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
