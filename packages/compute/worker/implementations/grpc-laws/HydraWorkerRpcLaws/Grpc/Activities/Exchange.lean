module

public import HydraWorkerSession.Protocol.WorkerControl.Joint
public import HydraFoundationProof.WP
public import HydraNixExecution.ActivityCache
public import HydraWorkerRpc.Grpc.Activities
public import HydraSessions.JointObservation
public import HydraTransportLaws.Grpc.Unary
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

section
set_option experimental.vcgen true

/-- A successful lookup returns the first exact dispatch and evidence
match. An earlier match shadows every later one, even an empty trace. -/
public theorem lookup_iff {h : DispatchHandle} {e : Evidence} {rows : Array Store.Realization.Activity} :
    cache.lookup h e s = .ok (some rows) t ↔
      ∃ before after, cache.snapshot s = .ok (before ++ ⟨h, e, rows⟩ :: after) t ∧
        ∀ a ∈ before, ¬ (a.handle = h ∧ a.evidence = e) := by
  unfold Cache.lookup
  constructor
  · intro run
    apply Triple.of_ok run; vcgen; subst_vars
    unfold ActivityCache.find at *
    obtain ⟨⟨handle, evidence, result⟩, first, heq⟩ :=
      Option.map_eq_some_iff.mp (by assumption : Option.map _ _ = some rows)
    cases heq; obtain ⟨same, pre, post, rfl, earlier⟩ := List.find?_eq_some_iff_append.mp first
    obtain ⟨rfl, rfl⟩ := decide_eq_true_eq.mp same
    exact ⟨pre, post, ‹_›, by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using earlier⟩
  · rintro ⟨pre, post, snap, earlier⟩
    apply Triple.ok_of
    have found : ActivityCache.find (pre ++ ⟨h, e, rows⟩ :: post) h e = some rows :=
      Option.map_eq_some_iff.mpr ⟨⟨h, e, rows⟩, List.find?_eq_some_iff_append.mpr
        ⟨by simp, pre, post, rfl, by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using earlier⟩, rfl⟩
    vcgen <;> simp_all

end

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

section
set_option experimental.vcgen true

private theorem client_ok {endpoint : Transport.Grpc.Endpoint} {deadline : Nat}
    (ok : client endpoint deadline q s = .ok (some rows) t) :
    ∃ before u reply v after,
      (liftM IO.monoMsNow : IO Nat) s = .ok before u ∧ before < deadline ∧
      fetch endpoint deadline (encodeRequest q) u = .ok reply v ∧
      candidate reply = some (q, rows) ∧
      (liftM IO.monoMsNow : IO Nat) v = .ok after t ∧ after < deadline := by
  unfold client read at ok; change id _; apply Triple.of_OptionT_some ok; vcgen
  repeat cases ‹Unit›
  simp only [OptionT.guard_some_iff, OptionT.lift_some_iff] at *; subst_vars
  rename_i hread _ _ _ clk1 clk2 hlast hfirst
  obtain ⟨hf1, hf2⟩ := hfirst; obtain ⟨hl1, hl2⟩ := hlast; cases hf2; cases hl2
  dsimp only [OptionT.mk, OptionT.run] at hread
  obtain ⟨_ | reply, _, hRaw, heard⟩ := OptionT.bind_some hread
  · cases (OptionT.pure_some heard).1
  obtain ⟨accepted, rfl⟩ := OptionT.pure_some heard
  exact ⟨_, _, reply, _, _, clk1, hf1, EIO.toBaseIO_eq_ok.mp (EIO.lift_BaseIO_ok (OptionT.lift_some hRaw)),
    decode_iff.mp accepted, clk2, hl1⟩

end

variable {identity : Option String} {authority : RouteAuthority} {allowed : String → Bool}

/-- Positive authorization followed by this worker's actual cache read. -/
public def Answers (identity : Option String) (authority : RouteAuthority) (allowed : String → Bool)
    (cache : Cache) (s t : World) (q : Query) (rows : Rows) : Prop :=
  ∃ history u, identity = some history ∧ authority.read s = .ok (history, some q.scope) u ∧
    authority.claimant = q.handle.dispatch.claimant ∧ allowed q.handle.dispatch.descriptor = true ∧
    cache.lookup q.handle q.evidence u = .ok (some rows) t

section
set_option experimental.vcgen true

private theorem handleAuthorized_ok {identity authority allowed q body} (cache : Cache) {s t : World}
    (h : (handleAuthorized identity authority allowed cache.lookup q).run s = .ok (some body) t) :
    ∃ history activation u items,
      identity = some history ∧ authority.read s = .ok (history, activation) u ∧
      ReservationScope.permitsWorker identity (some history) activation authority.claimant
        q.handle.dispatch.claimant q.scope = true ∧
      allowed q.handle.dispatch.descriptor = true ∧
      cache.lookup q.handle q.evidence u = .ok (some items) t ∧
      body = encodeReply q items ∧
      items.all (fun row => row.provider.isNone && row.status.isNone &&
        row.elapsedMs.isNone && row.observedElapsedMs.isNone && !row.subject.isEmpty) = true := by
  change id _; apply Triple.of_OptionT_some h; unfold handleAuthorized; vcgen
  all_goals try (exfalso; exact OptionT.fail_EIO_some_absurd ‹_›)
  repeat cases ‹Unit›
  simp only [OptionT.guard_some_iff, OptionT.lift_some_iff, EIO.lift_BaseIO_eq] at *
  subst_vars; rename_i hlim henc hperm hraw hcall
  simp only [EST.Out.ok.injEq] at hraw hcall; rw [← hperm.2] at hcall
  cases hb1 : EIO.toBaseIO authority.read s; rw [hb1] at hraw
  cases hb2 : EIO.toBaseIO (cache.lookup q.handle q.evidence) _; rw [hb2] at hcall
  have hval := Bool.and_eq_true_iff.mp hperm.1
  exact ⟨_, _, _, _, (ReservationScope.permitsWorker_iff.mp hval.1).1,
    EIO.toBaseIO_eq_ok.mp (hb1 ▸ congrArg₂ ST.Out.mk hraw.1 hraw.2), hval.1, hval.2,
    hlim.2 ▸ henc.2 ▸ EIO.toBaseIO_eq_ok.mp (hb2 ▸ congrArg₂ ST.Out.mk hcall.1 hcall.2),
    rfl, (Bool.and_eq_true_iff.mp henc.1).2⟩

private theorem handler_ok {request : ByteArray} {status : _root_.Grpc.Status}
    (handled : handle identity authority allowed cache.lookup request s = .ok (bytes, status) t)
    (ok : status.code = .ok) :
    ∃ q items, Answers identity authority allowed cache s t q items ∧
      bytes = encodeReply q items ∧
      items.all (fun row => row.provider.isNone && row.status.isNone &&
        row.elapsedMs.isNone && row.observedElapsedMs.isNone && !row.subject.isEmpty) = true := by
  unfold handle at handled; cases decoded : decodeRequest request <;> rw [decoded] at handled
  case none => cases (EIO.pure_ok handled).1; cases ok
  rename_i q; obtain ⟨_ | body, _, hAuth, rest⟩ := EIO.bind_ok handled
  · cases (EIO.pure_ok rest).1; cases ok
  obtain ⟨heq, rfl⟩ := EIO.pure_ok rest; cases heq
  obtain ⟨history, activation, u, items, pin, hraw, permit, profile, hcall, rfl, valid⟩ :=
    handleAuthorized_ok cache hAuth
  have access := (ReservationScope.permitsWorker_iff.mp permit).2
  cases activation with
  | none => exact absurd (by simpa [ReservationScope.permits] using access) (nonempty_scope decoded)
  | some _ =>
    obtain ⟨rfl, claimant⟩ := ReservationScope.permits_scoped_iff.mp access
    exact ⟨q, items, ⟨_, _, pin, hraw, claimant, profile, hcall⟩, rfl, valid⟩

end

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
  · intro ok; obtain ⟨_, _, same, answer, checked⟩ := JointObservation.exchange_iff.mp (ok (.request q))
    exact ⟨same, answer, decode_iff.mp (of_decide_eq_true checked)⟩
  · rintro ⟨rfl, answer, checked⟩ old
    exact JointObservation.exchange_iff.mpr ⟨rfl, rfl, rfl, answer,
      by unfold checks; exact decide_eq_true (decode_iff.mpr checked)⟩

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
  exact ⟨_, _, _, _, _, first, early, call, last, timely, delivered_iff.mpr ⟨rfl, answer, accepted⟩⟩

end Hydra.Agent.Grpc.Activities.Exchange
