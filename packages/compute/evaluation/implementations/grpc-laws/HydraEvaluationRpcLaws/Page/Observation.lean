module

import Batteries.Lean.LawfulMonad
import Init.Internal.Order.While
import HydraFoundationProof.WP
public import HydraEvaluationRpc.Grpc
public import HydraEvaluationLaws.Remote.JournalPrefix
import all HydraEvaluationRpc.Grpc
import all HydraEvaluationRpc.Grpc.Client
import all HydraEvaluationLaws.Remote.JournalPrefix
import all HydraEvaluation.JournalAuthority.Wire
import all HydraEvaluationApi.JournalAuthority
import all HydraEvaluationApi.Journal
import all HydraTransport.Grpc
import all Grpc.Server

/-! An ordinary qualified page returned by the first unary call. A response
does not echo the requested limit or authenticate a serving history. -/

namespace Hydra.Evaluator.Grpc.Page

open PageWire
open scoped Hydra.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Token} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u =>
      rw [Hydra.WP.EIO.bind_of_ok _ hx] at h
      exact ⟨a, u, rfl, h⟩
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ hx] at h
      cases h
  · rintro ⟨a, u, hx, hk⟩
    exact (Hydra.WP.EIO.bind_of_ok _ hx).trans hk

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

private theorem readM_throw_bind {α β : Type} (e : ReadError) (k : α → ReadM β) (env : ReadEnv) :
    (throw e >>= k).run env = Pure.pure (f := IO) (Except.error e) :=
  pure_bind (m := IO) (Except.error e) (ExceptT.bindCont fun x => (k x).run env)

private theorem readM_read_bind {α : Type} (k : ReadEnv → ReadM α) (env : ReadEnv) :
    (read >>= k).run env = (k env).run env :=
  pure_bind (m := IO) (Except.ok env) (ExceptT.bindCont fun x => (k x).run env)

private theorem readerResult {α : Type} (op : IO α) {s t : Token} {r : Except IO.Error α}
    (got : (liftM op.toBaseIO : IO (Except IO.Error α)) s = .ok r t) :
    (∃ e, r = .error e) ∨ ∃ v, r = .ok v ∧ op s = .ok v t := by
  apply Hydra.WP.Triple.of_ok got
  vcgen
  all_goals grind

variable {endpoint : Endpoint} {id : JournalAuthority.Id} {attempt : Journal.Attempt}
  {start limit deadline budget : Nat} {s t u v : Token} {bytes : ByteArray}
  {receipt : JournalAuthority.Receipt id BytesResult}

/-- Exact request for this attempt, cursor and requested row limit. -/
public def request (id : JournalAuthority.Id) (attempt : Journal.Attempt) (start limit : Nat) : ByteArray :=
  ReadMethod.wrap .page id.val (PageWire.encodeRequest attempt start limit)

/-- A first ordinary response, before any resource refusal or range fallback. -/
public def First (endpoint : Endpoint) (id : JournalAuthority.Id) (attempt : Journal.Attempt)
    (start limit : Nat) (s u : Token) (bytes : ByteArray) : Prop :=
  ∃ deadline t, (liftM endpoint.deadline : IO Nat) s = .ok deadline t ∧
    readUnary endpoint deadline ReadMethod.page.qualified (request id attempt start limit)
      (maxPageBytes + ReadMethod.page.allowance) t = .ok (.ok bytes) u

private theorem extracted {echo body}
    (ok : ReadMethod.extract .page id bytes = .ok (echo, body)) :
    bytes = ReadMethod.page.echo id.val body ∧ body.size ≤ maxPageBytes := by
  unfold ReadMethod.extract at ok
  cases h : hydra_evaluator_v1.AuthorityPageReply.decode bytes with
  | error => simp [h, Bind.bind, Except.bind] at ok
  | ok wire =>
    simp only [h, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    split at ok
    · rename_i bound
      cases ok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at bound
      exact ⟨bound.2.symm, bound.1⟩
    · contradiction

private theorem selected {result echo}
    (call : readPageWith endpoint attempt start limit (some id) budget s = .ok (.ok (echo, result)) u)
    (accepted : readPageAtAuthority endpoint id attempt start limit budget s = .ok (.ok receipt) v) :
    u = v ∧ result = receipt.value := by
  unfold readPageAtAuthority at accepted
  obtain ⟨res, u', hCall, rest⟩ := io_bind_ok.mp accepted
  change readPageWith endpoint attempt start limit (some id) budget s = .ok res u' at hCall
  rw [call] at hCall
  cases hCall
  cases echo with
  | none => cases (eio_pure_ok rest).1
  | some label =>
    simp only [ExceptT.bindCont, ExceptT.mk] at rest
    cases checked : JournalAuthority.Wire.checked id label result with
    | error =>
      rw [checked] at rest
      cases (eio_pure_ok rest).1
    | ok r =>
      rw [checked] at rest
      obtain ⟨hr, rfl⟩ := eio_pure_ok rest
      cases hr
      exact ⟨rfl, (JournalAuthority.Wire.checked_value checked).2.symm⟩

/-- Reuse the native envelope and page decoders for the selected request. -/
public def parse (id : JournalAuthority.Id) (attempt : Journal.Attempt) (start limit : Nat)
    (bytes : ByteArray) : Except String BytesResult := do
  let (_, body) ← ReadMethod.extract .page id bytes
  PageWire.decodeReply attempt start limit body

private theorem readM_bind_ok {α β : Type} {env : ReadEnv} {x : ReadM α} {k : α → ReadM β}
    {v : Except ReadError β} {s t : Token}
    (ok : (x >>= k).run env s = .ok v t) :
    (∃ a m, x.run env s = .ok (.ok a) m ∧ (k a).run env m = .ok v t) ∨
      (∃ e, x.run env s = .ok (.error e) t ∧ v = .error e) := by
  obtain ⟨a, m, hx, hk⟩ := io_bind_ok.mp ok
  cases a with
  | ok a' => exact .inl ⟨a', m, hx, hk⟩
  | error e =>
    obtain ⟨rfl, rfl⟩ := eio_pure_ok hk
    exact .inr ⟨e, hx, rfl⟩

private theorem ordinary {echo result}
    (call : readPageWith endpoint attempt start limit (some id) budget s = .ok (.ok (echo, result)) v)
    (served : First endpoint id attempt start limit s u bytes) :
    u = v ∧ bytes = ReadMethod.page.echo id.val (encodeReply attempt start result) ∧
    (encodeReply attempt start result).size ≤ maxPageBytes ∧
    parse id attempt start limit bytes = .ok result := by
  obtain ⟨d, a, clock, first⟩ := served
  unfold request at first
  unfold readPageWith at call
  cases valid : PageWire.validateLimit limit <;> rw [valid] at call
  · cases (eio_pure_ok call).1
  simp only at call
  rw [Hydra.WP.EIO.bind_of_ok _ clock] at call
  obtain ⟨r, b, loop, done⟩ := io_bind_ok.mp call
  change Lean.Loop.forIn (m := IO) _ _ _ _ = _ at loop
  erw [Lean.Loop.forIn_eq_of_monadTail] at loop
  obtain ⟨step, c, body, tail⟩ := io_bind_ok.mp loop
  obtain ⟨reply, w', read, next⟩ := io_bind_ok.mp body
  by_cases hbig : maxRequestBytes < (encodeRequest attempt start limit).size
  · unfold callRead callReadM at read
    rw [ite_eq_left (by simp [hbig]), readM_throw_bind] at read
    obtain ⟨hr, rfl⟩ := eio_pure_ok read
    cases hr
    dsimp only at next
    obtain ⟨hn, rfl⟩ := eio_pure_ok next
    cases hn
    dsimp only at tail
    obtain ⟨ht, rfl⟩ := eio_pure_ok tail
    cases ht
    dsimp only at done
    cases (eio_pure_ok done).1
  · unfold callRead callReadM at read
    rw [ite_eq_right (by simp [hbig])] at read
    dsimp only at read
    rw [readM_read_bind] at read
    dsimp only [ReaderT.run, liftInvalidReply, liftReadIO, ExceptT.mk] at read
    change (ExceptT.run (ReaderT.run (readUnaryM ReadMethod.page.qualified
        (ReadMethod.page.wrap id.val (encodeRequest attempt start limit))
        (maxPageBytes + ReadMethod.page.allowance)) { endpoint := endpoint, deadline := d, authority := some id }) >>=
      ExceptT.bindCont fun bs =>
        Pure.pure (f := IO) ((ReadMethod.extract .page id bs).mapError ReadError.invalidReply)) a = .ok reply w' at read
    rw [show ExceptT.run (ReaderT.run (readUnaryM ReadMethod.page.qualified
        (ReadMethod.page.wrap id.val (encodeRequest attempt start limit))
        (maxPageBytes + ReadMethod.page.allowance)) { endpoint := endpoint, deadline := d, authority := some id }) =
        readUnary endpoint d ReadMethod.page.qualified
          (ReadMethod.page.wrap id.val (encodeRequest attempt start limit))
          (maxPageBytes + ReadMethod.page.allowance) from by
      unfold readUnary readUnaryM
      rw [readM_read_bind, readM_read_bind]
      rfl] at read
    obtain ⟨uReply, w'', hUnary, hExt⟩ := io_bind_ok.mp read
    rw [first] at hUnary
    cases hUnary
    dsimp only [ExceptT.bindCont] at hExt
    cases h : ReadMethod.extract .page id bytes with
    | error =>
      simp [h, Except.mapError] at hExt
      obtain ⟨hx, rfl⟩ := eio_pure_ok hExt
      cases hx
      dsimp only at next
      obtain ⟨hn, rfl⟩ := eio_pure_ok next
      cases hn
      dsimp only at tail
      obtain ⟨ht, rfl⟩ := eio_pure_ok tail
      cases ht
      dsimp only at done
      cases (eio_pure_ok done).1
    | ok pair =>
      obtain ⟨label, payload⟩ := pair
      simp [h, Except.mapError] at hExt
      obtain ⟨hext, rfl⟩ := eio_pure_ok hExt
      cases hext
      obtain ⟨decodedRes, c', hDecRun, hStep⟩ := io_bind_ok.mp next
      unfold decodePageReplyM at hDecRun
      rw [readM_read_bind] at hDecRun
      dsimp only [ReaderT.run] at hDecRun
      unfold liftInvalidReply liftReadIO at hDecRun
      cases dec : PageWire.decodeReply attempt start limit payload <;> rw [dec] at hDecRun
      · rcases readM_bind_ok hDecRun with ⟨_, _, h2, _⟩ | ⟨e, h2, rfl⟩
        · cases (eio_pure_ok h2).1
        · obtain ⟨h2eq, rfl⟩ := eio_pure_ok h2
          cases h2eq
          dsimp only at hStep
          obtain ⟨hs, rfl⟩ := eio_pure_ok hStep
          cases hs
          dsimp only at tail
          obtain ⟨ht, rfl⟩ := eio_pure_ok tail
          cases ht
          dsimp only at done
          cases (eio_pure_ok done).1
      · rename_i decRes
        rcases readM_bind_ok hDecRun with ⟨decRes', u2, h2, hDone⟩ | ⟨e, h2, _⟩
        · obtain ⟨h2eq, rfl⟩ := eio_pure_ok h2
          cases h2eq
          by_cases hCan : ((some id).isSome && encodeReply attempt start decRes != payload) = true
          · simp only [hCan, ↓reduceIte] at hDone
            rcases readM_bind_ok hDone with ⟨_, _, h3, _⟩ | ⟨e, h3, rfl⟩
            · cases (eio_pure_ok h3).1
            · obtain ⟨h3eq, rfl⟩ := eio_pure_ok h3
              cases h3eq
              dsimp only at hStep
              obtain ⟨hs, rfl⟩ := eio_pure_ok hStep
              cases hs
              dsimp only at tail
              obtain ⟨ht, rfl⟩ := eio_pure_ok tail
              cases ht
              dsimp only at done
              cases (eio_pure_ok done).1
          · simp only [hCan, Bool.false_eq_true, ↓reduceIte] at hDone
            obtain ⟨hd, rfl⟩ := eio_pure_ok hDone
            cases hd
            dsimp only at hStep
            obtain ⟨hs, rfl⟩ := eio_pure_ok hStep
            cases hs
            dsimp only at tail
            obtain ⟨ht, rfl⟩ := eio_pure_ok tail
            cases ht
            obtain ⟨hd2, rfl⟩ := eio_pure_ok done
            cases hd2
            simp at hCan
            obtain ⟨same, bound⟩ := extracted h
            rw [hCan]
            refine ⟨rfl, same, bound, ?_⟩
            unfold parse
            rw [h]
            exact dec
        · cases (eio_pure_ok h2).1

/-- For a fixed attempt and start ordinal, when the first unary request
succeeds, the accepted receipt fixes the
whole qualified response body. No request or reply round trip is assumed. -/
public theorem canonical
    (served : First endpoint id attempt start limit s u bytes)
    (accepted : readPageAtAuthority endpoint id attempt start limit budget s = .ok (.ok receipt) v) :
    u = v ∧ bytes = ReadMethod.page.echo id.val (encodeReply attempt start receipt.value) ∧
    (encodeReply attempt start receipt.value).size ≤ maxPageBytes ∧
    parse id attempt start limit bytes = .ok receipt.value := by
  have client := accepted
  unfold readPageAtAuthority at client
  obtain ⟨answer, a, call, rest⟩ := io_bind_ok.mp client
  cases answer with
  | error => cases (eio_pure_ok rest).1
  | ok pair =>
    obtain ⟨echo, result⟩ := pair
    obtain ⟨rfl, rfl⟩ := selected call accepted
    exact ordinary call served

/-- A byte-aware journal read as installed by registerBounded. -/
public abbrev Read := Nat → Journal.Attempt → Nat → Nat → IO (Option BytesResult)

/-- Observe the exact qualified callback installed last by registerBounded.
Routing this physical request and returning its response are external facts. -/
public def Served (base : _root_.Grpc.Server) (read : Read) (server : JournalAuthority.Id)
    (packet bytes : ByteArray) (a b : Token) : Prop :=
  ∃ handler, (registerBounded base read (some server)).methods.back? =
    some ⟨service, ReadMethod.page.qualified, .clientStream handler⟩ ∧
    handler #[packet] a = .ok (bytes, .ok) b

/-- Request codec obligations restricted to this submission. -/
public def RequestCodec (id : JournalAuthority.Id) (attempt : Journal.Attempt) (start limit : Nat) : Prop :=
  ReadMethod.page.unwrap (request id attempt start limit) =
    .ok (id.val, PageWire.encodeRequest attempt start limit) ∧
  decodeRequest (PageWire.encodeRequest attempt start limit) = .ok (attempt, start, limit)

variable {base : _root_.Grpc.Server} {read : Read} {server : JournalAuthority.Id} {a b : Token}

/-- The native callback validates the original observation before fitting
the response. Neither its report count nor its byte size is assumed. -/
public theorem recorded
    (served : Served base read server (request id attempt start limit) bytes a b)
    (codec : RequestCodec id attempt start limit) :
    server = id ∧ ∃ raw bounded,
      read maxPageBytes attempt start limit a = .ok (some raw) b ∧
      validateResult attempt start limit raw = .ok () ∧
      fitReply attempt start raw = .ok bounded ∧
      bytes = ReadMethod.page.echo id.val (encodeReply attempt start bounded) := by
  obtain ⟨handler, installed, run⟩ := served
  delta registerBounded registerRead at installed
  change (Array.push (_ : Array _root_.Grpc.ServiceMethod) _).back? = _ at installed
  rw [Array.back?_push] at installed
  cases installed
  change ((if _ then _ else _) : IO _) a = _ at run
  split at run
  · cases (eio_pure_ok run).1
  erw [codec.1] at run
  simp only at run
  split at run
  case isFalse => cases (eio_pure_ok run).1
  rename_i authority
  have same : server = id := Subtype.ext (beq_iff_eq.mp authority)
  subst server
  obtain ⟨⟨reply, status⟩, t, answer, returned⟩ := io_bind_ok.mp run
  split at answer
  · obtain ⟨ha, _⟩ := eio_pure_ok answer
    cases ha
    simp at returned
    cases (eio_pure_ok returned).1
  erw [codec.2] at answer
  simp only at answer
  obtain ⟨result, u, got, sent⟩ := io_bind_ok.mp answer
  rcases readerResult (read maxPageBytes attempt start limit) got with ⟨_, rfl⟩ | ⟨found, rfl, h⟩
  · dsimp only at sent
    obtain ⟨hs, _⟩ := eio_pure_ok sent
    cases hs
    simp at returned
    cases (eio_pure_ok returned).1
  · cases found with
    | none =>
      dsimp only at sent
      obtain ⟨hs, _⟩ := eio_pure_ok sent
      cases hs
      simp at returned
      cases (eio_pure_ok returned).1
    | some raw =>
      simp only at sent
      cases valid : validateResult attempt start limit raw <;> rw [valid] at sent
      · dsimp only at sent
        obtain ⟨hs, _⟩ := eio_pure_ok sent
        cases hs
        simp at returned
        cases (eio_pure_ok returned).1
      cases fit : fitReply attempt start raw <;> rw [fit] at sent
      · dsimp only at sent
        obtain ⟨hs, _⟩ := eio_pure_ok sent
        cases hs
        simp at returned
        cases (eio_pure_ok returned).1
      simp only at sent
      split at sent
      · obtain ⟨hs, _⟩ := eio_pure_ok sent
        cases hs
        simp at returned
        cases (eio_pure_ok returned).1
      obtain ⟨hs, hu⟩ := eio_pure_ok sent
      subst u
      cases hs
      change ((if _ then _ else _) : IO _) t = _ at returned
      split at returned
      · obtain ⟨hr, rfl⟩ := eio_pure_ok returned
        cases hr
        exact ⟨rfl, _, _, h, valid, fit, rfl⟩
      · cases (eio_pure_ok returned).1
        contradiction

private theorem then_ok {α β ε : Type} {op : Except ε α} {f : α → Except ε β} {r}
    (h : (op >>= f) = .ok r) : ∃ x, f x = .ok r := by
  cases op with
  | error => cases h
  | ok x => exact ⟨x, h⟩

private theorem fitted {raw page} (h : fitReply attempt start raw = .ok (.page page)) :
    ∃ original n, raw = .page original ∧ page = { original with reports := original.reports.extract 0 n } ∧
      (n = 0 → original.reports.isEmpty = true) := by
  cases raw <;> try cases h
  rename_i original
  unfold fitReply at h
  simp only at h
  split at h
  · cases h
  obtain ⟨x, next⟩ := then_ok h
  rcases x with ⟨count, _⟩
  simp only at next
  split at next
  · cases next
  rename_i enough
  cases next
  refine ⟨_, count, rfl, rfl, ?_⟩
  intro empty
  simpa [empty] using enough

/-- A per-response codec obligation. Restrict the round trip to the validated
observation actually returned by this read and its fitted response. -/
public def ReplyCodec (id : JournalAuthority.Id) (attempt : Journal.Attempt) (start limit : Nat)
    (read : Read) (a b : Token) : Prop :=
  ∀ raw bounded, read maxPageBytes attempt start limit a = .ok (some raw) b →
    validateResult attempt start limit raw = .ok () →
    fitReply attempt start raw = .ok bounded →
    parse id attempt start limit (ReadMethod.page.echo id.val (encodeReply attempt start bounded)) =
      .ok bounded

private theorem paired_rows {page : Journal.Page ByteArray ByteArray ByteArray}
    (first : First endpoint id attempt start limit s u bytes)
    (accepted : readPageAtAuthority endpoint id attempt start limit budget s = .ok (.ok receipt) v)
    (returned : receipt.value = .page page)
    (served : Served base read server (request id attempt start limit) bytes a b)
    (req : RequestCodec id attempt start limit)
    (reply : ReplyCodec id attempt start limit read a b) :
    server = id ∧ u = v ∧ ∃ raw n,
      read maxPageBytes attempt start limit a = .ok (some (.page raw)) b ∧
      validateResult attempt start limit (.page raw) = .ok () ∧
      page = { raw with reports := raw.reports.extract 0 n } ∧
      (n = 0 → raw.reports.isEmpty = true) := by
  obtain ⟨state, _, _, parsed⟩ := canonical first accepted
  obtain ⟨label, raw, bounded, reached, valid, fit, body⟩ := recorded served req
  rw [body, reply raw bounded reached valid fit] at parsed
  rw [(Except.ok.inj parsed).trans returned] at fit
  obtain ⟨original, n, rfl, shape⟩ := fitted fit
  exact ⟨label, state, original, n, reached, valid, shape⟩

/-- Given the delivery pairing and codec facts, the first ordinary receipt
is a prefix of the validated callback page, including the same source and
terminal. Authority continuity and the callback's fidelity remain external. -/
public theorem paired {page : Journal.Page ByteArray ByteArray ByteArray}
    (first : First endpoint id attempt start limit s u bytes)
    (accepted : readPageAtAuthority endpoint id attempt start limit budget s = .ok (.ok receipt) v)
    (returned : receipt.value = .page page)
    (served : Served base read server (request id attempt start limit) bytes a b)
    (req : RequestCodec id attempt start limit)
    (reply : ReplyCodec id attempt start limit read a b) :
    server = id ∧ u = v ∧ ∃ raw n,
      read maxPageBytes attempt start limit a = .ok (some (.page raw)) b ∧
      validateResult attempt start limit (.page raw) = .ok () ∧
      page = { raw with reports := raw.reports.extract 0 n } := by
  obtain ⟨same, done, raw, n, got, valid, shape, _⟩ := paired_rows first accepted returned served req reply
  exact ⟨same, done, raw, n, got, valid, shape⟩


private theorem received {page : Journal.Page ByteArray ByteArray ByteArray}
    (got : (readerAtAuthority endpoint id budget).reader.readPage attempt start 1 s =
      .ok (.page page) v) :
    ∃ receipt, readPageAtAuthority endpoint id attempt start 1 budget s = .ok (.ok receipt) v ∧
      receipt.value = .page page := by
  have unwrap (id : JournalAuthority.Id) (op : Journal.Attempt → Nat → Nat →
      IO (JournalAuthority.Receipt id BytesResult)) :
      (JournalAuthority.Wire.ofChecked id op).reader =
        ⟨fun attempt start limit => do return (← op attempt start limit).value⟩ :=
    JournalAuthority.Box.get_wrap (JournalAuthority.readerBox id) _
  unfold readerAtAuthority at got
  rw [unwrap] at got
  obtain ⟨r, t, called, done⟩ := io_bind_ok.mp got
  obtain ⟨same, final⟩ := eio_pure_ok done
  subst t
  unfold readOrThrow at called
  obtain ⟨reply, w, run, out⟩ := io_bind_ok.mp called
  cases reply with
  | ok receipt =>
    obtain ⟨ho, rfl⟩ := eio_pure_ok out
    cases ho
    exact ⟨_, run, same⟩
  | error err => cases err <;> (apply Hydra.WP.Triple.of_ok out; vcgen)

open Remote.PageHistory
local notation "Cut" => Hydra.AuthorityPromotion.State Entry
local notation "Raw" => Journal.Page ByteArray ByteArray ByteArray

private theorem shape_one {raw : Raw} {value : ByteArray}
    (valid : validateResult attempt start 1 (.page raw) = .ok ())
    (single : raw.reports.toList.map (·.report) = [value]) :
    raw.attempt = attempt ∧ raw.start = start ∧ raw.reports = #[⟨start, value⟩] := by
  obtain ⟨r, rows, payload⟩ := List.map_eq_singleton_iff.mp single
  have shape : raw.reports = #[r] := Array.toList_inj.mp rows
  obtain ⟨n,b⟩ := r
  simp [validateResult, shape, Bind.bind, Except.bind] at valid
  split at valid
  · rename_i identity
    have eq : raw.attempt = attempt := identity.1
    by_cases ordinal : n = start
    · change b = value at payload
      exact ⟨eq, identity.2, by rw [shape, ordinal, payload]⟩
    · simp only [ordinal, ↓reduceIte] at valid
      cases valid
  · cases valid

/-- A specific first unary response is paired with the installed callback.
The callback must expose the selected snapshot's payload at this cursor
when present. Its attempt, cursor and returned ordinal are checked by the
protocol. No other read is required to use this snapshot. -/
public def Selected (state : Cut) (endpoint : Endpoint) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (start : Nat) (s t : Token) : Prop :=
  ∃ base read server bytes a b,
    First endpoint id attempt start 1 s t bytes ∧
    Served base read server (request id attempt start 1) bytes a b ∧
    RequestCodec id attempt start 1 ∧ ReplyCodec id attempt start 1 read a b ∧
    ∀ raw : Raw, read maxPageBytes attempt start 1 a = .ok (some (.page raw)) b →
      ∃ snap, Remote.PageHistory.Served state attempt snap ∧ raw.source = snap.source ∧
        raw.reports.toList.map (·.report) = snap.rows[start]?.toList ∧ raw.terminal = snap.terminal

/-- A one-row retry through the checked reader recovers the acknowledged
bytes at that ordinal. The write history and selected serving snapshot
must belong to the same protected cut. The producer can still be open. -/
public theorem acknowledged {state : Cut} {page : Raw} {producer x y source written outcome value}
    (writes : Writes state producer attempt source x written outcome y)
    (stored : written[start]? = some value)
    (routed : Selected state endpoint id attempt start s v)
    (got : (readerAtAuthority endpoint id budget).reader.readPage attempt start 1 s =
      .ok (.page page) v) :
    page.attempt = attempt ∧ page.source = source ∧ page.start = start ∧
      page.reports = #[⟨start, value⟩] ∧
      ∃ snap, Remote.PageHistory.Served state attempt snap ∧ snap.rows[start]? = some value ∧
        page.terminal = snap.terminal := by
  obtain ⟨receipt, run, returned⟩ := received got
  obtain ⟨base, read, server, bytes, a, b, first, served, req, reply, reflects⟩ := routed
  obtain ⟨_, _, raw, n, reached, valid, rfl, enough⟩ :=
    paired_rows first run returned served req reply
  obtain ⟨snap, current, binding, single, terminal⟩ := reflects raw reached
  obtain ⟨bound, pre, _⟩ := writes.prefix current
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp stored
  have seen := List.prefix_iff_getElem?.mp pre start inside
  rw [eq] at seen
  rw [seen] at single
  obtain ⟨same, position, rows⟩ := shape_one valid single
  have positive : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro zero
    simpa [rows] using enough zero
  exact ⟨same, binding.trans bound, position,
    (Array.extract_eq_self_of_le (as := raw.reports) (j := n) (by rw [rows]; exact positive)).trans rows,
    snap, current, seen, terminal⟩

/-- Encoding alone hides mismatches of the embedded attempt and cursor.
Validation rejects a rival attempt even on an empty observation. -/
public theorem omitted_fields (attempt rival : Journal.Attempt) (start offset limit : Nat)
    (src : ByteArray) (other : (rival == attempt) = false) :
    let packet : Journal.Page ByteArray ByteArray ByteArray := ⟨attempt, src, start, #[], none⟩
    let changed := { packet with attempt := rival, start := offset }
    encodeReply attempt start (.page packet) = encodeReply attempt start (.page changed) ∧
    validateResult attempt start limit (.page changed) ≠ .ok () := by
  intro packet changed
  refine ⟨rfl, ?_⟩
  simp [validateResult, changed, other, Bind.bind, Except.bind]

end Hydra.Evaluator.Grpc.Page
