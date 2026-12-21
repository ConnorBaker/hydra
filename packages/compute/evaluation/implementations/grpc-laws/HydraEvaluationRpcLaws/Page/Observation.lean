module

import Init.Internal.Order.While
public import HydraFoundationProof.WP
public import HydraEvaluationRpc.Grpc
public import HydraEvaluationLaws.Remote.PageHistory
import all HydraEvaluationRpc.Grpc
import all HydraEvaluationRpc.Grpc.Client
import all HydraEvaluationLaws.Remote.PageHistory
import all HydraEvaluation.JournalAuthority.Wire
import all HydraEvaluationApi.JournalAuthority
import all HydraEvaluationApi.Journal
import all HydraTransport.Grpc
import all Grpc.Server

/-! An ordinary qualified page returned by the first unary call. A response
does not echo the requested limit or authenticate a serving history. -/

namespace Hydra.Evaluator.Grpc.Page

open PageWire Hydra.WP Std.WP

set_option experimental.vcgen true

variable {endpoint : Endpoint} {id : JournalAuthority.Id} {attempt : Journal.Attempt}
  {start limit deadline budget : Nat} {s t u v : World} {bytes : ByteArray}
  {receipt : JournalAuthority.Receipt id BytesResult}

/-- Exact request for this attempt, cursor and requested row limit. -/
public def request (id : JournalAuthority.Id) (attempt : Journal.Attempt) (start limit : Nat) : ByteArray :=
  ReadMethod.wrap .page id.val (PageWire.encodeRequest attempt start limit)

/-- A first ordinary response, before any resource refusal or range fallback. -/
public def First (endpoint : Endpoint) (id : JournalAuthority.Id) (attempt : Journal.Attempt)
    (start limit : Nat) (s u : World) (bytes : ByteArray) : Prop :=
  ∃ deadline t, (liftM endpoint.deadline : IO Nat) s = .ok deadline t ∧
    readUnary endpoint deadline ReadMethod.page.qualified (request id attempt start limit)
      (maxPageBytes + ReadMethod.page.allowance) t = .ok (.ok bytes) u

private theorem extracted {echo body} (ok : ReadMethod.extract .page id bytes = .ok (echo, body)) :
    bytes = ReadMethod.page.echo id.val body ∧ body.size ≤ maxPageBytes := by
  unfold ReadMethod.extract at ok
  cases h : hydra_evaluator_v1.AuthorityPageReply.decode bytes <;> rw [h] at ok
  · cases ok
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    split at ok <;> [rename_i bound; cases ok]; cases ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at bound; exact ⟨bound.2.symm, bound.1⟩

private theorem readPageAtAuthority_ok
    (accepted : readPageAtAuthority endpoint id attempt start limit budget s = .ok (.ok receipt) v) :
    ∃ label, readPageWith endpoint attempt start limit (some id) budget s = .ok (.ok (some label, receipt.value)) v := by
  unfold readPageAtAuthority at accepted; rw [ExceptT.run_bind] at accepted
  obtain ⟨_ | ⟨echo', page⟩, _, hCall, hRest⟩ := EIO.bind_ok accepted
  · cases (EIO.pure_ok hRest).1
  · dsimp only [ExceptT.run_mk] at hCall hRest; cases echo' with
    | none => rw [ExceptT.run_throw] at hRest; cases (EIO.pure_ok hRest).1
    | some label =>
      dsimp only [ExceptT.run_mk] at hRest; cases h : JournalAuthority.Wire.checked id label page <;> rw [h, Except.mapError] at hRest
      · cases (EIO.pure_ok hRest).1
      · obtain ⟨hrec, rfl⟩ := EIO.pure_ok hRest; cases hrec
        rw [← (JournalAuthority.Wire.checked_value h).2] at hCall; exact ⟨label, hCall⟩

private theorem selected {result echo}
    (call : readPageWith endpoint attempt start limit (some id) budget s = .ok (.ok (echo, result)) u)
    (accepted : readPageAtAuthority endpoint id attempt start limit budget s = .ok (.ok receipt) v) :
    u = v ∧ result = receipt.value := by
  obtain ⟨_, hCall⟩ := readPageAtAuthority_ok accepted; rw [call] at hCall; cases hCall; exact ⟨rfl, rfl⟩

/-- Reuse the native envelope and page decoders for the selected request. -/
public def parse (id : JournalAuthority.Id) (attempt : Journal.Attempt) (start limit : Nat) (bytes : ByteArray) : Except String BytesResult := do
  let (_, body) ← ReadMethod.extract .page id bytes; PageWire.decodeReply attempt start limit body

private theorem callRead_of_first {packet bytes}
    (first : readUnary endpoint deadline ReadMethod.page.qualified (ReadMethod.page.wrap id.val packet) (maxPageBytes + ReadMethod.page.allowance) a = .ok (.ok bytes) u) :
    callRead endpoint deadline .page (some id) packet a =
      if maxRequestBytes < packet.size then .ok (.error (.invalidRequest "journal request is too large")) a
      else .ok ((ReadMethod.extract .page id bytes).mapError ReadError.invalidReply) u := by
  by_cases hbig : maxRequestBytes < packet.size
  · rw [ite_eq_left hbig]; unfold callRead callReadM; rw [ite_eq_left (by simp [hbig]), ReaderT.run_bind, ReaderT.run_throw]
    change (ExceptT.run (m := IO) (throw (ReadError.invalidRequest "journal request is too large") >>= _)) a = _
    rw [ExceptT.run_bind, ExceptT.run_throw, pure_bind]; exact EIO.pure_eq _ a
  · rw [ite_eq_right hbig]; unfold callRead callReadM liftInvalidReply liftReadIO
    rw [ite_eq_right (by simp [hbig]), ReaderT.run_read_bind]; dsimp only; rw [ReaderT.run_bind]
    change ExceptT.run (ReaderT.run (readUnaryM ReadMethod.page.qualified (ReadMethod.page.wrap id.val packet) (maxPageBytes + ReadMethod.page.allowance))
        { endpoint := endpoint, deadline := deadline, authority := some id } >>= _) a = _
    rw [ExceptT.run_bind, show ExceptT.run (ReaderT.run (readUnaryM ReadMethod.page.qualified (ReadMethod.page.wrap id.val packet) (maxPageBytes + ReadMethod.page.allowance))
        { endpoint := endpoint, deadline := deadline, authority := some id }) =
        readUnary endpoint deadline ReadMethod.page.qualified (ReadMethod.page.wrap id.val packet) (maxPageBytes + ReadMethod.page.allowance) from by
      unfold readUnary readUnaryM; rw [ReaderT.run_read_bind, ReaderT.run_read_bind]; rfl, EIO.bind_of_ok _ first]
    dsimp only [ExceptT.run_mk, ExceptT.run_pure]; exact EIO.pure_eq _ u

private theorem decodePageReplyM_run (d : Nat) (label : Option String) (payload : ByteArray) :
    ReaderT.run (decodePageReplyM attempt start limit label payload) { endpoint := endpoint, deadline := d, authority := some id } u =
      .ok (match PageWire.decodeReply attempt start limit payload with
        | .error err => .error (.invalidReply err)
        | .ok res => if encodeReply attempt start res != payload then .error (.invalidReply "noncanonical journal page") else .ok (label, res)) u := by
  unfold decodePageReplyM liftInvalidReply liftReadIO; rw [ReaderT.run_read_bind, ReaderT.run_bind]
  change ExceptT.run (m := IO) _ u = _; rw [ExceptT.run_bind]; dsimp only [ReaderT.run, ExceptT.run_mk]
  cases dec : PageWire.decodeReply attempt start limit payload with
  | error err => rw [Except.mapError, EIO.bind_of_ok _ (EIO.pure_eq _ u)]; exact EIO.pure_eq _ u
  | ok res =>
    rw [Except.mapError, EIO.bind_of_ok _ (EIO.pure_eq _ u)]
    change ExceptT.run (m := IO) (ReaderT.run (m := ExceptT ReadError IO) _ _) u = _
    by_cases hcan : (encodeReply attempt start res != payload) = true
    · simp only [Option.isSome_some, hcan, Bool.true_and, dite_eq_left trivial, ReaderT.run_bind, ReaderT.run_throw]
      rw [ExceptT.run_bind, ExceptT.run_throw, pure_bind]; exact EIO.pure_eq _ u
    · simp only [Option.isSome_some, hcan, Bool.true_and, Bool.false_eq_true, dite_eq_right False.elim, ReaderT.run_pure]; exact EIO.pure_eq _ u

private theorem ordinary {echo result}
    (call : readPageWith endpoint attempt start limit (some id) budget s = .ok (.ok (echo, result)) v)
    (served : First endpoint id attempt start limit s u bytes) :
    u = v ∧ bytes = ReadMethod.page.echo id.val (encodeReply attempt start result) ∧
    (encodeReply attempt start result).size ≤ maxPageBytes ∧ parse id attempt start limit bytes = .ok result := by
  obtain ⟨d, a, clock, first⟩ := served; unfold request at first; unfold readPageWith at call
  cases valid : PageWire.validateLimit limit <;> rw [valid] at call; · cases (EIO.pure_ok call).1
  simp only at call; rw [EIO.bind_of_ok _ clock] at call; have hcall := callRead_of_first first
  dsimp only [forIn] at call; rw [Lean.Loop.forIn_eq_of_monadTail] at call; dsimp only at call; rw [bind_assoc, bind_assoc] at call
  split at hcall
  · rw [EIO.bind_of_ok _ hcall] at call; dsimp only at call; rw [EIO.bind_of_ok _ (EIO.pure_eq _ a), EIO.bind_of_ok _ (EIO.pure_eq _ a)] at call; cases (EIO.pure_ok call).1
  · rw [EIO.bind_of_ok _ hcall] at call
    cases h : ReadMethod.extract .page id bytes with
    | error => simp only [h, Except.mapError] at call; rw [EIO.bind_of_ok _ (EIO.pure_eq _ u), EIO.bind_of_ok _ (EIO.pure_eq _ u)] at call; cases (EIO.pure_ok call).1
    | ok pair =>
      obtain ⟨label, payload⟩ := pair; simp only [h, Except.mapError] at call; rw [bind_assoc] at call
      rw [EIO.bind_of_ok _ (decodePageReplyM_run d label payload)] at call
      cases dec : PageWire.decodeReply attempt start limit payload <;> rw [dec] at call
      · rw [EIO.bind_of_ok _ (EIO.pure_eq _ u), EIO.bind_of_ok _ (EIO.pure_eq _ u)] at call; cases (EIO.pure_ok call).1
      · rename_i res; by_cases hcan : (encodeReply attempt start res != payload) = true <;> simp only [hcan, ↓reduceIte, Bool.false_eq_true] at call
        · rw [EIO.bind_of_ok _ (EIO.pure_eq _ u), EIO.bind_of_ok _ (EIO.pure_eq _ u)] at call; cases (EIO.pure_ok call).1
        · rw [EIO.bind_of_ok _ (EIO.pure_eq _ u), EIO.bind_of_ok _ (EIO.pure_eq _ u)] at call
          obtain ⟨hp, rfl⟩ := EIO.pure_ok call; cases hp
          have heq : encodeReply attempt start result = payload := by simpa [bne_iff_ne] using hcan
          obtain ⟨same, bound⟩ := extracted h; exact ⟨rfl, heq.symm ▸ same, heq.symm ▸ bound, by unfold parse; rw [h]; exact dec⟩

/-- For a fixed attempt and start ordinal, when the first unary request
succeeds, the accepted receipt fixes the
whole qualified response body. No request or reply round trip is assumed. -/
public theorem canonical (served : First endpoint id attempt start limit s u bytes)
    (accepted : readPageAtAuthority endpoint id attempt start limit budget s = .ok (.ok receipt) v) :
    u = v ∧ bytes = ReadMethod.page.echo id.val (encodeReply attempt start receipt.value) ∧
    (encodeReply attempt start receipt.value).size ≤ maxPageBytes ∧ parse id attempt start limit bytes = .ok receipt.value :=
  let ⟨_, hCall⟩ := readPageAtAuthority_ok accepted; ordinary hCall served

/-- A byte-aware journal read as installed by registerBounded. -/
public abbrev Read := Nat → Journal.Attempt → Nat → Nat → IO (Option BytesResult)

/-- Observe the exact qualified callback installed last by registerBounded.
Routing this physical request and returning its response are external facts. -/
public def Served (base : _root_.Grpc.Server) (read : Read) (server : JournalAuthority.Id)
    (packet bytes : ByteArray) (a b : World) : Prop :=
  ∃ handler, (registerBounded base read (some server)).methods.back? =
    some ⟨service, ReadMethod.page.qualified, .clientStream handler⟩ ∧
    handler #[packet] a = .ok (bytes, .ok) b

/-- Request codec obligations restricted to this submission. -/
public def RequestCodec (id : JournalAuthority.Id) (attempt : Journal.Attempt) (start limit : Nat) : Prop :=
  ReadMethod.page.unwrap (request id attempt start limit) =
    .ok (id.val, PageWire.encodeRequest attempt start limit) ∧
  decodeRequest (PageWire.encodeRequest attempt start limit) = .ok (attempt, start, limit)

variable {base : _root_.Grpc.Server} {read : Read} {server : JournalAuthority.Id} {a b : World}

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
  rw [Array.back?_push] at installed; cases installed
  change ((if _ then _ else _) : IO _) a = _ at run
  split at run; · cases (EIO.pure_ok run).1
  erw [codec.1] at run; simp only at run
  split at run; case isFalse => cases (EIO.pure_ok run).1
  rename_i authority; have same : server = id := Subtype.ext (beq_iff_eq.mp authority); subst server
  apply Triple.of_ok run; vcgen <;>
    simp_all [codec.2, _root_.Grpc.Status.ok, _root_.Grpc.Status.unavailable,
      _root_.Grpc.Status.resourceExhausted, _root_.Grpc.Status.internal, _root_.Grpc.Status.mk.injEq,
      show (_root_.Grpc.StatusCode.ok == .ok) = true by decide]

private theorem then_ok {α β ε : Type} {op : Except ε α} {f : α → Except ε β} {r}
    (h : (op >>= f) = .ok r) : ∃ x, f x = .ok r := by
  cases op with
  | error => cases h
  | ok x => exact ⟨x, h⟩

private theorem fitted {raw page} (h : fitReply attempt start raw = .ok (.page page)) :
    ∃ original n, raw = .page original ∧ page = { original with reports := original.reports.extract 0 n } ∧
      (n = 0 → original.reports.isEmpty = true) := by
  cases raw <;> try cases h
  rename_i original; unfold fitReply at h; simp only at h; split at h; · cases h
  obtain ⟨⟨count, _⟩, next⟩ := then_ok h; simp only at next; split at next; · cases next
  rename_i enough; cases next; exact ⟨_, count, rfl, rfl, fun empty => by simpa [empty] using enough⟩

/-- A per-response codec obligation. Restrict the round trip to the validated
observation actually returned by this read and its fitted response. -/
public def ReplyCodec (id : JournalAuthority.Id) (attempt : Journal.Attempt) (start limit : Nat)
    (read : Read) (a b : World) : Prop :=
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
  unfold readerAtAuthority at got; rw [unwrap] at got
  apply Triple.of_ok got; unfold readOrThrow; vcgen; simp_all

open Remote.PageHistory
local notation "Cut" => Hydra.AuthorityPromotion.State Entry
local notation "Raw" => Journal.Page ByteArray ByteArray ByteArray

private theorem shape_one {raw : Raw} {value : ByteArray}
    (valid : validateResult attempt start 1 (.page raw) = .ok ())
    (single : raw.reports.toList.map (·.report) = [value]) :
    raw.attempt = attempt ∧ raw.start = start ∧ raw.reports = #[⟨start, value⟩] := by
  obtain ⟨⟨n, b⟩, rows, payload⟩ := List.map_eq_singleton_iff.mp single
  have shape : raw.reports = #[⟨n, b⟩] := Array.toList_inj.mp rows
  simp [validateResult, shape, Bind.bind, Except.bind] at valid
  split at valid
  · rename_i identity; by_cases ordinal : n = start
    · change b = value at payload; exact ⟨identity.1, identity.2, by rw [shape, ordinal, payload]⟩
    · simp only [ordinal, ↓reduceIte] at valid; cases valid
  · cases valid

/-- A specific first unary response is paired with the installed callback.
The callback must expose the selected snapshot's payload at this cursor
when present. Its attempt, cursor and returned ordinal are checked by the
protocol. No other read is required to use this snapshot. -/
public def Selected (state : Cut) (endpoint : Endpoint) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (start : Nat) (s t : World) : Prop :=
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
