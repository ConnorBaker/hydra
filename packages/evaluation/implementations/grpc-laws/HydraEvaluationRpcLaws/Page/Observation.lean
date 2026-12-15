import Batteries.Lean.LawfulMonad
import Batteries.Tactic.OpenPrivate
import Init.Internal.Order.While
import HydraFoundation.EST
import HydraEvaluationRpc.Grpc

/-! An ordinary qualified page returned by the first unary call. A response
does not echo the requested limit or authenticate a serving history. -/

namespace Hydra.Evaluator.Grpc.Page

open PageWire
open private readPageWith callRead readUnary ReadMethod.wrap ReadMethod.extract
  PageWire.validateLimit PageWire.encodeRequest PageWire.decodeReply from HydraEvaluationRpc.Grpc.Client
open private fitReply registerRead from HydraEvaluationRpc.Grpc

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {endpoint : Endpoint} {id : JournalAuthority.Id} {attempt : Journal.Attempt}
  {start limit deadline budget : Nat} {s t u v : Token} {bytes : ByteArray}
  {receipt : JournalAuthority.Receipt id BytesResult}

/-- Exact request for this attempt, cursor and requested row limit. -/
def request (id : JournalAuthority.Id) (attempt : Journal.Attempt) (start limit : Nat) : ByteArray :=
  ReadMethod.wrap .page id.val (PageWire.encodeRequest attempt start limit)

/-- A first ordinary response, before any resource refusal or range fallback. -/
def First (endpoint : Endpoint) (id : JournalAuthority.Id) (attempt : Journal.Attempt)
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
  erw [Hydra.EST.bind_of_ok _ call] at accepted
  cases echo with
  | none => cases accepted
  | some label =>
    simp only at accepted
    cases checked : JournalAuthority.Wire.checked id label result with
    | error => rw [checked] at accepted; cases accepted
    | ok r =>
      rw [checked] at accepted
      cases accepted
      exact ⟨rfl, (JournalAuthority.Wire.checked_value checked).2.symm⟩

/-- Reuse the native envelope and page decoders for the selected request. -/
def parse (id : JournalAuthority.Id) (attempt : Journal.Attempt) (start limit : Nat)
    (bytes : ByteArray) : Except String BytesResult := do
  let (_, body) ← ReadMethod.extract .page id bytes
  PageWire.decodeReply attempt start limit body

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
  · cases call
  simp only at call
  erw [Hydra.EST.bind_of_ok _ clock] at call
  obtain ⟨r, b, loop, done⟩ := Hydra.EST.bind_ok.mp call
  change Lean.Loop.forIn (m := IO) _ _ _ _ = _ at loop
  erw [Lean.Loop.forIn_eq_of_monadTail] at loop
  obtain ⟨step, c, body, tail⟩ := Hydra.EST.bind_ok.mp loop
  obtain ⟨reply, w, read, next⟩ := Hydra.EST.bind_ok.mp body
  unfold callRead at read
  split at read
  · cases read; cases next; cases tail; cases done
  simp only at read
  erw [Hydra.EST.bind_of_ok _ first] at read
  cases h : ReadMethod.extract .page id bytes with
  | error =>
    simp [h, Except.bind, Except.mapError] at read
    cases read; cases next; cases tail; cases done
  | ok pair =>
    obtain ⟨label, payload⟩ := pair
    simp [h, Except.bind, Except.mapError] at read
    cases read
    simp only at next
    cases dec : PageWire.decodeReply attempt start limit payload <;> rw [dec] at next
    · cases next; cases tail; cases done
    · simp only at next
      split at next
      · cases next; cases tail; cases done
      · rename_i canonical
        cases next; cases tail; cases done
        simp at canonical
        obtain ⟨same, bound⟩ := extracted h
        rw [canonical]
        refine ⟨rfl, same, bound, ?_⟩
        unfold parse
        rw [h]
        exact dec

/-- For a fixed attempt and start ordinal, when the first unary request
succeeds, the accepted receipt fixes the
whole qualified response body. No request or reply round trip is assumed. -/
theorem canonical
    (served : First endpoint id attempt start limit s u bytes)
    (accepted : readPageAtAuthority endpoint id attempt start limit budget s = .ok (.ok receipt) v) :
    u = v ∧ bytes = ReadMethod.page.echo id.val (encodeReply attempt start receipt.value) ∧
    (encodeReply attempt start receipt.value).size ≤ maxPageBytes ∧
    parse id attempt start limit bytes = .ok receipt.value := by
  have client := accepted
  unfold readPageAtAuthority at client
  obtain ⟨answer, a, call, rest⟩ := Hydra.EST.bind_ok.mp client
  cases answer with
  | error => cases rest
  | ok pair =>
    obtain ⟨echo, result⟩ := pair
    obtain ⟨rfl, rfl⟩ := selected call accepted
    exact ordinary call served

/-- A byte-aware journal read as installed by registerBounded. -/
abbrev Read := Nat → Journal.Attempt → Nat → Nat → IO (Option BytesResult)

/-- Observe the exact qualified callback installed last by registerBounded.
Routing this physical request and returning its response are external facts. -/
def Served (base : _root_.Grpc.Server) (read : Read) (server : JournalAuthority.Id)
    (packet bytes : ByteArray) (a b : Token) : Prop :=
  ∃ handler, (registerBounded base read (some server)).methods.back? =
    some ⟨service, ReadMethod.page.qualified, .clientStream handler⟩ ∧
    handler #[packet] a = .ok (bytes, .ok) b

/-- Request codec obligations restricted to this submission. -/
def RequestCodec (id : JournalAuthority.Id) (attempt : Journal.Attempt) (start limit : Nat) : Prop :=
  ReadMethod.page.unwrap (request id attempt start limit) =
    .ok (id.val, PageWire.encodeRequest attempt start limit) ∧
  decodeRequest (PageWire.encodeRequest attempt start limit) = .ok (attempt, start, limit)

variable {base : _root_.Grpc.Server} {read : Read} {server : JournalAuthority.Id} {a b : Token}

/-- The native callback validates the original observation before fitting
the response. Neither its report count nor its byte size is assumed. -/
theorem recorded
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
  · cases run
  erw [codec.1] at run
  simp only at run
  split at run
  case isFalse => cases run
  rename_i authority
  have same : server = id := Subtype.ext (beq_iff_eq.mp authority)
  subst server
  obtain ⟨⟨reply, status⟩, t, answer, returned⟩ := Hydra.EST.bind_ok.mp run
  split at answer
  · cases answer; cases returned
  erw [codec.2] at answer
  simp only at answer
  obtain ⟨result, u, got, sent⟩ := Hydra.EST.bind_ok.mp answer
  let op := read maxPageBytes attempt start limit
  change EST.Out.ok (op.toBaseIO a).val (op.toBaseIO a).state = _ at got
  unfold EIO.toBaseIO at got
  cases h : op a with
  | error => rw [h] at got; cases got; cases sent; cases returned
  | ok found =>
    rw [h] at got
    cases got
    cases found with
    | none => cases sent; cases returned
    | some raw =>
      simp only at sent
      cases valid : validateResult attempt start limit raw <;> rw [valid] at sent
      · cases sent; cases returned
      cases fit : fitReply attempt start raw <;> rw [fit] at sent
      · cases sent; cases returned
      simp only at sent
      split at sent
      · cases sent; cases returned
      cases sent
      cases returned
      exact ⟨rfl, _, _, h, valid, fit, rfl⟩

private theorem then_ok {α β ε : Type} {op : Except ε α} {f : α → Except ε β} {r}
    (h : (op >>= f) = .ok r) : ∃ x, f x = .ok r := by
  cases op with
  | error => cases h
  | ok x => exact ⟨x, h⟩

private theorem fitted {raw page} (h : fitReply attempt start raw = .ok (.page page)) :
    ∃ original n, raw = .page original ∧ page = { original with reports := original.reports.extract 0 n } := by
  cases raw <;> try cases h
  rename_i original
  unfold fitReply at h
  simp only at h
  split at h
  · cases h
  obtain ⟨x, next⟩ := then_ok h
  rcases x with ⟨_, _⟩
  simp only at next
  split at next
  · cases next
  cases next
  exact ⟨_, _, rfl, rfl⟩

/-- A per-response codec obligation. Restrict the round trip to the validated
observation actually returned by this read and its fitted response. -/
def ReplyCodec (id : JournalAuthority.Id) (attempt : Journal.Attempt) (start limit : Nat)
    (read : Read) (a b : Token) : Prop :=
  ∀ raw bounded, read maxPageBytes attempt start limit a = .ok (some raw) b →
    validateResult attempt start limit raw = .ok () →
    fitReply attempt start raw = .ok bounded →
    parse id attempt start limit (ReadMethod.page.echo id.val (encodeReply attempt start bounded)) =
      .ok bounded

/-- Given the delivery pairing and codec facts, the first ordinary receipt
is a prefix of the validated callback page, including the same source and
terminal. Authority continuity and the callback's fidelity remain external. -/
theorem paired {page : Journal.Page ByteArray ByteArray ByteArray}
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
  obtain ⟨state, _, _, parsed⟩ := canonical first accepted
  obtain ⟨label, raw, bounded, reached, valid, fit, body⟩ := recorded served req
  rw [body, reply raw bounded reached valid fit] at parsed
  rw [(Except.ok.inj parsed).trans returned] at fit
  obtain ⟨original, n, rfl, shape⟩ := fitted fit
  exact ⟨label, state, original, n, reached, valid, shape⟩

/-- Encoding alone hides mismatches of the embedded attempt and cursor.
Validation rejects a rival attempt even on an empty observation. -/
theorem omitted_fields (attempt rival : Journal.Attempt) (start offset limit : Nat)
    (src : ByteArray) (other : (rival == attempt) = false) :
    let packet : Journal.Page ByteArray ByteArray ByteArray := ⟨attempt, src, start, #[], none⟩
    let changed := { packet with attempt := rival, start := offset }
    encodeReply attempt start (.page packet) = encodeReply attempt start (.page changed) ∧
    validateResult attempt start limit (.page changed) ≠ .ok () := by
  intro packet changed
  refine ⟨rfl, ?_⟩
  simp [validateResult, changed, other, Bind.bind, Except.bind]

end Hydra.Evaluator.Grpc.Page
