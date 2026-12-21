module

import Batteries.Lean.LawfulMonad
import Init.Internal.Order.While
import HydraFoundationProof.WP
public import HydraEvaluationRpc.Grpc.Client
public import HydraEvaluationLaws.ReportRanges.Reader
public import HydraEvaluationLaws.Remote.PageHistory
import all HydraEvaluationRpc.Grpc.Client
import all HydraEvaluationLaws.ReportRanges.Refinement
import all HydraEvaluationLaws.ReportRanges.Reader
import all HydraEvaluationLaws.Remote.PageHistory
import all HydraEvaluation.JournalAuthority.Wire
import all HydraEvaluationApi.JournalAuthority
import all HydraAuthority.AuthorityPromotion

/-! The native page reader retries the same offset at smaller limits.
A chain of observed resource refusals down to one report selects the range
pull. Its successful result feeds the actual reader at the original limit.
Handler attribution and durable storage still require independent evidence. -/

namespace Hydra.Evaluator.Grpc.Fallback

open ReportRanges (World Returns)
open PageWire
open scoped Hydra.WP

set_option experimental.vcgen true

variable {endpoint : Endpoint} {deadline start limit : Nat} {attempt : Journal.Attempt}
    {authority : Option JournalAuthority.Id} {s t u v : World}

/-- An observed RESOURCE_EXHAUSTED status for one page request. -/
public def Refused (endpoint : Endpoint) (deadline : Nat) (authority : Option JournalAuthority.Id)
    (attempt : Journal.Attempt) (start limit : Nat) (s t : World) : Prop :=
  ∃ status : _root_.Grpc.Status, status.code == .resourceExhausted ∧
    Returns (callRead endpoint deadline .page authority (PageWire.encodeRequest attempt start limit))
      s (.error (.status status)) t

/-- Page requests halve the limit until a single report is refused. -/
public inductive Exhausted (endpoint : Endpoint) (deadline : Nat) (authority : Option JournalAuthority.Id)
    (attempt : Journal.Attempt) (start : Nat) : Nat → World → World → Prop where
  /-- A single-report request was refused with `RESOURCE_EXHAUSTED`. -/
  | one {s t : World} (last : Refused endpoint deadline authority attempt start 1 s t) :
    Exhausted endpoint deadline authority attempt start 1 s t
  /-- A larger request was refused and the limit halved for the remaining trace. -/
  | halve {n : Nat} {s t u : World} (many : 1 < n)
      (refused : Refused endpoint deadline authority attempt start n s t)
      (next : Exhausted endpoint deadline authority attempt start (n / 2) t u) :
    Exhausted endpoint deadline authority attempt start n s u

private theorem loop {β : Type} {l : Lean.Loop} {body : Unit → β → IO (ForInStep β)}
    (init : Nat → β) (done : β) (trace : Exhausted endpoint deadline authority attempt start limit s u)
    (step : ∀ n a b, 1 < n → Refused endpoint deadline authority attempt start n a b →
      body () (init n) a = .ok (.yield (init (n / 2))) b)
    (last : ∀ a, Refused endpoint deadline authority attempt start 1 a u →
      body () (init 1) a = .ok (.done done) v) :
    Lean.Loop.forIn (m := IO) l (init limit) body s = .ok done v := by
  induction trace with
  | one refused =>
    rw [Lean.Loop.forIn_eq_of_monadTail, Hydra.WP.EIO.bind_of_ok _ (last _ refused)]
    exact Hydra.WP.Triple.ok_of (by vcgen)
  | halve many refused _ ih =>
    rw [Lean.Loop.forIn_eq_of_monadTail, Hydra.WP.EIO.bind_of_ok _ (step _ _ _ many refused)]; exact ih last

variable {reconstructionBytes : Nat} {result : BytesResult} {echo : Option String}

private theorem readM_lift_bind {ρ ε α β : Type} (act : IO α) (k : α → ReaderT ρ (ExceptT ε IO) β) (env : ρ) :
    ((liftM (m := IO) act : ReaderT ρ (ExceptT ε IO) α) >>= k).run env =
      ExceptT.mk (ε := ε) (m := IO) (α := β) (act >>= fun a => ExceptT.run (ReaderT.run (k a) env)) := by
  change ((ExceptT.lift act : ExceptT ε IO α) >>= fun a => (k a).run env).run = _
  rw [Hydra.WP.ExceptT.run_bind]; change (Except.ok <$> act >>= _) = _; rw [map_eq_pure_bind, bind_assoc]; simp only [pure_bind, ExceptT.run]; rfl

private theorem recovered {reply : Except ReadError (Option String × BytesResult)}
    (valid : 0 < limit ∧ limit ≤ maxPageReports)
    (budget : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (trace : Exhausted endpoint deadline authority attempt start limit t u)
    (pull : (∃ value, reply = .ok value ∧
      Returns (readRanges endpoint deadline attempt start authority reconstructionBytes) u (.ok value) v) ∨
      ∃ (w : World) (status : _root_.Grpc.Status),
        Returns (readRanges endpoint deadline attempt start authority reconstructionBytes)
          u (.error (0, .status status)) w ∧
        ((status.code == .resourceExhausted ∧
          Returns (readRecord endpoint deadline attempt start authority reconstructionBytes status) w reply v) ∨
         (status.code = .notFound ∧
          Returns (readTerminal endpoint deadline attempt start authority reconstructionBytes status) w reply v))) :
    Returns (readPageWith endpoint attempt start limit authority reconstructionBytes) s reply v := by
  have validLimit : PageWire.validateLimit limit = .ok () := by unfold PageWire.validateLimit; simp [valid.1, valid.2]; rfl
  unfold Returns readPageWith; rw [validLimit]; dsimp only
  rw [Hydra.WP.EIO.bind_of_ok _ budget]
  refine (Hydra.WP.EIO.bind_of_ok _ (loop (fun n => (none, n)) (some reply, 1) trace ?_ ?_)).trans
    (Hydra.WP.Triple.ok_of (by vcgen))
  · rintro n a b many ⟨status, eq, read⟩
    rw [Hydra.WP.EIO.bind_of_ok _ read]; simp only [eq, many, ↓reduceIte]; exact Hydra.WP.Triple.ok_of (by vcgen)
  · rintro a ⟨status, eq, read⟩
    rw [Hydra.WP.EIO.bind_of_ok _ read]; simp only [eq, ↓reduceIte, lt_self_iff_false]
    rcases pull with ⟨val, rfl, reports⟩ | ⟨w, status, refused, route⟩
    · refine (Hydra.WP.EIO.bind_of_ok _ ?_).trans (Hydra.WP.Triple.ok_of (by vcgen))
      unfold readPageFallbackM; rw [Hydra.WP.ReaderT.run_read_bind, readM_lift_bind]
      refine (Hydra.WP.EIO.bind_of_ok _ reports).trans ?_
      change Pure.pure (f := IO) (Except.ok val) v = .ok (Except.ok val) v; exact Hydra.WP.Triple.ok_of (by vcgen)
    refine (Hydra.WP.EIO.bind_of_ok _ ?_).trans (Hydra.WP.Triple.ok_of (by vcgen))
    unfold readPageFallbackM; rw [Hydra.WP.ReaderT.run_read_bind, readM_lift_bind]
    refine (Hydra.WP.EIO.bind_of_ok _ refused).trans ?_
    rcases route with ⟨code, records⟩ | ⟨code, terminal⟩
    · simp only [code, beq_self_eq_true, Bool.true_and, ↓reduceIte]; exact records
    · have other : (status.code == .resourceExhausted) = false := by rw [code]; rfl
      have found : (status.code == .notFound) = true := by rw [code]; rfl
      simp only [other, found, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]; exact terminal

/-- The range client runs on the original route, deadline and byte budget. -/
public def UsesClient (endpoint : Endpoint) (deadline : Nat) (authority : Option JournalAuthority.Id)
    (attempt : Journal.Attempt) (start : Nat) (read : Nat → IO (Except ReadError ReportRanges.Fragment))
    (reconstructionBytes : Nat := maxReportBytes) : Prop :=
  read = fun offset =>
    (do
      let (echo, payload) ← callBlobM attempt (.report start) offset reconstructionBytes
      let .report chunk := payload | throw (ReadError.invalidReply "unexpected blob payload kind")
      return ⟨echo, chunk⟩ : ReadM ReportRanges.Fragment).run ⟨endpoint, deadline, authority⟩

/-- The same route, attempt and ordinal, with a full chunk requested. -/
public def request (authority : Option JournalAuthority.Id) (attempt : Journal.Attempt)
    (start : Nat) : ReportRanges.Request := ⟨authority.map (·.val), attempt, start, maxChunkBytes⟩

/-- Maximum number of range positions per reconstruction, excluding retries. -/
public def fuel (reconstructionBytes : Nat := maxReportBytes) : Nat := rangeFuel reconstructionBytes

/-- The actual reader for the selected authority mode. -/
public def selected (endpoint : Endpoint) (authority : Option JournalAuthority.Id)
    (reconstructionBytes : Nat := maxReportBytes) : Journal.Reader ByteArray ByteArray ByteArray :=
  match authority with
  | none => Grpc.reader endpoint reconstructionBytes
  | some id => (readerAtAuthority endpoint id reconstructionBytes).reader

variable {read : Nat → IO (Except ReadError ReportRanges.Fragment)}

private theorem selected_ok
    (ok : Returns (readPageWith endpoint attempt start limit authority reconstructionBytes)
      s (.ok (authority.map (·.val), result)) v) :
    (selected endpoint authority reconstructionBytes).readPage attempt start limit s = .ok result v := by
  cases authority with
  | none =>
    change readOrThrow (readPage endpoint attempt start limit reconstructionBytes) s = .ok result v
    unfold readOrThrow
    have hpage : readPage endpoint attempt start limit reconstructionBytes s = .ok (.ok result) v := by
      unfold readPage; exact (Hydra.WP.EIO.bind_of_ok _ ok).trans (Hydra.WP.Triple.ok_of (by vcgen; simp [Except.map]))
    exact (Hydra.WP.EIO.bind_of_ok _ hpage).trans (Hydra.WP.Triple.ok_of (by vcgen))
  | some id =>
    obtain ⟨receipt, eq⟩ : ∃ receipt, JournalAuthority.Wire.checked id id.val result = .ok receipt := by
      simp [JournalAuthority.Wire.checked]; exact ⟨_, rfl⟩
    have accepted : Returns (readPageAtAuthority endpoint id attempt start limit reconstructionBytes) s (.ok receipt) v := by
      unfold readPageAtAuthority; refine (Hydra.WP.EIO.bind_of_ok _ ok).trans ?_
      dsimp only [Option.map, ExceptT.bindCont, ExceptT.mk]; rw [eq]; exact Hydra.WP.Triple.ok_of (by vcgen; rfl)
    have hval := (JournalAuthority.Wire.checked_value eq).2
    dsimp only [selected, readerAtAuthority, JournalAuthority.Wire.ofChecked, JournalAuthority.Reader.reader,
      JournalAuthority.Reader.mk]
    rw [JournalAuthority.Box.get_wrap]; apply Hydra.WP.Triple.ok_of; unfold readOrThrow; vcgen
    all_goals (rw [accepted] at *; simp_all)

private theorem run_const_mk {ρ ε α : Type} (env : ρ) (act : IO (Except ε α)) :
    (ReaderT.run (fun _ : ρ => ExceptT.mk act) env).run = act := rfl

private theorem pullM_congr {ε : Type} {r : ReportRanges.Request} {fuel : Nat}
    {f g : Nat → IO (Except ε ReportRanges.Fragment)} {err : String → ε}
    (h : f = g) : ReportRanges.pullM r fuel f err = ReportRanges.pullM r fuel g err := h ▸ rfl

private theorem bind_congr_fst {m : Type → Type} [Bind m] {α β : Type} {x y : m α} {k : α → m β}
    (h : x = y) : (x >>= k) = (y >>= k) := h ▸ rfl

private theorem retry_congr {authority : Option JournalAuthority.Id}
    {f g : Nat → IO (Except ReadError ReportRanges.Fragment)} {offset : Nat}
    (h : f = g) : retryRange authority f offset = retryRange authority g offset := h ▸ rfl

private theorem client_callback_eq (endpoint : Endpoint) (deadline : Nat) (attempt : Journal.Attempt) (start : Nat)
    (authority : Option JournalAuthority.Id) (reconstructionBytes : Nat) :
    (fun off =>
      (do
        let (echo, payload) ← callBlobM attempt (.report start) off reconstructionBytes
        let .report chunk := payload | throw (ReadError.invalidReply "unexpected blob payload kind")
        return ⟨echo, chunk⟩ : ReadM ReportRanges.Fragment).run ⟨endpoint, deadline, authority⟩) =
    (fun off =>
      ExceptT.run ((callBlobM attempt (.report start) off reconstructionBytes).run ⟨endpoint, deadline, authority⟩) >>=
        ExceptT.bindCont (ε := ReadError) (m := IO) (β := ReportRanges.Fragment) fun p =>
          match p.2 with
          | .report chunk => (pure ⟨p.1, chunk⟩ : ExceptT ReadError IO ReportRanges.Fragment)
          | _ => throw (ReadError.invalidReply "unexpected blob payload kind")) := by
  funext off
  change ExceptT.run (ReaderT.run _ _) = _
  rw [Hydra.WP.ReaderT.run_bind, Hydra.WP.ExceptT.run_bind]
  refine congrArg (Bind.bind (ExceptT.run ((callBlobM attempt (.report start) off reconstructionBytes).run
    ⟨endpoint, deadline, authority⟩))) ?_
  funext x
  cases x with
  | error => rfl
  | ok p => dsimp only [ExceptT.bindCont]; cases p.2 <;> rfl

private theorem readRanges_eq_pullM (endpoint : Endpoint) (deadline : Nat) (attempt : Journal.Attempt) (start : Nat)
    (authority : Option JournalAuthority.Id) (reconstructionBytes : Nat) :
    readRanges endpoint deadline attempt start authority reconstructionBytes =
      ReportRanges.pullM (request authority attempt start) (fuel reconstructionBytes)
        (fun offset => Except.mapError (fun e => (offset, e)) <$>
          retryRange authority (fun off =>
            ExceptT.run ((callBlobM attempt (.report start) off reconstructionBytes).run ⟨endpoint, deadline, authority⟩) >>=
              ExceptT.bindCont (ε := ReadError) (m := IO) (β := ReportRanges.Fragment) fun p =>
                match p.2 with
                | .report chunk => (pure ⟨p.1, chunk⟩ : ExceptT ReadError IO ReportRanges.Fragment)
                | _ => throw (ReadError.invalidReply "unexpected blob payload kind")) offset)
        (fun msg => (0, ReadError.invalidReply msg)) := by
  unfold readRanges readRangesM; rw [Hydra.WP.ReaderT.run_read_bind]
  conv_lhs => dsimp only []; rw [run_const_mk]
  unfold request fuel
  apply pullM_congr
  funext offset; rw [map_eq_pure_bind]
  apply bind_congr_fst; apply retry_congr; funext off
  change ExceptT.run (ReaderT.run _ _) = _
  rw [Hydra.WP.ReaderT.run_bind, Hydra.WP.ExceptT.run_bind]
  refine congrArg (Bind.bind (ExceptT.run ((callBlobM attempt (.report start) off reconstructionBytes).run
    ⟨endpoint, deadline, authority⟩))) ?_
  funext x
  cases x with
  | error => rfl
  | ok p => dsimp only [ExceptT.bindCont]; cases p.2 <;> rfl

/-- The actual page reader returns the reconstructed result. For a
qualified route, acceptance of the echo follows from the pull itself. -/
public theorem linked (valid : 0 < limit ∧ limit ≤ maxPageReports)
    (budget : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (trace : Exhausted endpoint deadline authority attempt start limit t u)
    (client : UsesClient endpoint deadline authority attempt start read reconstructionBytes)
    (pull : Returns (ReportRanges.pullM (request authority attempt start) (fuel reconstructionBytes)
      (retryRange authority read) ReadError.invalidReply) u (.ok (echo, result)) v) :
    (selected endpoint authority reconstructionBytes).readPage attempt start limit s = .ok result v := by
  obtain ⟨_, _, _, _, _, _, _, identity, _⟩ := ReportRanges.pull_trace pull
  rw [identity] at pull; unfold UsesClient at client
  rw [client, client_callback_eq endpoint deadline attempt start authority reconstructionBytes] at pull
  have pulled : Returns (readRanges endpoint deadline attempt start authority reconstructionBytes) u
      (.ok ((request authority attempt start).authority, result)) v := by
    have hp := ReportRanges.pull_mapError (fun offset (e : ReadError) => (offset, e))
      (fun msg => (0, ReadError.invalidReply msg)) pull
    unfold Returns at hp ⊢
    rw [readRanges_eq_pullM endpoint deadline attempt start authority reconstructionBytes]
    exact hp
  exact selected_ok (result := result) (authority := authority)
    (recovered valid budget trace (.inl ⟨_, rfl, pulled⟩))

/-- A refusal at report byte zero selects the component reader on the
same call. Its checked echo and result reach the original page reader. -/
public theorem record_linked {id : JournalAuthority.Id} {w : World} {status : _root_.Grpc.Status}
    (valid : 0 < limit ∧ limit ≤ maxPageReports) (budget : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (trace : Exhausted endpoint deadline (some id) attempt start limit t u)
    (refused : Returns (readRanges endpoint deadline attempt start (some id) reconstructionBytes)
      u (.error (0, .status status)) w) (code : status.code == .resourceExhausted)
    (records : Returns (readRecord endpoint deadline attempt start (some id) reconstructionBytes status)
      w (.ok (some id.val, result)) v) :
    (readerAtAuthority endpoint id reconstructionBytes).reader.readPage attempt start limit s = .ok result v :=
  selected_ok (authority := some id) (recovered valid budget trace (.inr ⟨w, status, refused, .inl ⟨code, records⟩⟩))

/-- A NOT_FOUND response at report byte zero selects the terminal method. This also
covers an open page reached through that method's own fallback. -/
public theorem terminal_linked {id : JournalAuthority.Id} {w : World} {status : _root_.Grpc.Status}
    (valid : 0 < limit ∧ limit ≤ maxPageReports) (budget : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (trace : Exhausted endpoint deadline (some id) attempt start limit t u)
    (missing : Returns (readRanges endpoint deadline attempt start (some id) reconstructionBytes)
      u (.error (0, .status status)) w) (code : status.code = .notFound)
    (terminal : Returns (readTerminal endpoint deadline attempt start (some id) reconstructionBytes status)
      w (.ok (some id.val, result)) v) :
    (readerAtAuthority endpoint id reconstructionBytes).reader.readPage attempt start limit s = .ok result v :=
  selected_ok (authority := some id) (recovered valid budget trace (.inr ⟨w, status, missing, .inr ⟨code, terminal⟩⟩))

/-- The journal reader preserves transport errors and describes other read failures. -/
public def readerError : ReadError → IO.Error
  | .transport cause => cause
  | other => IO.userError other.message

private theorem selected_error {id : JournalAuthority.Id} {failure : ReadError}
    (failed : Returns (readPageWith endpoint attempt start limit (some id) reconstructionBytes)
      s (.error failure) v) :
    (readerAtAuthority endpoint id reconstructionBytes).reader.readPage attempt start limit s =
      .error (readerError failure) v := by
  have rejected : Returns (readPageAtAuthority endpoint id attempt start limit reconstructionBytes) s (.error failure) v := by
    unfold readPageAtAuthority; refine (Hydra.WP.EIO.bind_of_ok _ failed).trans ?_
    dsimp only [ExceptT.bindCont]; exact Hydra.WP.Triple.ok_of (by vcgen)
  dsimp only [readerAtAuthority, JournalAuthority.Wire.ofChecked, JournalAuthority.Reader.reader,
    JournalAuthority.Reader.mk]
  rw [JournalAuthority.Box.get_wrap]; apply Hydra.WP.Triple.error_of; unfold readOrThrow; vcgen
  all_goals (rw [rejected] at *; grind [readerError])

/-- A failed terminal fallback propagates through the qualified reader at the last IO state. -/
public theorem terminal_failed {id : JournalAuthority.Id} {w : World} {failure : ReadError}
    {status : _root_.Grpc.Status} (valid : 0 < limit ∧ limit ≤ maxPageReports)
    (budget : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (trace : Exhausted endpoint deadline (some id) attempt start limit t u)
    (missing : Returns (readRanges endpoint deadline attempt start (some id) reconstructionBytes)
      u (.error (0, .status status)) w) (code : status.code = .notFound)
    (terminal : Returns (readTerminal endpoint deadline attempt start (some id) reconstructionBytes status)
      w (.error failure) v) :
    (readerAtAuthority endpoint id reconstructionBytes).reader.readPage attempt start limit s =
      .error (readerError failure) v :=
  selected_error (recovered valid budget trace (.inr ⟨w, status, missing, .inr ⟨code, terminal⟩⟩))

/-- Once the first source slice promised a seal, an unsuccessful outcome
component fails the entire qualified read, even after a complete report. -/
public theorem outcome_interrupted {id : JournalAuthority.Id} {w x y : World}
    {status : _root_.Grpc.Status} {first second : RecordHeader} {source report : ByteArray}
    {failure : ReadError} (valid : 0 < limit ∧ limit ≤ maxPageReports)
    (budget : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (trace : Exhausted endpoint deadline (some id) attempt start limit t u)
    (refused : Returns (readRanges endpoint deadline attempt start (some id) reconstructionBytes)
      u (.error (0, .status status)) w) (code : status.code == .resourceExhausted)
    (binding : Returns (readComponent endpoint deadline attempt start (some id) reconstructionBytes
      status .source {}) w (.ok (first, source)) x) (sealed : first.initial.isSome)
    (row : Returns (readComponent endpoint deadline attempt start (some id) reconstructionBytes
      status .report first) x (.ok (second, report)) y)
    (cut : Returns (readComponent endpoint deadline attempt start (some id) reconstructionBytes
      status .outcome second) y (.error failure) v) :
    (readerAtAuthority endpoint id reconstructionBytes).reader.readPage attempt start limit s =
      .error (match failure with | .transport cause => cause | other => IO.userError other.message) v := by
  have records : Returns (readRecord endpoint deadline attempt start (some id) reconstructionBytes status)
      w (.error failure) v := by
    have hl : ∀ {α β : Type} (act : IO (Except ReadError α)) (k : α → ReadM β) (env : ReadEnv),
        (liftReadIO act >>= k).run env = act >>= ExceptT.bindCont fun x => (k x).run env := fun _ _ _ => rfl
    unfold Returns readRecord readRecordM; rw [Hydra.WP.ReaderT.run_read_bind]; dsimp only
    rw [hl]; refine (Hydra.WP.EIO.bind_of_ok _ binding).trans ?_; dsimp only [ExceptT.bindCont]
    rw [hl]; refine (Hydra.WP.EIO.bind_of_ok _ row).trans ?_
    have absent : first.initial.isNone = false := by simpa using sealed
    simp only [absent, Bool.false_eq_true, ↓reduceIte]; dsimp only [ExceptT.bindCont]
    rw [hl]; refine (Hydra.WP.EIO.bind_of_ok _ cut).trans ?_
    simp [ExceptT.bindCont]; exact Hydra.WP.EIO.pure_eq _ _
  have returned := selected_error (recovered valid budget trace (.inr ⟨w, status, refused, .inl ⟨code, records⟩⟩))
  cases failure <;> exact returned

open ReportRanges.History
open Remote.PageHistory (Snapshot Applied)

/-- The first unavailable response on a qualified suffix leaves exactly one read at that offset. -/
public theorem retry_unavailable {id : JournalAuthority.Id} {offset : Nat} {status : _root_.Grpc.Status}
    (suffix : 0 < offset) (unavailable : status.code == .unavailable)
    (first : Returns (read offset) s (.error (.status status)) t) :
    retryRange (some id) read offset s = read offset t := by
  unfold retryRange; refine (Hydra.WP.EIO.bind_of_ok _ first).trans ?_; simp [suffix, unavailable]

/-- Return the original observation unchanged on a legacy read, at byte zero, or on non-unavailable error. -/
public theorem retry_other {offset : Nat} {reply : Except ReadError ReportRanges.Fragment}
    (first : Returns (read offset) s reply t)
    (stop : authority = none ∨ offset = 0 ∨
      ∀ status : _root_.Grpc.Status, reply = .error (.status status) → (status.code == .unavailable) = false) :
    Returns (retryRange authority read offset) s reply t := by
  unfold Returns retryRange; refine (Hydra.WP.EIO.bind_of_ok _ first).trans ?_
  cases reply with
  | ok => exact Hydra.WP.Triple.ok_of (by vcgen)
  | error error =>
    cases error with
    | status status =>
      rcases stop with rfl | rfl | other
      · simp; exact Hydra.WP.Triple.ok_of (by vcgen)
      · simp; exact Hydra.WP.Triple.ok_of (by vcgen)
      · simp [other status rfl]; exact Hydra.WP.Triple.ok_of (by vcgen)
    | _ => exact Hydra.WP.Triple.ok_of (by vcgen)

/-- Every successful range used a successful read at that exact offset, optionally after one UNAVAILABLE. -/
public theorem retry_success {offset : Nat} {f : ReportRanges.Fragment}
    (ok : Returns (retryRange authority read offset) s (.ok f) u) :
    Returns (read offset) s (.ok f) u ∨
      ∃ status : _root_.Grpc.Status, authority.isSome ∧ 0 < offset ∧
        status.code == .unavailable ∧ ∃ t, Returns (read offset) s (.error (.status status)) t ∧
          Returns (read offset) t (.ok f) u := by
  apply Hydra.WP.Triple.of_ok ok; unfold Returns retryRange; vcgen; all_goals grind

/-- Delivery of each decoded success suffices even after a retry. -/
public theorem retry_delivered {r : ReportRanges.Request}
    {handler : Journal.BlobChunks (Journal.ReportHeader ByteArray) (Journal.Terminal ByteArray)} {metadata : Nat}
    (wire : Delivered r read handler metadata) : Delivered r (retryRange authority read) handler metadata := by
  intro offset before fragment after ok
  rcases retry_success ok with first | ⟨_, _, _, _, t, _, second⟩
  · exact wire offset before fragment after first
  · exact wire offset t fragment after second

/-- With delivery and storage evidence for the actual chunk calls, an active poll accepts
precisely the compatible page and appends the protected report. -/
public theorem protected_fallback {cursor : Remote.Cursor ByteArray ByteArray ByteArray}
    {cut : Hydra.AuthorityPromotion.State ByteArray} {source report : ByteArray} {rows : List ByteArray}
    {handler : Journal.BlobChunks (Journal.ReportHeader ByteArray) (Journal.Terminal ByteArray)}
    {metadata : Nat} {journal : Snapshot → Prop} (active : cursor.outcome = none)
    (valid : 0 < limit ∧ limit ≤ maxPageReports) (budget : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (trace : Exhausted endpoint deadline authority cursor.attempt cursor.next limit t u)
    (client : UsesClient endpoint deadline authority cursor.attempt cursor.next read reconstructionBytes)
    (pull : Returns (ReportRanges.pullM (request authority cursor.attempt cursor.next) (fuel reconstructionBytes)
      (retryRange authority read) ReadError.invalidReply) u (.ok (echo, result)) v)
    (covered : source :: rows <+: cut.protectedLog) (stored : rows[cursor.next]? = some report)
    (wire : Delivered (request authority cursor.attempt cursor.next) read handler metadata)
    (storage : Reads (request authority cursor.attempt cursor.next) handler metadata cut journal) :
    ∃ snap, journal snap ∧ Applied cut snap ∧ snap.source = source ∧ rows <+: snap.rows ∧
      ((∃ p, Remote.poll (selected endpoint authority reconstructionBytes) cursor limit s = .ok (.ok p) v) ↔
        Compatible cursor limit (request authority cursor.attempt cursor.next) snap) ∧
      ∀ p, Remote.poll (selected endpoint authority reconstructionBytes) cursor limit s = .ok (.ok p) v →
        p.reports = #[⟨cursor.next, report⟩] ∧ p.cursor.received = cursor.received.push report ∧
        p.cursor.next = cursor.next + 1 ∧ p.cursor.terminal = cursor.terminal.or snap.terminal := by
  obtain ⟨_, snap, auth, applied, binding, prefixRows, _, _, iff, advance⟩ :=
    protected_poll (cursor := cursor) covered stored (retry_delivered wire) storage pull
      (linked valid budget trace client pull) active
  refine ⟨snap, auth, applied, binding, prefixRows, iff, ?_⟩
  intro p ok; obtain ⟨fresh, pushed, next, terminal, _⟩ := advance p ok; exact ⟨fresh, pushed, next, terminal⟩

open Remote.PageHistory (Writes Entry)
open Hydra.AuthorityPromotion (State)

/-- A successful qualified range pull following actual page refusals, with delivery
and snapshot serving evidence above a common protected cut. -/
public def Ranged (state : State Entry)
    (handler : Journal.BlobChunks (Journal.ReportHeader ByteArray) (Journal.Terminal ByteArray))
    (metadata : Nat) (endpoint : Endpoint) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (start limit reconstructionBytes : Nat) (s v : World) : Prop :=
  let r := request (some id) attempt start
  (0 < limit ∧ limit ≤ maxPageReports) ∧ ∃ deadline t u read echo result,
    Returns (liftM endpoint.deadline : IO Nat) s deadline t ∧
    Exhausted endpoint deadline (some id) attempt start limit t u ∧
    UsesClient endpoint deadline (some id) attempt start read reconstructionBytes ∧
    Returns (ReportRanges.pullM r (fuel reconstructionBytes) (retryRange (some id) read)
      ReadError.invalidReply) u (.ok (echo, result)) v ∧
    Delivered r read handler metadata ∧
    ∀ offset a chunk b, Returns (handler attempt start offset r.limit metadata) a (.chunk chunk) b →
      ∃ snap, Remote.PageHistory.Served state attempt snap ∧
        ReportRanges.History.readChunk r snap.source snap.rows snap.terminal offset = some chunk

/-- The payload projection forgets the attempt header and seal. -/
public def payload (source : ByteArray) (written : List ByteArray) : State ByteArray :=
  ⟨⟨0, source :: written⟩, source :: written, List.prefix_rfl⟩

/-- Every snapshot served above the typed acknowledgement cut supplies the payload prefix needed for replay. -/
public theorem applied {state : State Entry} {producer x y source written outcome snap}
    (writes : Writes state producer attempt source x written outcome y)
    (served : Remote.PageHistory.Served state attempt snap) :
    Remote.PageHistory.Applied (payload source written) snap := by
  let cut := payload source written; obtain ⟨same, pre, _⟩ := writes.prefix served
  have prefixRows : cut.protectedLog <+: snap.source :: snap.rows := by rw [same]; exact List.cons_prefix_cons.mpr ⟨rfl, pre⟩
  exact ⟨_, _, .single (.promote _ ⟨1, snap.source :: snap.rows⟩ ⟨Nat.lt_succ_self 0, prefixRows⟩),
    rfl, prefixRows, List.prefix_rfl⟩

/-- The qualified reader returns the protected report. For a single
unmarked page the same native range calls witness the open relay. -/
public theorem acknowledged_relay {state : State Entry} {id : JournalAuthority.Id}
    {producer x y source written outcome value metadata}
    {handler : Journal.BlobChunks (Journal.ReportHeader ByteArray) (Journal.Terminal ByteArray)}
    (writes : Writes state producer attempt source x written outcome y) (stored : written[start]? = some value)
    (routed : Ranged state handler metadata endpoint id attempt start limit reconstructionBytes s v) :
    ∃ snap, Remote.PageHistory.Served state attempt snap ∧ snap.rows[start]? = some value ∧
      (readerAtAuthority endpoint id reconstructionBytes).reader.readPage attempt start limit s =
        .ok (.page ⟨attempt, source, start, #[⟨start, value⟩], snap.terminal⟩) v ∧
      (limit = 1 → snap.terminal = none →
        OpenRelay (payload source written) (Remote.PageHistory.Served state attempt)
          (some id.val) (readerAtAuthority endpoint id reconstructionBytes).reader attempt start s v) := by
  obtain ⟨valid, deadline, t, u, read, echo, result, budget, trace, client, pulled, delivered, storage⟩ := routed
  have observed : Reads (request (some id) attempt start) handler metadata (payload source written)
      (Remote.PageHistory.Served state attempt) := by
    intro offset a chunk b success; obtain ⟨snap, served, slice⟩ := storage offset a chunk b success
    exact ⟨snap, served, applied writes served, slice⟩
  obtain ⟨_, snap, served, _, _, _, exactRow, page⟩ :=
    protected_pull (source := source) (rows := written) List.prefix_rfl stored
      (retry_delivered delivered) observed pulled
  rw [page] at pulled; have returned := linked valid budget trace client pulled
  refine ⟨snap, served, exactRow, returned, ?_⟩; rintro rfl unmarked
  exact ⟨_, _, _, handler, metadata, _, _, _, _, _, _, rfl, rfl, rfl,
    retry_delivered delivered, observed, pulled, returned, unmarked⟩

/-- The ordinary page observation, including sealed snapshots. -/
public theorem acknowledged {state : State Entry} {id : JournalAuthority.Id}
    {producer x y source written outcome value metadata}
    {handler : Journal.BlobChunks (Journal.ReportHeader ByteArray) (Journal.Terminal ByteArray)}
    (writes : Writes state producer attempt source x written outcome y) (stored : written[start]? = some value)
    (routed : Ranged state handler metadata endpoint id attempt start limit reconstructionBytes s v) :
    ∃ snap, Remote.PageHistory.Served state attempt snap ∧ snap.rows[start]? = some value ∧
      (readerAtAuthority endpoint id reconstructionBytes).reader.readPage attempt start limit s =
        .ok (.page ⟨attempt, source, start, #[⟨start, value⟩], snap.terminal⟩) v := by
  obtain ⟨snap, served, exactRow, returned, _⟩ := acknowledged_relay writes stored routed
  exact ⟨snap, served, exactRow, returned⟩

end Hydra.Evaluator.Grpc.Fallback
