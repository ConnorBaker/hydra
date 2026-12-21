module

public import HydraAuthority.AuthorityPromotion
public import HydraEvaluationApi.Journal
public import HydraEvaluationApi.JournalAuthority
public import HydraEvaluationLaws.ReportReordering
public import HydraEvaluationSession.Protocol.PagedReportDelivery
public import HydraFoundationProof.WP
import all HydraAuthority.AuthorityPromotion
import all HydraEvaluationApi.Journal
import all HydraEvaluationApi.JournalAuthority
import all HydraEvaluationApi.Remote
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraEvaluationSession.Protocol.PagedReportDelivery
import all HydraIngestion.Remote
import all HydraIngestion.ReportDelivery
import all HydraIngestion.ReportStream

/-! Acceptance, delivery, replay, protected byte-journal snapshots, read/write
prefix comparisons, and delivered report inbox receipts at the journal reader. -/

namespace Hydra.Evaluator.Remote.Poll

open Hydra.Evaluator.Journal
open Hydra.Protocol
open Hydra.WP Std.WP

section Validation
set_option experimental.vcgen true

variable {S R O : Type} [DecidableEq S] [DecidableEq O]
    {before : EvaluationPages.Cursor S O} {limit : Nat} {page : Page S R O}

private theorem ordinals {rows : Array (ReportAt R)} {start stop : Nat}
    {f : ReportAt R → Nat → Except Error (ForInStep Nat)} (run : forIn rows start f = .ok stop)
    (step : ∀ row n result, f row n = .ok result → row.ordinal = n ∧ result = .yield (n + 1)) :
    ∀ i : Fin rows.size, rows[i].ordinal = start + i.val := by
  rw [← Array.forIn_toList] at run
  have go : ∀ (xs : List (ReportAt R)) n, forIn xs n f = .ok stop → ∀ i (h : i < xs.length), xs[i].ordinal = n + i := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih =>
      intro n ok i h; rw [List.forIn_cons] at ok
      cases hfx : f x n with
      | error => simp [hfx, bind, Except.bind] at ok
      | ok res => obtain ⟨ord, rfl⟩ := step x n res hfx; cases i with
        | zero => simpa using ord
        | succ j => simp only [hfx, bind, Except.bind] at ok; simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n + 1) ok j (by simpa using h)
  exact fun i => Array.getElem_toList _ ▸ go _ _ run i.val (by simp)

private theorem valid {marker : Option (Terminal O)} (start : page.start = before.ordinal)
    (ok : validatePage before.attempt before.source before.ordinal before.terminal page limit = .ok marker)
    (gap : ∀ m, marker = some m → before.ordinal < m.reportCount → 0 < page.reports.size) :
    marker = (before.advance page).terminal ∧ EvaluationPages.Accepts before limit page := by
  unfold validatePage at ok
  have hthrown : ∀ {α β : Type} (e : Error) (f : α → Except Error β), (throw e >>= f) = .error e := fun _ _ => rfl
  simp only [hthrown, pure_bind] at ok
  iterate 5 (split at ok <;> try contradiction)
  rename_i _ att src _ size
  cases old : before.terminal <;> cases raw : page.terminal <;> simp only [old, raw] at ok
  all_goals repeat split at ok <;> try contradiction
  all_goals
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    split at ok <;> [simp at ok; skip]
    cases ok
    have positions := ordinals ‹_› fun row n res step => by split at step <;> [exact ⟨beq_iff_eq.mp ‹_›, (Except.ok.inj step).symm⟩; contradiction]
    refine ⟨?_, att, src, start, Nat.le_of_not_gt size, start ▸ positions, ?_, ?_, ?_⟩ <;>
      simp [EvaluationPages.Cursor.advance, old, raw] at * <;> first | assumption | omega | grind

variable {reader : Reader S R O} {s t : World}

/-- A successful fresh pull came from the reader at the exact position.
The returned marker can be from an earlier read. The original response
is retained here so that its projected reply is not silently rewritten. -/
public theorem fresh
    (ok : pollFresh reader before.attempt before.source before.ordinal before.terminal limit s =
      .ok (.ok page) t) :
    0 < limit ∧ ∃ raw, reader.readPage before.attempt before.ordinal limit s = .ok (.page raw) t ∧
      EvaluationPages.Accepts before limit raw ∧
      page = {raw with terminal := (before.advance raw).terminal} := by
  obtain ⟨raw, pos, read, start, marker, observed, gap, rfl⟩ : ∃ raw,
      0 < limit ∧ reader.readPage before.attempt before.ordinal limit s = .ok (.page raw) t ∧
      raw.start = before.ordinal ∧
      ∃ marker, validatePage before.attempt before.source before.ordinal before.terminal raw limit = .ok marker ∧
      (∀ m, marker = some m → before.ordinal < m.reportCount → 0 < raw.reports.size) ∧
      page = {raw with terminal := marker} := by
    apply Triple.of_ok ok; unfold pollFresh; vcgen; all_goals try grind
    subst_vars; rename_i pageRaw _ hres _
    cases observed : validatePage before.attempt before.source before.ordinal before.terminal pageRaw limit with
    | error => simp [observed, Bind.bind, Except.bind] at hres
    | ok marker =>
      refine ⟨pageRaw, by simp only [beq_iff_eq] at *; omega, ‹_›, by simp only [bne_iff_ne, ne_eq, not_not] at *; grind, marker, observed, ?_, ?_⟩
      · rintro m rfl unread; by_contra empty
        have : pageRaw.reports.isEmpty = true := Array.isEmpty_iff.mpr (Array.eq_empty_of_size_eq_zero (by omega))
        simp [observed, Bind.bind, Except.bind, Pure.pure, Except.pure, this, unread] at hres
      · cases marker <;> simp only [observed, Bind.bind, Except.bind, Pure.pure, Except.pure] at hres <;> grind
  obtain ⟨eq, good⟩ := valid start observed gap; exact ⟨pos, raw, read, good, by rw [← eq]⟩

/-- Session cursor at the actual caller's accepted position. -/
@[expose] public def position (cursor : Cursor S R O) : EvaluationPages.Cursor S O :=
  ⟨cursor.attempt, cursor.source, cursor.next, cursor.terminal⟩

variable [DecidableEq R] {cursor : Cursor S R O} {progress : Progress S R O}

/-- An open poll accepted the original page. The caller retains its prior
reports, appends the fresh rows and preserves the first observed marker. -/
public theorem observed
    (active : cursor.outcome = none)
    (run : poll reader cursor limit s = .ok (.ok progress) t) :
    0 < limit ∧ ∃ raw, reader.readPage cursor.attempt cursor.next limit s = .ok (.page raw) t ∧
      EvaluationPages.Accepts (position cursor) limit raw ∧ progress.reports = raw.reports ∧
      progress.cursor.received = cursor.received ++ raw.reports.map (·.report) ∧
      position progress.cursor = (position cursor).advance raw := by
  obtain ⟨page, read, rfl⟩ : ∃ page, pollFresh reader cursor.attempt cursor.source cursor.next cursor.terminal limit s = .ok (.ok page) t ∧
      progress = ⟨⟨cursor.attempt, cursor.source, cursor.received ++ page.reports.map (·.report), page.terminal⟩, page.reports⟩ := by
    apply Triple.of_ok run; unfold poll; vcgen; all_goals grind
  obtain ⟨pos, raw, got, good, rfl⟩ := fresh (before := position cursor) read
  exact ⟨pos, raw, got, good, rfl, rfl, by simp [position, Cursor.next, EvaluationPages.Cursor.advance]⟩

private theorem poll_single {reader : Reader S R O} {cursor : Cursor S R O} {limit : Nat} {s t : World}
    {report : R} {marker : Option (Terminal O)} (active : cursor.outcome = none) (pos : 0 < limit)
    (read : reader.readPage cursor.attempt cursor.next limit s = .ok (.page ⟨cursor.attempt, cursor.source, cursor.next, #[⟨cursor.next, report⟩], marker⟩) t)
    (agree : ∀ m n, cursor.terminal = some m → marker = some n → n = m) (bound : ∀ m, cursor.terminal.or marker = some m → cursor.next < m.reportCount) :
    poll reader cursor limit s = .ok (.ok ⟨⟨cursor.attempt, cursor.source, cursor.received.push report, cursor.terminal.or marker⟩, #[⟨cursor.next, report⟩]⟩) t := by
  let raw : Page S R O := ⟨cursor.attempt, cursor.source, cursor.next, #[⟨cursor.next, report⟩], marker⟩
  have valid : validatePage cursor.attempt cursor.source cursor.next cursor.terminal raw limit = .ok (cursor.terminal.or marker) := by
    cases old : cursor.terminal <;> cases new : marker <;>
      simp [old, new, raw, validatePage, Nat.ne_of_gt pos, Nat.not_lt.mpr pos, bind, Except.bind, pure, Except.pure, ← Array.forIn_toList] at agree bound ⊢
    all_goals first | exact bound | (rw [agree]; simp; exact bound)
  have fresh : pollFresh reader cursor.attempt cursor.source cursor.next cursor.terminal limit s = .ok (.ok {raw with terminal := cursor.terminal.or marker}) t := by
    unfold pollFresh; simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos), Bool.false_eq_true, ↓reduceIte]
    rw [EIO.bind_of_ok _ read]; apply Triple.ok_of; vcgen; all_goals try grind
    dsimp only [raw] at valid; rw [valid]; cases cursor.terminal.or marker <;> simp [Bind.bind, Except.bind, Pure.pure, Except.pure]
  unfold poll; simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos), active, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ fresh]; dsimp only
  rw [show cursor.received ++ Array.map (·.report) raw.reports = cursor.received.push report by simp [raw]]; exact EIO.pure_eq _ _

end Validation

section Delivery
set_option experimental.vcgen true

open Hydra.Protocol.PagedReportDelivery

variable {S R O N J D : Type} [DecidableEq S] [DecidableEq O] [DecidableEq R]
    {reader : Reader S R O} {limit : Nat} {cursor : Cursor S R O}
    {progress : Progress S R O} {s t : World}

/-- The session stops only when the consumer has the whole declared prefix. -/
@[expose] public def phase (c : Cursor S R O) : EvaluationPages.Phase S O :=
  if c.outcome.isSome then .ended (position c) else .ready (position c)

omit [DecidableEq S] [DecidableEq O] [DecidableEq R] in
private theorem drained (c : Cursor S R O) :
    c.outcome.isSome ↔ (position c).Drained := by
  rw [EvaluationPages.Cursor.drained_iff]
  cases h : c.terminal <;> simp [position, Cursor.outcome, Cursor.completedMarker, h]
  exact eq_comm

/-- The typed reply carries the actual page even when an earlier marker
allows the caller to finish. -/
public theorem response
    (active : cursor.outcome = none)
    (run : poll reader cursor limit s = .ok (.ok progress) t) :
    0 < limit ∧ ∃ raw, reader.readPage cursor.attempt cursor.next limit s = .ok (.page raw) t ∧
      ∃ reply : EvaluationPages.Message R (.awaiting (position cursor) limit) (phase progress.cursor),
        reply.response = some (.page raw) := by
  obtain ⟨pos, raw, read, good, _, _, next⟩ := observed active run
  refine ⟨pos, raw, read, ?_⟩; unfold phase
  by_cases done : progress.cursor.outcome.isSome
  · rw [ite_eq_left done, next]; exact ⟨.finish _ _ _ good (next ▸ (drained _).mp done), rfl⟩
  · rw [ite_eq_right done, next]; exact ⟨.more _ _ _ good (next ▸ mt (drained _).mpr done), rfl⟩

/-- The accepted pull and page have exactly the implementation's delivery
list. This models the inbox only. Application callbacks are separate. -/
public theorem projection [DecidableEq N] [DecidableEq J] [DecidableEq D]
    (interpret : R → N × Except D J)
    (state : ReportDelivery.State N J D O)
    (active : cursor.outcome = none)
    (run : poll reader cursor limit s = .ok (.ok progress) t) :
    ∃ raw, reader.readPage cursor.attempt cursor.next limit s = .ok (.page raw) t ∧
      let labels : List (Observation S R O) :=
        [.pull limit, .page raw (completedMarker (position progress.cursor))]
      deliveries interpret labels = progress.delivery interpret ∧
      (transport interpret).MTr (.ready (position cursor), state) labels
        (Phase.afterPage (position progress.cursor), state.run (progress.delivery interpret)) := by
  obtain ⟨pos, raw, read, good, rows, _, next⟩ := observed active run
  refine ⟨raw, read, ?_⟩; dsimp only; rw [next]
  have same := page_deliveries_match_progress interpret raw (position cursor) progress rows
    (congrArg EvaluationPages.Cursor.ordinal next) (congrArg EvaluationPages.Cursor.terminal next)
  have pull : (transport interpret).Tr (.ready (position cursor), state) (.pull limit) (.reading (position cursor) limit, state) := ⟨Read.pull _ _ pos, rfl⟩
  exact ⟨by simp [← same, deliveries, Language.Hom.lift_eq_flatMap, events],
    .stepL pull (.stepL ⟨Read.page _ _ _ good, by simp [← same, deliveries, Language.Hom.lift_eq_flatMap]⟩ .refl)⟩

/-- A positive-limit poll of an already drained cursor returns local progress
without asking the reader. Its delivery list can repeat the end marker. -/
public theorem cached (reader : Reader S R O) (s : World)
    (done : cursor.outcome.isSome) (positive : 0 < limit) :
    ∃ progress, poll reader cursor limit s = .ok (.ok progress) s ∧
      progress.cursor = cursor ∧ progress.reports = #[] := by
  refine ⟨⟨cursor, #[]⟩, Triple.ok_of ?_, rfl, rfl⟩
  unfold poll; simp only [show (limit == 0) = false by simp; omega, Bool.false_eq_true, done, ↓reduceIte]; vcgen

/-- Any propagated IO failure comes from a pull at this cursor, which can be
retried. This includes local decoding failures after a successful wire reply. -/
public theorem failed {cause : IO.Error}
    (run : poll reader cursor limit s = .error cause t) :
    0 < limit ∧ cursor.outcome = none ∧
      reader.readPage cursor.attempt cursor.next limit s = .error cause t ∧
      EvaluationPages.Path R (.ready (position cursor)) (.retry (position cursor)) := by
  obtain ⟨pos, active, read⟩ : ∃ _ : 0 < limit, cursor.outcome = none ∧
      reader.readPage cursor.attempt cursor.next limit s = .error cause t := by
    apply Triple.of_error run; unfold poll pollFresh; vcgen <;> try grind
    cases hc : cursor.outcome <;> simp_all
  exact ⟨pos, active, read, .tail (.single ⟨.pull _ _ pos⟩) ⟨.transportFailure _ _⟩⟩

omit [DecidableEq S] [DecidableEq R] [DecidableEq O] in
/-- A prior marker survives a page which does not repeat it. -/
public theorem retained (before : EvaluationPages.Cursor S O) (page : Page S R O) :
    (before.advance page).terminal = before.terminal.or page.terminal := by
  simp [EvaluationPages.Cursor.advance]

omit [DecidableEq S] [DecidableEq R] [DecidableEq O] in
/-- While outcome remains unavailable a second pull starts at this cursor. -/
public theorem afterPage {c : Cursor S R O} (active : c.outcome = none) :
    Phase.afterPage (position c) = .ready (position c) := by
  have empty : c.completedMarker = none := by simpa [Cursor.outcome] using active
  change (if c.completedMarker.isSome then _ else _) = _; simp [empty]

end Delivery

section Progress

open ReportDelivery
open ReportStream (Reports)

variable {S R O N J D I K P : Type}

private theorem kept [DecidableEq N] [DecidableEq J] [DecidableEq D]
    {state : State N J D O} {k : Nat} {x : N × Except D J}
    (h : state.reports.positions[k]? = some x) (suffix : List (Event N J D O)) :
    (state.run suffix).reports.positions[k]? = some x := by
  induction suffix generalizing state with
  | nil => exact h
  | cons event _ ih =>
    refine ih ?_; cases event with | ended => exact h | report p n a => ?_
    simp only [State.deliver]
    by_cases same : p = k <;> [ (subst p; rwa [Reports.receive_occupied _ _ _ _ h]); rwa [Reports.receive_other _ _ _ _ _ _ same] ]

private theorem pending [DecidableEq N] [DecidableEq J] [DecidableEq D]
    (state : State N J D O) (rows : List (ReportAt R)) (interpret : R → N × Except D J) :
    (state.run (rows.map fun r => .report r.ordinal (interpret r.report).1 (interpret r.report).2)).marker =
      state.marker := by
  induction rows generalizing state with | nil => rfl | cons _ _ ih => exact ih _

/-- If the first row reports a job and the next pull fails, the inbox
has no end marker and keeps that job visible through any later deliveries.
Producers, application callbacks and dispatch are outside this statement. -/
public theorem interrupted [DecidableEq S] [DecidableEq O] [DecidableEq R]
    [DecidableEq N] [DecidableEq J] [DecidableEq D]
    {reader retry : Reader S R O} {attempt : Attempt} {binding : S}
    {limit next : Nat} {p : Progress S R O} {s t v : World} {cause : IO.Error}
    {row : ReportAt R} {rest : List (ReportAt R)} {name : N} {job : J}
    (interpret : R → N × Except D J) (source : Hydra.Evaluation.InputObservation I K P)
    (first : poll reader (Cursor.initial attempt binding) limit s = .ok (.ok p) t)
    (head : p.reports.toList = row :: rest) (positive : interpret row.report = (name, .ok job))
    (cut : poll retry p.cursor next t = .error cause v) :
    (∃ raw, reader.readPage attempt 0 limit s = .ok (.page raw) t ∧ raw.reports.toList = row :: rest) ∧
    retry.readPage attempt p.cursor.next next t = .error cause v ∧
    (State.initial.run (p.delivery interpret)).marker = none ∧
    ∀ later, ((State.initial.run (p.delivery interpret ++ later)).project source).discovery.lookup name =
      .present job := by
  classical
  obtain ⟨_, raw, read, _, rows, _, advanced⟩ := observed (cursor := Cursor.initial (Report := R) (Outcome := O) attempt binding) rfl first
  obtain ⟨_, openCursor, failure, _⟩ := failed cut
  have unsealed : p.cursor.completedMarker = none := by simpa [Cursor.outcome] using openCursor
  refine ⟨⟨raw, read, rows ▸ head⟩, (show p.cursor.attempt = attempt from congrArg EvaluationPages.Cursor.attempt advanced) ▸ failure,
    by simp only [Progress.delivery, unsealed, Option.map_none, Option.toList_none, List.append_nil]; exact pending State.initial p.reports.toList interpret,
    fun later => ?_⟩
  simp only [Progress.delivery, head, List.map_cons, positive, List.cons_append]
  apply Reports.lookup_present_of_received _ _ _ row.ordinal
  apply kept (state := (State.initial : State N J D O).deliver (.report row.ordinal name (.ok job)))
  exact Reports.receive_fresh Reports.empty none row.ordinal name (.ok job) rfl (by simp [Reports.empty]) (by simp [Reports.empty])

/-- A completed open poll delivers an end event at the retained count.
The response that supplied the last rows need not itself repeat the marker. -/
public theorem terminal [DecidableEq S] [DecidableEq O] [DecidableEq R]
    {reader : Reader S R O} {cursor : Cursor S R O} {limit : Nat}
    {p : Progress S R O} {s t : World} {outcome : O}
    (interpret : R → N × Except D J)
    (active : cursor.outcome = none)
    (run : poll reader cursor limit s = .ok (.ok p) t)
    (finished : p.cursor.outcome = some outcome) :
    ∃ raw, reader.readPage cursor.attempt cursor.next limit s = .ok (.page raw) t ∧
      cursor.terminal.or raw.terminal = some ⟨p.cursor.next, outcome⟩ ∧
      (p.delivery interpret).getLast? = some (.ended ⟨p.cursor.next, outcome, none⟩) := by
  obtain ⟨_, raw, read, _, _, _, next⟩ := observed active run
  obtain ⟨⟨count, value⟩, found, rfl⟩ : ∃ m, p.cursor.completedMarker = some m ∧ m.outcome = outcome := by
    simpa [Cursor.outcome] using finished
  have complete : p.cursor.completedMarker = some ⟨p.cursor.next, value⟩ :=
    (by simp [Cursor.completedMarker] at found; exact found.2 : count = p.cursor.next) ▸ found
  have atEnd := complete; simp [Cursor.completedMarker] at atEnd
  exact ⟨raw, read, (congrArg EvaluationPages.Cursor.terminal next).symm.trans atEnd,
    by simp [Progress.delivery, complete]⟩

/-- A retry at the same cursor can use a different reader or limit. This
path explains the polling observations only, independently of call delivery. -/
public theorem retry [DecidableEq S] [DecidableEq O] [DecidableEq R]
    {first second : Reader S R O} {cursor : Cursor S R O} {limit next : Nat}
    {p : Progress S R O} {s t u : World} {cause : IO.Error}
    (cut : poll first cursor limit s = .error cause t)
    (run : poll second cursor next t = .ok (.ok p) u) :
    EvaluationPages.Path R (.ready (position cursor)) (.retry (position cursor)) ∧
    EvaluationPages.Path R (.retry (position cursor)) (phase p.cursor) := by
  obtain ⟨_, active, _, path⟩ := failed cut
  obtain ⟨pos, _, _, reply, _⟩ := response active run
  exact ⟨path, .tail (.single ⟨.retryPull _ _ pos⟩) ⟨reply⟩⟩

end Progress

section Verification
set_option experimental.vcgen true

variable {authority : JournalAuthority.Id} {handle : JournalAuthority.Reader authority}
  {α : Type} {identify : ByteArray → α} {expected : Page α α α}
  {attempt : Attempt} {start limit : Nat} {s t : World}

/-- The exact byte check needs no fingerprint assumption. -/
public theorem evidence_id (page : Page ByteArray ByteArray ByteArray) :
    page.evidence id = page := by
  cases page; simp [Page.evidence]

/-- One encoded component of this observation. -/
@[expose] public def Payload (page : Page ByteArray ByteArray ByteArray) (bytes : ByteArray) : Prop :=
  page.source = bytes ∨ (∃ row ∈ page.reports, row.report = bytes) ∨
    ∃ marker, page.terminal = some marker ∧ marker.outcome = bytes

/-- Separation is required only between components of the two observations.
An arbitrary fingerprint, including a constant one, need not satisfy it. -/
public theorem evidence_exact {seen trusted : Page ByteArray ByteArray ByteArray}
    (same : seen.evidence identify = trusted.evidence identify)
    (separates : ∀ x y, Payload seen x → Payload trusted y → identify x = identify y → x = y) :
    seen = trusted := by
  obtain ⟨a, x, n, xs, s⟩ := seen; obtain ⟨b, y, m, ys, t⟩ := trusted
  simp only [Page.evidence, Page.mk.injEq] at same
  obtain ⟨rfl, source, rfl, rows, marker⟩ := same
  refine Page.mk.injEq .. |>.mpr ⟨rfl, separates _ _ (.inl rfl) (.inl rfl) source, rfl, ?_, ?_⟩
  · refine Array.ext (by simpa using congrArg Array.size rows) fun i hi hj => ?_
    have row := congrArg (·[i]?) rows
    simp only [Array.getElem?_map, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq, ReportAt.mk.injEq] at row
    exact congrArg₂ ReportAt.mk row.1 (separates _ _ (.inr (.inl ⟨xs[i], Array.getElem_mem hi, rfl⟩)) (.inr (.inl ⟨ys[i], Array.getElem_mem hj, rfl⟩)) row.2)
  · cases s <;> cases t <;> simp only [Option.map_some, Option.map_none, Option.some.injEq, Terminal.mk.injEq] at marker ⊢ <;> try contradiction
    exact congrArg₂ Terminal.mk marker.1 (separates _ _ (.inr (.inr ⟨_, rfl, rfl⟩)) (.inr (.inr ⟨_, rfl, rfl⟩)) marker.2)

variable [DecidableEq α]

private theorem verifyPage_readPage_eq :
    (handle.verifyPage identify expected).reader.readPage attempt start limit s =
      (do
        let answer ← handle.reader.readPage attempt start limit
        match answer with
        | .page page => if page.evidence identify = expected then pure () else throw (IO.userError "journal page differs from independent evidence")
        | _ => pure ()
        pure answer) s := by
  unfold JournalAuthority.Reader.verifyPage; rw [JournalAuthority.Reader.reader_checkPages]; unfold JournalAuthority.checkPages
  refine congrArg (fun k => (handle.reader.readPage attempt start limit >>= k) s) (funext fun answer => ?_)
  cases answer with | page => dsimp only; split <;> simp | _ => rfl

/-- Success is the original qualified read at exactly the same states,
with all components compared before the cursor can merge any marker. -/
public theorem verified_page {page : Page ByteArray ByteArray ByteArray} :
    (handle.verifyPage identify expected).reader.readPage attempt start limit s = .ok (.page page) t ↔
      handle.reader.readPage attempt start limit s = .ok (.page page) t ∧
      page.evidence identify = expected := by
  rw [verifyPage_readPage_eq]
  exact ⟨fun run => by apply Triple.of_ok run; vcgen; all_goals grind,
    fun ⟨read, same⟩ => by rw [EIO.bind_of_ok _ read]; dsimp only; rw [ite_eq_left same, EIO.pure_eq]⟩

/-- A mismatch fails after the original read, before polling can consume
the page. There is no extra read or replacement observation. -/
public theorem verified_rejection {page : Page ByteArray ByteArray ByteArray}
    (read : handle.reader.readPage attempt start limit s = .ok (.page page) t)
    (different : page.evidence identify ≠ expected) :
    (handle.verifyPage identify expected).reader.readPage attempt start limit s =
      .error (IO.userError "journal page differs from independent evidence") t := by
  rw [verifyPage_readPage_eq, EIO.bind_of_ok _ read]; dsimp only; rw [ite_eq_right different, EIO.bind_throw_eq]

/-- Observations without a page keep the original status. -/
public theorem verified_status {result : ReadResult ByteArray ByteArray ByteArray}
    (read : handle.reader.readPage attempt start limit s = .ok result t)
    (status : ∀ page, result ≠ .page page) :
    (handle.verifyPage identify expected).reader.readPage attempt start limit s = .ok result t := by
  rw [verifyPage_readPage_eq, EIO.bind_of_ok _ read]
  cases result with | page p => exact (status p rfl).elim | _ => exact EIO.pure_eq _ _

/-- Transport exceptions are returned unchanged, with no check or retry. -/
public theorem verified_failure {cause : IO.Error}
    (failed : handle.reader.readPage attempt start limit s = .error cause t) :
    (handle.verifyPage identify expected).reader.readPage attempt start limit s = .error cause t := by
  rw [verifyPage_readPage_eq]; exact EIO.bind_of_error _ failed

/-- Only an active poll performs a read. Its fresh rows and next position
come from the actual checked page, independently of its transport route. -/
public theorem verified {cursor : Cursor ByteArray ByteArray ByteArray}
    {progress : Progress ByteArray ByteArray ByteArray}
    (active : cursor.outcome = none)
    (run : poll (handle.verifyPage identify expected).reader cursor limit s = .ok (.ok progress) t) :
    ∃ page, handle.reader.readPage cursor.attempt cursor.next limit s = .ok (.page page) t ∧
      page.evidence identify = expected ∧ progress.reports = page.reports ∧
      progress.cursor.received = cursor.received ++ page.reports.map (·.report) ∧
      position progress.cursor = (position cursor).advance page := by
  obtain ⟨_, page, read, _, rows, received, next⟩ := observed active run
  obtain ⟨original, same⟩ := verified_page.mp read; exact ⟨page, original, same, rows, received, next⟩

end Verification

section Replay

variable {S R O : Type} [DecidableEq S] [DecidableEq R] [DecidableEq O]

/-- Fresh rows observed across polls, starting at a possibly resumed cursor.
Readers and limits can change. A retry after an IO failure keeps the cursor. -/
public inductive Calls (first : Cursor S R O) (initial : World) :
    List (ReportAt R) → Cursor S R O → World → Prop where
  /-- Start from the supplied cursor without consuming any new rows. -/
  | start : Calls first initial [] first initial
  /-- Append exactly the reports returned by a successful poll of the active cursor. -/
  | step {rows cursor s t} {reader : Reader S R O} {limit} {p : Progress S R O}
      (prior : Calls first initial rows cursor s) (active : cursor.outcome = none)
      (ok : poll reader cursor limit s = .ok (.ok p) t) :
      Calls first initial (rows ++ p.reports.toList) p.cursor t
  /-- Application work or an idle wait that leaves the cursor in use. -/
  | between {rows cursor s t} {action : IO Unit}
      (prior : Calls first initial rows cursor s) (ran : action s = .ok () t) :
      Calls first initial rows cursor t
  /-- An I/O failure advances the external state but retains the cursor for retry. -/
  | retry {rows cursor s t} {reader : Reader S R O} {limit} {cause : IO.Error}
      (prior : Calls first initial rows cursor s)
      (cut : poll reader cursor limit s = .error cause t) :
      Calls first initial rows cursor t

omit [DecidableEq R] in
private theorem page_prefix (prior journal : List R) (rows : List (ReportAt R))
    (ordinal : ∀ i (h : i < rows.length), rows[i].ordinal = prior.length + i) :
    prior ++ rows.map (·.report) <+: journal ↔
      prior <+: journal ∧ ∀ row ∈ rows, journal[row.ordinal]? = some row.report := by
  refine ⟨fun all => ⟨(List.prefix_append _ _).trans all, fun row mem => ?_⟩, fun ⟨before, fresh⟩ => List.prefix_iff_getElem?.mpr fun i h => ?_⟩
  · obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp mem; rw [ordinal i h]
    have same := List.prefix_iff_getElem?.mp all (prior.length + i) (by simpa using h)
    simpa [List.getElem_append_right] using same
  · by_cases old : i < prior.length
    · rw [List.getElem_append_left old]; exact List.prefix_iff_getElem?.mp before i old
    · simp only [List.length_append, List.length_map] at h
      have inside : i - prior.length < rows.length := by omega
      have same := fresh rows[i - prior.length] (List.getElem_mem inside)
      rw [ordinal _ inside, Nat.add_sub_of_le (by omega)] at same
      rw [List.getElem_append_right (by omega), List.getElem_map]; exact same

variable {first last : Cursor S R O} {initial final : World} {rows : List (ReportAt R)}

/-- Starting at any retained cursor, successful polls append precisely the
fresh reports in ordinal order. Empty pages and I/O failures consume no positions.
This local check permits changes of reader and page limit. -/
public theorem Calls.positions (calls : Calls first initial rows last final) :
    last.received.toList = first.received.toList ++ rows.map (·.report) ∧
    last.next = first.next + rows.length ∧
    rows.map ReportAt.ordinal = List.range' first.next rows.length := by
  induction calls with
  | start => simp
  | between _ _ ih | retry _ _ ih => exact ih
  | @step rows cursor s t reader limit p _ active ok ih =>
    obtain ⟨_, raw, _, good, same, appended, _⟩ := observed active ok
    have page : raw.reports.toList.map ReportAt.ordinal = List.range' cursor.next raw.reports.size :=
      List.ext_getElem (by simp) fun i hi _ => by simpa [position] using good.contiguous ⟨i, by simpa using hi⟩
    simp only [same, List.map_append, List.length_append, Array.length_toList, page]
    exact ⟨by simp [appended, ih.1],
      by simp only [Cursor.next, appended, Array.size_append, Array.size_map]; exact (congrArg (· + raw.reports.size) ih.2.1).trans (Nat.add_assoc _ _ _),
      by rw [ih.2.2, ih.2.1]; simpa only [one_mul] using List.range'_append (s := first.next) (step := 1) (m := rows.length) (n := raw.reports.size)⟩

/-- An independent journal explains the retained prefix exactly when it
agrees with the resumed rows and every newly observed report at its ordinal. -/
public theorem Calls.prefix_iff (calls : Calls first initial rows last final) (journal : List R) :
    last.received.toList <+: journal ↔
      first.received.toList <+: journal ∧ ∀ row ∈ rows, journal[row.ordinal]? = some row.report := by
  obtain ⟨appended, _, ordinals⟩ := calls.positions
  rw [appended]; exact page_prefix _ _ _ fun i h => by simpa [List.getElem?_eq_getElem h, h, Cursor.next] using congrArg (·[i]?) ordinals

/-- At completion the retained seal must also declare the journal length.
The final reader need not have supplied the seal. -/
public theorem Calls.complete_iff (calls : Calls first initial rows last final)
    {outcome : O} (done : last.outcome = some outcome) (journal : List R) :
    last.received.toList = journal ↔
      last.terminal = some ⟨journal.length, outcome⟩ ∧
      first.received.toList <+: journal ∧ ∀ row ∈ rows, journal[row.ordinal]? = some row.report := by
  rw [← calls.prefix_iff]
  cases marker : last.terminal with
  | none => simp [Cursor.outcome, Cursor.completedMarker, marker] at done
  | some m =>
    obtain ⟨count, value⟩ := m; simp [Cursor.outcome, Cursor.completedMarker, marker, Cursor.next] at done
    obtain ⟨rfl, rfl⟩ := done
    exact ⟨fun h => h ▸ ⟨rfl, List.prefix_rfl⟩, fun ⟨same, pre⟩ => pre.eq_of_length (by simpa using same)⟩

/-- Two readers offer the same attempt, source, count and outcome.
Each supplies a row from its own constant two-row journal. Polling
the first and resuming with the second completes a different list. -/
public theorem mixed_readers (s : World) :
    let attempt : Attempt := ⟨1, 1⟩
    let start : Cursor Unit Bool Unit := Cursor.initial attempt ()
    let reader (value : Bool) : Reader Unit Bool Unit :=
      ⟨fun requested n limit => do
        if requested != attempt then return .unknown
        if n > 2 then return .offsetAhead 2
        let batch := if n < 2 && limit > 0 then #[⟨n, value⟩] else #[]
        return .page ⟨attempt, (), n, batch, some ⟨2, ()⟩⟩⟩
    ∃ p q : Progress Unit Bool Unit,
      poll (reader false) start 1 s = .ok (.ok p) s ∧ p.cursor.outcome = none ∧
      poll (reader true) p.cursor 1 s = .ok (.ok q) s ∧
      Calls start s [⟨0, false⟩, ⟨1, true⟩] q.cursor s ∧
      q.cursor.outcome = some () ∧ q.cursor.received = #[false, true] ∧
      ∀ value, q.cursor.received ≠ #[value, value] := by
  intro attempt start reader
  have first := poll_single (reader := reader false) (cursor := start) (limit := 1) (s := s) (report := false) (marker := some ⟨2, ()⟩) rfl (by decide)
    (by simp [reader, start, Cursor.initial, Cursor.next]; exact EIO.pure_eq _ _) (by simp [start, Cursor.initial]) (by simp [start, Cursor.initial, Cursor.next])
  have next := poll_single (reader := reader true) (cursor := ⟨attempt, (), #[false], some ⟨2, ()⟩⟩) (limit := 1) (s := s) (report := true) (marker := some ⟨2, ()⟩) rfl (by decide)
    (by simp [reader, Cursor.next]; exact EIO.pure_eq _ _) (by simp) (by simp [Cursor.next])
  exact ⟨_, _, first, rfl, next, Calls.step (Calls.step .start rfl first) rfl next, rfl, rfl, fun value => by cases value <;> decide⟩

end Replay

end Hydra.Evaluator.Remote.Poll

namespace Hydra.Evaluator.Remote.PageHistory

open Hydra.AuthorityPromotion (State)
open Hydra.Protocol Hydra.WP Std.WP
open Journal

/-- One observation of an attempt. Its outcome, when present, seals all rows. -/
public structure Snapshot where
  /-- The retained input binding. -/
  source : ByteArray
  /-- Retained reports in ordinal order. -/
  rows : List ByteArray
  /-- The committed outcome in this observation, absent while open. -/
  outcome : Option ByteArray

/-- The seal count is the length of this snapshot, independent of page size. -/
@[expose] public def Snapshot.terminal (snap : Snapshot) : Option (Terminal ByteArray) :=
  snap.outcome.map fun outcome => ⟨snap.rows.length, outcome⟩

/-- The source and reports are applied at an eligible epoch above this cut. -/
@[expose] public def Applied (start : State ByteArray) (snap : Snapshot) : Prop :=
  ∃ finish epoch, Relation.ReflTransGen State.Step start finish ∧
    finish.CanServe epoch (snap.source :: snap.rows)

/-- The protected observations of one provisioned attempt, in commit order. -/
public inductive Entry where
  | bind (attempt : Attempt) (source : ByteArray)
  | report (bytes : ByteArray)
  | seal (marker : Terminal ByteArray)

/-- A sealed journal ends with its marker, even when it has no rows. -/
@[expose] public def log (attempt : Attempt) (snap : Snapshot) : List Entry :=
  .bind attempt snap.source :: (snap.rows.map Entry.report ++ snap.terminal.toList.map Entry.seal)

/-- A provisioned authority protected all the observations at this cut. -/
@[expose] public def Covered (state : State Entry) (attempt : Attempt) (snap : Snapshot) : Prop :=
  log attempt snap <+: state.protectedLog

/-- At an eligible serving epoch, a single applied snapshot above the cut. -/
@[expose] public def Served (state : State Entry) (attempt : Attempt) (snap : Snapshot) : Prop :=
  ∃ finish epoch, Relation.ReflTransGen State.Step state finish ∧
    finish.CanServe epoch (log attempt snap)

/-- Open prefixes may grow. A sealed attempt cannot gain or lose a report
or change its outcome. -/
public structure Extends (prior later : Snapshot) : Prop where
  source : later.source = prior.source
  rows : prior.rows <+: later.rows
  sealed : prior.outcome.isSome → later = prior

private def row : Entry → Option ByteArray | .report bytes => some bytes | _ => none
private def marker : Entry → Option (Terminal ByteArray) | .seal value => some value | _ => none

variable {state : State Entry} {attempt : Attempt} {prior later : Snapshot}

/-- Promotion preserves the whole protected observation. It imposes
no order between two independently served unprotected suffixes. -/
public theorem monotone (covered : Covered state attempt prior) (served : Served state attempt later) :
    Extends prior later := by
  obtain ⟨finish, epoch, steps, applied⟩ := served
  have pre := List.cons_prefix_cons.mp (List.IsPrefix.trans covered (State.served_prefix_of_steps steps applied))
  have source := (Entry.bind.inj pre.1).2.symm
  have rows : prior.rows <+: later.rows := by simpa [List.filterMap_map, Function.comp_def, row] using pre.2.filterMap row
  have seals : prior.terminal.toList <+: later.terminal.toList := by simpa [List.filterMap_map, Function.comp_def, marker] using pre.2.filterMap marker
  refine ⟨source, rows, ?_⟩
  cases prior; cases later; simp only [Snapshot.terminal] at rows source seals ⊢
  rename_i t1 _ _ t2; cases t1 <;> cases t2 <;> simp at seals ⊢; exact ⟨source, (rows.eq_of_length seals.1).symm, seals.2.symm⟩

/-- At an exact cut these conditions are also sufficient in the promotion
model. A permitted newer writer may carry any extension of an open prefix.
This does not promise physical availability of such a writer. -/
public theorem served_iff (exact : state.protectedLog = log attempt prior) :
    Served state attempt later ↔ Extends prior later := by
  refine ⟨monotone (by rw [Covered, exact]), fun ext => ?_⟩
  have allowed : state.protectedLog <+: log attempt later := by
    rw [exact]; cases h : prior.outcome with
    | some => rw [ext.sealed (by simp [h])]
    | none => obtain ⟨tail, rows⟩ := ext.rows; simp [log, Snapshot.terminal, h, ← rows, ext.source, List.append_assoc]
  exact ⟨_, state.writer.epoch + 1, .single (.promote state ⟨state.writer.epoch + 1, log attempt later⟩ ⟨Nat.lt_succ_self _, allowed⟩), rfl, allowed, List.prefix_rfl⟩

/-- Protecting only source and report bytes would admit a missing seal.
Protecting the terminal observation rules out that same reply. -/
public theorem missing_seal {bytes : State ByteArray}
    (covered : Covered state attempt prior) (done : prior.outcome.isSome)
    (applied : Applied bytes prior) :
    Applied bytes {prior with outcome := none} ∧
    ¬ Served state attempt {prior with outcome := none} :=
  ⟨applied, fun served => by
    have eq := congrArg Snapshot.outcome ((monotone covered served).sealed done)
    simp [← eq] at done⟩

/-- Deployment premise at one particular opening call. A successful page
has a witness at the requested authority and attempt, including the first
retained row if present and the marker visible at that snapshot. No guarantee
of delivery, producer progress or future service is required. -/
@[expose] public def Probe (state : State Entry) (reader : Journal.Reader ByteArray ByteArray ByteArray)
    (attempt : Attempt) (initial : World) : Prop :=
  ∀ page final, reader.readPage attempt 0 1 initial = .ok (.page page) final →
    ∃ snap, Served state attempt snap ∧ page.source = snap.source ∧
      page.reports.toList.map (·.report) = snap.rows.take 1 ∧ page.terminal = snap.terminal

/-- At a common cut, the resumed bytes and each subsequently accepted row
must be covered. Their witnessing snapshots may differ. -/
public structure ProtectedReplay (state : State Entry) (first : Cursor ByteArray ByteArray ByteArray)
    (rows : List (ReportAt ByteArray)) : Prop where
  resumed : ∃ snap, Covered state first.attempt snap ∧ snap.source = first.source ∧
    first.received.toList <+: snap.rows
  recorded : ∀ entry ∈ rows, ∃ snap, Covered state first.attempt snap ∧
    snap.rows[entry.ordinal]? = some entry.report

variable {first last : Cursor ByteArray ByteArray ByteArray} {initial final : World}
  {rows : List (ReportAt ByteArray)}

/-- A finite replay, including a retry after an interrupted poll, retains an
ordered prefix of every later served snapshot. No seal is necessary. -/
public theorem replay_prefix (calls : Poll.Calls first initial rows last final)
    (protectedRows : ProtectedReplay state first rows)
    (served : Served state first.attempt later) :
    later.source = first.source ∧ last.received.toList <+: later.rows := by
  obtain ⟨_, prior, source, retained⟩ := protectedRows.resumed; have grows := monotone prior served
  refine ⟨grows.source.trans source, (calls.prefix_iff _).mpr ⟨retained.trans grows.rows, fun entry mem => ?_⟩⟩
  obtain ⟨_, protectedAt, stored⟩ := protectedRows.recorded entry mem; obtain ⟨inside, equal⟩ := List.getElem?_eq_some_iff.mp stored
  exact (List.prefix_iff_getElem?.mp (monotone protectedAt served).rows _ inside).trans (congrArg some equal)

private theorem sealed_of_covered {count : Nat} {outcome : ByteArray}
    (marker : ∃ snap, Covered state attempt snap ∧ snap.terminal = some ⟨count, outcome⟩)
    (served : Served state attempt later) :
    later.rows.length = count ∧ later.outcome = some outcome := by
  obtain ⟨snap, covered, eq⟩ := marker
  obtain ⟨value, found, equal⟩ := Option.map_eq_some_iff.mp eq
  have preserved := (monotone covered served).sealed (by simp [found])
  subst later; obtain ⟨hcount, rfl⟩ := Terminal.mk.inj equal
  exact ⟨hcount, found⟩

/-- Completion additionally requires protection of the marker seen by
the poller, which may come from a different call than the final row. -/
public theorem replay_complete {outcome : ByteArray}
    (calls : Poll.Calls first initial rows last final)
    (protectedRows : ProtectedReplay state first rows)
    (done : last.outcome = some outcome)
    (marker : ∃ snap, Covered state first.attempt snap ∧ snap.terminal = last.terminal)
    (served : Served state first.attempt later) :
    last.received.toList = later.rows ∧ later.outcome = some outcome := by
  have preserved := (replay_prefix calls protectedRows served).2
  cases seen : last.terminal with
  | none => simp [Cursor.outcome, Cursor.completedMarker, seen] at done
  | some value =>
    simp [Cursor.outcome, Cursor.completedMarker, seen] at done
    obtain ⟨len, out⟩ := sealed_of_covered (seen ▸ marker) served
    exact ⟨preserved.eq_of_length (by simpa [Cursor.next] using (len.trans done.1).symm), out.trans (congrArg some done.2)⟩

section JournalPrefix

local notation "BytesCursor" => Cursor ByteArray ByteArray ByteArray
local notation "BytesStore" => Store ByteArray ByteArray ByteArray

/-- A finite sequence of store observations from a fresh begin. Only
acknowledgements of the next ordinal count. An uncertain append can be
retried at that position by a store client. Capture itself stops on
an append error. Intervening work need not be observed. -/
public inductive Writes (state : State Entry) (store : BytesStore) (attempt : Attempt)
    (source : ByteArray) (initial : World) : List ByteArray → Option ByteArray → World → Prop where
  /-- Create the attempt and protect its source binding before counting appends. -/
  | begin {t} (fresh : store.begin attempt source initial = .ok .created t)
      (bound : Covered state attempt ⟨source, [], none⟩) : Writes state store attempt source initial [] none t
  /-- Acknowledge the next ordinal once, including replay after an uncertain append. -/
  | append {rows s t bytes receipt}
      (prior : Writes state store attempt source initial rows none s)
      (returned : store.append attempt rows.length bytes s = .ok receipt t)
      (accepted : receipt = .appended ∨ receipt = .replayed)
      (stored : ∃ snap, Covered state attempt snap ∧ snap.rows[rows.length]? = some bytes) :
      Writes state store attempt source initial (rows ++ [bytes]) none t
  /-- Acknowledge a protected terminal marker at the current count. -/
  | finish {rows s t outcome receipt}
      (prior : Writes state store attempt source initial rows none s)
      (returned : store.seal attempt ⟨rows.length, outcome⟩ s = .ok receipt t)
      (accepted : receipt = .sealed ∨ receipt = .replayed)
      (marker : ∃ snap, Covered state attempt snap ∧ snap.terminal = some ⟨rows.length, outcome⟩) :
      Writes state store attempt source initial rows (some outcome) t
  /-- An append error leaves the acknowledged count and rows unchanged. -/
  | lost {rows s t bytes cause}
      (prior : Writes state store attempt source initial rows none s)
      (cut : store.append attempt rows.length bytes s = .error cause t) :
      Writes state store attempt source initial rows none t
  /-- An intervening successful action preserves the recorded acknowledgements. -/
  | between {rows s t} {action : IO Unit}
      (prior : Writes state store attempt source initial rows none s)
      (ran : action s = .ok () t) : Writes state store attempt source initial rows none t

variable {store : BytesStore} {source : ByteArray} {start stop : World} {written : List ByteArray}

/-- The next write position counts receipts, including exact replays.
Its bytes form a prefix even if the final append reply was lost. -/
public theorem Writes.prefix {result : Option ByteArray}
    (writes : Writes state store attempt source start written result stop)
    (served : Served state attempt later) :
    later.source = source ∧ written <+: later.rows ∧
    ∀ outcome, result = some outcome → written = later.rows ∧ later.outcome = some outcome := by
  induction writes with
  | begin _ bound => exact ⟨(monotone bound served).source, List.nil_prefix, by simp⟩
  | between _ _ ih | lost _ _ ih => exact ih
  | @append rows _ _ bytes _ _ _ _ stored ih =>
    obtain ⟨snap, covered, atRow⟩ := stored; obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp atRow
    obtain ⟨valid, eq⟩ := List.getElem?_eq_some_iff.mp (same ▸ List.prefix_iff_getElem?.mp (monotone covered served).rows _ inside)
    exact ⟨ih.1, List.prefix_iff_eq_take.mpr (by rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem valid, eq, ← List.prefix_iff_eq_take.mp ih.2.1]), by simp⟩
  | finish _ _ _ marker ih =>
    refine ⟨ih.1, ih.2.1, fun answer matchAnswer => ?_⟩; cases matchAnswer
    obtain ⟨len, out⟩ := sealed_of_covered marker served; exact ⟨ih.2.1.eq_of_length len.symm, out⟩

/-- A raw page can expose a shorter batch than requested. Protect its
actual slice and any visible seal. A missing marker makes no claim that
the producer is still running. This explains exposed bytes, without
requiring the witness to be the physical serving snapshot. -/
@[expose] public def CoveredPage (state : State Entry) (page : Page ByteArray ByteArray ByteArray) : Prop :=
  ∃ snap, Covered state page.attempt snap ∧ snap.source = page.source ∧
    page.reports.toList.map (·.report) <+: snap.rows.drop page.start ∧
    (page.terminal.isSome → snap.terminal = page.terminal)

/-- Successful active polls with a storage explanation for the actual
page returned. Readers, limits and visible seals may vary. -/
public inductive Reads (state : State Entry) (first : BytesCursor) (initial : World) :
    List (ReportAt ByteArray) → BytesCursor → World → Prop where
  /-- Start at the supplied cursor with no newly received rows. -/
  | start : Reads state first initial [] first initial
  /-- Advance by the actual rows and cursor from one successful active poll. -/
  | step {rows cursor s t limit} {reader : Reader ByteArray ByteArray ByteArray}
      {p : Progress ByteArray ByteArray ByteArray}
      (prior : Reads state first initial rows cursor s) (active : cursor.outcome = none)
      (ok : poll reader cursor limit s = .ok (.ok p) t)
      (storage : ∀ raw, reader.readPage cursor.attempt cursor.next limit s = .ok (.page raw) t →
        CoveredPage state raw) :
      Reads state first initial (rows ++ p.reports.toList) p.cursor t
  /-- A failed poll leaves the recorded rows and cursor available for retry. -/
  | retry {rows cursor s t limit cause} {reader : Reader ByteArray ByteArray ByteArray}
      (prior : Reads state first initial rows cursor s)
      (cut : poll reader cursor limit s = .error cause t) :
      Reads state first initial rows cursor t
  /-- An intervening successful action preserves the reader's observations. -/
  | between {rows cursor s t} {action : IO Unit}
      (prior : Reads state first initial rows cursor s) (ran : action s = .ok () t) :
      Reads state first initial rows cursor t

variable {first last : BytesCursor} {reports : List (ReportAt ByteArray)}

/-- An earlier marker can justify completion after a later page without one. -/
@[expose] public def CoveredMarker (state : State Entry) (attempt : Attempt) (cursor : BytesCursor) : Prop :=
  cursor.terminal.isSome → ∃ snap, Covered state attempt snap ∧ snap.terminal = cursor.terminal

public theorem Reads.replay (reads : Reads state first initial reports last final)
    (resumed : ProtectedReplay state first [])
    (marker : CoveredMarker state first.attempt first) :
    Poll.Calls first initial reports last final ∧ last.attempt = first.attempt ∧
    last.source = first.source ∧ ProtectedReplay state first reports ∧
    CoveredMarker state first.attempt last := by
  induction reads with
  | start => exact ⟨.start, rfl, rfl, resumed, marker⟩ | between _ ran ih => exact ⟨.between ih.1 ran, ih.2⟩ | retry _ cut ih => exact ⟨.retry ih.1 cut, ih.2⟩
  | @step rows cursor s t limit reader p _ active ok storage ih =>
    obtain ⟨calls, att, src, previous, known⟩ := ih
    obtain ⟨_, raw, read, good, exactRows, _, advanced⟩ := Poll.observed active ok
    obtain ⟨snap, covered, _, slice, sealed⟩ := storage raw read
    rw [good.sameAttempt, show (Poll.position cursor).attempt = first.attempt from att] at covered
    refine ⟨.step calls active ok, (congrArg EvaluationPages.Cursor.attempt advanced).trans att,
      (congrArg EvaluationPages.Cursor.source advanced).trans src, ⟨previous.resumed, fun entry mem => ?_⟩, ?_⟩
    · rcases List.mem_append.mp mem with old | fresh
      · exact previous.recorded entry old
      obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp (exactRows ▸ fresh)
      have row := List.prefix_iff_getElem?.mp slice i (by simpa using inside)
      rw [List.getElem?_drop, List.getElem_map, good.sameStart] at row
      exact ⟨snap, covered, (Array.getElem_toList _ ▸ good.contiguous ⟨i, by simpa using inside⟩ : raw.reports.toList[i].ordinal = _) ▸ row⟩
    · unfold CoveredMarker; rw [show p.cursor.terminal = cursor.terminal.or raw.terminal from congrArg EvaluationPages.Cursor.terminal advanced]
      cases h : cursor.terminal with | none => exact fun seen => ⟨snap, covered, sealed seen⟩ | some old => exact fun _ => let ⟨p, b, e⟩ := known (by simp [h]); ⟨p, b, e.trans h⟩

/-- Retries and idle reads do not consume ordinals. Account for every
physical row, including repeated bytes and non-job records. -/
public theorem Reads.positions (reads : Reads state first initial reports last final) :
    last.received.toList = first.received.toList ++ reports.map (·.report) ∧
    last.next = first.next + reports.length := by
  have calls : Poll.Calls first initial reports last final := by
    induction reads with | start => exact .start | step _ a ok _ ih => exact ih.step a ok | retry _ c ih => exact ih.retry c | between _ r ih => exact ih.between r
  exact ⟨calls.positions.1, calls.positions.2.1⟩

/-- A fresh begin protects the initial cursor even when neither process
has seen a report or a seal. -/
public theorem Writes.origin {result : Option ByteArray}
    (writes : Writes state store attempt source start written result stop) :
    ProtectedReplay state (Cursor.initial attempt source) [] := by
  suffices bound : Covered state attempt ⟨source, [], none⟩ from ⟨⟨_, bound, rfl, List.prefix_rfl⟩, by simp⟩
  induction writes with
  | begin _ bound => exact bound
  | append _ _ _ _ ih | finish _ _ _ _ ih | lost _ _ ih | between _ _ ih => exact ih

/-- Compare independent IO histories at a common protection cut. Each
side may lag the other. Having observed both completions, one knows the
same ordered bytes and outcome on both sides. This is about physical
rows before any interpretation, filtering or consumer callback. -/
public theorem prefixes {result : Option ByteArray}
    (writes : Writes state store attempt source start written result stop)
    (reads : Reads state (Cursor.initial attempt source) initial reports last final)
    (served : Served state attempt later) :
    later.source = source ∧ written <+: later.rows ∧ last.received.toList <+: later.rows ∧
    (written <+: last.received.toList ∨ last.received.toList <+: written) ∧
    ∀ a b, result = some a → last.outcome = some b →
      written = last.received.toList ∧ a = b := by
  obtain ⟨calls, _, _, recorded, marker⟩ := reads.replay writes.origin (by simp [CoveredMarker, Cursor.initial])
  obtain ⟨identity, produced, sealed⟩ := writes.prefix served
  have consumed := (replay_prefix calls recorded served).2
  refine ⟨identity, produced, consumed, List.prefix_or_prefix_of_prefix produced consumed, fun a b done finished => ?_⟩
  have seen : last.terminal.isSome := by cases eq : last.terminal <;> simp [Cursor.outcome, Cursor.completedMarker, eq] at finished ⊢
  obtain ⟨allWritten, producer⟩ := sealed a done; obtain ⟨allRead, consumer⟩ := replay_complete calls recorded finished (marker seen) served
  exact ⟨allWritten.trans allRead.symm, Option.some.inj (producer.symm.trans consumer)⟩

/-- Even from an empty consumer cursor the protected row can be visible
despite an append error and zero acknowledged rows.
This example describes the observations alone. -/
public theorem consumer_ahead (s : World) :
    ∃ state, ∃ store : BytesStore, ∃ attempt source later last reports,
      store.append attempt 0 ByteArray.empty s = .error (IO.userError "reply lost") s ∧
      Writes state store attempt source s [] none s ∧
      Reads state (Cursor.initial attempt source) s reports last s ∧
      Served state attempt later ∧ last.next = 1 ∧ last.outcome = none := by
  let attempt : Attempt := ⟨1, 0⟩; let source := ByteArray.empty; let snap : Snapshot := ⟨source, [source], none⟩
  let state : State Entry := ⟨⟨1, log attempt snap⟩, log attempt snap, List.prefix_rfl⟩
  let store : BytesStore := ⟨fun _ _ => pure .created, fun _ _ _ => throw (IO.userError "reply lost"),
    fun _ _ => pure .unknown, ⟨fun _ _ _ => pure (.page ⟨attempt, source, 0, #[⟨0, source⟩], none⟩)⟩⟩
  have ok := Poll.poll_single (reader := store.reader) (cursor := Cursor.initial attempt source) (limit := 1) (s := s)
    (report := source) (marker := none) rfl (by decide) (by simp [store, Cursor.initial, Cursor.next]; exact EIO.pure_eq _ _)
    (by simp [Cursor.initial]) (by simp [Cursor.initial])
  exact ⟨state, store, attempt, source, snap, _, _, EIO.throw_eq _ _,
    .lost (bytes := source) (cause := IO.userError "reply lost") (.begin (EIO.pure_eq _ _) ⟨[.report source], rfl⟩) (EIO.throw_eq _ _),
    .step .start rfl ok (fun page read => by cases (EIO.pure_ok read).1; exact ⟨snap, List.prefix_rfl, rfl, List.prefix_rfl, fun _ => rfl⟩),
    (served_iff (state := state) (attempt := attempt) (prior := snap) rfl).mpr ⟨rfl, List.prefix_rfl, fun _ => rfl⟩, rfl, rfl⟩

end JournalPrefix

section Inbox

open ReportDelivery (Event State)
open ReportStream (EndMarker)

variable {N J D : Type}

/-- A supplied attribution to a fresh poll of this attempt. Earlier calls
may include failures. Only the last poll supplies events, even if the
cursor already retains more reports. -/
@[expose] public def Receipt (cut : Hydra.AuthorityPromotion.State Entry) (attempt : Attempt)
    (interpret : ByteArray → (N × Except D J)) (event : Event N J D ByteArray) : Prop :=
  ∃ (first : Cursor ByteArray ByteArray ByteArray), ∃ initial rows cursor s t limit reader p,
    first.attempt = attempt ∧
    ProtectedReplay cut first [] ∧ CoveredMarker cut first.attempt first ∧
    Reads cut first initial rows cursor s ∧ cursor.outcome = none ∧
    poll reader cursor limit s = .ok (.ok p) t ∧
    (∀ raw, reader.readPage cursor.attempt cursor.next limit s = .ok (.page raw) t →
      CoveredPage cut raw) ∧ event ∈ p.delivery interpret

variable {cut : Hydra.AuthorityPromotion.State Entry} {attempt : Attempt}
  {interpret : ByteArray → (N × Except D J)} {later : Snapshot} {event : Event N J D ByteArray}

/-- Match a delivered report to its protected ordinal or a drained marker
to the served seal. The marker supplies no independent name coverage. -/
public theorem Receipt.observed (receipt : Receipt cut attempt interpret event)
    (served : Served cut attempt later) :
    match event with
    | .report i n a => later.rows[i]?.map interpret = some (n, a)
    | .ended m => later.outcome = some m.terminal ∧
        m.reportCount = later.rows.length ∧ m.certificate = none := by
  obtain ⟨first, initial, rows, cursor, s, t, limit, reader, p, rfl, prior, known, history, active, ok, storage, delivered⟩ := receipt
  obtain ⟨calls, _, _, covered, marker⟩ := (history.step active ok storage).replay prior known
  unfold Progress.delivery at delivered
  rcases List.mem_append.mp delivered with row | tail
  · obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp row
    simp [((calls.prefix_iff _).mp (replay_prefix calls covered served).2).2 entry (List.mem_append_right _ mem)]
  · obtain ⟨m, done, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp tail)
    have finished : p.cursor.outcome = some m.outcome := by simp [Cursor.outcome, done]
    obtain ⟨allRows, answer⟩ := replay_complete calls covered finished (marker (by simp [(Option.filter_eq_some_iff.mp done).1])) served
    exact ⟨answer, (eq_of_beq (Option.filter_eq_some_iff.mp done).2).trans (by simp [← allRows, Cursor.next]), rfl⟩

private theorem indexed (values : List (N × Except D J)) :
    ∃ table : Std.HashMap Nat (N × Except D J), ∀ i : Nat, table[i]? = values[i]? := by
  induction values using List.reverseRecOn with
  | nil => exact ⟨∅, by simp⟩
  | append_singleton xs x ih =>
    obtain ⟨table, correct⟩ := ih
    exact ⟨table.insert xs.length x, fun i => by rw [Std.HashMap.getElem?_insert, correct]; grind [List.getElem?_append_left, List.getElem?_append_right]⟩

/-- Construct a compatible inbox from one served journal. Name agreement
is independent of protection of the raw bytes at their ordinals. -/
public theorem Receipt.witnesses {events : List (Event N J D ByteArray)}
    (receipts : ∀ e ∈ events, Receipt cut attempt interpret e)
    (served : Served cut attempt later)
    (consistent : ∀ x ∈ later.rows, ∀ y ∈ later.rows,
      (interpret x).1 = (interpret y).1 → (interpret x).2 = (interpret y).2) :
    ∃ w, State.Witnesses w events := by
  obtain ⟨table, lookup⟩ := indexed (later.rows.map interpret)
  simp only [List.getElem?_map] at lookup
  have agrees : ∀ (i j : Nat) n a b, table[i]? = some (n, a) → table[j]? = some (n, b) → a = b := by
    intro i j n a b first second; rw [lookup] at first second
    obtain ⟨x, left, hx⟩ := Option.map_eq_some_iff.mp first
    obtain ⟨y, right, hy⟩ := Option.map_eq_some_iff.mp second
    simpa only [hx, hy] using consistent x (List.mem_of_getElem? left) y (List.mem_of_getElem? right) (by rw [hx, hy])
  refine ⟨⟨⟨table, agrees⟩, later.outcome.map fun o => ⟨later.rows.length, o, none⟩⟩, fun e mem => ?_, fun m i n a finished reported => ?_⟩
  · cases e with
    | report i n a => exact (lookup i).trans ((receipts _ mem).observed served)
    | ended m => obtain ⟨done, count, cert⟩ := (receipts _ mem).observed served; simp [State.Retains, done, ← count, ← cert]
  · obtain ⟨_, pos, _⟩ := Option.map_eq_some_iff.mp ((receipts _ reported).observed served)
    rw [((receipts _ finished).observed served).2.1]; exact (List.getElem?_eq_some_iff.mp pos).choose

/-- Starting empty, the inbox retains exactly the delivered events.
Reordering, replay and partial delivery are allowed. Readiness counts
distinct positions and requires delivery of the seal itself. -/
public theorem Receipt.accounted [DecidableEq N] [DecidableEq J] [DecidableEq D]
    {events : List (Event N J D ByteArray)}
    (receipts : ∀ e ∈ events, Receipt cut attempt interpret e)
    (served : Served cut attempt later)
    (consistent : ∀ x ∈ later.rows, ∀ y ∈ later.rows,
      (interpret x).1 = (interpret y).1 → (interpret x).2 = (interpret y).2) :
    (∀ e, State.Retains (State.initial.run events) e ↔ e ∈ events) ∧
    ∀ m, (State.initial.run events).ready = some m ↔
      .ended m ∈ events ∧ ∀ i < later.rows.length, ∃ n a, .report i n a ∈ events := by
  obtain ⟨w, compatible⟩ := Receipt.witnesses receipts served consistent
  refine ⟨State.retains_iff_mem compatible, fun m => ?_⟩
  rw [State.ready_iff_all_positions compatible]
  by_cases arrived : Event.ended m ∈ events <;> [rw [((receipts _ arrived).observed served).2.1]; simp [arrived]]

/-- A resumed poll completes from an earlier seal and one markerless
row. Delivering its last report twice to an empty inbox still misses the
first position. Delivering both positions in reverse order succeeds. -/
public theorem duplicate_gap (s : World) :
    let b := ByteArray.empty
    let interpret : ByteArray → Unit × Except Unit Unit := fun _ => ((), .ok ())
    let row (i : Nat) := Event.report (Terminal := ByteArray) i () (interpret b).2
    let m : EndMarker Unit ByteArray := ⟨2, b, none⟩
    let full := [.ended m, row 1, row 0]
    let gap := [.ended m, row 1, row 1]
    ∃ cut attempt reader p q,
      Served cut attempt ⟨b, [b, b], some b⟩ ∧
      poll reader (Cursor.initial attempt b) 1 s = .ok (.ok p) s ∧
      p.cursor.outcome = none ∧ p.delivery interpret = [row 0] ∧
      poll reader p.cursor 1 s = .ok (.ok q) s ∧
      q.cursor.outcome = some b ∧ q.delivery interpret = [row 1, .ended m] ∧
      (∀ e ∈ full, Receipt cut attempt interpret e) ∧
      (∀ e ∈ gap, Receipt cut attempt interpret e) ∧
      (State.initial.run full).ready = some m ∧ (State.initial.run gap).ready ≠ some m := by
  intro b interpret row m full gap
  let attempt : Attempt := ⟨1, 0⟩; let snap : Snapshot := ⟨b, [b, b], some b⟩
  let state : Hydra.AuthorityPromotion.State Entry := ⟨⟨1, log attempt snap⟩, log attempt snap, List.prefix_rfl⟩
  let page (n : Nat) : Journal.Page ByteArray ByteArray ByteArray := ⟨attempt, b, n, #[⟨n, b⟩], if n = 0 then some ⟨2, b⟩ else none⟩
  let reader : Journal.Reader ByteArray ByteArray ByteArray := ⟨fun _ n _ => pure (.page (page n))⟩
  let start := Cursor.initial (Report := ByteArray) (Outcome := ByteArray) attempt b
  let p : Progress ByteArray ByteArray ByteArray := ⟨⟨attempt, b, #[b], some ⟨2, b⟩⟩, (page 0).reports⟩
  have first := Poll.poll_single (reader := reader) (cursor := start) (limit := 1) (s := s) (report := b) (marker := some ⟨2, b⟩)
    rfl (by decide) (by simp [reader, start, Cursor.initial, Cursor.next, page]; exact EIO.pure_eq _ _) (by simp [start, Cursor.initial]) (by simp [start, Cursor.initial, Cursor.next])
  have next := Poll.poll_single (reader := reader) (cursor := p.cursor) (limit := 1) (s := s) (report := b) (marker := none)
    rfl (by decide) (by simp [reader, p, Cursor.next, page]; exact EIO.pure_eq _ _) (by simp [p]) (by simp [p, Cursor.next])
  have served : Served state attempt snap := (served_iff (prior := snap) rfl).mpr ⟨rfl, List.prefix_rfl, fun _ => rfl⟩
  have tail : ∀ e ∈ [row 1, .ended m], Receipt state attempt interpret e := fun e mem =>
    ⟨p.cursor, s, [], p.cursor, s, s, 1, reader, _, rfl, ⟨⟨snap, List.prefix_rfl, rfl, ⟨[b], rfl⟩⟩, by simp⟩, fun _ => ⟨snap, List.prefix_rfl, rfl⟩,
      .start, rfl, next, fun raw read => by cases (EIO.pure_ok read).1; exact ⟨snap, List.prefix_rfl, rfl, List.prefix_rfl, by simp [page, p, Cursor.next]⟩, mem⟩
  have entire : ∀ e ∈ full, Receipt state attempt interpret e := by
    have zero : Receipt state attempt interpret (row 0) :=
      ⟨start, s, [], start, s, s, 1, reader, _, rfl, ⟨⟨snap, List.prefix_rfl, rfl, List.nil_prefix⟩, by simp⟩, by simp [CoveredMarker, start, Cursor.initial],
        .start, rfl, first, fun raw read => by cases (EIO.pure_ok read).1; exact ⟨snap, List.prefix_rfl, rfl, ⟨[b], rfl⟩, fun _ => rfl⟩, .head _⟩
    simp [full, zero, tail _ (.head _), tail _ (.tail _ (.head _))]
  have lost : ∀ e ∈ gap, Receipt state attempt interpret e := by simp [gap, tail _ (.head _), tail _ (.tail _ (.head _))]
  refine ⟨state, attempt, reader, _, _, served, first, rfl, rfl, next, rfl, rfl, entire, lost,
    ((Receipt.accounted entire served (by intros; rfl)).2 m).mpr ⟨.head _, fun i inside => ⟨(), .ok (),
      by rcases (show i = 0 ∨ i = 1 by change i < 2 at inside; omega) with rfl | rfl <;> simp [full, row, interpret]⟩⟩,
    fun ready => by obtain ⟨_, _, mem⟩ := (((Receipt.accounted lost served (by intros; rfl)).2 m).mp ready).2 0 (by decide); simp [gap, row] at mem⟩

end Inbox

end Hydra.Evaluator.Remote.PageHistory
