module

public import HydraEvaluationSession.Protocol.PagedReportDelivery
public import HydraEvaluationApi.JournalAuthority
import all HydraEvaluationApi.JournalAuthority
import all HydraEvaluationSession.Protocol.PagedReportDelivery
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraIngestion.Remote
import all HydraEvaluationApi.Remote
import all HydraIngestion.ReportDelivery
import all HydraIngestion.ReportStream
import HydraFoundationProof.WP

/-! Acceptance and delivery at the journal reader. The poller can retain a
marker from an older read while accepting fresh rows. The projected reply
uses the reader's actual page. The inbox receives the marker only after
the last declared row. Journal consistency and producer attribution remain
separate from this local validation. -/

namespace Hydra.Evaluator.Remote.Poll

open Hydra.Evaluator.Journal
open Hydra.Protocol
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

section Validation

variable {S R O : Type} [DecidableEq S] [DecidableEq O]
    {before : EvaluationPages.Cursor S O} {limit : Nat} {page : Page S R O}

private theorem bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β}
    (ok : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [bind, Except.bind]

private theorem ordinals {rows : Array (ReportAt R)} {start stop : Nat}
    {f : ReportAt R → Nat → Except Error (ForInStep Nat)}
    (run : forIn rows start f = .ok stop)
    (step : ∀ row n result, f row n = .ok result → row.ordinal = n ∧ result = .yield (n + 1)) :
    ∀ i : Fin rows.size, rows[i].ordinal = start + i.val := by
  rw [← Array.forIn_toList] at run
  suffices ∀ (xs : List (ReportAt R)) n, forIn xs n f = .ok stop →
      ∀ i : Nat, ∀ h : i < xs.length, xs[i].ordinal = n + i by
    intro i
    have eq := this _ _ run i.val (by simp)
    rw [Array.getElem_toList] at eq
    exact eq
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro n ok i h
    rw [List.forIn_cons] at ok
    obtain ⟨result, one, rest⟩ := bind_ok ok
    obtain ⟨ord, rfl⟩ := step x n result one
    cases i with
    | zero => simpa using ord
    | succ i =>
      have eq := ih (n + 1) rest i (by simpa using h)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using eq

private theorem thrown {α β : Type} (e : Error) (f : α → Except Error β) :
    (throw e >>= f) = .error e := rfl

private theorem valid {marker : Option (Terminal O)}
    (start : page.start = before.ordinal)
    (ok : validatePage before.attempt before.source before.ordinal before.terminal page limit = .ok marker)
    (gap : ∀ m, marker = some m → before.ordinal < m.reportCount → 0 < page.reports.size) :
    marker = (before.advance page).terminal ∧ EvaluationPages.Accepts before limit page := by
  unfold validatePage at ok
  simp only [thrown, pure_bind] at ok
  iterate 5 (split at ok <;> try contradiction)
  rename_i _ att src _ size
  have rows : page.reports.size ≤ limit := Nat.le_of_not_gt size
  cases old : before.terminal <;> cases raw : page.terminal <;> simp only [old, raw] at ok
  all_goals repeat split at ok <;> try contradiction
  all_goals
    obtain ⟨last, loop, returned⟩ := bind_ok ok
    cases returned
    have positions := ordinals loop (by
      intro row n result step
      split at step
      · rename_i equal
        cases step
        exact ⟨beq_iff_eq.mp equal, rfl⟩
      · contradiction)
    rw [start] at positions
    clear ok loop
    refine ⟨?_, att, src, start, rows, positions, ?_, ?_, ?_⟩ <;>
      simp [EvaluationPages.Cursor.advance, old, raw] at * <;> first | assumption | omega | grind

variable {reader : Reader S R O} {s t : Token}

section
set_option experimental.vcgen true

/-- A successful fresh pull came from the reader at the exact position.
The returned marker can be from an earlier read. The original response
is retained here so that its projected reply is not silently rewritten. -/
public theorem fresh
    (ok : pollFresh reader before.attempt before.source before.ordinal before.terminal limit s =
      .ok (.ok page) t) :
    0 < limit ∧ ∃ raw, reader.readPage before.attempt before.ordinal limit s = .ok (.page raw) t ∧
      EvaluationPages.Accepts before limit raw ∧
      page = {raw with terminal := (before.advance raw).terminal} := by
  have hspec : ∃ raw,
      0 < limit ∧
      reader.readPage before.attempt before.ordinal limit s = .ok (.page raw) t ∧
      raw.start = before.ordinal ∧
      ∃ marker, validatePage before.attempt before.source before.ordinal before.terminal raw limit = .ok marker ∧
      (∀ m, marker = some m → before.ordinal < m.reportCount → 0 < raw.reports.size) ∧
      page = {raw with terminal := marker} := by
    apply Triple.of_ok ok
    unfold pollFresh
    vcgen
    all_goals try grind
    subst_vars
    rename_i pageRaw _ hres _
    cases observed : validatePage before.attempt before.source before.ordinal before.terminal pageRaw limit with
    | error => simp [observed, Bind.bind, Except.bind] at hres
    | ok marker =>
      refine ⟨pageRaw, ?_, by assumption, ?_, marker, observed, ?_, ?_⟩
      · simp only [beq_iff_eq] at *; omega
      · simp only [bne_iff_ne, ne_eq, not_not] at *; grind
      · rintro m hme unread
        by_contra empty
        subst hme
        have absent : pageRaw.reports.isEmpty = true :=
          Array.isEmpty_iff.mpr (Array.eq_empty_of_size_eq_zero (by omega))
        simp only [observed, Bind.bind, Except.bind, Pure.pure, Except.pure, absent, unread,
          decide_true, Bool.and_self, ↓reduceIte] at hres
        cases hres
      · cases marker <;>
          simp only [observed, Bind.bind, Except.bind, Pure.pure, Except.pure] at hres <;>
          grind
  obtain ⟨raw, pos, read, start, marker, observed, gap, rfl⟩ := hspec
  obtain ⟨eq, good⟩ := valid start observed gap
  exact ⟨pos, raw, read, good, by rw [← eq]⟩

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
  have hread : ∃ page, pollFresh reader cursor.attempt cursor.source cursor.next cursor.terminal limit s =
      .ok (.ok page) t ∧
      progress = ⟨⟨cursor.attempt, cursor.source,
        cursor.received ++ page.reports.map (·.report), page.terminal⟩, page.reports⟩ := by
    apply Triple.of_ok run
    unfold poll
    vcgen
    all_goals grind
  obtain ⟨page, read, rfl⟩ := hread
  obtain ⟨pos, raw, got, good, rfl⟩ := fresh (before := position cursor) read
  exact ⟨pos, raw, got, good, rfl, rfl, by simp [position, Cursor.next, EvaluationPages.Cursor.advance]⟩

end

end Validation

section Delivery

open Hydra.Protocol.PagedReportDelivery

variable {S R O N J D : Type} [DecidableEq S] [DecidableEq O] [DecidableEq R]
    {reader : Reader S R O} {limit : Nat} {cursor : Cursor S R O}
    {progress : Progress S R O} {s t : Token}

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
  refine ⟨pos, raw, read, ?_⟩
  unfold phase
  by_cases done : progress.cursor.outcome.isSome
  · rw [ite_eq_left done]
    have closed := (drained _).mp done
    rw [next] at closed ⊢
    exact ⟨.finish _ _ _ good closed, rfl⟩
  · rw [ite_eq_right done]
    have pending := mt (drained _).mpr done
    rw [next] at pending ⊢
    exact ⟨.more _ _ _ good pending, rfl⟩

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
  refine ⟨raw, read, ?_⟩
  dsimp only
  rw [next]
  have same := page_deliveries_match_progress interpret raw (position cursor) progress rows
    (congrArg EvaluationPages.Cursor.ordinal next) (congrArg EvaluationPages.Cursor.terminal next)
  have pull : (transport interpret).Tr (.ready (position cursor), state) (.pull limit)
      (.reading (position cursor) limit, state) := ⟨Read.pull _ _ pos, rfl⟩
  refine ⟨?_, .stepL pull (.stepL ?_ .refl)⟩
  · rw [← same]
    simp [deliveries, Language.Hom.lift_eq_flatMap, events]
  · refine ⟨Read.page _ _ _ good, ?_⟩
    rw [← same]
    simp [deliveries, Language.Hom.lift_eq_flatMap]

section
set_option experimental.vcgen true

/-- A positive-limit poll of an already drained cursor returns local progress
without asking the reader. Its delivery list can repeat the end marker. -/
public theorem cached (reader : Reader S R O) (s : Token)
    (done : cursor.outcome.isSome) (positive : 0 < limit) :
    ∃ progress, poll reader cursor limit s = .ok (.ok progress) s ∧
      progress.cursor = cursor ∧ progress.reports = #[] := by
  refine ⟨⟨cursor, #[]⟩, ?_, rfl, rfl⟩
  apply Triple.ok_of
  unfold poll
  simp only [show (limit == 0) = false by simp; omega, Bool.false_eq_true, done, ↓reduceIte]
  vcgen

/-- Any propagated IO failure comes from a pull at this cursor, which can be
retried. This includes local decoding failures after a successful wire reply. -/
public theorem failed {cause : IO.Error}
    (run : poll reader cursor limit s = .error cause t) :
    0 < limit ∧ cursor.outcome = none ∧
      reader.readPage cursor.attempt cursor.next limit s = .error cause t ∧
      EvaluationPages.Path R (.ready (position cursor)) (.retry (position cursor)) := by
  have hinfo : ∃ _ : 0 < limit, cursor.outcome = none ∧
      reader.readPage cursor.attempt cursor.next limit s = .error cause t := by
    apply Triple.of_error run
    unfold poll pollFresh
    vcgen
    all_goals try grind
    cases hc : cursor.outcome <;> simp_all
  exact ⟨hinfo.1, hinfo.2.1, hinfo.2.2,
    .tail (.single ⟨.pull _ _ hinfo.1⟩) ⟨.transportFailure _ _⟩⟩

end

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
  change (if c.completedMarker.isSome then _ else _) = _
  simp [empty]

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
  | cons event suffix ih =>
    apply ih (state := state.deliver event)
    cases event with
    | ended => exact h
    | report p n a =>
      simp only [State.deliver]
      by_cases same : p = k
      · subst p; rw [Reports.receive_occupied _ _ _ _ h]; exact h
      · rw [Reports.receive_other _ _ _ _ _ _ same]; exact h

private theorem pending [DecidableEq N] [DecidableEq J] [DecidableEq D]
    (state : State N J D O) (rows : List (ReportAt R))
    (interpret : R → N × Except D J) :
    (state.run (rows.map (fun r => Event.report r.ordinal (interpret r.report).1
      (interpret r.report).2))).marker = state.marker := by
  induction rows generalizing state with
  | nil => rfl
  | cons r rows ih => exact ih (state.deliver (.report _ _ _))

/-- If the first row reports a job and the next pull fails, the inbox
has no end marker and keeps that job visible through any later deliveries.
Producers, application callbacks and dispatch are outside this statement. -/
public theorem interrupted [DecidableEq S] [DecidableEq O] [DecidableEq R]
    [DecidableEq N] [DecidableEq J] [DecidableEq D]
    {reader retry : Reader S R O} {attempt : Attempt} {binding : S}
    {limit next : Nat} {p : Progress S R O} {s t v : Token} {cause : IO.Error}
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
  have active : (Cursor.initial (Report := R) (Outcome := O) attempt binding).outcome = none := rfl
  obtain ⟨_, raw, read, _, rows, _, advanced⟩ := observed active first
  obtain ⟨_, openCursor, failure, _⟩ := failed cut
  have same : p.cursor.attempt = attempt := by
    exact congrArg EvaluationPages.Cursor.attempt advanced
  have unsealed : p.cursor.completedMarker = none := by simpa [Cursor.outcome] using openCursor
  rw [same] at failure
  refine ⟨⟨raw, read, rows ▸ head⟩, failure, ?_, ?_⟩
  · simp only [Progress.delivery, unsealed, Option.map_none, Option.toList_none, List.append_nil]
    exact pending State.initial p.reports.toList interpret
  · intro later
    simp only [Progress.delivery, head, List.map_cons, positive, List.cons_append]
    apply Reports.lookup_present_of_received _ _ _ row.ordinal
    apply kept (state := (State.initial : State N J D O).deliver (.report row.ordinal name (.ok job)))
    exact Reports.receive_fresh Reports.empty none row.ordinal name (.ok job) rfl
      (by simp [Reports.empty]) (by simp [Reports.empty])

/-- A completed open poll delivers an end event at the retained count.
The response that supplied the last rows need not itself repeat the marker. -/
public theorem terminal [DecidableEq S] [DecidableEq O] [DecidableEq R]
    {reader : Reader S R O} {cursor : Cursor S R O} {limit : Nat}
    {p : Progress S R O} {s t : Token} {outcome : O}
    (interpret : R → N × Except D J)
    (active : cursor.outcome = none)
    (run : poll reader cursor limit s = .ok (.ok p) t)
    (finished : p.cursor.outcome = some outcome) :
    ∃ raw, reader.readPage cursor.attempt cursor.next limit s = .ok (.page raw) t ∧
      cursor.terminal.or raw.terminal = some ⟨p.cursor.next, outcome⟩ ∧
      (p.delivery interpret).getLast? = some (.ended ⟨p.cursor.next, outcome, none⟩) := by
  obtain ⟨_, raw, read, _, _, _, next⟩ := observed active run
  have complete : p.cursor.completedMarker = some ⟨p.cursor.next, outcome⟩ := by
    have someMarker : ∃ m, p.cursor.completedMarker = some m ∧ m.outcome = outcome := by
      simpa [Cursor.outcome] using finished
    obtain ⟨⟨count, value⟩, found, rfl⟩ := someMarker
    have equal : count = p.cursor.next := by
      simp [Cursor.completedMarker] at found
      exact found.2
    exact equal ▸ found
  refine ⟨raw, read, ?_, ?_⟩
  · have atEnd := complete
    simp [Cursor.completedMarker] at atEnd
    exact (congrArg EvaluationPages.Cursor.terminal next).symm.trans atEnd
  · simp [Progress.delivery, complete]

/-- A retry at the same cursor can use a different reader or limit. This
path explains the polling observations only, independently of call delivery. -/
public theorem retry [DecidableEq S] [DecidableEq O] [DecidableEq R]
    {first second : Reader S R O} {cursor : Cursor S R O} {limit next : Nat}
    {p : Progress S R O} {s t u : Token} {cause : IO.Error}
    (cut : poll first cursor limit s = .error cause t)
    (run : poll second cursor next t = .ok (.ok p) u) :
    EvaluationPages.Path R (.ready (position cursor)) (.retry (position cursor)) ∧
    EvaluationPages.Path R (.retry (position cursor)) (phase p.cursor) := by
  obtain ⟨_, active, _, path⟩ := failed cut
  obtain ⟨pos, _, _, reply, _⟩ := response active run
  exact ⟨path, .tail (.single ⟨.retryPull _ _ pos⟩) ⟨reply⟩⟩

end Progress

section Verification

variable {authority : JournalAuthority.Id} {handle : JournalAuthority.Reader authority}
  {α : Type} {identify : ByteArray → α} {expected : Page α α α}
  {attempt : Attempt} {start limit : Nat} {s t : Token}

/-- The exact byte check needs no fingerprint assumption. -/
public theorem evidence_id (page : Page ByteArray ByteArray ByteArray) :
    page.evidence id = page := by
  cases page
  simp [Page.evidence]

/-- One encoded component of this observation. -/
public def Payload (page : Page ByteArray ByteArray ByteArray) (bytes : ByteArray) : Prop :=
  page.source = bytes ∨ (∃ row ∈ page.reports, row.report = bytes) ∨
    ∃ marker, page.terminal = some marker ∧ marker.outcome = bytes

/-- Separation is required only between components of the two observations.
An arbitrary fingerprint, including a constant one, need not satisfy it. -/
public theorem evidence_exact {seen trusted : Page ByteArray ByteArray ByteArray}
    (same : seen.evidence identify = trusted.evidence identify)
    (separates : ∀ x y, Payload seen x → Payload trusted y → identify x = identify y → x = y) :
    seen = trusted := by
  obtain ⟨a, x, n, xs, s⟩ := seen
  obtain ⟨b, y, m, ys, t⟩ := trusted
  simp only [Page.evidence, Page.mk.injEq] at same
  obtain ⟨rfl, source, rfl, rows, marker⟩ := same
  refine Page.mk.injEq .. |>.mpr ⟨rfl, separates _ _ (.inl rfl) (.inl rfl) source, rfl, ?_, ?_⟩
  · apply Array.ext
    · simpa using congrArg Array.size rows
    intro i hi hj
    have row := congrArg (·[i]?) rows
    simp only [Array.getElem?_map, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj,
      Option.map_some, Option.some.injEq, ReportAt.mk.injEq] at row
    have eq := separates _ _ (.inr (.inl ⟨xs[i], Array.getElem_mem hi, rfl⟩))
      (.inr (.inl ⟨ys[i], Array.getElem_mem hj, rfl⟩)) row.2
    exact congrArg₂ ReportAt.mk row.1 eq
  · cases s <;> cases t <;> simp only [Option.map_some, Option.map_none, Option.some.injEq,
      Terminal.mk.injEq] at marker ⊢ <;> try contradiction
    rename_i left right
    have eq := separates _ _ (.inr (.inr ⟨left, rfl, rfl⟩)) (.inr (.inr ⟨right, rfl, rfl⟩)) marker.2
    exact congrArg₂ Terminal.mk marker.1 eq

variable [DecidableEq α]

section
set_option experimental.vcgen true

/-- Success is the original qualified read at exactly the same states,
with all components compared before the cursor can merge any marker. -/
public theorem verified_page {page : Page ByteArray ByteArray ByteArray} :
    (handle.verifyPage identify expected).reader.readPage attempt start limit s = .ok (.page page) t ↔
      handle.reader.readPage attempt start limit s = .ok (.page page) t ∧
      page.evidence identify = expected := by
  unfold JournalAuthority.Reader.verifyPage
  rw [JournalAuthority.Reader.reader_checkPages]
  unfold JournalAuthority.checkPages
  dsimp only
  constructor
  · intro run
    apply Triple.of_ok run
    vcgen
    all_goals grind
  · rintro ⟨read, same⟩
    rw [EIO.bind_of_ok _ read]
    simp only [same, ↓reduceIte]
    apply Triple.ok_of
    vcgen

/-- A mismatch fails after the original read, before polling can consume
the page. There is no extra read or replacement observation. -/
public theorem verified_rejection {page : Page ByteArray ByteArray ByteArray}
    (read : handle.reader.readPage attempt start limit s = .ok (.page page) t)
    (different : page.evidence identify ≠ expected) :
    (handle.verifyPage identify expected).reader.readPage attempt start limit s =
      .error (IO.userError "journal page differs from independent evidence") t := by
  unfold JournalAuthority.Reader.verifyPage
  rw [JournalAuthority.Reader.reader_checkPages]
  unfold JournalAuthority.checkPages
  dsimp only
  rw [EIO.bind_of_ok _ read]
  simp only [different, ↓reduceIte]
  apply Triple.error_of
  vcgen

/-- Observations without a page keep the original status. -/
public theorem verified_status {result : ReadResult ByteArray ByteArray ByteArray}
    (read : handle.reader.readPage attempt start limit s = .ok result t)
    (status : ∀ page, result ≠ .page page) :
    (handle.verifyPage identify expected).reader.readPage attempt start limit s = .ok result t := by
  unfold JournalAuthority.Reader.verifyPage
  rw [JournalAuthority.Reader.reader_checkPages]
  unfold JournalAuthority.checkPages
  dsimp only
  rw [EIO.bind_of_ok _ read]
  cases result
  · apply Triple.ok_of; vcgen
  · apply Triple.ok_of; vcgen
  · apply Triple.ok_of; vcgen
  · exact (status _ rfl).elim

/-- Transport exceptions are returned unchanged, with no check or retry. -/
public theorem verified_failure {cause : IO.Error}
    (failed : handle.reader.readPage attempt start limit s = .error cause t) :
    (handle.verifyPage identify expected).reader.readPage attempt start limit s = .error cause t := by
  unfold JournalAuthority.Reader.verifyPage
  rw [JournalAuthority.Reader.reader_checkPages]
  unfold JournalAuthority.checkPages
  dsimp only
  exact EIO.bind_of_error _ failed

end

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
  obtain ⟨original, same⟩ := verified_page.mp read
  exact ⟨page, original, same, rows, received, next⟩

end Verification

end Hydra.Evaluator.Remote.Poll
