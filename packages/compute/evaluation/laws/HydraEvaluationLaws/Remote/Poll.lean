module

public import HydraEvaluationApi.JournalAuthority
public import HydraEvaluationSession.Protocol.PagedReportDelivery
public import HydraFoundationProof.WP
import all HydraEvaluationApi.Journal
import all HydraEvaluationApi.JournalAuthority
import all HydraEvaluationApi.Remote
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraEvaluationSession.Protocol.PagedReportDelivery
import all HydraIngestion.Remote
import all HydraIngestion.ReportDelivery
import all HydraIngestion.ReportStream

/-! Acceptance, delivery, and replay at the journal reader. The poller can
retain a marker from an older read while accepting fresh rows. Readers and
limits can change across calls, and retries preserve the cursor. -/

namespace Hydra.Evaluator.Remote.Poll

open Hydra.Evaluator.Journal
open Hydra.Protocol
open Hydra.WP Std.WP

section Validation

variable {S R O : Type} [DecidableEq S] [DecidableEq O]
    {before : EvaluationPages.Cursor S O} {limit : Nat} {page : Page S R O}

private theorem ordinals {rows : Array (ReportAt R)} {start stop : Nat}
    {f : ReportAt R → Nat → Except Error (ForInStep Nat)}
    (run : forIn rows start f = .ok stop)
    (step : ∀ row n result, f row n = .ok result → row.ordinal = n ∧ result = .yield (n + 1)) :
    ∀ i : Fin rows.size, rows[i].ordinal = start + i.val := by
  rw [← Array.forIn_toList] at run
  suffices ∀ (xs : List (ReportAt R)) n, forIn xs n f = .ok stop →
      ∀ i : Nat, ∀ h : i < xs.length, xs[i].ordinal = n + i from
    fun i => Array.getElem_toList _ ▸ this _ _ run i.val (by simp)
  intro xs; induction xs with
  | nil => simp
  | cons x xs ih =>
    intro n ok i h; rw [List.forIn_cons] at ok
    cases hfx : f x n with
    | error => simp [hfx, bind, Except.bind] at ok
    | ok result =>
      simp only [hfx, bind, Except.bind] at ok
      obtain ⟨ord, rfl⟩ := step x n result hfx
      cases i with
      | zero => simpa using ord
      | succ j => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n + 1) ok j (by simpa using h)

private theorem valid {marker : Option (Terminal O)}
    (start : page.start = before.ordinal)
    (ok : validatePage before.attempt before.source before.ordinal before.terminal page limit = .ok marker)
    (gap : ∀ m, marker = some m → before.ordinal < m.reportCount → 0 < page.reports.size) :
    marker = (before.advance page).terminal ∧ EvaluationPages.Accepts before limit page := by
  unfold validatePage at ok
  have hthrown : ∀ {α β : Type} (e : Error) (f : α → Except Error β), (throw e >>= f) = .error e := fun _ _ => rfl
  simp only [hthrown, pure_bind] at ok
  iterate 5 (split at ok <;> try contradiction)
  rename_i _ att src _ size
  have rows : page.reports.size ≤ limit := Nat.le_of_not_gt size
  cases old : before.terminal <;> cases raw : page.terminal <;> simp only [old, raw] at ok
  all_goals repeat split at ok <;> try contradiction
  all_goals
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    split at ok
    · simp at ok
    · rename_i loop
      cases ok
      have positions := ordinals loop (by
        intro row n result step; split at step
        · cases step; exact ⟨beq_iff_eq.mp ‹_›, rfl⟩
        · contradiction)
      rw [start] at positions
      refine ⟨?_, att, src, start, rows, positions, ?_, ?_, ?_⟩ <;>
        simp [EvaluationPages.Cursor.advance, old, raw] at * <;> first | assumption | omega | grind

variable {reader : Reader S R O} {s t : World}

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
    unfold pollFresh; vcgen; all_goals try grind
    subst_vars
    rename_i pageRaw _ hres _
    cases observed : validatePage before.attempt before.source before.ordinal before.terminal pageRaw limit with
    | error => simp [observed, Bind.bind, Except.bind] at hres
    | ok marker =>
      refine ⟨pageRaw, by simp only [beq_iff_eq] at *; omega, by assumption,
        by simp only [bne_iff_ne, ne_eq, not_not] at *; grind, marker, observed, ?_, ?_⟩
      · rintro m rfl unread
        by_contra empty
        have absent : pageRaw.reports.isEmpty = true :=
          Array.isEmpty_iff.mpr (Array.eq_empty_of_size_eq_zero (by omega))
        simp only [observed, Bind.bind, Except.bind, Pure.pure, Except.pure, absent, unread,
          decide_true, Bool.and_self, ↓reduceIte] at hres
        cases hres
      · cases marker <;> simp only [observed, Bind.bind, Except.bind, Pure.pure, Except.pure] at hres <;> grind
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
    apply Triple.of_ok run; unfold poll; vcgen; all_goals grind
  obtain ⟨page, read, rfl⟩ := hread
  obtain ⟨pos, raw, got, good, rfl⟩ := fresh (before := position cursor) read
  exact ⟨pos, raw, got, good, rfl, rfl, by simp [position, Cursor.next, EvaluationPages.Cursor.advance]⟩

end

end Validation

section Delivery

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
  have pull : (transport interpret).Tr (.ready (position cursor), state) (.pull limit)
      (.reading (position cursor) limit, state) := ⟨Read.pull _ _ pos, rfl⟩
  refine ⟨by rw [← same]; simp [deliveries, Language.Hom.lift_eq_flatMap, events],
    .stepL pull (.stepL ⟨Read.page _ _ _ good,
      by rw [← same]; simp [deliveries, Language.Hom.lift_eq_flatMap]⟩ .refl)⟩

section
set_option experimental.vcgen true

/-- A positive-limit poll of an already drained cursor returns local progress
without asking the reader. Its delivery list can repeat the end marker. -/
public theorem cached (reader : Reader S R O) (s : World)
    (done : cursor.outcome.isSome) (positive : 0 < limit) :
    ∃ progress, poll reader cursor limit s = .ok (.ok progress) s ∧
      progress.cursor = cursor ∧ progress.reports = #[] := by
  refine ⟨⟨cursor, #[]⟩, Triple.ok_of ?_, rfl, rfl⟩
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
    apply Triple.of_error run; unfold poll pollFresh; vcgen; all_goals try grind
    cases hc : cursor.outcome <;> simp_all
  exact ⟨hinfo.1, hinfo.2.1, hinfo.2.2, .tail (.single ⟨.pull _ _ hinfo.1⟩) ⟨.transportFailure _ _⟩⟩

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
  | cons _ _ ih => exact ih (state.deliver (.report _ _ _))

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
  obtain ⟨_, raw, read, _, rows, _, advanced⟩ :=
    observed (cursor := Cursor.initial (Report := R) (Outcome := O) attempt binding) rfl first
  obtain ⟨_, openCursor, failure, _⟩ := failed cut
  have same : p.cursor.attempt = attempt := congrArg EvaluationPages.Cursor.attempt advanced
  have unsealed : p.cursor.completedMarker = none := by simpa [Cursor.outcome] using openCursor
  rw [same] at failure
  refine ⟨⟨raw, read, rows ▸ head⟩, failure,
    by simp only [Progress.delivery, unsealed, Option.map_none, Option.toList_none, List.append_nil]
       exact pending State.initial p.reports.toList interpret, fun later => ?_⟩
  simp only [Progress.delivery, head, List.map_cons, positive, List.cons_append]
  apply Reports.lookup_present_of_received _ _ _ row.ordinal
  apply kept (state := (State.initial : State N J D O).deliver (.report row.ordinal name (.ok job)))
  exact Reports.receive_fresh Reports.empty none row.ordinal name (.ok job) rfl
    (by simp [Reports.empty]) (by simp [Reports.empty])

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
  refine ⟨raw, read, ?_, by simp [Progress.delivery, complete]⟩
  have atEnd := complete; simp [Cursor.completedMarker] at atEnd
  exact (congrArg EvaluationPages.Cursor.terminal next).symm.trans atEnd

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
  · apply Array.ext (by simpa using congrArg Array.size rows)
    intro i hi hj
    have row := congrArg (·[i]?) rows
    simp only [Array.getElem?_map, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj,
      Option.map_some, Option.some.injEq, ReportAt.mk.injEq] at row
    exact congrArg₂ ReportAt.mk row.1
      (separates _ _ (.inr (.inl ⟨xs[i], Array.getElem_mem hi, rfl⟩))
        (.inr (.inl ⟨ys[i], Array.getElem_mem hj, rfl⟩)) row.2)
  · cases s <;> cases t <;> simp only [Option.map_some, Option.map_none, Option.some.injEq,
      Terminal.mk.injEq] at marker ⊢ <;> try contradiction
    rename_i left right
    exact congrArg₂ Terminal.mk marker.1
      (separates _ _ (.inr (.inr ⟨left, rfl, rfl⟩)) (.inr (.inr ⟨right, rfl, rfl⟩)) marker.2)

variable [DecidableEq α]

private theorem verifyPage_readPage_eq :
    (handle.verifyPage identify expected).reader.readPage attempt start limit s =
      (do
        let answer ← handle.reader.readPage attempt start limit
        match answer with
        | .page page =>
          if page.evidence identify = expected then pure ()
          else throw (IO.userError "journal page differs from independent evidence")
        | _ => pure ()
        pure answer) s := by
  unfold JournalAuthority.Reader.verifyPage
  rw [JournalAuthority.Reader.reader_checkPages]
  unfold JournalAuthority.checkPages; dsimp only
  refine congrArg (fun k => (handle.reader.readPage attempt start limit >>= k) s) (funext fun answer => ?_)
  cases answer with | page => dsimp only; split <;> simp | _ => rfl

section
set_option experimental.vcgen true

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
  rw [verifyPage_readPage_eq, EIO.bind_of_ok _ read]; dsimp only
  rw [ite_eq_right different, EIO.bind_throw_eq]

/-- Observations without a page keep the original status. -/
public theorem verified_status {result : ReadResult ByteArray ByteArray ByteArray}
    (read : handle.reader.readPage attempt start limit s = .ok result t)
    (status : ∀ page, result ≠ .page page) :
    (handle.verifyPage identify expected).reader.readPage attempt start limit s = .ok result t := by
  rw [verifyPage_readPage_eq, EIO.bind_of_ok _ read]
  cases result with
  | page p => exact (status p rfl).elim
  | _ => exact EIO.pure_eq _ _

/-- Transport exceptions are returned unchanged, with no check or retry. -/
public theorem verified_failure {cause : IO.Error}
    (failed : handle.reader.readPage attempt start limit s = .error cause t) :
    (handle.verifyPage identify expected).reader.readPage attempt start limit s = .error cause t := by
  rw [verifyPage_readPage_eq]; exact EIO.bind_of_error _ failed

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
  constructor
  · intro all
    refine ⟨(List.prefix_append _ _).trans all, fun row mem => ?_⟩
    obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp mem
    rw [ordinal i h]
    have same := List.prefix_iff_getElem?.mp all (prior.length + i) (by simpa using h)
    simpa [List.getElem_append_right] using same
  · rintro ⟨before, fresh⟩
    apply List.prefix_iff_getElem?.mpr
    intro i h
    by_cases old : i < prior.length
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
    have page : raw.reports.toList.map ReportAt.ordinal = List.range' cursor.next raw.reports.size := by
      apply List.ext_getElem (by simp)
      intro i hi _; simpa [position] using good.contiguous ⟨i, by simpa using hi⟩
    simp only [same, List.map_append, List.length_append, Array.length_toList, page]
    refine ⟨by simp [appended, ih.1], ?_, ?_⟩
    · simp only [Cursor.next, appended, Array.size_append, Array.size_map]
      exact (congrArg (· + raw.reports.size) ih.2.1).trans (Nat.add_assoc _ _ _)
    · rw [ih.2.2, ih.2.1]
      simpa only [one_mul] using List.range'_append (s := first.next) (step := 1)
        (m := rows.length) (n := raw.reports.size)

/-- An independent journal explains the retained prefix exactly when it
agrees with the resumed rows and every newly observed report at its ordinal. -/
public theorem Calls.prefix_iff (calls : Calls first initial rows last final) (journal : List R) :
    last.received.toList <+: journal ↔
      first.received.toList <+: journal ∧ ∀ row ∈ rows, journal[row.ordinal]? = some row.report := by
  obtain ⟨appended, _, ordinals⟩ := calls.positions
  rw [appended]; apply page_prefix
  intro i h; simpa [List.getElem?_eq_getElem h, h, Cursor.next] using congrArg (·[i]?) ordinals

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
    obtain ⟨count, value⟩ := m
    simp [Cursor.outcome, Cursor.completedMarker, marker, Cursor.next] at done
    obtain ⟨rfl, rfl⟩ := done
    exact ⟨fun h => h ▸ ⟨rfl, List.prefix_rfl⟩, fun ⟨same, pre⟩ => pre.eq_of_length (by simpa using same)⟩

section
set_option experimental.vcgen true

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
  let p : Progress Unit Bool Unit := ⟨⟨attempt, (), #[false], some ⟨2, ()⟩⟩, #[⟨0, false⟩]⟩
  let q : Progress Unit Bool Unit := ⟨⟨attempt, (), #[false, true], some ⟨2, ()⟩⟩, #[⟨1, true⟩]⟩
  have first : poll (reader false) start 1 s = .ok (.ok p) s := by
    apply Triple.ok_of; unfold poll pollFresh; vcgen; all_goals cbv at *
    all_goals simp_all (config := { zetaDelta := true }) [Cursor.initial, Cursor.next]
    subst_vars; simp
  have next : poll (reader true) p.cursor 1 s = .ok (.ok q) s := by
    apply Triple.ok_of; unfold poll pollFresh; vcgen; all_goals cbv at *
    all_goals simp_all (config := { zetaDelta := true }) [Cursor.next]
    subst_vars; simp
  exact ⟨p, q, first, rfl, next, Calls.step (Calls.step .start rfl first) rfl next, rfl, rfl,
    fun value => by cases value <;> decide⟩

end

end Replay

end Hydra.Evaluator.Remote.Poll
