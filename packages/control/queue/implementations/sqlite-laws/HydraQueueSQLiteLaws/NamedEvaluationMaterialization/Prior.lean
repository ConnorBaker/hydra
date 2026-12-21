module

public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
public import HydraSqlSQLite.Client
public import HydraSqlApi.Batch
public import HydraFoundationProof.WP
import all HydraQueueSQLite.NamedEvaluationMaterialization.Journal
public import HydraSqlSQLiteLaws.Client
public import HydraEvaluationLaws.Remote.Poll
import all HydraEvaluationSession.Protocol.EvaluationPages
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! A named SQLite visit asks only for first answers to names on the fresh
page. Recover prior-name agreement from the actual response cells and the
visited rows. The SQL contract concerns one statement and allows a racing
append. Authentication of the prefix, acknowledged storage effects and
the order of separate visits remain external. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Controller.ReportMaterialization
open Hydra.WP Std.WP

local notation "Writer" => RealizationHandoff.Registry Attempt (List String) String ByteArray
local notation "Row" => ReportAt (Iets.Report × String)
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Pending" => Item (Except String ByteArray)

variable {s t : World} {journal : SQLite.Journal} {registry : Writer} {limits : Array Limit}
    {rules : Array Rule} {work : Descriptor} {grant : RecordedGrant}
    {sqlite ledger : System.FilePath} {page : Batch} {before : SQLite.Position}

/-- A handle returned by the SQLite journal opener. It exposes the
reservation identity and selection policy used by its operations. -/
@[expose] public def Opened (sqlite ledger : System.FilePath) (journal : SQLite.Journal) : Prop :=
  ∃ maximum scope s t, SQLite.openJournal sqlite ledger scope maximum s = .ok journal t

/-- Each operation uses the paths and policy of the successful opener. -/
private theorem Opened.handle (opened : Opened sqlite ledger journal) :
    ∃ maximum scope, journal = SQLite.handle sqlite ledger scope maximum := by
  obtain ⟨maximum, scope, _, _, handle⟩ := opened
  apply Triple.of_ok handle; unfold SQLite.openJournal
  set_option experimental.vcgen true in (vcgen; grind)

/-- The exact query sent to the SQLite adapter for a nonempty page. -/
public def priorQuery (grant : RecordedGrant) (rows : SQLite.Rows) : String :=
  let names := String.intercalate "," (rows.toList.map fun row => s!"({SQLite.nameLiteral row.report.1})")
  s!"
    WITH sought(target) AS (VALUES {names})
    SELECT (SELECT ordinal || ':' || lower(hex(report)) FROM hydra_queue_report_rows
      WHERE {SQLite.key grant} AND name = target ORDER BY length(ordinal), ordinal LIMIT 1)
    FROM sought;"

/-- One nonblank SQLite result line, decoded without any table lookup. -/
@[expose] public def Cell (line : String) (row : Row) : Prop :=
  line.isEmpty = false ∧ ∃ ordinal report bytes,
    line.splitOn ":" = [ordinal, report] ∧ ordinal.toNat? = some row.ordinal ∧
    Hydra.Sql.decodeBlob report = some bytes ∧ IetsJournal.decodeReport bytes = .ok row.report

private theorem lines_exact {step : String → SQLite.Rows → IO (ForInStep SQLite.Rows)}
    (hstep : ∀ line answers s res u, step line answers s = .ok res u →
      (line.isEmpty = true ∧ res = .yield answers ∧ s = u) ∨
      (line.isEmpty = false ∧ ∃ ordinal report ord bytes value,
        line.splitOn ":" = [ordinal, report] ∧ ordinal.toNat? = some ord ∧
        Hydra.Sql.decodeBlob report = some bytes ∧
        IetsJournal.decodeReport bytes = .ok value ∧
        res = .yield (answers.push ⟨ord, value⟩) ∧ s = u))
    {lines : List String} {start prior : SQLite.Rows}
    (parsed : forIn lines start step s = .ok prior t) (row : Row) :
    row ∈ prior ↔ row ∈ start ∨ ∃ line ∈ lines, Cell line row := by
  induction lines generalizing start s with
  | nil => rw [List.forIn_nil] at parsed; obtain ⟨rfl, _⟩ := EIO.pure_ok parsed; simp
  | cons line lines ih =>
    rw [List.forIn_cons] at parsed
    obtain ⟨step', u, one, tail⟩ := EIO.bind_ok parsed
    rcases hstep line start s step' u one with
      ⟨blank, rfl, rfl⟩ | ⟨nonblank, ordinal, report, ord, bytes, value, splitLine, number, blob, dec, rfl, rfl⟩
    · rw [ih tail]; have missing : ¬ Cell line row := by simp only [Cell, blank]; simp
      simp [missing]
    · rw [ih tail]; have here : Cell line row ↔ row = ⟨ord, value⟩ := by
        obtain ⟨i, y⟩ := row; simp [Cell, nonblank, splitLine, number, blob, dec, eq_comm]
      simp [here, or_assoc]

/-- The exact original grant and pinned policy are checked together with this query. -/
public def GrantRead (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant)
    (sql : String) (s : World) (result : String) (t : World) : Prop :=
  SQLite.readGrant sqlite ledger scope grant sql s = .ok result t

/-- Relate the actual journal read to its batch and the cells parsed from
stdout. An empty page bypasses SQLite entirely. -/
public theorem Opened.prior {rows prior : SQLite.Rows}
    (opened : Opened sqlite ledger journal)
    (read : journal.prior grant rows s = .ok prior t)
    (nonempty : rows.isEmpty = false) :
    ∃ result u, GrantRead sqlite ledger journal.scope grant (priorQuery grant rows) s result u ∧
      ∀ row, row ∈ prior ↔ ∃ line ∈ result.splitOn "\n", Cell line row := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle
  change SQLite.prior sqlite ledger scope grant rows s = .ok prior t at read
  unfold SQLite.prior at read; simp only [nonempty, Bool.false_eq_true, ↓reduceIte] at read
  obtain ⟨result, v, query, parse⟩ := EIO.bind_ok read
  obtain ⟨answers, w, lines, returned⟩ := EIO.bind_ok parse
  obtain ⟨rfl, _⟩ := EIO.pure_ok returned
  refine ⟨result, v, query, fun row => ?_⟩
  simpa using lines_exact (lines := result.splitOn "\n") (start := #[])
    (fun _ _ _ _ _ h => by apply Triple.of_ok h; set_option experimental.vcgen true in vcgen <;> simp_all) lines row

/-- External prior-query contract at this visit. The SQL answer is taken
from the given replayed prefix, possibly extended before the statement
runs. The decoded nonblank cells must cover exactly the first
matching rows of the requested names. Repetition, missing blank cells and order of rows
are immaterial. -/
@[expose] public def Lookup (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant)
    (prefixRows : List Row) (next : Nat) (rows : SQLite.Rows) (s : World) : Prop :=
  rows.isEmpty = false → ∀ result t, GrantRead sqlite ledger scope grant (priorQuery grant rows) s result t →
    ∃ suffix : List Row, (∀ row ∈ suffix, next ≤ row.ordinal) ∧
      ∀ row, (∃ line ∈ result.splitOn "\n", Cell line row) ↔
        ∃ request ∈ rows.toList,
          (prefixRows ++ suffix).find? (fun entry =>
            entry.report.1.name == request.report.1.name) = some row

variable {prefixRows : List Row} {next : Nat} {rows prior : SQLite.Rows}

/-- The page may restore only part of the past and may race a concurrent
append. In a successful visit, the actual ordinal check rules out an
answer contributed solely by a later suffix. -/
public theorem Lookup.agrees (lookup : Lookup sqlite ledger journal.scope grant prefixRows next rows s)
    (opened : Opened sqlite ledger journal)
    (read : journal.prior grant rows s = .ok prior t)
    (bound : ∀ row ∈ prior, row.ordinal < next)
    (request : Row) (asked : request ∈ rows.toList) :
    request.report.1.name ∈ prior.toList.map (·.report.1.name) ↔
    request.report.1.name ∈ prefixRows.map (·.report.1.name) := by
  obtain ⟨result, u, query, parsed⟩ := opened.prior read
    (Array.isEmpty_eq_false_iff.mpr (by have := List.ne_nil_of_mem asked; simpa using this))
  obtain ⟨suffix, later, cells⟩ := lookup (Array.isEmpty_eq_false_iff.mpr
    (by have := List.ne_nil_of_mem asked; simpa using this)) result u query
  refine ⟨fun present => ?_, fun present => ?_⟩
  · obtain ⟨row, mem, eq⟩ := List.mem_map.mp present
    have h := Array.mem_toList_iff.mp mem
    obtain ⟨_, _, found⟩ := (cells row).mp ((parsed row).mp h)
    rcases List.mem_append.mp (List.mem_of_find?_eq_some found) with old | new
    · exact List.mem_map.mpr ⟨row, old, eq⟩
    · exact False.elim ((Nat.not_le.mpr (bound row h)) (later row new))
  · obtain ⟨row, mem, eq⟩ := List.mem_map.mp present
    cases found : (prefixRows ++ suffix).find? (fun entry =>
        entry.report.1.name == request.report.1.name) with
    | none => have bad := List.find?_eq_none.mp found row (List.mem_append_left _ mem); simp [eq] at bad
    | some answer => exact List.mem_map.mpr ⟨answer,
        Array.mem_toList_iff.mpr ((parsed answer).mpr ((cells answer).mpr ⟨request, asked, found⟩)),
        by have h := List.find?_some found; exact eq_of_beq h⟩

/-- A successful SQLite visit made the same ordered registration calls as
a full replay restricted to this page. Durable effects and agreement of
keys across retries remain external. -/
public theorem Appended.replayed
    (done : Appended journal registry limits rules grant work before page s t)
    (opened : Opened sqlite ledger journal)
    (lookup : Lookup sqlite ledger journal.scope grant prefixRows before.next page.reports s) :
    ∃ prior u v, journal.prior grant page.reports s = .ok prior u ∧
      Confirmed registry grant work.attempt u
        (due limits rules grant work (prefixRows.map (·.report.1.name)) page.reports.toList) v ∧
      AppendResult journal grant before page.reports page.terminal v (.ok () t) :=
  done.confirmed _ fun _ _ read bound row asked _ =>
    lookup.agrees opened read bound row asked

/-- The visits chosen to explain the observed prefix of a single grant.
The frontier and marker of each returned append must feed the next visit.
Handles may be reopened between visits. Identify the retained history
and the producer separately. Hidden commits require additional evidence. -/
public inductive Replay (sqlite ledger : System.FilePath) (registry : Writer)
    (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor) :
    List Row → SQLite.Position → Prop where
  /-- Begin at ordinal zero. -/
  | empty : Replay sqlite ledger registry limits rules grant work [] ⟨0, none⟩
  /-- One returned append, including the actual query at the prior-read state. -/
  | append {prefixRows : List Row} {before : SQLite.Position} {journal : SQLite.Journal}
      {page : Batch} {s t : World}
      (history : Replay sqlite ledger registry limits rules grant work prefixRows before)
      (opened : Opened sqlite ledger journal)
      (lookup : Lookup sqlite ledger journal.scope grant prefixRows before.next page.reports s)
      (done : Appended journal registry limits rules grant work before page s t) :
      Replay sqlite ledger registry limits rules grant work (prefixRows ++ page.reports.toList)
        ⟨before.next + page.reports.size, page.terminal⟩

/-- Each demand from the one-pass replay has an actual positive receipt
among the contributing visits. -/
public theorem Replay.receipt {item : Pending}
    (history : Replay sqlite ledger registry limits rules grant work prefixRows before)
    (selected : item ∈ due limits rules grant work [] prefixRows) :
    item.origin.attempt = work.attempt ∧ ∃ bytes key u v, item.evidence = .ok bytes ∧
      registry.ensure (rekey grant item bytes) u = .ok (.registered key) v := by
  induction history with
  | empty => simp [due] at selected
  | append history opened lookup done ih =>
    rw [due_append, List.nil_append, List.mem_append] at selected
    rcases selected with prior | fresh
    · exact ih prior
    · obtain ⟨_, _, _, _, c, _⟩ := done.replayed opened lookup; exact c.receipt fresh

private def index (next : Nat) (row : Row) (indices : Std.Legacy.Range) :
    IO (ForInStep Std.Legacy.Range) := do
  match Std.Stream.next? indices with
  | none => pure (.done indices)
  | some (i, rest) =>
    unless row.ordinal == next + i do throw (IO.userError "nonconsecutive evaluator report page")
    pure (.yield rest)

private theorem ordinals {xs : List Row} {i stop next : Nat} {last : Std.Legacy.Range}
    (size : i + xs.length = stop)
    (checked : forIn xs [i:stop] (index next) s = .ok last t) :
    xs.map (·.ordinal) = List.range' (next + i) xs.length ∧ s = t := by
  induction xs generalizing i s with
  | nil => rw [List.forIn_nil] at checked; obtain ⟨rfl, rfl⟩ := EIO.pure_ok checked; simp
  | cons row xs ih =>
    rw [List.forIn_cons] at checked
    obtain ⟨step, u, first, more⟩ := EIO.bind_ok checked
    have lt : i < stop := by simp at size; omega
    have hstep : (row.ordinal == next + i) = true ∧ step = .yield [i+1:stop] ∧ u = s := by
      apply Triple.of_ok first; unfold index
      rw [show Std.Stream.next? [i:stop] = some (i, [i+1:stop]) by simp [Std.Stream.next?, lt]]
      set_option experimental.vcgen true in (vcgen <;> try (exfalso; grind))
      all_goals (subst_vars; first | assumption | rfl)
    obtain ⟨heq, rfl, rfl⟩ := hstep
    have rest := ih (i := i+1) (by simp at size; omega) more
    exact ⟨by simp [List.range'_succ, eq_of_beq heq, rest.1, Nat.add_assoc], rest.2⟩

private theorem interruption {observe : IO (Option SQLite.Position)} {cause : IO.Error} :
    SQLite.interrupted observe cause s ≠ .ok () t := by
  intro h; unfold SQLite.interrupted at h; apply Triple.of_ok h; set_option experimental.vcgen true in vcgen

/-- A returned SQLite append passed the actual per-row ordinal guard. -/
public theorem Opened.consecutive (opened : Opened sqlite ledger journal)
    (done : AppendResult journal grant before page.reports page.terminal s (.ok () t)) :
    page.reports.toList.map (·.ordinal) = List.range' before.next page.reports.size := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle; obtain ⟨evidence, done⟩ := done
  change SQLite.append sqlite ledger scope grant before page.reports page.terminal evidence s = .ok () t at done
  unfold SQLite.append at done
  cases action : SQLite.writePage sqlite ledger scope grant before page.reports page.terminal evidence s with
  | error => erw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ s), EIO.toBaseIO_eq_error.mpr action] at done; exact absurd done interruption
  | ok =>
    unfold SQLite.writePage at action
    obtain ⟨last, v, test, _⟩ := EIO.bind_ok action
    change forIn page.reports [:page.reports.size] (index before.next) s = .ok last v at test
    rw [← Array.forIn_toList] at test; simpa using (ordinals (by simp) test).1

/-- The replayed prefix has exactly one row at each ordinal below the
frontier. This says nothing about future SQL snapshots. -/
public theorem Replay.ordinals
    (history : Replay sqlite ledger registry limits rules grant work prefixRows before) :
    prefixRows.map (·.ordinal) = List.range before.next := by
  induction history with
  | empty => rfl
  | @append xs pos handle batch u v _ opened _ done ih =>
    obtain ⟨_, _, _, _, _, _, _, _, write⟩ := done
    rw [List.map_append, ih, opened.consecutive (page := batch) write]
    simpa [List.range_eq_range'] using
      (List.range'_append (s := 0) (m := pos.next) (n := batch.reports.size) (step := 1))

/-- A first answer at ordinal zero suppresses this selected duplicate on
resumption. Without that row the empty request list is impossible. -/
public theorem omitted (event : Iets.Report × String)
    (selected : demand limits rules grant work [] ⟨1, event⟩ ≠ []) :
    Classified limits rules grant work #[⟨0, event⟩] #[⟨1, event⟩] [] ∧
    ¬ Classified limits rules grant work #[] #[⟨1, event⟩] [] := by
  obtain ⟨_, duplicate, renewed⟩ := false_prior event selected
  exact ⟨duplicate, fun fresh => renewed fresh.exact.symm⟩

section Progress

open Hydra.Protocol.EvaluationPages (Cursor)
open Filter

local notation "Marker" => Journal.Terminal IetsJournal.TerminalOutcome

variable {ε : Type} {s u v t : World} {endpoint : Endpoint ε} {limit : Nat} {marker : Marker}

/-- A successful poll carrying a new or retained seal cannot take the
idle branch of the selected visit. With no rows left it appends the
marker alone. With unread rows it supplies at least one of them. -/
public theorem Observed.sealed_page
    (done : Observed endpoint journal registry limits rules grant work limit s t)
    (start : journal.position grant s = .ok before u)
    (poll : Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal limit u = .ok (.ok page) v)
    (known : page.terminal = some marker) :
    Appended journal registry limits rules grant work before page v t ∧
    before.next + page.reports.size ≤ marker.reportCount ∧
    (before.next < marker.reportCount → 0 < page.reports.size) := by
  obtain ⟨pos, _, result, _, position, seen, cases⟩ := done
  rw [start] at position; cases position; rw [poll] at seen; cases seen
  rcases cases with ⟨h, _⟩ | ⟨_, h, idle | ⟨_, applied⟩⟩
  · contradiction
  · cases h; simp [known] at idle
  cases h
  let cursor : Cursor ByteArray IetsJournal.TerminalOutcome := ⟨work.attempt, work.source, before.next, before.terminal⟩
  obtain ⟨_, raw, _, accepted, rfl⟩ := Remote.Poll.fresh (before := cursor) poll
  exact ⟨applied, accepted.withinTerminal marker known, accepted.includesUnread marker known⟩

/-- The frontier accounts for every row and for the exact outcome. -/
@[expose] public def Complete (marker : Marker) (pos : SQLite.Position) : Prop :=
  pos.next = marker.reportCount ∧ pos.terminal = some marker

/-- Even at the exclusive count, an unmarked checkpoint leaves the
terminal observation outstanding. This includes a zero-report attempt. -/
public theorem unmarked_incomplete (marker : Marker) :
    ¬Complete marker ⟨marker.reportCount, none⟩ := by
  simp [Complete]

/-- A selected visit in a trace. Record just the calls needed to relate
the actual poll to the returned append. Handles can change on restart. -/
public structure Contact (ε : Type) where
  /-- Route used for this visit. -/
  endpoint : Endpoint ε
  /-- Report checkpoint handle used by the worker. -/
  journal : SQLite.Journal
  /-- Requested report limit. -/
  limit : Nat
  /-- Validated page, including any retained marker. -/
  page : Batch
  /-- IO state before the checkpoint lookup. -/
  start : World
  /-- IO state before polling the evaluator. -/
  read : World
  /-- IO state after the poll and before first-answer lookup. -/
  prior : World
  /-- IO state after the selected visit returned. -/
  finish : World

/-- The visit observed a page at this exact durable position. Its
effective terminal may have come from the previously saved position. -/
@[expose] public def Contact.Sealed (c : Contact ε) (registry : Writer)
    (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor)
    (pos : SQLite.Position) (marker : Marker) : Prop :=
  Observed c.endpoint c.journal registry limits rules grant work c.limit c.start c.finish ∧
  c.journal.position grant c.start = .ok pos c.read ∧
  Remote.pollFresh (admittedReader c.journal grant work pos c.endpoint.reader) work.attempt work.source
    pos.next pos.terminal c.limit c.read = .ok (.ok c.page) c.prior ∧
  c.page.terminal = some marker

/-- If the grant stays unfinished, require arbitrarily late successful
visits with its seal. Persist those returned appends in the same history.
Other steps may stall or advance farther. No time bound follows. -/
public theorem eventually_complete {pos : Nat → SQLite.Position}
    {contact : Nat → Contact ε → Prop}
    (bounded : ∀ i, (pos i).next ≤ marker.reportCount)
    (forward : Monotone fun i => (pos i).next)
    (retained : ∀ i, (pos i).terminal = some marker → (pos (i+1)).terminal = some marker)
    (fair : (∀ i, ¬Complete marker (pos i)) → ∃ᶠ i in atTop, ∃ c, contact i c)
    (observed : ∀ i c, contact i c → c.Sealed registry limits rules grant work (pos i) marker)
    (stored : ∀ i c, contact i c → ∀ w,
      AppendResult c.journal grant (pos i) c.page.reports c.page.terminal w (.ok () c.finish) →
      (pos i).next + c.page.reports.size ≤ (pos (i+1)).next ∧
        (pos (i+1)).terminal = c.page.terminal) :
    ∀ᶠ i in atTop, Complete marker (pos i) := by
  classical
  suffices ∃ i, Complete marker (pos i) by
    obtain ⟨i, hi⟩ := this; apply eventually_atTop.mpr
    refine ⟨i, fun j later => ⟨Nat.le_antisymm (bounded j) (hi.1 ▸ forward later), ?_⟩⟩
    induction j, later using Nat.le_induction with
    | base => exact hi.2
    | succ j _ ih => exact retained j ih
  by_contra! pending
  let reached : Nat → Prop := fun n => ∃ i, (pos i).next = n
  obtain ⟨i, hi⟩ := Nat.findGreatest_spec (P := reached) (bounded 0) ⟨0, rfl⟩
  obtain ⟨j, later, c, asked⟩ := frequently_atTop.mp (fair pending) i
  obtain ⟨visit, start, poll, known⟩ := observed j c asked
  obtain ⟨appended, _, step⟩ := visit.sealed_page start poll known
  obtain ⟨_, _, _, _, _, _, _, _, committed⟩ := appended
  obtain ⟨saved, markerSaved⟩ := stored j c asked _ committed
  have peak := Nat.le_findGreatest (P := reached) (bounded (j+1)) ⟨j+1, rfl⟩
  have beforePeak := forward later
  change (pos i).next ≤ (pos j).next at beforePeak
  apply pending (j+1); refine ⟨?_, markerSaved.trans known⟩
  have atMost := bounded (j+1); by_contra ne; have := step (by omega); omega

end Progress

end Hydra.Controller.NamedEvaluationMaterialization.Visit
