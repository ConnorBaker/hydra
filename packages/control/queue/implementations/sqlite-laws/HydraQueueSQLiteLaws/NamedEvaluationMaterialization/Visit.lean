module

public import HydraQueueSQLite.NamedEvaluationMaterialization
public import HydraQueueSQLite.NamedEvaluationMaterialization.Journal
public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.OpenPrefix
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
public import HydraAdmission.RemoteEvaluationWork.NamedCapacity
public import HydraEvaluation.IetsInventoryProfile.Binding
public import HydraSqlSQLite.Client
public import HydraSqlApi.Batch
public import HydraSqlSQLiteLaws.Client
public import HydraEvaluationLaws.Remote.Poll
public import HydraFoundationProof.WP
public import Mathlib.Order.Filter.AtTopBot.Basic
import HydraFoundationProof.Distinct
import all HydraEvaluationApi.Journal
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.OpenPrefix
import all HydraIngestion.Ingestion
import all HydraIngestion.EvaluationIngestion
import all HydraQueue.ReportMaterialization.Core
import all HydraQueueSQLite.NamedEvaluationMaterialization
import all HydraQueueSQLite.NamedEvaluationMaterialization.Journal
import all HydraQueue.NamedEvaluationMaterialization.Codec
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraRegistryLaws.Protocol.ReportMaterialization
public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit.Core
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit.Core

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.WP Std.WP

open Hydra.Completion (Key)
open Hydra.Completion.ResourceReservation (Limit Store)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Controller.ReportMaterialization
open Hydra.Controller.ReportMaterialization.Runtime (Rounds registerRows_returns appendRow)

local notation "Writer" => RealizationHandoff.Registry Attempt (List String) String ByteArray
local notation "Event" => Iets.Report × String
local notation "Table" => Ingestion.ReportTable GrantCall ByteArray String Iets.Job Iets.Diagnostic IetsJournal.TerminalOutcome
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Pending" => Item (Except String ByteArray)
local notation "Citation" => Core.AcceptedReport GrantCall ByteArray String Iets.Job
local notation "Row" => ReportAt (Iets.Report × String)
local notation "Names" => List (List String)

variable {ε : Type} {s t : World} {store : Store} {endpoint : Endpoint ε} {grant : RecordedGrant}
    {work : Descriptor} {registry : Writer} {journal : SQLite.Journal}

set_option experimental.vcgen true

section Prior

open Hydra.Completion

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
  apply Triple.of_ok handle; unfold SQLite.openJournal; vcgen; grind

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
        line.splitOn ":" = [ordinal, report] ∧ ordinal.toNat? = some ord ∧ Hydra.Sql.decodeBlob report = some bytes ∧
        IetsJournal.decodeReport bytes = .ok value ∧ res = .yield (answers.push ⟨ord, value⟩) ∧ s = u))
    {lines : List String} {start prior : SQLite.Rows} (parsed : forIn lines start step s = .ok prior t) (row : Row) :
    row ∈ prior ↔ row ∈ start ∨ ∃ line ∈ lines, Cell line row := by
  induction lines generalizing start s with
  | nil => rw [List.forIn_nil] at parsed; obtain ⟨rfl, _⟩ := EIO.pure_ok parsed; simp
  | cons line lines ih =>
    rw [List.forIn_cons] at parsed; obtain ⟨step', u, one, tail⟩ := EIO.bind_ok parsed
    rcases hstep line start s step' u one with
      ⟨blank, rfl, rfl⟩ | ⟨nonblank, ordinal, report, ord, bytes, value, splitLine, number, blob, dec, rfl, rfl⟩
    · rw [ih tail]; have missing : ¬ Cell line row := by simp only [Cell, blank]; simp
      simp [missing]
    · rw [ih tail]; obtain ⟨_, _⟩ := row; simp only [Cell]; grind

/-- The exact original grant and pinned policy are checked together with this query. -/
public def GrantRead (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant)
    (sql : String) (s : World) (result : String) (t : World) : Prop :=
  SQLite.readGrant sqlite ledger scope grant sql s = .ok result t

/-- Relate the actual journal read to its batch and the cells parsed from
stdout. An empty page bypasses SQLite entirely. -/
public theorem Opened.prior {rows prior : SQLite.Rows} (opened : Opened sqlite ledger journal)
    (read : journal.prior grant rows s = .ok prior t) (nonempty : rows.isEmpty = false) :
    ∃ result u, GrantRead sqlite ledger journal.scope grant (priorQuery grant rows) s result u ∧
      ∀ row, row ∈ prior ↔ ∃ line ∈ result.splitOn "\n", Cell line row := by
  obtain ⟨_, scope, rfl⟩ := opened.handle
  change SQLite.prior sqlite ledger scope grant rows s = .ok prior t at read
  unfold SQLite.prior at read; simp only [nonempty, Bool.false_eq_true, ↓reduceIte] at read
  obtain ⟨result, v, query, parse⟩ := EIO.bind_ok read
  obtain ⟨_, _, lines, returned⟩ := EIO.bind_ok parse; obtain ⟨rfl, _⟩ := EIO.pure_ok returned
  exact ⟨result, v, query, fun row => by
    simpa using lines_exact (lines := result.splitOn "\n") (start := #[])
      (fun _ _ _ _ _ h => by apply Triple.of_ok h; vcgen <;> simp_all) lines row⟩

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
        ∃ request ∈ rows.toList, (prefixRows ++ suffix).find? (fun entry => entry.report.1.name == request.report.1.name) = some row

variable {prefixRows : List Row} {next : Nat} {rows prior : SQLite.Rows}

/-- The page may restore only part of the past and may race a concurrent
append. In a successful visit, the actual ordinal check rules out an
answer contributed solely by a later suffix. -/
public theorem Lookup.agrees (lookup : Lookup sqlite ledger journal.scope grant prefixRows next rows s)
    (opened : Opened sqlite ledger journal) (read : journal.prior grant rows s = .ok prior t)
    (bound : ∀ row ∈ prior, row.ordinal < next) (request : Row) (asked : request ∈ rows.toList) :
    request.report.1.name ∈ prior.toList.map (·.report.1.name) ↔
    request.report.1.name ∈ prefixRows.map (·.report.1.name) := by
  have ne : rows.isEmpty = false := Array.isEmpty_eq_false_iff.mpr (by have := List.ne_nil_of_mem asked; simpa using this)
  obtain ⟨result, u, query, parsed⟩ := opened.prior read ne
  obtain ⟨suffix, later, cells⟩ := lookup ne result u query
  constructor <;> rintro present <;> obtain ⟨row, mem, eq⟩ := List.mem_map.mp present
  · have h := Array.mem_toList_iff.mp mem
    obtain ⟨_, _, found⟩ := (cells row).mp ((parsed row).mp h)
    exact (List.mem_append.mp (List.mem_of_find?_eq_some found)).elim
      (fun old => List.mem_map.mpr ⟨row, old, eq⟩) (fun new => absurd (later row new) (Nat.not_le.mpr (bound row h)))
  · cases found : (prefixRows ++ suffix).find? (fun entry => entry.report.1.name == request.report.1.name) with
    | none => have bad := List.find?_eq_none.mp found row (List.mem_append_left _ mem); simp [eq] at bad
    | some answer =>
      have b : (answer.report.1.name == request.report.1.name) = true :=
        List.find?_some (p := fun entry : Row => entry.report.1.name == request.report.1.name) found
      exact List.mem_map.mpr ⟨answer, Array.mem_toList_iff.mpr ((parsed answer).mpr ((cells answer).mpr ⟨request, asked, found⟩)), eq_of_beq b⟩

/-- A successful SQLite visit made the same ordered registration calls as
a full replay restricted to this page. Durable effects and agreement of
keys across retries remain external. -/
public theorem Appended.replayed (done : Appended journal registry limits rules grant work before page s t)
    (opened : Opened sqlite ledger journal)
    (lookup : Lookup sqlite ledger journal.scope grant prefixRows before.next page.reports s) :
    ∃ prior u v, journal.prior grant page.reports s = .ok prior u ∧
      Confirmed registry grant work.attempt u
        (due limits rules grant work (prefixRows.map (·.report.1.name)) page.reports.toList) v ∧
      AppendResult journal grant before page.reports page.terminal v (.ok () t) :=
  done.confirmed _ fun _ _ read bound row asked _ => lookup.agrees opened read bound row asked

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
  | append {prefixRows : List Row} {before : SQLite.Position} {journal : SQLite.Journal} {page : Batch} {s t : World}
      (history : Replay sqlite ledger registry limits rules grant work prefixRows before)
      (opened : Opened sqlite ledger journal) (lookup : Lookup sqlite ledger journal.scope grant prefixRows before.next page.reports s)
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
    exact selected.elim ih fun fresh => (done.replayed opened lookup).choose_spec.choose_spec.choose_spec.2.1.receipt fresh

private def index (next : Nat) (row : Row) (indices : Std.Legacy.Range) :
    IO (ForInStep Std.Legacy.Range) := do
  match Std.Stream.next? indices with
  | none => pure (.done indices)
  | some (i, rest) =>
    unless row.ordinal == next + i do throw (IO.userError "nonconsecutive evaluator report page")
    pure (.yield rest)

private theorem ordinals {xs : List Row} {i stop next : Nat} {last : Std.Legacy.Range}
    (size : i + xs.length = stop) (checked : forIn xs [i:stop] (index next) s = .ok last t) :
    xs.map (·.ordinal) = List.range' (next + i) xs.length ∧ s = t := by
  induction xs generalizing i s with
  | nil => rw [List.forIn_nil] at checked; obtain ⟨rfl, rfl⟩ := EIO.pure_ok checked; simp
  | cons row xs ih =>
    rw [List.forIn_cons] at checked; obtain ⟨step, u, first, more⟩ := EIO.bind_ok checked
    have lt : i < stop := by simp at size; omega
    have hstep : (row.ordinal == next + i) = true ∧ step = .yield [i+1:stop] ∧ u = s := by
      apply Triple.of_ok first; unfold index
      rw [show Std.Stream.next? [i:stop] = some (i, [i+1:stop]) by simp [Std.Stream.next?, lt]]
      vcgen <;> try (exfalso; grind)
      all_goals (subst_vars; first | assumption | rfl)
    obtain ⟨heq, rfl, rfl⟩ := hstep; have rest := ih (i := i+1) (by simp at size; omega) more
    exact ⟨by simp [List.range'_succ, eq_of_beq heq, rest.1, Nat.add_assoc], rest.2⟩

private theorem interruption {observe : IO (Option SQLite.Position)} {cause : IO.Error} :
    SQLite.interrupted observe cause s ≠ .ok () t := by
  intro h; unfold SQLite.interrupted at h; apply Triple.of_ok h; vcgen

/-- A returned SQLite append passed the actual per-row ordinal guard. -/
public theorem Opened.consecutive (opened : Opened sqlite ledger journal)
    (done : AppendResult journal grant before page.reports page.terminal s (.ok () t)) :
    page.reports.toList.map (·.ordinal) = List.range' before.next page.reports.size := by
  obtain ⟨_, scope, rfl⟩ := opened.handle; obtain ⟨evidence, done⟩ := done
  change SQLite.append sqlite ledger scope grant before page.reports page.terminal evidence s = .ok () t at done
  unfold SQLite.append at done
  cases action : SQLite.writePage sqlite ledger scope grant before page.reports page.terminal evidence s with
  | error => erw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ s), EIO.toBaseIO_eq_error.mpr action] at done; exact absurd done interruption
  | ok =>
    unfold SQLite.writePage at action; obtain ⟨_, _, test, _⟩ := EIO.bind_ok action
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
    simpa [List.range_eq_range'] using (List.range'_append (s := 0) (m := pos.next) (n := batch.reports.size) (step := 1))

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
private theorem Observed.sealed_page (done : Observed endpoint journal registry limits rules grant work limit s t)
    (start : journal.position grant s = .ok before u)
    (poll : Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal limit u = .ok (.ok page) v) (known : page.terminal = some marker) :
    Appended journal registry limits rules grant work before page v t ∧
    before.next + page.reports.size ≤ marker.reportCount ∧ (before.next < marker.reportCount → 0 < page.reports.size) := by
  obtain ⟨_, _, _, _, position, seen, cases⟩ := done
  rw [start] at position; cases position; rw [poll] at seen; cases seen
  rcases cases with ⟨_, _⟩ | ⟨_, h, idle | ⟨_, applied⟩⟩
  · contradiction
  · cases h; simp [known] at idle
  cases h; obtain ⟨_, _, _, accepted, rfl⟩ := Remote.Poll.fresh (before := ⟨work.attempt, work.source, before.next, before.terminal⟩) poll
  exact ⟨applied, accepted.withinTerminal marker known, accepted.includesUnread marker known⟩

/-- The frontier accounts for every row and for the exact outcome. -/
@[expose] public def Complete (marker : Marker) (pos : SQLite.Position) : Prop :=
  pos.next = marker.reportCount ∧ pos.terminal = some marker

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
@[expose] public def Contact.Sealed (c : Contact ε) (registry : Writer) (limits : Array Limit)
    (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor) (pos : SQLite.Position) (marker : Marker) : Prop :=
  Observed c.endpoint c.journal registry limits rules grant work c.limit c.start c.finish ∧
  c.journal.position grant c.start = .ok pos c.read ∧
  Remote.pollFresh (admittedReader c.journal grant work pos c.endpoint.reader) work.attempt work.source
    pos.next pos.terminal c.limit c.read = .ok (.ok c.page) c.prior ∧ c.page.terminal = some marker

/-- If the grant stays unfinished, require arbitrarily late successful
visits with its seal. Persist those returned appends in the same history.
Other steps may stall or advance farther. No time bound follows. -/
public theorem eventually_complete {pos : Nat → SQLite.Position} {contact : Nat → Contact ε → Prop}
    (bounded : ∀ i, (pos i).next ≤ marker.reportCount) (forward : Monotone fun i => (pos i).next)
    (retained : ∀ i, (pos i).terminal = some marker → (pos (i+1)).terminal = some marker)
    (fair : (∀ i, ¬Complete marker (pos i)) → ∃ᶠ i in atTop, ∃ c, contact i c)
    (observed : ∀ i c, contact i c → c.Sealed registry limits rules grant work (pos i) marker)
    (stored : ∀ i c, contact i c → ∀ w,
      AppendResult c.journal grant (pos i) c.page.reports c.page.terminal w (.ok () c.finish) →
      (pos i).next + c.page.reports.size ≤ (pos (i+1)).next ∧ (pos (i+1)).terminal = c.page.terminal) :
    ∀ᶠ i in atTop, Complete marker (pos i) := by
  classical
  suffices ∃ i, Complete marker (pos i) by
    obtain ⟨i, hi⟩ := this; apply eventually_atTop.mpr
    refine ⟨i, fun j later => ⟨Nat.le_antisymm (bounded j) (hi.1 ▸ forward later), ?_⟩⟩
    induction j, later using Nat.le_induction with | base => exact hi.2 | succ j _ ih => exact retained j ih
  by_contra! pending
  let reached : Nat → Prop := fun n => ∃ i, (pos i).next = n
  obtain ⟨i, _⟩ := Nat.findGreatest_spec (P := reached) (bounded 0) ⟨0, rfl⟩
  obtain ⟨j, later, c, asked⟩ := frequently_atTop.mp (fair pending) i
  obtain ⟨visit, start, poll, known⟩ := observed j c asked
  obtain ⟨⟨_, _, _, _, _, _, _, _, committed⟩, _, step⟩ := visit.sealed_page start poll known
  obtain ⟨_, markerSaved⟩ := stored j c asked _ committed
  have peak := Nat.le_findGreatest (P := reached) (bounded (j+1)) ⟨j+1, rfl⟩
  have beforePeak : (pos i).next ≤ (pos j).next := forward later
  apply pending (j+1); refine ⟨?_, markerSaved.trans known⟩
  have atMost := bounded (j+1); by_contra ne; have := step (by omega); omega

end Progress

end Prior

section Interrupted

variable {s t : World} {registry : Writer} {limits : Array Limit} {rules : Array Rule}
    {work : Descriptor} {grant : RecordedGrant} {prior rows : SQLite.Rows} {n : Nat} {cause : IO.Error}

/-- The registration phase of a selected visit, after confirmation,
polling and the ordinal guard on restored rows. -/
public def Interrupted (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior rows : SQLite.Rows) (s t : World) (n : Nat) (cause : IO.Error) : Prop :=
  Core.registerRows (fun row : Iets.Report × String => (row.1.name, row.1.result)) observeJob
    (attributedRegistry registry (parent grant) work.attempt) work.attempt (prior.toList.foldl restore (initial grant work)) rows
    (fun c => selectedOutputs rules c.name c.job) (build limits rules grant) (fun _ _ => pure ()) s = .ok (.error (.registrationIO n cause)) t

private theorem attempt_refl (a : Journal.Attempt) : (a == a) = true := by cases a; change ((_ == _) && (_ == _)) = true; simp

private theorem attributed_ok {item : Pending} {u : World} {r} (prod : item.origin.attempt = work.attempt)
    (h : (attributedRegistry registry (parent grant) work.attempt).ensure item u = .ok r t) :
    ∃ bytes, item.evidence = .ok bytes ∧ registry.ensure (rekey grant item bytes) u = .ok r t := by
  apply Triple.of_ok h; unfold attributedRegistry; simp only [prod, attempt_refl, ↓reduceIte]; vcgen
  exact ⟨_, by assumption, by subst_vars; assumption⟩

private theorem Interrupted.classified (failed : Interrupted registry limits rules grant work prior rows s t n cause) :
    ∃ first, ∃ row : Journal.ReportAt (Iets.Report × String), ∃ later earlier, ∃ item : Pending, ∃ rest u,
      rows.toList = first ++ row :: later ∧ row.ordinal = n ∧ item.ordinal = n ∧
      Classified limits rules grant work prior (first ++ [row]).toArray (earlier ++ item :: rest) ∧
      Confirmed registry grant work.attempt s earlier u ∧
      ((∃ reason, item.evidence = .error reason ∧ cause = IO.userError reason ∧ u = t) ∨
        ∃ bytes, item.evidence = .ok bytes ∧ registry.ensure (rekey grant item bytes) u = .error cause t) := by
  unfold Interrupted at failed
  obtain ⟨_, item, rest, first, row, later, _, next, u, split, atRow, atItem, producer, previous, _, last, rounds, lost⟩ := Runtime.registerRows_lost _ _ _ _ _ _ _ _ _ _ _ failed
  refine ⟨first, row, later, _, item, rest, u, split, atRow, atItem, ⟨next, by simp only [List.foldlM_append, previous, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, last]; rfl⟩, positive rounds, ?_⟩
  apply Triple.of_error lost; unfold attributedRegistry; simp only [producer, attempt_refl, ↓reduceIte]; vcgen <;> [exact .inr ⟨_, by assumption, by subst_vars; assumption⟩; exact .inl ⟨_, by assumption, by subst_vars; rfl, by subst_vars; rfl⟩]

/-- The confirmed parent calls form the ordered prefix before the interrupted
selection. Local evidence rejection leaves the token unchanged. Otherwise
the underlying registry threw while ensuring the exact parent intent. -/
public theorem Interrupted.requests (failed : Interrupted registry limits rules grant work prior rows s t n cause) :
    ∃ first, ∃ row : Journal.ReportAt (Iets.Report × String), ∃ later earlier, ∃ item : Pending, ∃ rest u,
      rows.toList = first ++ row :: later ∧ row.ordinal = n ∧ item.ordinal = n ∧
      due limits rules grant work (prior.toList.map (·.report.1.name)) (first ++ [row]) = earlier ++ item :: rest ∧
      Confirmed registry grant work.attempt s earlier u ∧
      ((∃ reason, item.evidence = .error reason ∧ cause = IO.userError reason ∧ u = t) ∨
        ∃ bytes, item.evidence = .ok bytes ∧ registry.ensure (rekey grant item bytes) u = .error cause t) := by
  obtain ⟨first, row, later, earlier, item, rest, u, split, atRow, atItem, fold, calls, stop⟩ := failed.classified
  exact ⟨first, row, later, earlier, item, rest, u, split, atRow, atItem, by simpa using fold.exact.symm, calls, stop⟩

private theorem confirmed_at {items earlier : List Pending} {item : Pending}
    (done : Confirmed registry grant work.attempt s items t)
    (selected : earlier ++ [item] <+: items) :
    ∃ u v bytes key, Confirmed registry grant work.attempt s earlier u ∧
      item.evidence = .ok bytes ∧ registry.ensure (rekey grant item bytes) u = .ok (.registered key) v := by
  induction done with
  | nil => simp at selected
  | push prior _ built receipt ih =>
    obtain ⟨tail, eq⟩ := selected
    cases tail using List.reverseRecOn with
    | nil => rw [List.append_nil] at eq; obtain ⟨rfl, ⟨⟩⟩ := List.append_inj' eq rfl; exact ⟨_, _, _, _, prior, built, receipt⟩
    | append_singleton rest _ => rw [← List.append_assoc] at eq; exact ih ⟨rest, List.append_inj_left' eq rfl⟩

/-- A successful append through the failed row rules out local evidence
rejection. Both passes confirmed the same selection prefix. The underlying
call which threw and the one which returned use identical parent evidence.
No seal or agreement beyond this row is needed. The error does not tell
whether the first call committed or what key it might have allocated. -/
public theorem Interrupted.retry {journal : SQLite.Journal} {other : Writer} {x y : World}
    {pos : SQLite.Position} {page : Batch}
    (failed : Interrupted registry limits rules grant work prior rows s t n cause)
    (done : Appended journal other limits rules grant work pos page x y)
    (through : ∀ first row later, rows.toList = first ++ row :: later → row.ordinal = n → first ++ [row] <+: page.reports.toList)
    (agree : ∀ seen u, journal.prior grant page.reports x = .ok seen u → (∀ row ∈ seen, row.ordinal < pos.next) →
      ∀ first row later, rows.toList = first ++ row :: later → row.ordinal = n →
      ∀ r ∈ first ++ [row], demand limits rules grant work [] r ≠ [] →
        (r.report.1.name ∈ seen.toList.map (·.report.1.name) ↔ r.report.1.name ∈ prior.toList.map (·.report.1.name))) :
    ∃ earlier, ∃ item : Pending, ∃ bytes key u v w z seen,
      earlier ++ [item] <+: due limits rules grant work (prior.toList.map (·.report.1.name)) rows.toList ∧
      item.ordinal = n ∧ item.evidence = .ok bytes ∧ Confirmed registry grant work.attempt s earlier u ∧
      registry.ensure (rekey grant item bytes) u = .error cause t ∧ journal.prior grant page.reports x = .ok seen v ∧
      Confirmed other grant work.attempt v earlier w ∧ other.ensure (rekey grant item bytes) w = .ok (.registered key) z := by
  obtain ⟨first, row, later, earlier, item, _, u, split, index, atItem, order, confirmed, failure⟩ := failed.requests
  obtain ⟨seen, v, _, _, observed, bounds, classified, replay, _⟩ := done
  obtain ⟨_, eq⟩ := through first row later split index
  rw [classified.exact, ← eq, due_append, due_congr (agree seen v observed bounds first row later split index), order] at replay
  obtain ⟨w, z, bytes, key, before, built, receipt⟩ := confirmed_at replay (earlier := earlier) (item := item) (by simp)
  rcases failure with ⟨_, rejected, _⟩ | ⟨_, ok, lost⟩
  · simp [built] at rejected
  · cases built.symm.trans ok; exact ⟨earlier, item, bytes, key, u, v, w, z, seen,
      by rw [split, show first ++ row :: later = (first ++ [row]) ++ later by simp, due_append, order]; simp,
      atItem, built, confirmed, lost, observed, before, receipt⟩

local notation "Model" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray

private theorem represented {view : World → Model → Prop} {initial : Model} {items : List Pending}
    (calls : Confirmed registry grant work.attempt s items t)
    (start : view s initial) (sound : Runtime.Reflects view registry (fun _ _ => pure ())) :
    ∃ final, view t final ∧ Runtime.Keeps initial final := by
  induction calls with
  | nil => exact ⟨initial, start, fun _ _ known => known⟩
  | push _ _ _ receipt ih =>
    obtain ⟨_, here, prior⟩ := ih; obtain ⟨after, done, kept, _⟩ := sound _ _ _ _ _ _ here receipt (EIO.pure_eq _ _)
    exact ⟨after, done, fun i k h => kept i k (prior i k h)⟩

/-- Replay a registration interrupted after a hidden positive transition.
Both prior queries answer against the same replayed rows. The registry
history links the lost call to the return of the retry's prior query.
That premise is additional evidence, never inferred from an IO exception.
The retry may read a different suffix after the interrupted row. -/
public theorem Interrupted.recovered {sqlite ledger : System.FilePath}
    {old journal : SQLite.Journal} {other : Writer} {a x y : World}
    {pos : SQLite.Position} {page : Batch} {prefixRows : List Row}
    {view nextView : World → Model → Prop} {initial : Model} {known : Hydra.Completion.Key}
    (history : Replay sqlite ledger other limits rules grant work prefixRows pos)
    (opened : Opened sqlite ledger old) (lookup : Lookup sqlite ledger old.scope grant prefixRows pos.next rows a)
    (read : old.prior grant rows a = .ok prior s) (bounds : ∀ row ∈ prior, row.ordinal < pos.next)
    (failed : Interrupted registry limits rules grant work prior rows s t n cause)
    (reopened : Opened sqlite ledger journal) (again : Lookup sqlite ledger journal.scope grant prefixRows pos.next page.reports x)
    (done : Appended journal other limits rules grant work pos page x y)
    (through : ∀ first row later, rows.toList = first ++ row :: later → row.ordinal = n → first ++ [row] <+: page.reports.toList)
    (start : view s initial) (sound : Runtime.Reflects view registry (fun _ _ => pure ())) (resumed : Runtime.Reflects nextView other (fun _ _ => pure ()))
    (commit : ∀ earlier (item : Pending) bytes u seen v before,
      earlier ++ [item] <+: due limits rules grant work (prior.toList.map (·.report.1.name)) rows.toList →
      item.ordinal = n → item.evidence = .ok bytes → Confirmed registry grant work.attempt s earlier u → view u before →
      registry.ensure (rekey grant item bytes) u = .error cause t → journal.prior grant page.reports x = .ok seen v →
      ∃ calls upper next later, (Runtime.history before calls).ensure upper (rekey grant item bytes) = (.registered known, next) ∧ nextView v (Runtime.history next later)) :
    Replay sqlite ledger other limits rules grant work (prefixRows ++ page.reports.toList) ⟨pos.next + page.reports.size, page.terminal⟩ ∧
    ∃ earlier, ∃ item : Pending, ∃ bytes u v w z,
      earlier ++ [item] <+: due limits rules grant work (prior.toList.map (·.report.1.name)) rows.toList ∧
      item.ordinal = n ∧ item.evidence = .ok bytes ∧ Confirmed registry grant work.attempt s earlier u ∧
      registry.ensure (rekey grant item bytes) u = .error cause t ∧ Confirmed other grant work.attempt v earlier w ∧ other.ensure (rekey grant item bytes) w = .ok (.registered known) z := by
  refine ⟨.append history reopened again done, ?_⟩
  have agree : ∀ seen u, journal.prior grant page.reports x = .ok seen u → (∀ row ∈ seen, row.ordinal < pos.next) →
      ∀ first row later, rows.toList = first ++ row :: later → row.ordinal = n →
      ∀ r ∈ first ++ [row], demand limits rules grant work [] r ≠ [] → (r.report.1.name ∈ seen.toList.map (·.report.1.name) ↔ r.report.1.name ∈ prior.toList.map (·.report.1.name)) :=
    fun _ _ readAgain bound first row later split number r mem _ =>
      (again.agrees reopened readAgain bound r ((through first row later split number).subset mem)).trans
        (lookup.agrees opened read bounds r (split ▸ List.mem_append.mpr (by rcases List.mem_append.mp mem with h | h <;> [exact .inl h; exact .inr (by simp_all)]))).symm
  obtain ⟨earlier, item, bytes, _, u, v, w, z, seen, dueNow, number, built, previous, lost, priorRead, repeated, success⟩ := failed.retry done through agree
  obtain ⟨before, valid, _⟩ := represented previous start sound
  obtain ⟨calls, upper, next, later, hidden, linked⟩ := commit earlier item bytes u seen v before dueNow number built previous valid lost priorRead
  obtain ⟨state, present, kept⟩ := represented repeated linked resumed
  obtain ⟨_, _, more, found⟩ := resumed w z z state _ _ present success (EIO.pure_eq _ _)
  have same := more _ _ (kept _ _ (Runtime.hidden_receipt calls hidden later).2)
  unfold Hydra.Protocol.ReportMaterialization.recorded at same found; cases same.symm.trans found
  exact ⟨earlier, item, bytes, u, v, w, z, dueNow, number, built, previous, lost, repeated, success⟩

/-- The registration loop returned normally, including evidence construction,
before the consumer submitted this page to the checkpoint journal. -/
public def Registered (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior rows : SQLite.Rows) (s t : World) : Prop :=
  ∃ after pairs,
    Core.registerRows (fun row : Iets.Report × String => (row.1.name, row.1.result)) observeJob
      (attributedRegistry registry (parent grant) work.attempt) work.attempt
      (prior.toList.foldl restore (initial grant work)) rows
      (fun c => selectedOutputs rules c.name c.job) (build limits rules grant) (fun _ _ => pure ()) s =
        .ok (.ok (after, pairs)) t

local notation "ParentPair" => Item ByteArray × Hydra.Completion.Key

/-- Restore the producer on the citation while preserving the ordinal,
evidence and key that the parent registry acknowledged. -/
@[expose] public def producerPair (producer : Journal.Attempt) (pair : ParentPair) :
    Pending × Hydra.Completion.Key :=
  (⟨{pair.1.origin with attempt := producer}, pair.1.ordinal, .ok pair.1.evidence⟩, pair.2)

/-- A checkpoint receipt omits the parent because the inventory is
restricted to that parent. Its evidence is the exact encoded citation. -/
@[expose] public def encodeReceipt (pair : ParentPair) : SQLite.Receipt :=
  ⟨pair.1.origin.name, pair.1.origin.selection, pair.1.ordinal, Hydra.Sql.encodeBlob pair.1.evidence,
    pair.2.request, pair.2.generation⟩

private theorem attributed_rounds {pairs : List (Pending × Hydra.Completion.Key)}
    (rounds : Runtime.Rounds (attributedRegistry registry (parent grant) work.attempt) (fun _ _ => pure ()) s pairs t) :
    ∃ parents, Runtime.Rounds registry (fun _ _ => pure ()) s parents t ∧
      (∀ p ∈ parents, p.1.origin.attempt = parent grant) ∧ pairs = parents.map (producerPair work.attempt) := by
  induction rounds with
  | nil => exact ⟨[], .nil, by simp, rfl⟩
  | @push _ _ _ _ item _ _ registered returned ih =>
    obtain ⟨_, rfl⟩ := EIO.pure_ok returned
    have hprod : (item.origin.attempt == work.attempt) = true := by apply Triple.of_ok registered; unfold attributedRegistry; vcgen; grind
    obtain ⟨_, _, receipt⟩ := attributed_ok (attempt_eq hprod) registered
    obtain ⟨parents, prior, attributed, same⟩ := ih
    refine ⟨_, .push prior receipt (EIO.pure_eq _ _), fun p h => (List.mem_append.mp h).elim (attributed p) (fun h => by obtain rfl := List.mem_singleton.mp h; rfl), ?_⟩
    rw [same, List.map_append, List.map_singleton]; cases item with | mk origin _ _ => cases origin; simp_all [producerPair, rekey]

private theorem mapped_receipts {sqlite : System.FilePath} {registrations : RegistrationSource}
    {pairs : Array (Pending × Hydra.Completion.Key)} {parents : List ParentPair}
    (same : pairs.toList = parents.map (producerPair work.attempt)) :
    (coverage registrations sqlite grant pairs).fresh = .ok (parents.map encodeReceipt).toArray := by
  let encode := fun (pair : Pending × Hydra.Completion.Key) => do
    let bytes ← pair.1.evidence; pure (receipt (rekey grant pair.1 bytes) pair.2)
  have exactList (ps : List ParentPair) : (ps.map (producerPair work.attempt)).mapM encode = .ok (ps.map encodeReceipt) := by
    induction ps with | nil => rfl | cons _ _ ih => rw [List.map_cons, List.mapM_cons, ih]; rfl
  change pairs.mapM encode = _; rw [Array.mapM_eq_mapM_toList, same, exactList]; rfl

/-- The actual observation used for a grant's parent inventory. -/
public def Inventory (sqlite : System.FilePath) (registrations : RegistrationSource)
    (grant : RecordedGrant) (observed : Array SQLite.Receipt) (s t : World) : Prop :=
  registrations.inventory sqlite grant s = .ok observed t

/-- Preserve the keys from the registration loop through submission even
if the journal subsequently raises an error. No registry model is needed. -/
public theorem SubmittedAs.encoded {sqlite : System.FilePath} {registrations : RegistrationSource}
    {journal : SQLite.Journal} {pos : SQLite.Position} {page : Batch}
    {result : EST.Out IO.Error IO.RealWorld Unit} {evidence : SQLite.Coverage}
    (done : SubmittedAs sqlite registrations journal registry limits rules grant work prior pos page s t result evidence) :
    ∃ parents, Runtime.Rounds registry (fun _ _ => pure ()) s parents t ∧
      (∀ p ∈ parents, p.1.origin.attempt = parent grant) ∧
      (parents.map (producerPair work.attempt)).map Prod.fst =
        due limits rules grant work (prior.toList.map (·.report.1.name)) page.reports.toList ∧
      journal.append grant pos page.reports page.terminal evidence t = result ∧
      evidence.fresh = .ok (parents.map encodeReceipt).toArray ∧
      ∀ observed u v, evidence.observe u = .ok observed v → Inventory sqlite registrations grant observed u v := by
  obtain ⟨after, pairs, loop, rfl, wrote⟩ := done
  obtain ⟨fold, rounds⟩ := Runtime.registerRows_returns _ _ _ _ _ _ _ _ _ _ _ loop
  obtain ⟨parents, calls, source, same⟩ := attributed_rounds rounds
  exact ⟨_, calls, source, by rw [← same, Classified.exact ⟨after, fold⟩], wrote, mapped_receipts same, fun _ _ _ h => h⟩

/-- Project the positively confirmed calls to the parent request and the
actual key returned at each occurrence. -/
private theorem Confirmed.parentRounds {items : List Pending}
    (done : Confirmed registry grant work.attempt s items t) :
    ∃ pairs, Runtime.Rounds registry (fun _ _ => pure ()) s pairs t ∧ pairs.length = items.length ∧
      pairs.map Prod.fst = items.filterMap (fun i => i.evidence.toOption.map (rekey grant i)) := by
  induction done with
  | nil => exact ⟨[], .nil, rfl, rfl⟩
  | @push _ _ _ _ _ _ _ _ built receipt ih =>
    obtain ⟨pairs, calls, count, same⟩ := ih
    exact ⟨_, .push calls receipt (EIO.pure_eq _ _), by simp [count], by simp [same, built, Except.toOption]⟩

/-- Registration receipts are available before any checkpoint response.
Each selected occurrence contributes one parent intent and key. This uses
the prior answers actually supplied to the loop. -/
public theorem Registered.receipts (done : Registered registry limits rules grant work prior rows s t) :
    let items := due limits rules grant work (prior.toList.map (·.report.1.name)) rows.toList
    ∃ pairs, Runtime.Rounds registry (fun _ _ => pure ()) s pairs t ∧ pairs.length = items.length ∧
      pairs.map Prod.fst = items.filterMap (fun i => i.evidence.toOption.map (rekey grant i)) := by
  obtain ⟨after, pairs, loop⟩ := done
  obtain ⟨fold, rounds⟩ := Runtime.registerRows_returns _ _ _ _ _ _ _ _ _ _ _ loop
  dsimp only; rw [← Classified.exact ⟨after, fold⟩]; exact (positive rounds).parentRounds

/-- After a failed checkpoint append, a retry from the same frontier can
extend the page. Its returned parent intents and keys start with all the
original receipts in order, including repeats. Both prior reads must answer
against the same prefix. The caller establishes that the registry retained
its bindings through the append error and the next prior read. -/
public theorem Registered.retry {sqlite ledger : System.FilePath}
    {old journal : SQLite.Journal} {other : Writer} {a b x y : World}
    {pos : SQLite.Position} {page retry : Batch} {prefixRows : List Row}
    {view nextView : World → Model → Prop} {initial : Model}
    (history : Replay sqlite ledger other limits rules grant work prefixRows pos)
    (opened : Opened sqlite ledger old) (lookup : Lookup sqlite ledger old.scope grant prefixRows pos.next page.reports a)
    (read : old.prior grant page.reports a = .ok prior s) (bounds : ∀ row ∈ prior, row.ordinal < pos.next)
    (done : Registered registry limits rules grant work prior page.reports s t)
    (failed : AppendResult old grant pos page.reports page.terminal t (.error cause b))
    (reopened : Opened sqlite ledger journal) (again : Lookup sqlite ledger journal.scope grant prefixRows pos.next retry.reports x)
    (appended : Appended journal other limits rules grant work pos retry x y)
    (through : page.reports.toList <+: retry.reports.toList)
    (start : view s initial) (sound : Runtime.Reflects view registry (fun _ _ => pure ())) (resumed : Runtime.Reflects nextView other (fun _ _ => pure ()))
    (keep : ∀ final seen v, view t final → AppendResult old grant pos page.reports page.terminal t (.error cause b) →
      journal.prior grant retry.reports x = .ok seen v → ∃ next, nextView v next ∧ Runtime.Keeps final next) :
    Replay sqlite ledger other limits rules grant work (prefixRows ++ retry.reports.toList) ⟨pos.next + retry.reports.size, retry.terminal⟩ ∧
    ∃ pairs seen v w more, Runtime.Rounds registry (fun _ _ => pure ()) s pairs t ∧
      pairs.length = (due limits rules grant work (prefixRows.map (·.report.1.name)) page.reports.toList).length ∧
      pairs.map Prod.fst = (due limits rules grant work (prefixRows.map (·.report.1.name)) page.reports.toList).filterMap (fun i => i.evidence.toOption.map (rekey grant i)) ∧
      journal.prior grant retry.reports x = .ok seen v ∧ Runtime.Rounds other (fun _ _ => pure ()) v (pairs ++ more) w ∧
      AppendResult journal grant pos retry.reports retry.terminal w (.ok () y) := by
  obtain ⟨pairs, oldCalls, count, exactOld⟩ := done.receipts
  rw [due_congr (fun row asked _ => lookup.agrees opened read bounds row asked)] at count exactOld
  obtain ⟨seen, v, w, newRead, confirmed, write⟩ := appended.replayed reopened again
  obtain ⟨_, newCalls, _, exactNew⟩ := confirmed.parentRounds
  obtain ⟨_, longer⟩ := through
  rw [← longer, due_append, List.filterMap_append, ← exactOld] at exactNew
  obtain ⟨first, more, split, eq, _⟩ := List.map_eq_append_iff.mp exactNew
  obtain ⟨before, atEnd, _, known⟩ := oldCalls.retained start sound
  obtain ⟨next, nextStart, kept⟩ := keep before seen v atEnd failed newRead
  obtain ⟨last, _, retained, recorded⟩ := newCalls.retained nextStart resumed
  rw [split, Runtime.same_pairs last first pairs eq (fun p h => recorded p (split ▸ List.mem_append_left more h))
    (fun p h => retained _ _ (kept _ _ (known p h)))] at newCalls
  exact ⟨.append history reopened again appended, pairs, seen, v, w, more, oldCalls, count, exactOld, newRead, newCalls, write⟩

/-- Failure of the actual private action launched by the report sweep. -/
public def Failed {ε : Type} (sqlite : System.FilePath) (registrations : RegistrationSource)
    (store : Hydra.Completion.ResourceReservation.Store) (resolve : String → Option (Endpoint ε))
    (journal : SQLite.Journal) (registry : Writer) (limits : Array Limit) (config : Config)
    (grant : RecordedGrant) (s t : World) (cause : IO.Error) : Prop :=
  advance sqlite registrations store resolve journal registry limits config grant s = .error cause t

/-- A returned page error other than a registration IO failure. -/
public def Rejected (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior rows : SQLite.Rows) (s t : World) (reason : Error) : Prop :=
  Core.registerRows (fun row : Iets.Report × String => (row.1.name, row.1.result)) observeJob
    (attributedRegistry registry (parent grant) work.attempt) work.attempt (prior.toList.foldl restore (initial grant work)) rows
    (fun c => selectedOutputs rules c.name c.job) (build limits rules grant) (fun _ _ => pure ()) s = .ok (.error reason) t ∧
  ∀ n cause, reason ≠ .registrationIO n cause

/-- A row rejected by the classifier starts no new registration. A refusal
instead identifies a parent request with successfully constructed evidence.
The tail counts only the selections left in the current row. -/
public def Rejection (registry : Writer) (grant : RecordedGrant) (rows : SQLite.Rows)
    (first : List Row) (rest : List Pending) (u t : World) (reason : Error) : Prop :=
  (∃ row later, rows.toList = first ++ row :: later ∧ rest = [] ∧ u = t ∧
    (reason = .conflictingReport row.ordinal row.report.1.name ∨ reason = .closed row.ordinal)) ∨
  ∃ item tail bytes, rest = item :: tail ∧ item.evidence = .ok bytes ∧
    ((reason = .registrationConflict item.ordinal ∧ registry.ensure (rekey grant item bytes) u = .ok .conflict t) ∨
     (reason = .registrationExhausted item.ordinal ∧ registry.ensure (rekey grant item bytes) u = .ok .exhausted t))

variable {reason : Error}

/-- The first rejected row or request follows exactly these confirmed
parent calls. No assumption on classification of any later row is needed. -/
public theorem Rejected.requests (failed : Rejected registry limits rules grant work prior rows s t reason) :
    ∃ first earlier rest u, first <+: rows.toList ∧ Classified limits rules grant work prior first.toArray (earlier ++ rest) ∧
      Confirmed registry grant work.attempt s earlier u ∧ Rejection registry grant rows first rest u t reason := by
  obtain ⟨failed, other⟩ := failed
  obtain ⟨_, first, row, later, z, split, previous, stop⟩ :=
    Runtime.registerRows_stopped _ _ _ _ _ _ _ _ _ (.ok reason) failed
  rcases stop with ⟨_, eq, bad, order, rounds⟩ | ⟨item, rest, next, u, _, producer, _, last, rounds, reply⟩
  · cases eq
    refine ⟨first, _, [], t, ⟨_, split.symm⟩, ⟨z.1, ?_⟩, positive rounds, .inl ⟨row, later, split, rfl, rfl, ?_⟩⟩
    · rw [List.toList_toArray, List.append_nil, ← order]; exact previous
    · unfold Core.selectRow at bad; dsimp only at bad; repeat' split at bad
      all_goals cases bad
      all_goals first | exact .inl rfl | exact .inr rfl
  · refine ⟨first ++ [row], _, item :: rest, u, ⟨later, by simp [split]⟩, ⟨next, ?_⟩, positive rounds, .inr ?_⟩
    · simp only [List.foldlM_append, previous, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, last]; rfl
    cases reply with
    | unanswered => exact False.elim (other _ _ rfl)
    | conflict answer => obtain ⟨bytes, built, ensured⟩ := attributed_ok producer answer; exact ⟨item, rest, bytes, rfl, built, .inl ⟨rfl, ensured⟩⟩
    | exhausted answer => obtain ⟨bytes, built, ensured⟩ := attributed_ok producer answer; exact ⟨item, rest, bytes, rfl, built, .inr ⟨rfl, ensured⟩⟩

/-- The named visit loses the distinction between exhaustion and conflict
when it converts a registration refusal to a caller-visible diagnostic. -/
@[expose] public def diagnostic : Error → IO.Error
  | .registrationIO _ cause => cause
  | .conflictingReport ordinal name =>
    IO.userError s!"conflicting evaluator binding at ordinal {ordinal} for {Lean.toJson name}"
  | _ => IO.userError "could not materialize the next exact evaluator report page"

end Interrupted

end Hydra.Controller.NamedEvaluationMaterialization.Visit
