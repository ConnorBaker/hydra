module

public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
public import HydraSqlSQLite.Client
public import HydraSqlApi.Batch
public import HydraFoundationProof.WP
import all HydraQueueSQLite.NamedEvaluationMaterialization.Journal
public import HydraSqlSQLiteLaws.Client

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
  unfold SQLite.openJournal at handle
  split at handle <;> [obtain ⟨_, _, _, loaded⟩ := EIO.bind_ok handle; exact False.elim (EIO.throw_bind_ok_absurd handle)]
  split at loaded <;> [exact ⟨_, _, (EIO.pure_ok loaded).1.symm⟩; exact False.elim (EIO.throw_bind_ok_absurd loaded)]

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
      ⟨blank, rfl, rfl⟩ |
      ⟨nonblank, ordinal, report, ord, bytes, value, splitLine, number, blob, dec, rfl, rfl⟩
    · rw [ih tail]; have missing : ¬ Cell line row := by simp only [Cell, blank]; simp
      simp [missing]
    · rw [ih tail]
      have here : Cell line row ↔ row = ⟨ord, value⟩ := by
        obtain ⟨i, y⟩ := row; simp [Cell, nonblank, splitLine, number, blob, dec, eq_comm]
      simp [here, or_assoc]

/-- The exact original grant and pinned policy are checked together with this query. -/
public def GrantRead (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant)
    (sql : String) (s : World) (result : String) (t : World) : Prop :=
  SQLite.readGrant sqlite ledger scope grant sql s = .ok result t

set_option experimental.vcgen true in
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
  unfold SQLite.prior at read
  simp only [nonempty, Bool.false_eq_true, ↓reduceIte] at read
  obtain ⟨result, v, query, parse⟩ := EIO.bind_ok read
  obtain ⟨answers, w, lines, returned⟩ := EIO.bind_ok parse
  obtain ⟨rfl, _⟩ := EIO.pure_ok returned
  refine ⟨result, v, query, fun row => ?_⟩
  have exact := lines_exact (lines := result.splitOn "\n") (start := #[]) ?_ lines row
  · simpa using exact
  · intro line answers s res u h; apply Triple.of_ok h; vcgen <;> simp_all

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
    unfold index at first
    rw [show Std.Stream.next? [i:stop] = some (i, [i+1:stop]) by simp [Std.Stream.next?, lt]] at first
    dsimp only at first
    split at first
    · obtain ⟨rfl, rfl⟩ := EIO.pure_ok first
      have rest := ih (i := i+1) (by simp at size; omega) more
      exact ⟨by simp [List.range'_succ, eq_of_beq ‹_›, rest.1, Nat.add_assoc], rest.2⟩
    · exact False.elim (EIO.throw_bind_ok_absurd first)

set_option experimental.vcgen true in
private theorem interruption {observe : IO (Option SQLite.Position)} {cause : IO.Error} :
    SQLite.interrupted observe cause s ≠ .ok () t := by
  intro h; unfold SQLite.interrupted at h; apply Triple.of_ok h; vcgen

/-- A returned SQLite append passed the actual per-row ordinal guard. -/
public theorem Opened.consecutive (opened : Opened sqlite ledger journal)
    (done : AppendResult journal grant before page.reports page.terminal s (.ok () t)) :
    page.reports.toList.map (·.ordinal) = List.range' before.next page.reports.size := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle
  obtain ⟨evidence, done⟩ := done
  change SQLite.append sqlite ledger scope grant before page.reports page.terminal evidence s =
    .ok () t at done
  unfold SQLite.append at done
  cases action : SQLite.writePage sqlite ledger scope grant before
      page.reports page.terminal evidence s with
  | error cause u =>
    erw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ s), EIO.toBaseIO_eq_error.mpr action] at done
    exact absurd done interruption
  | ok val u =>
    unfold SQLite.writePage at action
    obtain ⟨last, v, test, _⟩ := EIO.bind_ok action
    change forIn page.reports [:page.reports.size] (index before.next) s = .ok last v at test
    rw [← Array.forIn_toList] at test
    simpa using (ordinals (by simp) test).1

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

end Hydra.Controller.NamedEvaluationMaterialization.Visit
