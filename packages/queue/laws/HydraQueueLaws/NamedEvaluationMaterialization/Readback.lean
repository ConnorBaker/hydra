module

public import HydraQueueLaws.NamedEvaluationMaterialization.History
import HydraFoundation.EST
import all HydraQueueSQLite.NamedEvaluationMaterialization.Journal
import all HydraEvaluationLaws.Protocol.EvaluationPages
import all Init.System.ST
import all Init.System.IO

/-! Resolve the checkpoint side of a lost SQLite acknowledgement by
rereading the same grant before any competing writer can advance it. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Evaluator
open Hydra.Protocol.EvaluationPages (Cursor)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome

variable {sqlite ledger : System.FilePath} {journal : SQLite.Journal} {grant : RecordedGrant}
    {s t : Token} {before after : SQLite.Position} {page : Batch} {work : Descriptor}

/-- The SQLite query of the checkpoint for this request, generation and operation. -/
public def positionQuery (grant : RecordedGrant) : String :=
  s!"
    SELECT next_ordinal || ':' || coalesce(report_count, '') || ':' || lower(hex(outcome))
    FROM hydra_queue_report_cursor WHERE {SQLite.key grant};"

/-- The SQL and codec boundary. A missing cursor means the initial position.
A seal includes both its exclusive count and the retained terminal outcome. -/
public inductive PositionCell (row : String) : SQLite.Position → Prop where
  /-- No row has been committed for the grant. -/
  | missing (empty : row.isEmpty = true) : PositionCell row ⟨0, none⟩
  /-- Both terminal fields are empty. -/
  | unmarked {ordinal : String} {next : Nat}
      (present : row.isEmpty = false)
      (split : row.splitOn ":" = [ordinal, "", ""]) (number : ordinal.toNat? = some next) :
      PositionCell row ⟨next, none⟩
  /-- The seal decodes with a valid count covering the observed frontier. -/
  | marked {ordinal count blob : String} {next bound : Nat} {bytes : ByteArray}
      {outcome : IetsJournal.TerminalOutcome}
      (present : row.isEmpty = false)
      (split : row.splitOn ":" = [ordinal, count, blob])
      (number : ordinal.toNat? = some next)
      (nonempty : count.isEmpty = false)
      (total : count.toNat? = some bound)
      (decoded : Hydra.Sql.decodeBlob blob = some bytes)
      (terminal : IetsJournal.decodeTerminal bytes = .ok outcome)
      (inRange : next ≤ bound)
      (valid : outcome.validReportCount bound = true) :
      PositionCell row ⟨next, some ⟨bound, outcome⟩⟩

/-- The handle returned by the real opener evaluates the frontier decoder
on the response of exactly this query. -/
public theorem Opened.position {row : String}
    (opened : Opened sqlite ledger journal)
    (read : Hydra.Sql.SQLite.query sqlite ledger (positionQuery grant) false s = .ok row t)
    (cell : PositionCell row after) :
    journal.position grant s = .ok after t := by
  obtain ⟨maximum, policy, a, b, handle⟩ := opened
  unfold SQLite.openJournal at handle
  obtain ⟨status, u, _, loaded⟩ := EST.bind_ok.mp handle
  split at loaded
  · cases loaded
    change SQLite.position sqlite ledger grant s = .ok after t
    unfold SQLite.position
    erw [EST.bind_of_ok _ read]
    cases cell with
    | missing empty => simp only [empty, ↓reduceIte]; rfl
    | unmarked present split number =>
      simp only [present, Bool.false_eq_true, ↓reduceIte, split, number]
      rfl
    | marked present split number nonempty total decoded terminal inRange valid =>
      simp only [present, Bool.false_eq_true, ↓reduceIte, split, number, nonempty, Bool.false_and,
        total, decoded, terminal]
      erw [EST.bind_of_ok _ (show IO.ofExcept (Except.ok _ : Except String _) t = .ok _ t from rfl)]
      simp [inRange, valid]
      rfl
  · cases loaded

/-- Candidate durable frontier after one atomic append, before any
competing successor. The Bool describes the physical transaction. -/
@[expose] public def frontier (before : SQLite.Position) (page : Batch) (published : Bool) :
    SQLite.Position :=
  if published then ⟨before.next + page.reports.size, page.terminal⟩ else before

/-- A terminal-only append changes marker presence even at a fixed ordinal. -/
@[expose] public def advanced (before after : SQLite.Position) : Bool :=
  before.next != after.next || before.terminal.isSome != after.terminal.isSome

/-- From an unfinished frontier an active real poll cannot produce an
indistinguishable successor. With an early marker and unread positions,
the reader must supply at least one report. -/
public theorem advanced_frontier {ε : Type} {endpoint : Endpoint ε} {limit : Nat}
    (polled : Remote.pollFresh (IetsJournal.reader endpoint.reader) work.attempt work.source
      before.next before.terminal limit s = .ok (.ok page) t)
    (unfinished : ∀ m, before.terminal = some m → before.next < m.reportCount)
    (active : (page.reports.isEmpty && page.terminal.isNone) = false)
    (published : Bool) :
    advanced before (frontier before page published) = published := by
  cases published with
  | false => simp [advanced, frontier]
  | true =>
    by_cases empty : page.reports.size = 0
    · have marked := (show page.terminal.isNone = false by simpa [Array.isEmpty, empty] using active)
      cases prev : before.terminal with
      | none => simp [advanced, frontier, prev, ← Option.not_isNone, marked]
      | some m =>
        let cursor : Cursor ByteArray IetsJournal.TerminalOutcome :=
          ⟨work.attempt, work.source, before.next, before.terminal⟩
        obtain ⟨_, raw, _, valid, rfl⟩ := Remote.Poll.fresh (before := cursor) polled
        have positive := valid.includesUnread m (by simp [Cursor.advance, cursor, prev]) (unfinished m prev)
        exact absurd empty (Nat.ne_of_gt positive)
    · simp [advanced, frontier, empty]

/-- The append error flows into a read on the same SQLite journal and
grant. Under atomicity, exclusive succession and faithful cells, the new
observation identifies which checkpoint branch to use. This evidence
does not attribute any registration or callback to a particular client. -/
public theorem Opened.readback {ε : Type} {endpoint : Endpoint ε} {limit : Nat}
    {limits : Array Limit} {rules : Array Rule} {prior : SQLite.Rows}
    {registry : RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray}
    {v x y z : Token} {cause : IO.Error} {row : String} {published : Bool}
    (opened : Opened sqlite ledger journal)
    (polled : Remote.pollFresh (IetsJournal.reader endpoint.reader) work.attempt work.source
      before.next before.terminal limit s = .ok (.ok page) t)
    (unfinished : ∀ m, before.terminal = some m → before.next < m.reportCount)
    (active : (page.reports.isEmpty && page.terminal.isNone) = false)
    (restored : journal.prior grant page.reports t = .ok prior v)
    (bounds : ∀ r ∈ prior, r.ordinal < before.next)
    (registered : Registered registry limits rules grant work prior page.reports v x)
    (lost : journal.append grant before page.reports page.terminal x = .error cause y)
    (read : Hydra.Sql.SQLite.query sqlite ledger (positionQuery grant) false y = .ok row z)
    (atomic : PositionCell row (frontier before page published)) :
    ∃ observed, journal.position grant y = .ok observed z ∧
      advanced before observed = published ∧
      CheckpointWrite journal grant before page x true (advanced before observed) ∧
      ∃ pairs, Pass registry limits rules grant work prior page.reports v x true pairs none ∧
        journal.prior grant page.reports t = .ok prior v ∧ (∀ r ∈ prior, r.ordinal < before.next) := by
  refine ⟨_, opened.position read atomic, advanced_frontier polled unfinished active published, ?_⟩
  obtain ⟨pairs, pass⟩ := registered.pass
  exact ⟨.uncertain _ lost, pairs, pass, restored, bounds⟩

/-- A competing writer can install the very same checkpoint. Reading it
cannot distinguish which attempt performed the transition. -/
public theorem competing_writer (before : SQLite.Position) (page : Batch) :
    ¬ ∃ identify : SQLite.Position → Bool, ∀ first second,
      identify (frontier (frontier before page first) page second) = first := by
  rintro ⟨identify, correct⟩
  have first : identify (frontier before page true) = true := correct true false
  have second : identify (frontier before page true) = false := correct false true
  cases first.symm.trans second

end Hydra.Controller.NamedEvaluationMaterialization.Visit
