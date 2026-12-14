module

public import HydraEvaluationLaws.Grpc.ReportRanges.JournalPull
public import HydraEvaluationSQLite.Journal
import all HydraEvaluationSQLite.Journal
import all HydraEvaluation.JournalAuthority
import HydraEvaluationSQLite.JournalAuthority
import all HydraEvaluationRpc.Grpc.ReportRanges.Reader
import all HydraEvaluationLaws.Grpc.ReportRanges.History
import all Init.System.ST

/-!
Relate the SQLite journal's actual joined SELECT and response decoder to
the retained report reader. The database contract is stated on raw fields.
It trusts SQLite's transaction, joins, lengths, BLOB slicing and encoding,
and the interpretation of the committed journal. It does not assume the
handler supplied any particular ReportChunk or the reader returned a page.
-/

namespace Hydra.Evaluator.SQLiteJournal

open Hydra.AuthorityPromotion (State)
open Grpc.ReportRanges Grpc.ReportRanges.History
open Remote.PageHistory (Snapshot Applied)

/-- The journal's hexadecimal field decoder yields these bytes. -/
public def Blob (encoded : String) (bytes : ByteArray) : Prop :=
  parseHex encoded = pure bytes

/-- One successful execution of the adapter's range SELECT, with the
authority guard in the same transaction. The SQL and decoder stay private. -/
public def Selected (executable database : System.FilePath) (authority : Option JournalAuthority.Id)
    (r : Request) (offset metadata : Nat) (fields : List String) : Prop :=
  ∃ u v text, Returns (JournalAuthority.SQLite.transaction executable database authority
    (rangeQuery r.attempt r.ordinal offset r.limit metadata)) u text v ∧ text.splitOn ":" = fields

/-- The terminal columns come from the same attempt as the selected row. -/
@[expose] public def TerminalFields (snap : Snapshot) (fields : List String) : Prop :=
  match snap.outcome with
  | none => fields = ["running"]
  | some outcome => ∃ count encoded, fields = ["sealed", count, encoded] ∧
      count.toNat? = some snap.rows.length ∧ Blob encoded outcome

/-- Database premise at a fixed read position. On a data row the SQL fields
represent one committed applied snapshot. Absence and oversized metadata
carry no report or terminal evidence. -/
@[expose] public def RangeRows (executable database : System.FilePath)
    (authority : Option JournalAuthority.Id) (r : Request) (metadata : Nat)
    (start : State ByteArray) (journal : Snapshot → Prop) : Prop :=
  ∀ offset fields, 0 < r.limit → offset + r.limit < 9223372036854775807 →
    Selected executable database authority r offset metadata fields →
    fields = ["absent"] ∨ fields = ["metadata-too-large"] ∨
    ∃ snap report source size bytes ending, journal snap ∧ Applied start snap ∧
      snap.rows[r.ordinal]? = some report ∧ offset ≤ report.size ∧
      fields = source :: size :: bytes :: ending ∧ Blob source snap.source ∧
      size.toNat? = some report.size ∧ Blob bytes (report.extract offset (offset + r.limit)) ∧
      TerminalFields snap ending

variable {executable database : System.FilePath} {authority : Option JournalAuthority.Id}
  {r : Request} {metadata : Nat} {start : State ByteArray} {journal : Snapshot → Prop}

private theorem io_bind {α β : Type} (a : α) (f : α → IO β) : (pure a >>= f) = f a := rfl

private theorem decode {snap : Snapshot} {report : ByteArray} {offset : Nat}
    {source size bytes : String} {ending : List String}
    (inside : offset ≤ report.size) (src : Blob source snap.source)
    (len : size.toNat? = some report.size) (data : Blob bytes (report.extract offset (offset + r.limit)))
    (sealFields : TerminalFields snap ending) :
    rangeReply r.attempt r.ordinal offset r.limit (source :: size :: bytes :: ending) =
      pure (.chunk ⟨r.attempt, r.ordinal, offset, report.size, snap.source, snap.terminal,
        report.extract offset (offset + r.limit)⟩) := by
  unfold Blob at src data
  have width : (report.extract offset (offset + r.limit)).size = min r.limit (report.size - offset) := by
    rw [ByteArray.size_extract]
    omega
  unfold TerminalFields at sealFields
  split at sealFields
  · rename_i openRow
    subst ending
    simp [io_bind, rangeReply, parseOrdinal, Snapshot.terminal, openRow, src, len, data, width, inside]
  · rename_i outcome closed
    obtain ⟨count, encoded, rfl, n, payload⟩ := sealFields
    unfold Blob at payload
    simp [io_bind, rangeReply, parseOrdinal, Snapshot.terminal, closed, src, len, data, width, inside, n, payload]

private theorem reads_at (rows : RangeRows executable database authority r metadata start journal) :
    Reads r (reportChunksAt executable database authority) metadata start journal := by
  intro offset u chunk v ok
  unfold reportChunksAt at ok
  dsimp only at ok
  split at ok
  · rename_i within
    simp only [Bool.and_eq_true, decide_eq_true_eq] at within
    obtain ⟨text, w, selected, received⟩ := returns_bind ok
    have raw : Selected executable database authority r offset metadata (text.splitOn ":") :=
      ⟨u, w, text, selected, rfl⟩
    rcases rows offset _ within.1 within.2 raw with missing | tooBig |
      ⟨snap, report, source, size, bytes, ending, authentic, applied, stored, inside,
        fields, src, len, data, tail⟩
    · rw [missing] at received
      cases (returns_pure received).1
    · rw [tooBig] at received
      cases (returns_pure received).1
    · rw [fields, decode inside src len data tail] at received
      cases (returns_pure received).1
      exact ⟨snap, authentic, applied, by simp [readChunk, stored, inside]⟩
  · obtain ⟨_, _, thrown, _⟩ := returns_bind ok
    change EST.Out.error _ _ = EST.Out.ok _ _ at thrown
    contradiction

variable {attempt : Journal.Attempt} {ordinal limit : Nat}

/-- Qualified reads use the exact handler installed by this successful
protected open. The request carries the same authority as the open. -/
public theorem protected_reads {id : JournalAuthority.Id} {handle : Protected id}
    {before after : World} (opened : Returns (openProtected executable database id) before handle after)
    (rows : RangeRows executable database (some id) ⟨some id.val, attempt, ordinal, limit⟩ metadata start journal) :
    Reads ⟨some id.val, attempt, ordinal, limit⟩ handle.reportChunks metadata start journal := by
  unfold openProtected at opened
  obtain ⟨ops, _, _, packed⟩ := returns_bind opened
  obtain ⟨rfl, _⟩ := returns_pure packed
  unfold Protected.reportChunks
  rw [(operationsBox id).get_wrap]
  exact reads_at rows

/-- The ordinary local handler has the same range contract. -/
public theorem local_reads
    (rows : RangeRows executable database none ⟨none, attempt, ordinal, limit⟩ metadata start journal) :
    Reads ⟨none, attempt, ordinal, limit⟩ (reportChunks executable database) metadata start journal :=
  reads_at rows

end Hydra.Evaluator.SQLiteJournal
