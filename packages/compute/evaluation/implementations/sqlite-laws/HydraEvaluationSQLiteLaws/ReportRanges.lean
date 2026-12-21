module

public import HydraEvaluationSQLite.Journal
import all HydraEvaluationSQLite.Journal
import all HydraEvaluationApi.JournalAuthority
import HydraEvaluationSQLite.JournalAuthority
import all HydraEvaluation.ReportRanges.Reader
import all HydraEvaluationLaws.ReportRanges.Refinement
import all HydraEvaluationLaws.ReportRanges.Reader
public import HydraEvaluationLaws.ReportRanges.Reader
import HydraFoundationProof.WP

/-!
Relate the SQLite journal's actual joined SELECT and response decoder to
the retained report reader. The database contract is stated on raw fields.
It trusts SQLite's transaction, joins, lengths, BLOB slicing and encoding,
and the interpretation of the committed journal. It does not assume the
handler supplied any particular ReportChunk or the reader returned a page.
-/

namespace Hydra.Evaluator.SQLiteJournal

open Hydra.AuthorityPromotion (State)
open ReportRanges ReportRanges.History
open Remote.PageHistory (Snapshot Applied)

public theorem admit_of_le {α : Type} {cap bytes : Nat} (action : IO α) (h : bytes ≤ cap) :
    admit cap bytes action = action := by simp [admit, h]

public theorem refuse {α : Type} {cap bytes : Nat} (action : IO α) (h : cap < bytes) :
    admit cap bytes action = throw (IO.userError "evaluation record exceeds the configured admission budget") :=
  by simp [admit, Nat.not_le.mpr h]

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

private theorem decode {snap : Snapshot} {report : ByteArray} {offset : Nat}
    {source size bytes : String} {ending : List String}
    (inside : offset ≤ report.size) (src : Blob source snap.source)
    (len : size.toNat? = some report.size) (data : Blob bytes (report.extract offset (offset + r.limit)))
    (sealFields : TerminalFields snap ending) :
    rangeReply r.attempt r.ordinal offset r.limit (source :: size :: bytes :: ending) =
      pure (.chunk ⟨r.attempt, r.ordinal, offset, ⟨report.size, snap.source⟩, snap.terminal,
        report.extract offset (offset + r.limit)⟩) := by
  unfold Blob at src data
  have width : (report.extract offset (offset + r.limit)).size = min r.limit (report.size - offset) := by
    rw [ByteArray.size_extract]; omega
  unfold TerminalFields at sealFields
  split at sealFields
  · rename_i openRow; subst ending
    simp [pure_bind, rangeReply, parseOrdinal, Snapshot.terminal, openRow, src, len, data, width, inside]
  · obtain ⟨count, encoded, rfl, n, payload⟩ := sealFields; unfold Blob at payload
    simp [pure_bind, rangeReply, parseOrdinal, Snapshot.terminal, ‹snap.outcome = _›,
      src, len, data, width, inside, n, payload]

private theorem runRangeQuery_ok {Header Seal : Type}
    {executable database : System.FilePath} {authority : Option JournalAuthority.Id}
    {offset limit : Nat} {query : String} {invalid : IO.Error}
    {decode : List String → IO (Journal.BlobChunkResult Header Seal)}
    {u v : World} {c : Journal.BlobChunk Header Seal}
    (ok : Returns (runRangeQuery executable database authority offset limit query invalid decode)
      u (.chunk c) v) :
    0 < limit ∧ offset + limit < 9223372036854775807 ∧
      ∃ text w, Returns (JournalAuthority.SQLite.transaction executable database authority query) u text w ∧
        text.splitOn ":" ≠ ["absent"] ∧ text.splitOn ":" ≠ ["large"] ∧
        text.splitOn ":" ≠ ["metadata-too-large"] ∧
        Returns (decode (text.splitOn ":")) w (.chunk c) v := by
  unfold runRangeQuery at ok; dsimp only at ok
  split at ok
  · rename_i within; simp only [Bool.and_eq_true, decide_eq_true_eq] at within
    obtain ⟨text, w, selected, received⟩ := returns_bind ok
    refine ⟨within.1, within.2, text, w, selected, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro h; rw [h] at received; cases (returns_pure received).1)
      | (split at received <;> first | cases (returns_pure received).1 | exact received)
  · obtain ⟨_, _, thrown, _⟩ := returns_bind ok; exact absurd thrown returns_throw

private theorem reads_at (rows : RangeRows executable database authority r metadata start journal) :
    Reads r (reportChunksAt executable database authority) metadata start journal := by
  intro offset u chunk v ok
  obtain ⟨pos, within, text, w, selected, ne1, _, ne3, received⟩ := runRangeQuery_ok ok
  rcases rows offset _ pos within ⟨u, w, text, selected, rfl⟩ with missing | tooBig |
    ⟨snap, report, source, size, bytes, ending, authentic, applied, stored, inside,
      fields, src, len, data, tail⟩
  · exact absurd missing ne1
  · exact absurd tooBig ne3
  · rw [fields, decode inside src len data tail] at received
    cases (returns_pure received).1
    exact ⟨snap, authentic, applied, by simp [readChunk, stored, inside]⟩

variable {attempt : Journal.Attempt} {ordinal limit : Nat}

/-- Qualified reads use the exact handler installed by this successful
protected open. The request carries the same authority as the open. -/
public theorem protected_reads {id : JournalAuthority.Id} {handle : Protected id}
    {before after : World} (opened : Returns (openProtected executable database id) before handle after)
    (rows : RangeRows executable database (some id) ⟨some id.val, attempt, ordinal, limit⟩ metadata start journal) :
    Reads ⟨some id.val, attempt, ordinal, limit⟩ handle.reportChunks metadata start journal := by
  unfold openProtected at opened
  obtain ⟨_, _, _, packed⟩ := returns_bind opened
  obtain ⟨rfl, _⟩ := returns_pure packed
  unfold Protected.reportChunks; rw [(operationsBox id).get_wrap]; exact reads_at rows

/-- The ordinary local handler has the same range contract. -/
public theorem local_reads
    (rows : RangeRows executable database none ⟨none, attempt, ordinal, limit⟩ metadata start journal) :
    Reads ⟨none, attempt, ordinal, limit⟩ (reportChunks executable database) metadata start journal :=
  reads_at rows

-- The open-source adapter issues its SELECT inline. The proof below
-- checks this statement definitionally against the actual callback.
private def openQuery (attempt : Journal.Attempt) (next offset limit budget : Nat) : String :=
  s!"
    SELECT coalesce((
      SELECT CASE WHEN length(source) > {budget} THEN 'large'
        ELSE length(source) || ':' || lower(hex(sha3(source,256))) || ':' ||
          lower(hex(substr(source, {offset + 1}, {limit})))
        END
      FROM hydra_eval_attempts WHERE {attemptCondition attempt}
        AND next_ordinal = '{next}' AND outcome IS NULL AND {offset} <= length(source)
    ), 'absent');"

/-- Fields from the same guarded transaction as the open-frontier check. -/
public def OpenSelected (executable database : System.FilePath) (authority : Option JournalAuthority.Id)
    (attempt : Journal.Attempt) (ordinal offset limit budget : Nat) (fields : List String) : Prop :=
  ∃ u v text, Returns (JournalAuthority.SQLite.transaction executable database authority
    (openQuery attempt ordinal offset limit budget)) u text v ∧ text.splitOn ":" = fields

/-- Raw storage premise at an open frontier. The authority-guarded read
exposes no payload for absence or excess size. Each successful data row
comes from one authentic applied snapshot, possibly at a different epoch.
The decoder checks fingerprint encoding and width. No digest equality is used. -/
@[expose] public def OpenRows (executable database : System.FilePath)
    (authority : Option JournalAuthority.Id) (attempt : Journal.Attempt) (ordinal limit budget : Nat)
    (start : State ByteArray) (journal : Snapshot → Prop) : Prop :=
  ∀ offset fields, 0 < limit → offset + limit < 9223372036854775807 →
    OpenSelected executable database authority attempt ordinal offset limit budget fields →
    fields = ["absent"] ∨ fields = ["large"] ∨
    ∃ snap size tag payload, journal snap ∧ Applied start snap ∧
      snap.rows.length = ordinal ∧ snap.outcome = none ∧
      fields = [size, tag, payload] ∧ size.toNat? = some snap.source.size ∧
      Blob payload (snap.source.extract offset (offset + limit))

/-- A successful callback is at the requested open frontier. Protection of
the source alone fixes the advertised size and exact bytes across reads. -/
public theorem protected_open_slice {source : ByteArray} {offset : Nat}
    {u v : World} {c : Journal.OpenSourceChunk}
    (rows : OpenRows executable database authority attempt ordinal limit metadata start journal)
    (covered : [source] <+: start.protectedLog)
    (ok : Returns (openSourceChunks executable database authority attempt ordinal offset limit metadata)
      u (.chunk c) v) :
    (∃ reports, journal ⟨source, reports, none⟩ ∧ reports.length = ordinal) ∧
    c.header.sourceSize = source.size ∧ c.bytes = source.extract offset (offset + limit) := by
  obtain ⟨pos, within, text, w, selected, ne1, ne2, _, received⟩ := runRangeQuery_ok ok
  rcases rows offset _ pos within ⟨u, w, text, selected, rfl⟩ with missing | tooBig |
    ⟨⟨actual, reports, outcome⟩, size, tag, payload, authentic, ⟨_, _, steps, applied⟩,
     count, opened, fields, len, data⟩
  · exact absurd missing ne1
  · exact absurd tooBig ne2
  · obtain ⟨tail, eq⟩ := covered.trans (State.served_prefix_of_steps steps applied)
    change source :: tail = actual :: reports at eq
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    change outcome = none at opened; subst outcome
    refine ⟨⟨tail, authentic, count⟩, ?_⟩
    unfold Blob at data; rw [fields] at received
    simp only [parseOrdinal, len, pure_bind] at received
    obtain ⟨_, _, _, received⟩ := returns_bind received
    simp only [pure_bind, data] at received
    split at received
    · cases (returns_pure received).1; exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, thrown, _⟩ := returns_bind received; exact absurd thrown returns_throw

/-- A component SELECT under the requested authority, including the selected
column, report position, byte interval and reconstruction budget. -/
public def RecordSelected (executable database : System.FilePath) (authority : Option JournalAuthority.Id)
    (attempt : Journal.Attempt) (ordinal : Nat) (field : Journal.RecordField)
    (offset limit budget : Nat) (fields : List String) : Prop :=
  ∃ u v text, Returns (JournalAuthority.SQLite.transaction executable database authority
    (recordQuery attempt ordinal field offset limit budget)) u text v ∧ text.splitOn ":" = fields

/-- The seal columns describe the outcome in this row's own attempt snapshot.
The source and report fingerprint supplies no evidence about this outcome. -/
@[expose] public def RecordEnding (snap : Snapshot) (outcomeId : ByteArray → ByteArray)
    (fields : List String) : Prop :=
  match snap.outcome with
  | none => fields = ["open"]
  | some outcome => ∃ count size digest, fields = [count, size, digest] ∧
      count.toNat? = some snap.rows.length ∧ size.toNat? = some outcome.size ∧
      Blob digest (outcomeId outcome)

/-- SQLite chooses the payload from one column of the joined row. -/
@[expose] public def recordValue (snap : Snapshot) (report : ByteArray) :
    Journal.RecordField → Option ByteArray
  | .source => some snap.source
  | .report => some report
  | .outcome => snap.outcome

/-- Database premise on the raw fields, before the callback parses or checks
them. The caller chooses which snapshots are admissible for this attempt.
In particular this can require coverage by the same protected journal cut. -/
@[expose] public def RecordRows (executable database : System.FilePath)
    (authority : Option JournalAuthority.Id) (attempt : Journal.Attempt) (ordinal limit budget : Nat)
    (journal : Snapshot → Prop) (recordId : ByteArray × ByteArray → ByteArray)
    (outcomeId : ByteArray → ByteArray) : Prop :=
  ∀ field offset fields, 0 < limit → offset + limit < 9223372036854775807 →
    RecordSelected executable database authority attempt ordinal field offset limit budget fields →
    fields = ["absent"] ∨ fields = ["large"] ∨
    ∃ snap report value s r token payload ending, journal snap ∧ snap.rows[ordinal]? = some report ∧
      recordValue snap report field = some value ∧
      fields = s :: r :: token :: payload :: ending ∧
      s.toNat? = some snap.source.size ∧ r.toNat? = some report.size ∧
      Blob token (recordId (snap.source, report)) ∧
      Blob payload (value.extract offset (offset + limit)) ∧ RecordEnding snap outcomeId ending

/-- A successful component callback returns the exact slice and both identities
from one selected snapshot. A later call may observe a longer journal. -/
public theorem record_slice {field : Journal.RecordField} {offset : Nat}
    {recordId : ByteArray × ByteArray → ByteArray} {outcomeId : ByteArray → ByteArray}
    {u v : World} {c : Journal.RecordChunk}
    (rows : RecordRows executable database authority attempt ordinal limit metadata journal recordId outcomeId)
    (ok : Returns (recordChunks executable database authority attempt ordinal field offset limit metadata)
      u (.chunk c) v) :
    ∃ snap report value, journal snap ∧ snap.rows[ordinal]? = some report ∧
      recordValue snap report field = some value ∧
      c = ⟨attempt, ordinal, offset, ⟨field, snap.source.size, report.size, recordId (snap.source, report)⟩,
          snap.outcome.map (fun y => ⟨snap.rows.length, y.size, outcomeId y⟩),
          value.extract offset (offset + limit)⟩ := by
  obtain ⟨pos, within, text, w, selected, ne1, ne2, _, received⟩ := runRangeQuery_ok ok
  rcases rows field offset _ pos within ⟨u, w, text, selected, rfl⟩ with missing | tooBig |
    ⟨snap, report, value, s, r, token, payload, ending, authentic, stored, chosen,
      fields, src, len, label, data, tail⟩
  · exact absurd missing ne1
  · exact absurd tooBig ne2
  · refine ⟨snap, report, value, authentic, stored, chosen, ?_⟩
    unfold Blob at data label; rw [fields] at received; unfold RecordEnding at tail
    cases sealed : snap.outcome
    case' none =>
      rw [sealed] at tail; change ending = ["open"] at tail; subst ending
      simp only [parseOrdinal, src, len, label, data, pure_bind] at received
    case' some y =>
      rw [sealed] at tail; obtain ⟨count, size, digest, rfl, n, total, hash⟩ := tail
      unfold Blob at hash
      simp only [parseOrdinal, src, len, label, data, n, total, hash, pure_bind] at received
    all_goals
      repeat' split at received
      all_goals first
        | cases (returns_pure received).1; rfl
        | (obtain ⟨_, _, thrown, _⟩ := returns_bind received; exact absurd thrown returns_throw)
        | exact absurd received returns_throw

end Hydra.Evaluator.SQLiteJournal
