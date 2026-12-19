module

public import HydraEvaluationPostgres.Protected.Reads
import all HydraEvaluationPostgres.Protected.Reads
import all HydraEvaluationPostgres.Journal

/-! Cursor and wire-range prefix laws for authority-guarded PostgreSQL reads. -/

namespace Hydra.Evaluator.PostgresJournal.Protected

open Journal

/-- The accepted slice advances exactly to the next cursor, capped by
the component size. A positive request stalls only at the end. -/
public theorem fits_cursor {size offset limit : Nat} {bytes : ByteArray}
    (positive : 0 < limit) (checked : fits size offset limit bytes = true) :
    offset + bytes.size = min (offset + limit) size ∧ (bytes.size = 0 ↔ offset = size) := by
  simp only [fits, decide_eq_true_eq] at checked
  omega

/-- For a wire request, the two SQL slice lengths suffice to extend a
correct prefix of the combined payload. This assumes faithful bytea
extraction and the same source and outcome as the earlier ranges. -/
public theorem terminal_prefix {source outcome prior left right : ByteArray}
    {offset limit : Nat} (wire : limit ≤ 1073741823)
    (prefixOk : prior = (source ++ outcome).extract 0 offset)
    (fromSource : left = source.extract offset (offset + limit))
    (fromOutcome : right = outcome.extract (offset - source.size)
      (offset - source.size + min (min limit 1073741823) (offset + limit - source.size))) :
    prior ++ (left ++ right) = (source ++ outcome).extract 0 (offset + limit) := by
  apply Journal.append_report_chunk_preserves_prefix _ _ _ offset limit prefixOk
  rw [fromSource, fromOutcome, ByteArray.extract_append, Nat.min_eq_left wire]
  congr 2
  omega
