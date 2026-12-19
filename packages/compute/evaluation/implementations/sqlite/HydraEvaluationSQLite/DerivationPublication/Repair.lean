module

public import HydraEvaluationNixCache.DerivationPublication.Repair
import HydraEvaluationSQLite.JournalAuthority
import HydraEvaluationSQLite.Journal

/-! Startup discovery in an append-only SQLite report journal. The physical
row number bounds this one pass only. It is never a citation or a durable
checkpoint. The protected database must not be rewritten or vacuumed during
the pass. Only the checked attempt, ordinal and contents authorize a retry. -/

namespace Hydra.Evaluator.DerivationPublication.Repair.SQLite

open Journal

private def natural (text : String) : IO Nat := do
  let some n := text.toNat? | throw (IO.userError "invalid publication row coordinate")
  unless toString n == text do throw (IO.userError "noncanonical publication row coordinate")
  return n

private def identifier (text : String) : IO UInt64 := do
  let n ← natural text
  unless n < UInt64.size do throw (IO.userError "publication identifier out of range")
  return n.toUInt64

/-- Visit committed reports up to the initial SQLite high-water mark in
bounded batches. New appends cannot extend the pass. A per-report failure
leaves other candidates eligible. A failed inventory read stops this pass.
The next opted-in restart begins a fresh pass, including warm entries. -/
public def sweep (sqlite database : System.FilePath) (id : JournalAuthority.Id)
    (config : Config) (executable : String) (profile : Profiles.Profile) : IO Unit := do
  let reader ← SQLiteJournal.openReader sqlite database id
  let query := fun sql =>
    JournalAuthority.SQLite.transaction sqlite database (some id) sql (readOnly := true)
  let last ← natural (← query "SELECT COALESCE(max(rowid), 0) FROM hydra_eval_reports;")
  let mut cursor := 0
  while cursor < last do
    if ← IO.checkCanceled then return
    let batch ← query s!"
      SELECT rowid, invocation, number, ordinal FROM hydra_eval_reports
      WHERE rowid > {cursor} AND rowid <= {last} ORDER BY rowid LIMIT 64;"
    for row in batch.splitOn "\n" do
      if ← IO.checkCanceled then return
      let [position, invocation, number, start] := row.splitOn "|"
        | throw (IO.userError "missing or invalid publication inventory")
      let next ← natural position
      unless cursor < next && next ≤ last do throw (IO.userError "publication cursor did not advance")
      cursor := next
      let attempt : Attempt := ⟨← identifier invocation, ← identifier number⟩
      let ordinal ← natural start
      let label := s!"{invocation}/{number} report {ordinal}"
      try
        if (← republish config executable profile reader attempt ordinal) == .verified then
          discard (IO.eprintln s!"verified derivation publication for {label}").toBaseIO
      catch cause =>
        discard (IO.eprintln s!"unconfirmed derivation publication for {label}: {cause}").toBaseIO
  IO.eprintln "startup publication sweep complete"

end Hydra.Evaluator.DerivationPublication.Repair.SQLite
