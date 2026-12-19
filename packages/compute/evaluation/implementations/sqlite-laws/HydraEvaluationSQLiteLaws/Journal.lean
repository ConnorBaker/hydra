module

public import HydraEvaluationSQLite.Journal
import all HydraEvaluationSQLite.Journal

/-! Pure admission budget bounds for the SQLite evaluation journal. -/

namespace Hydra.Evaluator.SQLiteJournal

public theorem admit_of_le {α : Type} {cap bytes : Nat} (action : IO α) (h : bytes ≤ cap) :
    admit cap bytes action = action := by simp [admit, h]

public theorem refuse {α : Type} {cap bytes : Nat} (action : IO α) (h : cap < bytes) :
    admit cap bytes action = throw (IO.userError "evaluation record exceeds the configured admission budget") :=
  by simp [admit, Nat.not_le.mpr h]

end Hydra.Evaluator.SQLiteJournal
