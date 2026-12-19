module

public import HydraQueuePostgres.Cursor
public import HydraQueue.DurableQueue.Cursor
public import HydraCompletionPostgres.ResourceReserved.HeldPage
import all HydraCompletionPostgres.ResourceReserved
public import HydraFoundationProof.WP
import all HydraQueuePostgres.Cursor

namespace Hydra.Controller.DurableQueue.PostgresCursor

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres

open Hydra.WP Std.WP

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Token" => World

variable {tx : Tx} {s : Scope} {u v : Token}

/-- Successful validated decoding leaves the IO state unchanged. -/
public theorem ofExcept_ok {α : Type} {x : Except String α} {a : α} :
    IO.ofExcept x u = .ok a v ↔ x = .ok a ∧ u = v := by
  apply Triple.iff_ok
  set_option experimental.vcgen true in vcgen <;> grind

section
set_option experimental.vcgen true

/-- The returned action compares exactly the read revision and marker. -/
public theorem observed {cursor : WindowCursor} (ok : observe tx s u = .ok cursor v) :
    ∃ sql reply revision, statement s = .ok sql ∧ tx sql true u = .ok reply v ∧
      snapshot s reply = .ok (revision, cursor.after) ∧
      cursor.advance = advance tx s revision cursor.after := by
  apply Triple.of_ok ok
  unfold observe
  vcgen
  grind

/-- Each returned Boolean requires its corresponding transaction reply. -/
public theorem advanced {revision before next won}
    (ok : advance tx s revision before next u = .ok won v) :
    ∃ sql, update s revision before next = .ok sql ∧
      tx sql false u = .ok (if won then "advanced" else "lost") v := by
  apply Triple.of_ok ok
  unfold advance
  vcgen
  rename_i hwon hv
  cases hwon
  cases hv
  rename_i sql hform reply hans hsent
  refine ⟨sql, hform, ?_⟩
  unfold answer at hans
  split at hans
  · cases hans; simp_all
  · split at hans
    · cases hans; simp_all
    · contradiction

end

/-- A dropped transaction reply is an error, including after commit. -/
public theorem interrupted {revision before next sql err}
    (formed : update s revision before next = .ok sql)
    (failed : tx sql false u = .error err v) :
    advance tx s revision before next u = .error err v := by
  unfold advance
  erw [EIO.bind_of_ok _ (ofExcept_ok.mpr ⟨formed, rfl⟩), EIO.bind_of_error _ failed]

end Hydra.Controller.DurableQueue.PostgresCursor
