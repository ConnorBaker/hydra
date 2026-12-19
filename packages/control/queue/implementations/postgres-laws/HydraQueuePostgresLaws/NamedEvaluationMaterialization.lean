module

public import HydraQueuePostgres.NamedEvaluationMaterialization
public import HydraQueue.NamedEvaluationMaterialization.Checkpoint
public import HydraEvaluation.IetsJournal.Reader
public import HydraCompletionPostgres.ResourceReserved.HeldPage
import all HydraCompletionPostgres.ResourceReserved
public import HydraSqlApi.Batch
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres

open Hydra.Evaluator Checkpoint

open Lean (fromJson? Json)

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {tx : Tx} {scope : Scope} {g : Grant} {r : Range} {s t : Token}

private theorem ofExcept_ok {α : Type} {x : Except String α} {a : α} :
    IO.ofExcept x s = .ok a t ↔ x = .ok a ∧ s = t := by
  apply Triple.iff_ok
  vcgen <;> grind

private theorem checked :
    validate g r = .ok () ↔ ∃ w, g.work = .ok w ∧ r.page.reports.size ≤ 256 ∧ canonical r ∧ r.valid w := by
  unfold validate
  cases h : g.work <;> simp [Except.bind, Bind.bind]
  split <;> simp_all [and_assoc]; rfl

/-- A required preflight observed an affirmative response to the
grant-bound writer query. Skipping it performs no transaction. -/
public theorem preflight_checked {needed : Bool}
    (ok : preflight tx scope g needed s = .ok () t) :
    if needed then ∃ sql, writerStatement scope g = .ok sql ∧ tx sql false s = .ok "appendable" t
    else s = t := by
  apply Triple.of_ok ok
  unfold preflight
  vcgen
  · simp only [show needed = true by grind, ↓reduceIte]
    exact ⟨_, by assumption, by grind⟩
  · simp only [show needed = false by grind, Bool.false_eq_true, ↓reduceIte]
    grind

/-- A fresh or interrupted selection cannot proceed to registration on
a preflight alone. Its exact range and citation have an affirmative
writer acknowledgement after that check. SQL durability remains a
provider assumption. -/
public theorem accepted {p page citation}
    (ok : accept tx scope g (some p) page citation s = .ok () t) :
    ∃ u sql, preflight tx scope g true s = .ok () u ∧
      acceptStatement scope g ⟨p, page⟩ citation = .ok sql ∧ tx sql false u = .ok "accepted" t := by
  apply Triple.of_ok ok
  unfold accept
  vcgen
  refine ⟨_, _, by assumption, by assumption, ?_⟩
  grind

/-- A successful append requires the original producer coordinates and
a returned acknowledgement from the exact compare-and-append transaction.
Failed replies confer no evidence of rollback. -/
public theorem appended (ok : append tx scope g r s = .ok () t) :
    ∃ w sql, g.work = .ok w ∧ r.page.reports.size ≤ 256 ∧ canonical r ∧ r.valid w ∧
      update scope g r = .ok sql ∧ tx sql false s = .ok "advanced" t := by
  apply Triple.of_ok ok
  unfold append
  vcgen
  obtain ⟨w, work, bound, codec, page⟩ := checked.mp (by assumption)
  refine ⟨w, _, work, bound, codec, page, by assumption, ?_⟩
  grind

/-- Exact comparison through the installed read-only action, including
the transaction's real IO states. A matching result may contain a newer
marker or later frontier. It names no writer. -/
public theorem readback_iff {p : Position} :
    readback tx scope g r s = .ok (some p) t ↔
    ∃ w sql reply found, g.work = .ok w ∧ r.page.reports.size ≤ 256 ∧ canonical r ∧ r.valid w ∧
      statement scope g r.before.next r.after.next = .ok sql ∧ tx sql true s = .ok reply t ∧
      parse reply = .ok ⟨p, found⟩ ∧ r.matchesAt p found := by
  unfold readback
  constructor
  · intro ok
    apply Triple.of_ok ok
    vcgen
    obtain ⟨w, work, bound, codec, page⟩ := checked.mp (by assumption)
    subst_vars
    rcases observed with ⟨pos, found⟩
    have hpos : pos = p := by grind
    subst hpos
    exact ⟨w, sql, _, found, work, bound, codec, page, by assumption, by assumption, by assumption,
      by grind⟩
  · rintro ⟨w, sql, reply, found, work, bound, codec, page, formed, sent, parsed, matched⟩
    rw [EIO.bind_of_ok _ (ofExcept_ok.mpr ⟨checked.mpr ⟨w, work, bound, codec, page⟩, rfl⟩)]
    rw [EIO.bind_of_ok _ (ofExcept_ok.mpr ⟨formed, rfl⟩)]
    rw [EIO.bind_of_ok _ sent]
    rw [EIO.bind_of_ok _ (ofExcept_ok.mpr ⟨parsed, rfl⟩)]
    simp only [matched, ↓reduceIte]
    apply Triple.ok_of
    vcgen

/-- The failed writer and the later reader can use different connections.
A matching served range recovers evidence even after a write error. It
does not convert the error into a receipt from this writer. -/
public theorem interrupted {observer : Tx} {sql : String} {err : IO.Error}
    {p : Position} {u v : Token}
    (formed : update scope g r = .ok sql)
    (failed : tx sql false s = .error err t)
    (matched : readback observer scope g r u = .ok (some p) v) :
    append tx scope g r s = .error err t ∧
    ∃ w query reply, g.work = .ok w ∧ r.page.attempt = w.attempt ∧ r.page.source = w.source ∧
      statement scope g r.before.next r.after.next = .ok query ∧ observer query true u = .ok reply v ∧
      parse reply = .ok ⟨p, r.rows⟩ ∧ r.rows.map Prod.fst = List.range' r.before.next r.page.reports.size ∧
      r.after.next ≤ p.next ∧ (r.page.terminal = none ∨ r.page.terminal = p.terminal) := by
  obtain ⟨w, query, reply, found, work, bound, codec, valid, exactRead, read, decoded, retained⟩ :=
    readback_iff.mp matched
  obtain ⟨attempt, source, _, rfl, ordinals, later, _, marker⟩ := Range.retained valid retained
  refine ⟨?_, w, query, reply, work, attempt, source, exactRead, read, decoded, ordinals, later, marker⟩
  unfold append
  rw [EIO.bind_of_ok _ (ofExcept_ok.mpr ⟨checked.mpr ⟨w, work, bound, codec, valid⟩, rfl⟩)]
  rw [EIO.bind_of_ok _ (ofExcept_ok.mpr ⟨formed, rfl⟩)]
  exact EIO.bind_of_error _ failed

end Hydra.Controller.NamedEvaluationMaterialization.Postgres
