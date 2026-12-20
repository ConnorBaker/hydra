module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Visit
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
public import HydraEvaluationApi.Remote.RecoveryPrefix
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
public import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Visit
public import HydraQueueLaws.NamedEvaluationMaterialization.Successor.Visit
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork

open ManagedWarm (Transfer)

open Std.Do Hydra.WP

set_option experimental.vcgen true

/-- The port used for Start can return only the exact charged dispatch
and only after observing that dispatch on the actual reopened store. -/
public theorem dispatched {store : ResourceReservation.Store} {call key d} {s t : World}
    (seen : (restricted store call).authority.dispatch key s = .ok (some d) t) :
    key = call.key ∧ d = expected call ∧ store.authority.dispatch key s = .ok (some d) t := by
  apply Triple.of_ok seen
  simp only [restricted]
  split <;> vcgen <;> grind

-- Never call reserve here. A held row is a hint and cannot authorize
-- allocating an absent transfer or consuming a different journal.

/-- The same held inventory includes the predecessor. It cannot reach
a journal or a reservation operation through this visitor. -/
public theorem skipped_assignment {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} (other : row.assignment ≠ 1) (s : World) :
    visit l i route row s = .ok .skipped s := by
  have hnot : recover l i route row s = .ok none s := by
    unfold recover guard
    rw [OptionT.run_bind]
    simp only [beq_false_of_ne other, Bool.false_eq_true, ↓reduceIte,
      Alternative.failure, OptionT.fail, Option.elimM, OptionT.run, OptionT.mk,
      pure_bind, Option.elim]
    apply Triple.ok_of
    vcgen
  unfold visit
  exact NamedEvaluationMaterialization.Successor.visitM_ok_skipped_of_recover_none hnot

/-- Point reads behind a successor visit. They neither allocate a
replacement nor use the historical receipt as a dispatch permission. -/
public def Recovered (l : Transfer grouped) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (r : Receipt) (work : Descriptor) (s t : World) : Prop :=
  ∃ bound b d e,
    verified l s = .ok bound b ∧
    Reconcile.originalGrant l i.trigger i.original route.claimant b = .ok r.original d ∧
    candidate i r.original id = .ok (work, r.successor) ∧
    retainedPage l bound i r.original d = .ok r.retained e ∧
    recorded l i r e = .ok true t ∧ NamedCapacity.interpret r.successor.request.descriptor = .ok work

private theorem recovered {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} {r work} {s t : World}
    (ok : recover l i route row s = .ok (some (r, work)) t) :
    row.assignment = 1 ∧ row.call = r.successor ∧ Recovered l i route r work s t := by
  apply Triple.of_OptionT_some ok
  unfold guard
  vcgen
  all_goals
    try
      exfalso
      first
      | exact Hydra.WP.OptionT.fail_EIO_some_absurd (by assumption)
      | exact Hydra.WP.OptionT.lift_throw_EIO_some_absurd (by assumption)
  · grind
  · grind
  · rename_i hpair _
    obtain ⟨hr, hw⟩ := Prod.mk.inj hpair
    subst hr hw
    subst_vars
    obtain ⟨hcand, hs1⟩ := Hydra.WP.OptionT.ofExcept_IO_some_ok
      (by assumption :
        OptionT.run (IO.ofExcept (do let a ← candidate i receipt.original id; pure (some a))) _ =
          .ok (some (decoded, receipt.successor)) _)
    obtain ⟨hdec, hs2⟩ := Hydra.WP.OptionT.ofExcept_IO_some_ok
      (by assumption :
        OptionT.run (IO.ofExcept (do let a ← NamedCapacity.interpret receipt.successor.request.descriptor; pure (some a))) _ =
          .ok (some decoded) _)
    subst hs1 hs2
    refine ⟨_, _, _, _, by assumption, by assumption, ?_, by assumption, by assumption, ?_⟩
    · cases h : candidate i receipt.original id <;> simp_all
    · cases h : NamedCapacity.interpret receipt.successor.request.descriptor <;> simp_all

/-- A match follows one recorded transfer, a successful protected Begin,
the comparison on that journal and a final exact dispatch observation.
Even this last read cannot authorize a later registration. -/
public theorem matched {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} {result} {s t : World}
    (ok : visit l i route row s = .ok (.matched result) t) :
    let e := l.evaluator
    let c := e.config
    let r := result.receipt
    let work := result.work
    row.assignment = 1 ∧ row.call = r.successor ∧
    ∃ store a b d f, Recovered l i route r work s a ∧
      ResourceReservedPostgres.reopen (Early.ledger e.source e.writer c) c.pool c.limits c.pin.identity a =
        .ok store b ∧
      NamedCapacity.begin (restricted store r.successor) (.bound route) r.successor b =
        .ok (.ok result.admission) d ∧
      Remote.RecoveryPrefix.compare (fun report => report.2.toUTF8) (IetsJournal.reader route.reader.reader)
        work.attempt work.source r.retained.reports i.frontier d = .ok (.ok (some result.confirmed)) f ∧
      store.authority.dispatch r.successor.key f = .ok (some (expected r.successor)) t := by
  unfold visit at ok
  obtain ⟨⟨rec, work⟩, store, admission, confirmed, a, b, d, f,
      hrec, hreopen, hbegin, hcmp, hdisp, hfin⟩ :=
    NamedEvaluationMaterialization.Successor.visitM_ok_matched ok
  obtain ⟨hassign, hcall, checked⟩ := recovered hrec
  obtain ⟨res, b', hbeg, hmatch⟩ := EIO.bind_ok hbegin
  have hbeg' : NamedCapacity.begin (restricted store rec.successor) (.bound route) rec.successor b =
      .ok (.ok admission) d := by
    cases res with
    | ok reply =>
      dsimp only at hmatch
      obtain ⟨hsome, rfl⟩ := EIO.pure_ok hmatch
      cases hsome
      exact hbeg
    | error err =>
      cases err <;> dsimp only at hmatch
      all_goals
        first
        | cases (EIO.pure_ok hmatch).1
        | exact False.elim (EIO.throw_ok_absurd hmatch)
  obtain ⟨cur, f', hcur, hpure⟩ := EIO.bind_ok hdisp
  obtain ⟨hdec, rfl⟩ := EIO.pure_ok hpure
  simp only [decide_eq_true_eq] at hdec
  subst hdec
  subst hfin
  exact ⟨hassign, hcall, store, a, b, d, f, checked, hreopen, hbeg', hcmp, hcur⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
