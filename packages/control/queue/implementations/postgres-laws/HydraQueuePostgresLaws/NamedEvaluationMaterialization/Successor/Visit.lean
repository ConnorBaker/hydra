module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Visit
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
public import HydraEvaluationApi.Remote.RecoveryPrefix
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Visit
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork

open ManagedWarm (Transfer)

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The port used for Start can return only the exact charged dispatch
and only after observing that dispatch on the actual reopened store. -/
public theorem dispatched {store : ResourceReservation.Store} {call key d} {s t : Token}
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
    {route : Protected ε id} {row : Row l i route.claimant} (other : row.assignment ≠ 1) (s : Token) :
    visit l i route row s = .ok .skipped s := by
  have hnot : recover l i route row s = .ok none s := by
    unfold recover guard
    rw [OptionT.run_bind]
    simp only [beq_false_of_ne other, Bool.false_eq_true, ↓reduceIte,
      Alternative.failure, OptionT.fail, Option.elimM, OptionT.run, OptionT.mk,
      pure_bind, Option.elim]
    apply Triple.ok_of
    vcgen
  unfold visit NamedEvaluationMaterialization.Successor.visitM
  dsimp only
  rw [bind_assoc, EIO.bind_of_ok _ hnot]
  apply Triple.ok_of
  vcgen

/-- Point reads behind a successor visit. They neither allocate a
replacement nor use the historical receipt as a dispatch permission. -/
public def Recovered (l : Transfer grouped) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (r : Receipt) (work : Descriptor) (s t : Token) : Prop :=
  ∃ bound b d e,
    verified l s = .ok bound b ∧
    Reconcile.originalGrant l i.trigger i.original route.claimant b = .ok r.original d ∧
    candidate i r.original id = .ok (work, r.successor) ∧
    retainedPage l bound i r.original d = .ok r.retained e ∧
    recorded l i r e = .ok true t ∧ NamedCapacity.interpret r.successor.request.descriptor = .ok work

private theorem optionT_fail_ne_some {α : Type} {s t : Token} {x : α}
    (h : (failure : OptionT (EIO IO.Error) α).run s = .ok (some x) t) : False := by
  dsimp only [OptionT.run, Alternative.failure, OptionT.fail, OptionT.mk] at h
  apply Triple.of_ok h
  vcgen; grind

private theorem optionT_lift_throw_ne_some {α : Type} {e : IO.Error} {s t : Token} {x : α}
    (h : (OptionT.lift (throw e : EIO IO.Error α)).run s = .ok (some x) t) : False := by
  dsimp only [OptionT.run, OptionT.lift, OptionT.mk] at h
  apply Triple.of_ok h
  vcgen

private theorem ofExcept_opt_ok {ε α : Type} [ToString ε] {x : Except ε (Option α)}
    {y : α} {s t : Token} (h : OptionT.run (IO.ofExcept x) s = .ok (some y) t) :
    x = .ok (some y) ∧ s = t := by
  dsimp only [OptionT.run] at h
  apply Triple.of_ok h
  vcgen <;> grind

private theorem recovered {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} {r work} {s t : Token}
    (ok : recover l i route row s = .ok (some (r, work)) t) :
    row.assignment = 1 ∧ row.call = r.successor ∧ Recovered l i route r work s t := by
  apply Triple.of_OptionT_some ok
  unfold guard
  vcgen
  all_goals
    try
      exfalso
      first
      | exact optionT_fail_ne_some (by assumption)
      | exact optionT_lift_throw_ne_some (by assumption)
  · grind
  · grind
  · rename_i hpair _
    obtain ⟨hr, hw⟩ := Prod.mk.inj hpair
    subst hr hw
    subst_vars
    obtain ⟨hcand, hs1⟩ := ofExcept_opt_ok
      (by assumption :
        OptionT.run (IO.ofExcept (do let a ← candidate i receipt.original id; pure (some a))) _ =
          .ok (some (decoded, receipt.successor)) _)
    obtain ⟨hdec, hs2⟩ := ofExcept_opt_ok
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
    {route : Protected ε id} {row : Row l i route.claimant} {result} {s t : Token}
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
  apply Triple.of_ok ok
  unfold visit NamedEvaluationMaterialization.Successor.visitM
  vcgen
  all_goals try (exfalso; grind)
  all_goals simp only [Visit.matched.injEq] at *
  all_goals subst_vars
  · exact (recovered (by assumption)).1
  · exact (recovered (by assumption)).2.1
  · obtain ⟨_, _, checked⟩ := recovered (by assumption)
    exact ⟨_, _, _, _, _, checked, by assumption, by assumption, by assumption, by grind⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
