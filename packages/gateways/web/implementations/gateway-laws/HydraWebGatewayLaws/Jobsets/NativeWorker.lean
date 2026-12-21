module

public import HydraWeb.Jobsets.NativeWorker
public import HydraAuthorityLaws.Execution.AuthorizedCompletion
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc
public import HydraWorkerLaws.WorkerDispatch.Grant
public import HydraAdmissionLaws.LiveAdmission
public import HydraWebLocalLaws.Jobsets
import all HydraWeb.Jobsets.NativeWorker
import all HydraWeb.Jobsets.EvaluationAdmission
import all HydraAdmission.LiveAdmission
import all HydraWorker.WorkerDispatch.Grant


namespace Hydra.Web.Jobsets.NativeWorker

open Lean Hydra.Completion Hydra.Controller.WorkerDispatch

open Hydra.Evaluator

open Hydra.Agent

open Hydra.Controller

/-- Retirement eligibility survives logical reconciliation in the sense
that the same grant cannot commit its first decision in any later state of
the same authority. Physical quiescence still needs worker evidence. -/
public theorem retirement_has_no_later_first_commit {before after : Authorized.State}
    (steps : Relation.ReflTransGen Authorized.State.Step before after) (key : Key)
    (assignment : Authorized.Assignment) (outcome : Outcome)
    (eligible : permitsRetirement assignment (before key) = true) :
    (after.resolve key assignment outcome).1 ≠ .committed := by
  cases snapshot : before key with
  | unknown => simp [snapshot, permitsRetirement] at eligible
  | pending current =>
    cases current with
    | none => simp [snapshot, permitsRetirement] at eligible
    | some successor =>
      have bound : assignment < successor := by simpa [snapshot, permitsRetirement] using eligible
      have observed : (before key).assignment = some successor := by
        simp [snapshot, Authorized.Entry.assignment]
      simp [Authorized.State.stale_through_steps steps key observed bound outcome]
  | terminal _ recorded =>
    intro committed
    have pending := (Authorized.State.resolve_commits_iff after key assignment outcome).mp committed
    have retained : (key, recorded) ∈ before.history.decisions := by
      change before.history.read key = .terminal recorded
      simp [Authorized.State.history, History.read, snapshot, Authorized.Entry.observe]
    have observed := Authorized.State.decisions_subset_steps steps retained
    change after.history.read key = .terminal recorded at observed
    simp [Authorized.State.history, History.read, pending, Authorized.Entry.observe] at observed

end Hydra.Web.Jobsets.NativeWorker

namespace Hydra.Web.Jobsets.NativeAdmission

open Hydra.Controller

/-- The authorization callback returns a submission result exactly when
the captured work contains this first call and the action yields that
result. This includes the same final I/O state. -/
public theorem authorize_some_iff (work : Array (LiveAdmission.Work UInt64 UInt64 String))
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String)
    (submit : BaseIO (PreparedGrant.Result call)) (result : PreparedGrant.Result call)
    (s t : Hydra.WP.World) :
    authorize work call submit s = .ok (some result) t ↔
      (∃ row ∈ work, row.kind = .realization ∧
        ∃ offer ∈ row.placements, offer.firstCall row.key = call) ∧
      submit s = ⟨result, t⟩ := by
  open Hydra.WP Std.WP in
  unfold authorize
  simp [Array.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Array.mem_iff_getElem]
  constructor
  · intro ok
    apply Triple.of_ok ok
    set_option experimental.vcgen true in vcgen <;> simp_all
  · rintro ⟨h, hsub⟩
    rw [ite_eq_left h, map_eq_pure_bind]
    exact Hydra.WP.EIO.bind_of_ok _ (Hydra.WP.EIO.lift_BaseIO_eq _ s |>.trans (by rw [hsub])) |>.trans
      (Hydra.WP.EIO.pure_eq _ _)

end Hydra.Web.Jobsets.NativeAdmission

namespace Hydra.Web.Jobsets.NativeWorker

open Hydra.Controller Hydra.Completion Hydra.Evaluator Hydra.Controller.WorkerDispatch

/-- A positive return requires a successful receipt for the exact offer's
first call, from the pool that supplies the placement. This does not assert
that this grant won the subsequent terminal decision. -/
public theorem Pool.advanceGranted_receipt (pool : Pool) (key : Key) (job : Iets.Job) (output : String)
    {s t : Hydra.WP.World}
    (advanced : pool.advanceGranted key job output s = .ok true t) :
    ∃ offer assignment u, pool.offer job output = .ok offer ∧
      pool.lookupGrantReceipt (offer.firstCall key) s = .ok (some (.recorded (.granted assignment))) u := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok advanced
  unfold advanceGranted
  set_option experimental.vcgen true in vcgen <;> subst_vars <;> simp_all
  all_goals
    have receipt := ‹pool.recovered _ s = .ok (.granted _) _›
    unfold recovered at receipt
    unfold lookupGrantReceipt
    cases h : Hydra.Web.Jobsets.NativeWorker.Pool.store pool <;> rw [h] at receipt <;>
      obtain ⟨assignment, lookup, _⟩ := (recover_iff _ _ _).mp receipt <;>
      exact ⟨offer, by unfold Pool.offer; rw [‹pool.launchOffer job output = _›]; rfl, assignment, _, lookup⟩

/-- A missing receipt causes no worker command, publication or reservation.
Another controller may still commit the grant later. -/
public theorem Pool.advanceGranted_missing (pool : Pool) (key : Key) (job : Iets.Job) (output : String)
    {s t : Hydra.WP.World} {offer}
    (offered : pool.offer job output = .ok offer)
    (missing : pool.lookupGrantReceipt (offer.firstCall key) s = .ok none t) :
    pool.advanceGranted key job output s = .ok false t := by
  unfold Pool.offer at offered
  cases fixed : pool.launchOffer job output with
  | error => simp [fixed] at offered
  | ok pair =>
    rw [fixed] at offered; obtain rfl := Except.ok.inj offered
    unfold advanceGranted; rw [fixed, Hydra.WP.EIO.bind_of_ok _ (Hydra.WP.IO.ofExcept_ok_iff.mpr ⟨rfl, rfl⟩)]
    dsimp only; unfold recovered; unfold lookupGrantReceipt at missing
    cases h : Hydra.Web.Jobsets.NativeWorker.Pool.store pool <;> rw [h] at missing <;>
      simp [recover, Hydra.WP.EIO.bind_of_ok _ missing, Hydra.WP.EIO.pure_eq]

end Hydra.Web.Jobsets.NativeWorker
