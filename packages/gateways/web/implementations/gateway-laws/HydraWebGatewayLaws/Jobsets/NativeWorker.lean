module

public import HydraWeb.Jobsets.NativeWorker
public import HydraAdmission.LiveAdmission
public import HydraCompletionApi.AuthorizedCompletion
public import HydraAuthorityLaws.Execution.AuthorizedCompletion
import HydraFoundation.Hex
public import HydraWebLocal.Jobsets.OutputPath
public import HydraWorkerRecoverySQLite.Recovery
public import HydraWorkerRecoveryPostgres.Service
public import HydraWorkerRecoveryPostgres.Evidence
public import HydraNixExecution.LaunchScope
public import HydraCompletionSQLite.Reserved
public import HydraDeliverySQLite.NativePublication
public import HydraDeliveryPostgres.NativePublication
public import HydraWorkerRpc.WorkerDispatch.Grpc
public import HydraTransport.Grpc
public import HydraWebLocal.Jobsets
public import HydraWeb.Jobsets.EvaluationAdmission
public import HydraWeb.Jobsets.PostgresMode
public import HydraWeb.Jobsets.SQLiteMode
public import HydraFoundationProof.WP
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc
public import HydraWorkerLaws.WorkerDispatch.Grant
public import HydraAdmissionLaws.LiveAdmission
public import HydraWebLocalLaws.Jobsets
import HydraAuthorityLaws.Execution.AuthorizedCompletion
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
  unfold authorize
  simp only [Array.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Array.mem_iff_getElem]
  simp
  split <;> rename_i h
  · simp only [h, true_and]
    cases hsub : submit s with
    | mk res u =>
      have hlift : (liftM submit : IO _) s = .ok res u := by
        open Hydra.WP Std.WP in set_option experimental.vcgen true in
        exact Triple.ok_of (by vcgen <;> simp_all)
      change (liftM submit >>= fun r => pure (some r) : IO _) s = .ok (some result) t ↔ _
      rw [Hydra.WP.EIO.bind_of_ok _ hlift]
      constructor
      · intro hok
        have heq : some res = some result ∧ u = t := by
          open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hok; vcgen <;> simp_all
        obtain ⟨hres, rfl⟩ := heq
        cases hres
        rfl
      · rintro ⟨rfl, rfl⟩
        open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)
  · simp only [h, false_and, iff_false]
    intro bad
    exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok bad; vcgen; simp_all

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
  unfold advanceGranted at advanced
  cases fixed : pool.launchOffer job output with
  | error e =>
    rw [fixed] at advanced
    exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok advanced; vcgen <;> simp_all
  | ok pair =>
    obtain ⟨expected, offer⟩ := pair
    rw [fixed] at advanced
    have hof : (IO.ofExcept (Except.ok (expected, offer) : Except String _) : IO _) s = .ok (expected, offer) s := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen <;> simp_all)
    rw [Hydra.WP.EIO.bind_of_ok _ hof] at advanced
    dsimp only at advanced
    cases receipt : pool.recovered (offer.firstCall key) s with
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ receipt] at advanced
      cases advanced
    | ok seen u =>
      rw [Hydra.WP.EIO.bind_of_ok _ receipt] at advanced
      cases seen with
      | unobserved | refused _ =>
        exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok advanced; vcgen
      | granted grant =>
        refine ⟨offer, grant.handle.dispatch.assignment, u, by unfold Pool.offer; rw [fixed]; rfl, ?_⟩
        unfold recovered at receipt
        unfold lookupGrantReceipt
        cases h : Hydra.Web.Jobsets.NativeWorker.Pool.store pool <;> rw [h] at receipt <;>
          obtain ⟨assignment, lookup, handle⟩ := (recover_iff _ _ _).mp receipt <;>
          rw [handle] <;> exact lookup

/-- A missing receipt causes no worker command, publication or reservation.
Another controller may still commit the grant later. -/
public theorem Pool.advanceGranted_missing (pool : Pool) (key : Key) (job : Iets.Job) (output : String)
    {s t : Hydra.WP.World} {offer}
    (offered : pool.offer job output = .ok offer)
    (missing : pool.lookupGrantReceipt (offer.firstCall key) s = .ok none t) :
    pool.advanceGranted key job output s = .ok false t := by
  unfold Pool.offer at offered
  cases fixed : pool.launchOffer job output with
  | error e =>
    rw [fixed] at offered
    change Except.error e = Except.ok offer at offered
    contradiction
  | ok pair =>
    obtain ⟨expected, placement⟩ := pair
    rw [fixed] at offered
    change Except.ok placement = Except.ok offer at offered
    cases offered
    unfold advanceGranted
    rw [fixed]
    have hof : (IO.ofExcept (Except.ok (expected, offer) : Except String _) : IO _) s = .ok (expected, offer) s := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen <;> simp_all)
    rw [Hydra.WP.EIO.bind_of_ok _ hof]
    dsimp only
    have absent : pool.recovered (offer.firstCall key) s = .ok .unobserved t := by
      have noGrant {D R : Type} (store : ReservedStore UInt64 UInt64 String D R) (call : FirstCall)
          (noneSeen : store.lookupGrantReceipt call.key call.operation call.request s = .ok none t) :
          recover store call s = .ok .unobserved t := by
        unfold recover
        rw [Hydra.WP.EIO.bind_of_ok _ noneSeen]
        open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)
      unfold recovered
      unfold lookupGrantReceipt at missing
      cases h : Hydra.Web.Jobsets.NativeWorker.Pool.store pool <;> rw [h] at missing <;> exact noGrant _ _ missing
    rw [Hydra.WP.EIO.bind_of_ok _ absent]
    open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)

end Hydra.Web.Jobsets.NativeWorker
