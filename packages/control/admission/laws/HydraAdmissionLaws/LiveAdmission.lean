module

public import HydraAdmission.LiveAdmission
public import HydraAdmission.AdmissionLoop
public import HydraAdmission.LiveAdmission.Placement
public import HydraRegistryApi.JobsetRunRegistry
public import HydraPlanning.Planning
public import HydraRegistryRealizationApi.RealizationRegistration
public import Std.Data.HashSet.Basic
import HydraFoundationProof.WP
import all HydraAdmission.LiveAdmission
public import HydraAdmissionLaws.AdmissionLoop

namespace Hydra.Controller.LiveAdmission

open Hydra.Completion (Key ReservedStore)

open Hydra.Controller.GrantProposalJournal (Journal)

open Hydra.GrantProposal (Call)

open Hydra.Scheduler (Snapshot)

open Hydra.WP Std.WP

variable {OperationId Claimant Descriptor Decision Read : Type}

section
set_option experimental.vcgen true

/-- The recheck uses only this observation. Failure or absence returns
a deferral in the state left by the reader. -/
public theorem Routes.guard_run (routes : IO (Routes OperationId Claimant Descriptor))
    (authorize : AdmissionLoop.Authorize OperationId Claimant Descriptor)
    (call : Call OperationId Claimant Descriptor)
    (submit : BaseIO (PreparedGrant.Result call)) (s : ST.Internal.Void IO.RealWorld) :
    Routes.guard routes authorize call submit s =
      match routes s with
      | .error _ u => .ok none u
      | .ok ready u => if ready call then authorize call submit u else .ok none u := by
  cases hr : routes s with
  | error e u =>
    suffices Routes.guard routes authorize call submit s = .ok none u by simpa [hr] using this
    apply Triple.ok_of
    unfold Routes.guard Routes.observe
    vcgen <;> simp_all [Except.toOption, Option.getD]
  | ok ready u =>
    cases yes : ready call
    · suffices Routes.guard routes authorize call submit s = .ok none u by simpa [hr, yes] using this
      apply Triple.ok_of
      unfold Routes.guard Routes.observe
      vcgen <;> simp_all [Except.toOption, Option.getD]
    · suffices Routes.guard routes authorize call submit s = authorize call submit u by
        simpa [hr, yes] using this
      cases ha : authorize call submit u with
      | ok res t =>
        apply Triple.ok_of
        unfold Routes.guard Routes.observe
        vcgen <;> simp_all [Except.toOption, Option.getD]
      | error e t =>
        apply Triple.error_of
        unfold Routes.guard Routes.observe
        vcgen <;> simp_all [Except.toOption, Option.getD]

end

/-- A reported submission requires an affirmative observation for the
exact call and the original authorization on the same action. -/
public theorem Routes.guard_some_iff (routes : IO (Routes OperationId Claimant Descriptor))
    (authorize : AdmissionLoop.Authorize OperationId Claimant Descriptor)
    (call : Call OperationId Claimant Descriptor)
    (submit : BaseIO (PreparedGrant.Result call)) (result : PreparedGrant.Result call)
    (s t : ST.Internal.Void IO.RealWorld) :
    Routes.guard routes authorize call submit s = .ok (some result) t ↔
      ∃ ready u, routes s = .ok ready u ∧ ready call = true ∧
        authorize call submit u = .ok (some result) t := by
  rw [guard_run]
  cases routes s with
  | error => simp
  | ok ready u => cases yes : ready call <;> simp [yes]

/-- The routing filter neither adds placements nor changes grant data. -/
public theorem Work.mem_routed_iff (work : Work OperationId Claimant Descriptor)
    (available ready : Call OperationId Claimant Descriptor → Bool)
    (offer : Placement OperationId Claimant Descriptor) :
    offer ∈ work.routed available ready ↔
      offer ∈ work.placements ∧ available (offer.firstCall work.key) = true ∧
        ready (offer.firstCall work.key) = true := by
  simp [routed]

end Hydra.Controller.LiveAdmission
