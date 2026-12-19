module

public import HydraWeb.Jobsets.Remote
public import HydraWebGatewayLaws.Jobsets.Remote
import HydraFoundationProof.WP
import HydraWebLocalLaws.Jobsets.Inventory
import all HydraCompletionApi.AuthorizedCompletion
import all HydraJobsetApi.Service.Types
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.SelectedPublication
import all HydraWeb.Jobsets.Verdict
import all HydraWebGatewayLaws.Jobsets.Remote

/-! An authoritative cancellation is a distinct historical decision.
Dispatch interruption alone supplies no terminal observation. -/


namespace Hydra.Web.Jobsets.DecisionStatus

open Hydra.Completion Hydra.Jobset
open Hydra.Controller.RealizationHandoff (SelectedIntent)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Classify terminal observations without consulting a cache or inferring
a failure from absent work. -/
public theorem direct (history : Observation) (active : Bool) :
    (directStatus history active = .failed ↔ history = .terminal .failed) ∧
    (directStatus history active = .cancelled ↔ history = .terminal .cancelled) ∧
    (directStatus history active = .succeeded ↔ history = .terminal .succeeded) := by
  rcases history with _ | _ | (_ | _ | _) <;> cases active <;> simp [directStatus]

variable {service : RemoteService} {intent : SelectedIntent} {key : Key}
  {s u t : Token} {observed : Option RunObservation}

/-- An ordinary completion read supplies the status even when the process
still remembers a successful worker call for this key. -/
public theorem ordinary {evidence history build}
    (localOnly : (Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service)) = none)
    (unshared : (Hydra.Web.Jobsets.Stores.shared (RemoteService.stores service)) = none)
    (plain : (Hydra.Web.Jobsets.Stores.publication (RemoteService.stores service)) = none)
    (decoded : WorkEvidence.decode intent s = .ok evidence u)
    (read : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).read key u = .ok history t)
    (shown : RemoteService.readUnreserved service observed intent key s = .ok build t) :
    (build.status = .failed ↔ history = .terminal .failed) ∧
    (build.status = .cancelled ↔ history = .terminal .cancelled) ∧
    (history ≠ .terminal .succeeded → build.outputPath = none ∧ build.worker = none) := by
  rw [Hydra.Web.Jobsets.RemoteService.readUnreserved_ordinary localOnly unshared plain decoded read observed] at shown
  cases shown
  refine ⟨(direct _ _).1, (direct _ _).2.1, ?_⟩
  intro noSuccess
  have absent (active : Bool) : directStatus history active ≠ .succeeded :=
    mt (direct history active).2.2.mp noSuccess
  simp [directBuild, Realized.confirm, absent]

/-- For a failed or cancelled scheduled build there is no result probe
or publication read. The row keeps the exact selection and status. -/
public theorem scheduled {gateway started context winner outcome message evidence}
    (configured : RemoteService.scheduled service = some gateway)
    (progress : gateway.progress key s = .ok (.terminal winner outcome, message) u)
    (decoded : WorkEvidence.decode intent u = .ok evidence t)
    (negative : outcome ≠ .succeeded) :
    Hydra.Web.Jobsets.RemoteService.readBuild service observed started intent key context s =
      .ok { finish := fun _ => pure {
        selection := ⟨intent.origin.name, intent.origin.selection⟩
        status := if outcome = .cancelled then .cancelled else .failed
        derivationPath := evidence.derivationPath } } t := by
  simp only [Hydra.Web.Jobsets.RemoteService.readBuild, configured, scheduledBuild]
  rw [Hydra.WP.EIO.bind_of_ok _ progress, Hydra.WP.EIO.bind_of_ok _ decoded]
  cases outcome
  · contradiction
  · dsimp only [directStatus, Build.scheduled]
    open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen; simp)
  · dsimp only [directStatus, Build.scheduled]
    open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)

/-- The same keyed authority read supplies the pending diagnostic. Neither
a missing entry nor an assignment probes a result or publication. -/
public theorem scheduledPending {gateway started context entry message evidence}
    (configured : RemoteService.scheduled service = some gateway)
    (progress : gateway.progress key s = .ok (entry, message) u)
    (decoded : WorkEvidence.decode intent u = .ok evidence t)
    (openDecision : entry.observe = .unknown ∨ entry.observe = .pending) :
    let diagnostic := match entry with
      | .unknown => "No scheduler entry was observed for this realization."
      | .pending none => "The scheduler reports a pending realization without an assignment."
      | .pending (some _) => "The scheduler reports an assignment. Execution is unconfirmed."
      | .terminal .. => ""
    Hydra.Web.Jobsets.RemoteService.readBuild service observed started intent key context s =
      .ok { finish := fun _ => pure (Build.scheduled ⟨intent.origin.name, intent.origin.selection⟩
        .pending evidence.derivationPath evidence.outputs (some (message.getD diagnostic))) } t := by
  simp only [Hydra.Web.Jobsets.RemoteService.readBuild, configured, scheduledBuild]
  rw [Hydra.WP.EIO.bind_of_ok _ progress, Hydra.WP.EIO.bind_of_ok _ decoded]
  rcases entry with _ | (_ | _) | _
  · simp only [Authorized.Entry.assignment]; open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen; simp_all)
  · simp only [Authorized.Entry.assignment]; open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen; simp_all)
  · simp only [Authorized.Entry.assignment]; open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen; simp_all)
  · simp [Authorized.Entry.observe] at openDecision

/-- Only a complete accounted inventory with a successful evaluation
can report an aggregate cancellation. The other rows must all have a
successful or cancelled decision. -/
public theorem cancelled_iff (selections : Array Selection) (evaluation : EvaluationStatus)
    (builds : Array Build) (accounting : DurableEvaluator.Accounting) :
    (verdict selections evaluation builds accounting).1 = .cancelled ↔
      accounting = .accounted ∧ evaluation.status = .succeeded ∧
      (builds.toList.map Build.selection).Perm selections.toList ∧
      (∃ b ∈ builds, b.status = .cancelled) ∧
      ∀ b ∈ builds, b.status = .succeeded ∨ b.status = .cancelled := by
  have hasCancelled : builds.any (·.status == .cancelled) = true ↔ ∃ b ∈ builds, b.status = .cancelled := by
    rw [Array.any_eq_true]
    constructor
    · rintro ⟨i, h, found⟩
      exact ⟨_, Array.getElem_mem h, eq_of_beq found⟩
    · rintro ⟨b, mem, found⟩
      obtain ⟨i, h, eq⟩ := Array.mem_iff_getElem.mp mem
      exact ⟨i, h, by simp [eq, found]⟩
  cases accounting with
  | pending => simp [verdict]
  | rejected => simp [verdict]; split <;> simp
  | accounted =>
    simp only [verdict, true_and]
    split
    · rename_i success
      simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, beq_iff_eq] at success
      have only := success.1.2
      refine iff_of_false (by simp) ?_
      rintro ⟨_, _, ⟨b, mem, h⟩, _⟩
      rw [only b mem] at h
      contradiction
    · split
      · rename_i cancelled
        simp only [Bool.and_eq_true, hasCancelled, Array.all_eq_true_iff_forall_mem,
          beq_iff_eq, exactSelections_iff, Bool.or_eq_true] at cancelled
        exact iff_of_true rfl ⟨cancelled.1.1.1, cancelled.2, cancelled.1.1.2, cancelled.1.2⟩
      · rename_i miss
        simp only [Bool.and_eq_true, hasCancelled, Array.all_eq_true_iff_forall_mem,
          beq_iff_eq, exactSelections_iff, Bool.or_eq_true] at miss
        refine iff_of_false ?_ (fun ⟨ok, perm, any, all⟩ => miss ⟨⟨⟨ok, any⟩, all⟩, perm⟩)
        split_ifs <;> simp

end Hydra.Web.Jobsets.DecisionStatus
