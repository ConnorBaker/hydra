module

public import HydraWeb.Jobsets.Remote
public import HydraWebGatewayLaws.Jobsets.ShardReattachment
public import HydraWebGatewayLaws.Jobsets.NamedQueue
public import HydraWebGatewayLaws.Jobsets.Notifications
public import HydraCompletionPostgresLaws.Store
import all HydraWeb.Jobsets.Remote.Config
import all HydraWeb.Jobsets.Remote.Destination
import all HydraWeb.Jobsets.Remote.Journal
import all HydraWeb.Jobsets.Remote.Scheduled
import all HydraWeb.Jobsets.Publication
import all HydraWeb.Jobsets.NamedQueue.Core
import all HydraWeb.Jobsets.DurableEvaluator


namespace Hydra.Web.Jobsets

open Lean Hydra.Controller Hydra.Evaluator Hydra.Jobset

open Hydra.Evaluator.Journal (Attempt Terminal)

open Hydra.Completion (GuardedStore Key)

open Hydra.Controller.RealizationHandoff (SelectedIntent)

open DurableEvaluator (Accounting reportConflictMessage)

/-- In the separated role neither a trigger nor startup uses the supplied
reconciliation callback. Registration and both observations are unchanged. -/
public theorem RemoteConfig.headless_gateway {remote : RemoteConfig}
    (separate : remote.headlessReconciliation = true) (durable : DurableService)
    (list : IO (Array Summary)) (read : String → String → IO (Option Detail))
    (wake : DurableReceipt → BaseIO Bool) (poll : IO α → IO α)
    (use : Hydra.Jobset.Service → IO α) :
    remote.withGateway durable list read wake poll use =
      use (durable.gateway list read (fun _ => pure false)) := by
  cases h : remote.mode <;> simp_all [withGateway, headlessReconciliation]

/-- Without an external result source the completion read contributes
only status. The local observation is selected by the same work key. -/
private theorem RemoteService.readUnreserved_ordinary
    {service : RemoteService} {intent : SelectedIntent} {key : Key}
    {s u t : Hydra.WP.World} {evidence history}
    (direct : Hydra.Web.Jobsets.Stores.worker service.stores = none) (ordinary : Hydra.Web.Jobsets.Stores.shared service.stores = none)
    (noPublication : Hydra.Web.Jobsets.Stores.publication service.stores = none)
    (decoded : WorkEvidence.decode intent s = .ok evidence u)
    (read : (Hydra.Web.Jobsets.Stores.completion service.stores).read key u = .ok history t)
    (observed : Option RunObservation) :
    let work := observed.bind (fun run => run.builds[buildKey key]?)
    service.readUnreserved observed intent key s =
      .ok (directBuild ⟨intent.origin.name, intent.origin.selection⟩
        ⟨evidence.derivationPath, evidence.outputs⟩ history (work.any Hydra.Web.Jobsets.BuildObservation.active)
        (work.bind Hydra.Web.Jobsets.BuildObservation.result) .ordinary) t := by
  dsimp only [readUnreserved]
  rw [Hydra.WP.EIO.bind_of_ok _ decoded]
  simp only [direct, ordinary, noPublication]
  rw [Hydra.WP.EIO.bind_of_ok _ read, pure_bind]
  exact Hydra.WP.EIO.pure_eq _ _

/-- Unscheduled `RemoteService.readRun` extracts the observed run, intent inventory,
branch-specific pending builds, and finished display builds. -/
public theorem RemoteService.readRun_unscheduled_builds
    {service : RemoteService} {receipt : DurableReceipt} {shown : DurableService.Displayed receipt}
    {s t : Hydra.WP.World}
    (direct : service.scheduled = none)
    (read : service.readRun receipt s = .ok shown t) :
    ∃ observed : Option RunObservation, ∃ all : Array (SelectedIntent × Key), ∃ u v started a,
      ∃ pending : Array NamedPublication.Pending, ∃ b deadline c,
      (Stores.intents service.stores).observe u = .ok all v ∧
      (liftM IO.monoMsNow : IO Nat) v = .ok started a ∧
      readUnscheduledPending service observed receipt (all.filter (·.1.origin.attempt == receipt.attempt))
        started none a = .ok pending b ∧
      pending.mapM (fun row => (liftM (row.finish deadline) : IO Build)) c = .ok shown.val.builds t := by
  open Hydra.WP in
  unfold readRun finishRun at read
  obtain ⟨observed, _, _, read⟩ := EIO.bind_ok read
  simp only [direct, Option.bind_none, pure_bind] at read
  obtain ⟨⟨evaluation, marker⟩, _, _, read⟩ := EIO.bind_ok read
  obtain ⟨all, v, obs, read⟩ := EIO.bind_ok read
  obtain ⟨started, a, hclock, read⟩ := EIO.bind_ok read
  obtain ⟨pending, b, hbranch, read⟩ := EIO.bind_ok read
  obtain ⟨_, _, _, read⟩ := EIO.bind_ok read
  obtain ⟨deadline, c, _, read⟩ := EIO.bind_ok read
  obtain ⟨builds, _, hfin, read⟩ := EIO.bind_ok read
  obtain ⟨hret, rfl⟩ := EIO.pure_ok read
  rw [← hret]
  exact ⟨observed, all, _, v, started, a, pending, b, deadline + 1000, c, obs, hclock, hbranch, hfin⟩

end Hydra.Web.Jobsets
