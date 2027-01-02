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

/-- Every checked configuration separates scheduled, split and direct work.
The registry and worker may still fail their runtime checks. -/
public theorem RemoteConfig.mode_constraints (c : RemoteConfig) :
    (c.shards.isEmpty → c.shardReplayReports.isNone) ∧
    (c.plannedRealization → c.headlessReconciliation) ∧
    (c.notifications.isSome → c.headlessReconciliation = false ∧ c.namedQueue.isNone ∧
      c.reservations.isNone ∧ c.publication.isNone ∧ c.realizationWorker.isNone ∧
      c.shards.isEmpty ∧ c.independentRegistry.isNone) ∧
    (c.headlessReconciliation → c.evaluator.isSome ∧ c.realizationWorker.isSome ∧
      c.evaluationAdmission.isSome ∧ c.reservations.isSome ∧ c.triggerRegistry.isNone ∧
      c.independentRegistry.isNone ∧ c.namedQueue.isNone ∧ c.publication.isNone ∧
      c.shards.isEmpty ∧ c.shardReplayReports.isNone) ∧
    (c.namedQueue.isSome → c.independentRegistry.isNone ∧ c.reservations.isNone ∧
      c.publication.isNone ∧ c.evaluationAdmission.isNone ∧ c.realizationWorker.isNone ∧
      c.shards.isEmpty ∧ c.shardReplayReports.isNone) ∧
    (c.realizationWorker.isSome → c.reservations.isSome ∧ c.publication.isNone ∧ c.shards.isEmpty) ∧
    (c.independentRegistry.isSome → c.triggerRegistry.isNone ∧ c.notifications.isNone ∧
      c.realizationWorker.isNone ∧ c.evaluationAdmission.isSome ∧ c.shards.isEmpty ∧
      c.shardReplayReports.isNone) := by
  obtain ⟨limit, mode⟩ := c.checked
  simp only [RemoteOptions.checkMode, RemoteOptions.ordinaryCompletion, Bool.and_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_imp, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none,
    Option.isNone_eq_false_iff] at mode ⊢
  repeat' (split at mode <;> try contradiction)
  all_goals grind only

/-- In the separated role neither a trigger nor startup uses the supplied
reconciliation callback. Registration and both observations are unchanged. -/
public theorem RemoteConfig.headless_gateway {remote : RemoteConfig}
    (separate : remote.headlessReconciliation = true) (durable : DurableService)
    (list : IO (Array Summary)) (read : String → String → IO (Option Detail))
    (wake : DurableReceipt → BaseIO Bool) (poll : IO α → IO α)
    (use : Hydra.Jobset.Service → IO α) :
    remote.withGateway durable list read wake poll use =
      use (durable.gateway list read (fun _ => pure false)) := by
  rw [withGateway, ite_eq_left separate]

/-- Direct reads return the builds for this attempt, in inventory order,
with the original clock observations on either side of the work. -/
public theorem RemoteService.readRun_unscheduled_builds
    {service : RemoteService} {receipt : DurableReceipt} {shown : DurableService.Displayed receipt}
    {s t : Hydra.WP.World} {backend runtime historical}
    (direct : service.reader = .direct backend runtime)
    (read : service.readRun historical receipt s = .ok shown t) :
    ∃ observed : Option RunObservation, ∃ all : Array (SelectedIntent × Key), ∃ u v started a b c finished,
      (Stores.intents service.stores).observe u = .ok all v ∧
      (liftM IO.monoMsNow : IO Nat) v = .ok started a ∧
      readDirect backend service.stores.completion service.dispatcher observed receipt
        (all.filter (·.1.origin.attempt == receipt.attempt)) a = .ok shown.val.builds b ∧
      (liftM IO.monoMsNow : IO Nat) c = .ok finished t := by
  open Hydra.WP in
  unfold readRun finishRun at read
  rw [direct] at read
  peel_eio at read
  obtain ⟨observed, _, _, _, u, _, all, v, obs, started, a, hclock, builds, b, branch,
    _, c, _, finished, hdone, rfl⟩ := read
  exact ⟨observed, all, u, v, started, a, b, c, finished, obs, hclock, branch, hdone⟩

end Hydra.Web.Jobsets
