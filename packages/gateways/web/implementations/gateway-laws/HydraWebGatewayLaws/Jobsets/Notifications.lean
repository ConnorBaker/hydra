module

public import HydraWeb.Jobsets.Notifications
import all HydraWeb.Jobsets.Notifications
public import HydraAdmissionLaws.SweepWake
public import HydraCompletionSQLiteLaws.Store
public import HydraNotificationsSQLiteLaws.BuildDecisions

namespace Hydra.Web.Jobsets.BuildNotifications

open Lean Hydra.Controller Hydra.Controller.Notifications

open Hydra.Controller.Notifications.BuildDecisions

open Hydra.Controller.Notifications.BuildDecisions.V1 (Pin inboxScope outboxScope)

open Hydra.Controller.Notifications.SQLite.BuildDecisions (bindSource readSource)

public theorem Subscription.opened {route : Subscription} {history : String}
    {s t : Hydra.WP.World} {handler : Receiver (Event × Subscriber) Subscriber Payload Row} :
    route.receiver history s = .ok handler t ↔
      ∃ inbox, route.inbox.resume route.inbox.pin.identity s = .ok inbox t ∧
        handler = BuildDecisions.receiver history route.subscriber (inbox "build-decisions-v1") := by
  unfold Subscription.receiver JournalAccess.reopen
  dsimp only [inboxScope]
  constructor
  · intro h
    obtain ⟨inbox, w, hres, done⟩ := Hydra.WP.EIO.bind_ok h
    obtain ⟨rfl, rfl⟩ := Hydra.WP.EIO.pure_ok done
    exact ⟨inbox, hres, rfl⟩
  · rintro ⟨inbox, hres, rfl⟩
    rw [Hydra.WP.EIO.bind_of_ok _ hres]
    exact Hydra.WP.EIO.pure_eq _ _

end Hydra.Web.Jobsets.BuildNotifications
