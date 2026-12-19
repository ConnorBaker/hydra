module

public import HydraWeb.Jobsets.Notifications
public import HydraWeb.Jobsets.NotificationBinding
public import HydraCompletionSQLite.Store
public import HydraNotificationsJson.BuildDecisions
public import HydraNotificationsSQLite.BuildDecisions
public import HydraSqlPostgres.Service
public import HydraNotificationsPostgres.Postgres
public import HydraAdmission.SweepWake
public import HydraRegistrySQLite.JobsetRunRegistry
public import HydraRegistrySQLite.RealizationRegistration
import all HydraWeb.Jobsets.Notifications
import HydraFoundationProof.WP
public import HydraAdmissionLaws.SweepWake
public import HydraCompletionSQLiteLaws.Store
public import HydraNotificationsSQLiteLaws.BuildDecisions

namespace Hydra.Web.Jobsets.BuildNotifications

open Lean Hydra.Controller Hydra.Controller.Notifications

open Hydra.Controller.Notifications.BuildDecisions

open Hydra.Controller.Notifications.BuildDecisions.V1 (Pin inboxScope outboxScope)

open Hydra.Controller.Notifications.SQLite.BuildDecisions (bindSource readSource)

public theorem Subscription.opened {route : Subscription} {history : String}
    {s t : ST.Internal.Void IO.RealWorld} {handler : Receiver (Event × Subscriber) Subscriber Payload Row} :
    route.receiver history s = .ok handler t ↔
      ∃ inbox, route.inbox.resume route.inbox.pin.identity s = .ok inbox t ∧
        handler = BuildDecisions.receiver history route.subscriber (inbox "build-decisions-v1") := by
  unfold Subscription.receiver JournalAccess.reopen
  dsimp only [inboxScope]
  constructor
  · intro h
    have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : ST.Internal.Void IO.RealWorld}
        (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
    obtain ⟨inbox, w, hres, done⟩ := step h
    have hok : BuildDecisions.receiver history route.subscriber (inbox "build-decisions-v1") = handler ∧ w = t := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok done; vcgen <;> simp_all
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨inbox, hres, rfl⟩
  · rintro ⟨inbox, hres, rfl⟩
    rw [Hydra.WP.EIO.bind_of_ok _ hres]
    open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)

end Hydra.Web.Jobsets.BuildNotifications
