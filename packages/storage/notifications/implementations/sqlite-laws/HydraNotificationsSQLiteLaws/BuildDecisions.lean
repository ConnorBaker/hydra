module

public import HydraNotificationsSQLite.BuildDecisions
public import HydraNotificationsJson.BuildDecisions
public import HydraNotificationsSQLite.SQLite
public import HydraSqlApi.Batch
public import HydraSqlSQLite.Client
import all HydraNotificationsSQLite.BuildDecisions
import HydraFoundationProof.WP
public import HydraSqlSQLiteLaws.Client

namespace Hydra.Controller.Notifications.SQLite.BuildDecisions

open Lean Hydra.Controller.Notifications.BuildDecisions
open Hydra.WP Std.WP

export Hydra.Controller.Notifications.BuildDecisions.V1 (Pin inboxScope outboxScope)

namespace Pin

export Hydra.Controller.Notifications.BuildDecisions.V1.Pin (sqlite remote file identity)

end Pin

section
set_option experimental.vcgen true

/-- Opening the SQLite receiver first resumes the pinned inbox. The guard
uses this route's subscriber and the publisher supplied by the caller. -/
public theorem Route.opened {route : Route} {sqlite : System.FilePath} {history : String}
    {s t : ST.Internal.Void IO.RealWorld} {handler : Receiver (Event × Subscriber) Subscriber Payload Row} :
    route.receiver sqlite history s = .ok handler t ↔
      ∃ inbox, route.inbox.resume sqlite s = .ok inbox t ∧
        handler = Notifications.BuildDecisions.receiver history ⟨route.name, route.generation⟩
          (inbox.publisher "build-decisions-v1") := by
  unfold Route.receiver Route.subscriber
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    subst_vars
    exact ⟨_, ‹_›, rfl⟩
  · rintro ⟨inbox, hres, rfl⟩
    rw [EIO.bind_of_ok _ hres]
    apply Triple.ok_of; vcgen; rfl

end

end Hydra.Controller.Notifications.SQLite.BuildDecisions
