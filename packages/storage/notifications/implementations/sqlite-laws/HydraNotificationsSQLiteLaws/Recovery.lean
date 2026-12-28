module

public import HydraNotificationsSQLite.SQLite
public import HydraNotificationsSQLite.BuildDecisions
public import HydraNotificationsJson.BuildDecisions
public import HydraNotificationsJson.Recovery
public import HydraFoundationProof.WP
public import HydraNotificationsJsonLaws.Recovery
import all HydraNotificationsJsonLaws.Recovery
import all HydraNotificationsSQLite.SQLite
import all HydraNotifications.Notifications
import all HydraNotificationsSQLite.BuildDecisions

namespace Hydra.Controller.Notifications.SQLite

open Lean (ToJson FromJson)
open JournalJson Hydra.WP Std.WP Hydra.Semantics

section
variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]

/-- Raw SQL operations backing a SQLite notification store. -/
public def ops (history : History) (scope : String) : RawSql.Ops I D P R :=
  -- Specify the individual calls independently of the adapter wiring. The
  -- generic refinement below must reduce to these exact SQL commands.
  { (backend history scope).ops with
    separator := "|"
    recordOp row := history.run (mutation false (blob (encodeScope scope)) (encodeRow row) none)
    acknowledgeOp row receipt := history.run (mutation false (blob (encodeScope scope)) (encodeRow row) (some (encode receipt)))
    lookupOp id := history.run (selectEntry (encodeScope scope) (encode id))
    pendingOp := history.run (selectPending (encodeScope scope)) }

variable [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R]

/-- Under canonical codecs, `History.store` refines its raw SQL operations. -/
public theorem refines (history : History) (scope : String) :
    RawSql.Refines (history.store scope : Store I D P R) (ops history scope) :=
  RawSql.storeOf_refines (backend history scope)

end

namespace BuildDecisions
open Lean Hydra.Controller.Notifications.BuildDecisions
export Hydra.Controller.Notifications.BuildDecisions.V1 (inboxScope outboxScope)
namespace Pin
export Hydra.Controller.Notifications.BuildDecisions.V1.Pin (sqlite remote file identity)
end Pin

set_option experimental.vcgen true in
/-- Opening the SQLite receiver first resumes the pinned inbox. -/
public theorem Route.opened {route : Route} {sqlite : System.FilePath} {history : String}
    {s t : World} {handler : Receiver (Event × Subscriber) Subscriber Payload Row} :
    route.receiver sqlite history s = .ok handler t ↔
      ∃ inbox, route.inbox.resume sqlite s = .ok inbox t ∧
        handler = Notifications.BuildDecisions.receiver history ⟨route.name, route.generation⟩
          (inbox.publisher "build-decisions-v1") := by
  unfold Route.receiver Route.subscriber
  exact ⟨fun h => by apply Triple.of_ok h; vcgen; subst_vars; exact ⟨_, ‹_›, rfl⟩,
    fun ⟨_, hres, heq⟩ => by subst heq; rw [EIO.bind_of_ok _ hres]; apply Triple.ok_of; vcgen; rfl⟩

end BuildDecisions

end Hydra.Controller.Notifications.SQLite
