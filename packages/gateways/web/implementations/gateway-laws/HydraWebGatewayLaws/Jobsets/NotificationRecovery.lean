module

public import HydraWebGatewayLaws.Jobsets.Notifications
public import HydraNotificationsLaws.Notifications.Subscribers
public import HydraNotificationsPostgresLaws.Refinement
public import HydraNotificationsSQLiteLaws.Recovery
public import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
import all HydraWebGatewayLaws.Jobsets.Notifications
import all HydraWeb.Jobsets.Notifications
import all HydraNotifications.Notifications.Runtime
import all HydraNotifications.Notifications
import all HydraNotifications.Notifications.Subscribers
import all HydraNotifications.Notifications.BuildDecisions
import all HydraNotifications.Notifications.Inbox
import all HydraNotificationsPostgres.Postgres
import all HydraNotificationsSQLite.SQLite
import all HydraCompletionLaws.Execution.BackendSubstitution.Refinement
public import HydraWebGatewayLaws.Jobsets.NotificationRecovery.Core
import all HydraWebGatewayLaws.Jobsets.NotificationRecovery.Core

namespace Hydra.Web.Jobsets.BuildNotifications.Subscription

/-! Finite concurrent histories of returned writes at a fixed pair of
notification journals. A caller observes its own ordered replies. -/

namespace Interleaving

open Hydra.Controller.Notifications BuildDecisions JournalJson Hydra.Semantics
open BuildDecisions.V1 (outboxScope inboxScope)
open scoped Hydra.Controller.Notifications.OccurrenceJson
open Backend _root_.Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery Hydra.BackendSubstitution.Refinement
open Hydra.WP

local notation "History" => State (Event × Subscriber) Subscriber Payload Row

/-- The two writes made during delivery. Each targets a different journal. -/
public inductive Operation where
  /-- Submit the occurrence to the inbox. -/
  | deposit
  /-- Acknowledge the occurrence with its own verified receipt. -/
  | submit

/-- One caller can make several attempts against the same slot. -/
public structure Call where
  /-- Worker identity within this interval. -/
  caller : Nat
  /-- Which journal is being written. -/
  operation : Operation
  /-- Exact occurrence, including its binding. -/
  row : Row

/-- Keep the entire call with its answer, including the proposed binding. -/
public abbrev Answer := Call × WriteResult

/-- Scope and client selection stay fixed for this comparison. Each
caller uses its own pair of reopened handles at the same two histories. -/
public structure Route where
  /-- Publisher history used in the outbox scope. -/
  history : String
  /-- Subscriber name and generation. -/
  subscriber : Subscriber
  /-- Handles for the continuing outbox. -/
  publisher : Nat → Client
  /-- Handles for the continuing inbox. -/
  recipient : Nat → Client

/-- Evidence for one answered SQL write. At a submission the receipt
must have been verified against the continuing inbox. The environment
supplies the order, the protected histories and the untouched frame. -/
public inductive Returned (route : Route) (a b : Snapshot) (call : Call) (reply : WriteResult) : Prop where
  /-- The inbox answered and the outbox did not change. -/
  | deposit {s t : World} (op : call.operation = .deposit)
      (sql : Record (route.recipient call.caller) inboxScope a.tables.inbox b.tables.inbox a.cut.inbox call.row s t)
      (answer : ((route.recipient call.caller).store inboxScope).record call.row s = .ok reply t)
      (frame : b.tables.outbox = a.tables.outbox)
  /-- The outbox answered a verified submission and the inbox stayed fixed during the write. -/
  | submit {s t u : World} {prior : Raw} {view : History} (op : call.operation = .submit) (rep : Represents prior view)
      (read : Lookup (route.recipient call.caller) inboxScope prior view call.row.id s t)
      (verified : (BuildDecisions.receiver route.history route.subscriber
        ((route.recipient call.caller).store inboxScope)).verify call.row call.row s = .ok true t)
      (since : Relation.ReflTransGen Incoming prior a.tables.inbox)
      (sql : Acknowledge (route.publisher call.caller) (outboxScope route.history route.subscriber)
        a.tables.outbox b.tables.outbox a.cut.sender call.row t u)
      (answer : ((route.publisher call.caller).store (outboxScope route.history route.subscriber)).acknowledge
        call.row call.row t = .ok reply u) (frame : b.tables.inbox = a.tables.inbox)

variable {route : Route} {a b : Snapshot} {call : Call} {reply : WriteResult}

/-- One supplied order of returned writes. The same snapshots explain
every caller. The deployment must exclude hidden or other intervening writes. -/
public inductive Trace (route : Route) : Snapshot → List Answer → Snapshot → Prop where
  /-- No returned writes and no change. -/
  | nil (a : Snapshot) : Trace route a [] a
  /-- Prepend one scoped callback at the first cut of the remaining history. -/
  | cons {a b c : Snapshot} {call : Call} {reply : WriteResult} {rest : List Answer}
      (history : call.row.id.1.history = route.history) (sub : call.row.id.2 = route.subscriber)
      (one : Returned route a b call reply) (more : Trace route b rest c) : Trace route a ((call, reply) :: rest) c

/-- Adjacent writes by different callers to different journal slots.
This relation compares model executions. It does not grant authorization. -/
public inductive Swap : List Call → List Call → Prop where
  /-- Exchange two independent writes at the front. -/
  | pair (x y : Call) (tail : List Call) (workers : x.caller ≠ y.caller)
      (slots : x.operation ≠ y.operation ∨ x.row.id ≠ y.row.id) : Swap (x :: y :: tail) (y :: x :: tail)
  /-- Preserve a common earlier write. -/
  | under (x : Call) {left right : List Call} (rest : Swap left right) : Swap (x :: left) (x :: right)

end Interleaving

/-! How much a cold notification retry can establish about a failed deposit. -/

namespace Retry

open Hydra.Controller.Notifications BuildDecisions JournalJson
open BuildDecisions.V1 (outboxScope inboxScope)
open scoped Hydra.Controller.Notifications.OccurrenceJson
open Backend _root_.Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery Interleaving Hydra.Semantics
open Hydra.WP

local notation "Between" => Relation.ReflTransGen Commit

/-- A failed inbox call with an independently established SQL commit. -/
public def Hidden (client : Client) (before : Snapshot) (after : Raw)
    (row : Row) (cause : IO.Error) (s t : World) : Prop :=
  match client with
  | .sqlite h => SQLite.LostRecord h inboxScope before.tables.inbox after before.cut.inbox row cause s t
  | .postgres h => Postgres.LostRecord h inboxScope before.tables.inbox after before.cut.inbox row cause s t

/-- Three candidate explanations for a row error. The Boolean describes the
proposed effect on an empty slot. The actual protected cut is separate. -/
public inductive Stop (client : Client) (before : Snapshot) (row : Row) (cause : IO.Error) (s : World) : Bool → Raw → Prop where
  /-- The deposit failed and the protected table did not change. -/
  | absent {t : World} (failed : (client.store inboxScope).record row s = .error cause t) :
      Stop client before row cause s false before.tables.inbox
  /-- The deposit committed but its reply was lost. -/
  | hidden {after : Raw} {t : World} (sql : Hidden client before after row cause s t) : Stop client before row cause s true after
  /-- The deposit returned and the confirming lookup failed. -/
  | returned {after : Raw} {u t : World} (sql : Record client inboxScope before.tables.inbox after before.cut.inbox row s u)
      (failed : (client.store inboxScope).lookup row.id u = .error cause t) : Stop client before row cause s true after

variable {row : Row} {initial before restart current : Snapshot} {cause : IO.Error}
  {s a : World} {committed : Bool} {after : Raw}

variable {last : Snapshot}

variable {observed : Snapshot} {u v : World}

end Retry

end Hydra.Web.Jobsets.BuildNotifications.Subscription
