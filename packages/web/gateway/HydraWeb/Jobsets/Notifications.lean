module

public import HydraWeb.Jobsets.Durable
public import HydraCompletion.SQLite
public import HydraNotificationsSQLite.BuildDecisions
import HydraNotifications.Notifications.BuildDecisions
import HydraRegistrySql.SQLiteJobsetRunRegistry
import HydraRegistrySql.SQLiteRealizationRegistration

/-! Historical build decisions for ordinary SQLite jobsets. The terminal
completion, its selected intent and its original registration are retained
together. They suffice to reconstruct an outbox after any interruption.
Each subscriber covers all retained decisions in configured scopes. -/

namespace Hydra.Web.Jobsets.BuildNotifications

open Lean Hydra.Controller Hydra.Controller.Notifications

open Hydra.Controller.Notifications.BuildDecisions
open Hydra.Controller.Notifications.SQLite.BuildDecisions (outbox)

public abbrev Journal := Hydra.Controller.Notifications.SQLite.BuildDecisions.Journal
public abbrev Route := Hydra.Controller.Notifications.SQLite.BuildDecisions.Route
public abbrev Config := Hydra.Controller.Notifications.SQLite.BuildDecisions.Config

private def decode [FromJson α] (bytes : ByteArray) : IO α := do
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid retained jobset bytes")
  IO.ofExcept (Json.parse text >>= fromJson?)

private def project (sqlite database : System.FilePath) (scopes : Array Scope)
    (completion : Hydra.Completion.GuardedStore) (history : String)
    (intent : SQLiteRealizationRegistration.SelectedIntent) (key : Hydra.Completion.Key) :
    IO (Option (Event × Payload)) := do
  let .terminal outcome ← completion.read key | return none
  let attempt := intent.origin.attempt
  let some (bytes, run) ← SQLiteJobsetRunRegistry.byInvocation sqlite database attempt.invocation
    | throw (IO.userError "missing original jobset registration")
  let scope : Scope ← decode bytes
  unless scopes.contains scope do return none
  let launch : LaunchBinding ← decode run.binding
  let job := intent.origin.name
  let output := intent.origin.selection
  unless run.attempt == attempt && launch.selections.any (fun s => s.name == job && s.output == output) do
    throw (IO.userError "build decision does not match original jobset attempt and selection")
  let decision := match outcome with
    | .succeeded => "success"
    | .failed => "failure"
    | .cancelled => "cancelled"
  let event : Event := {
    history, project := scope.1, jobset := scope.2, invocation := attempt.invocation.toNat
    attempt := attempt.number.toNat, request := key.request.toNat, generation := key.generation.toNat }
  return some (event, ⟨job, output, decision⟩)

private def report (message : String) : BaseIO Unit := do
  discard <| (IO.eprintln s!"hydra-web-gateway: notifications: {message}").toBaseIO

-- A pass stops at its original upper bound even under continuous insertion.
-- No durable cursor can strand old pending builds or a partially recorded
-- fan-out. Read errors and conflicts are reported and retried on later passes.
private def scan (config : Config) (sqlite database : System.FilePath) (scopes : Array Scope)
    (completion : Hydra.Completion.GuardedStore) (history : String) : IO Unit := do
  let some through ← SQLiteRealizationRegistration.lastRequest sqlite database | return
  let sender ← config.sender.resume sqlite
  let mut after := none
  while !(← IO.checkCanceled) do
    let page ← SQLiteRealizationRegistration.page sqlite database after 32
    if page.isEmpty then return
    for (intent, key) in page do
      if (← IO.checkCanceled) || key.request > through then return
      match ← (project sqlite database scopes completion history intent key).toBaseIO with
      | .error e => report s!"request {key.request}: {e}"
      | .ok none => pure ()
      | .ok (some (event, payload)) =>
        for route in config.subscribers do
          let row := Subscribers.occurrence event route.subscriber payload
          match ← ((outbox sender history route).record row).toBaseIO with
          | .ok .recorded | .ok .replayed => pure ()
          | .ok result => report s!"request {key.request} for {route.name}: {repr result}"
          | .error e => report s!"request {key.request} for {route.name}: {e}"
      if key.request == through then return
      after := some key.request

private def deliver (sqlite : System.FilePath) (journal : Journal) (history : String)
    (route : Route) : IO Unit := do
  let sender := outbox (← journal.resume sqlite) history route
  let receiver ← route.receiver sqlite history
  let results ← IO.ofExcept (← reconcile sender receiver [])
  for ((event, _), result) in results do
    match result with
    | .ok .alreadyAcknowledged | .ok (.acknowledgement .recorded)
    | .ok (.acknowledgement .replayed) => pure ()
    | .ok refusal => report s!"request {event.request} for {route.name}: {repr refusal}"
    | .error e => report s!"request {event.request} for {route.name}: {e}"

private def poll (label : String) (pass : IO Unit) : BaseIO (Task Unit) :=
  BaseIO.asTask (prio := .dedicated) do
    while !(← IO.checkCanceled) do
      if let .error e ← pass.toBaseIO then report s!"{label}: {e}"
      IO.sleep 2000

/-- Each inbox reconciles independently of projection, producer recovery and
the other inboxes. Acknowledgement means a verified durable admission only.
The source identity is local to its registry. Retain the schema and fence
the registry and journals against replacement, copies and rollback. -/
public def Config.withPolling (config : Config) (sqlite database : System.FilePath)
    (scopes : Array Scope) (completion : Hydra.Completion.GuardedStore) (use : IO α) : IO α := do
  let history ← config.bind sqlite database
  let projection ← poll "projection" (scan config sqlite database scopes completion history)
  let deliveries ← config.subscribers.mapM fun route =>
    poll route.name (deliver sqlite config.sender history route)
  try use finally
    IO.cancel projection
    for task in deliveries do IO.cancel task

end Hydra.Web.Jobsets.BuildNotifications
