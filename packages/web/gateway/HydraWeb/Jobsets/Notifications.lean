module

public import HydraWeb.Jobsets.Durable
public import HydraCompletionSQLite.Store
public import HydraNotificationsSQLite.BuildDecisions
import HydraAdmission.SweepWake
import HydraNotifications.Notifications.BuildDecisions
import HydraRegistryRealizationApi.RealizationRegistration
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration

/-! Historical build decisions for ordinary SQLite jobsets. The terminal
completion, its selected intent and its original registration are retained
together. They suffice to reconstruct an outbox after any interruption.
Each subscriber covers all retained decisions in configured scopes. -/

namespace Hydra.Web.Jobsets.BuildNotifications

open Lean Hydra.Controller Hydra.Controller.Notifications

open Hydra.Controller.Notifications.BuildDecisions
open Hydra.Controller.Notifications.SQLite.BuildDecisions (outbox readSource)

public abbrev Journal := Hydra.Controller.Notifications.SQLite.BuildDecisions.Journal
public abbrev Route := Hydra.Controller.Notifications.SQLite.BuildDecisions.Route

/-- Scheduling is local to this gateway. Only the sender and subscriber
identities enter the durable binding. -/
public structure Config extends Hydra.Controller.Notifications.SQLite.BuildDecisions.Config where
  /-- A changed source file during a pass may shorten the next wait. -/
  wakeOnChange : Bool := false

public instance : FromJson Config where
  fromJson? json := do
    let fields ← json.getObj?
    return ⟨← fromJson? json, ← fromJson? (fields.getD "wakeOnChange" (toJson false))⟩

private def decode [FromJson α] (bytes : ByteArray) : IO α := do
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid retained jobset bytes")
  IO.ofExcept (Json.parse text >>= fromJson?)

private def project (read : String → IO String) (scopes : Array Scope) (history : String)
    (intent : RealizationHandoff.SelectedIntent) (key : Hydra.Completion.Key) :
    IO (Option (Event × Payload)) := do
  let .terminal outcome ← Hydra.Completion.SQLite.readGuardedUsing read key | return none
  let attempt := intent.origin.attempt
  let some (bytes, run) ← SQLiteJobsetRunRegistry.byInvocationUsing read attempt.invocation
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
    (history : String) : IO Unit := do
  let read := readSource sqlite database history
  let some through ← SQLiteRealizationRegistration.lastRequestUsing read | return
  let sender ← config.sender.resume sqlite
  let mut after := none
  while !(← IO.checkCanceled) do
    let page ← SQLiteRealizationRegistration.pageUsing read after 32
    if page.isEmpty then return
    for (intent, key) in page do
      if (← IO.checkCanceled) || key.request > through then return
      match ← (project read scopes history intent key).toBaseIO with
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

private def Config.poll (config : Config) (label : String) (source : System.FilePath)
    (pass : IO Unit) : BaseIO (Task Unit) :=
  BaseIO.asTask (prio := .dedicated) do
    let gate ← if config.wakeOnChange then SweepWake.file source else pure SweepWake.disabled
    while !(← IO.checkCanceled) do
      gate.arm
      if let .error e ← pass.toBaseIO then report s!"{label}: {e}"
      gate.wait (IO.sleep 2000)

/-- Each inbox reconciles independently of projection, producer recovery and
the other inboxes. Acknowledgement means a verified durable admission only.
The source identity is local to its registry. Retain the schema and fence
the registry and journals against replacement, copies and rollback. -/
public def Config.withPolling (config : Config) (sqlite database : System.FilePath)
    (scopes : Array Scope) (use : IO α) : IO α := do
  let history ← config.bind sqlite database
  let projection ← config.poll "projection" database (scan config sqlite database scopes history)
  let deliveries ← config.subscribers.mapM fun route =>
    config.poll route.name config.sender.database (deliver sqlite config.sender history route)
  try use finally
    IO.cancel projection
    for task in deliveries do IO.cancel task

end Hydra.Web.Jobsets.BuildNotifications
