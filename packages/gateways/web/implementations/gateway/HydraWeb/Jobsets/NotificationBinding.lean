module

public import HydraWeb.Jobsets.NotificationSource
public import HydraWeb.Jobsets.Durable
public import HydraNotifications.Notifications.BuildDecisions
import HydraFoundation.Config

namespace Hydra.Web.Jobsets.BuildNotifications

open Lean Hydra.Controller Hydra.Controller.Notifications.BuildDecisions

private def decode [FromJson α] (bytes : ByteArray) : Except String α := do
  let some text := String.fromUTF8? bytes | throw "invalid retained jobset bytes"
  Hydra.Config.parseJson text

/-- Expose the original registration without its request or producer details.
The launch decoder closes over the same read, even when forced later. -/
public def decodeRegistration
    (read : UInt64 → IO (Option (ByteArray × JobsetRunRegistry.Run ByteArray ByteArray)))
    (invocation : UInt64) : IO (Option Registration) := do
  let some (bytes, run) ← read invocation | return none
  let scope : Scope ← IO.ofExcept (decode bytes)
  return some ⟨scope, run.attempt, fun _ => do
    let launch : LaunchBinding ← decode run.binding
    return launch.selections⟩

/-- The gateway produces one v1 event kind. Other kinds and decision strings
remain valid in retained journal entries. -/
public def Decision.toV1 (d : Decision) : Event × Payload :=
  let attempt := d.origin.attempt
  let event : Event := {
    history := d.history, project := d.scope.1, jobset := d.scope.2
    invocation := attempt.invocation.toNat, attempt := attempt.number.toNat
    request := d.key.request.toNat, generation := d.key.generation.toNat }
  let decision := match d.outcome with
    | .succeeded => "success"
    | .failed => "failure"
    | .cancelled => "cancelled"
  (event, ⟨d.origin.name, d.origin.selection, decision⟩)

end Hydra.Web.Jobsets.BuildNotifications
