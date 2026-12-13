module

public import Hydra.Jobset.Service

/-! Command-indexed observations and the service invocation shared by the
HTTP gateway and its session semantics. -/

namespace Hydra.Protocol.JobsetGateway

open Hydra.Jobset (Command Summary Detail TriggerResult Service)

/-- The result type of a successful observation. An absent detail applies to
the requested key. Any present detail identifies that exact key. -/
public abbrev Reply : Command → Type
  | .list => Array Summary
  | .read project name => Option { detail : Detail // detail.project = project ∧ detail.name = name }
  | .trigger _ _ _ _ => TriggerResult

/-- The observable result of a call when the authority sends a reply. -/
public inductive Result (command : Command) where
  /-- The authority returned an observation of the requested operation. -/
  | observed (reply : Reply command)
  /-- The authority could not return an observation of the operation. -/
  | unavailable

/-- Check a service read before exposing it. A wrong key is a service failure,
distinct from a successful lookup of an absent key. -/
public def checkedRead (project name : String) (answer : Option Detail) : Result (.read project name) :=
  match answer with
  | none => .observed none
  | some detail =>
    if h : detail.project = project ∧ detail.name = name then .observed (some ⟨detail, h⟩)
    else .unavailable

/-- A durable registration or replay requires an explicit occurrence identity.
The service remains responsible for the actual durable binding. -/
public def checkedTrigger (project name : String) (force : Bool) (identity : Option String)
    (answer : TriggerResult) : Result (.trigger project name force identity) :=
  match answer with
  | .registered run replayed =>
    if identity.any (fun id => !id.trimAscii.isEmpty) then .observed (.registered run replayed)
    else .unavailable
  | other => .observed other

/-- Service response before correlating a detail with the requested key. -/
public abbrev ServiceReply : Command → Type
  | .list => Array Summary
  | .read .. => Option Detail
  | .trigger .. => TriggerResult

/-- Interpret one service response at the original decoded command. -/
public def checkReply : (request : Command) → ServiceReply request → Result request
  | .list, summaries => .observed summaries
  | .read project name, detail => checkedRead project name detail
  | .trigger project name force identity, answer => checkedTrigger project name force identity answer

/-- Select the service action with the complete decoded command. -/
public def invoke (service : Service) : (c : Command) → IO (ServiceReply c)
  | .list => service.list
  | .read p n => service.read p n
  | .trigger p n f k => service.trigger p n f k

/-- Check the service result before delivery. A reporting failure after a
service exception leaves the response unavailable. -/
public def handle (service : Service) (report : IO.Error → IO Unit) (c : Command) :
    IO (Result c) := do
  match ← (invoke service c).toBaseIO with
  | .ok reply => return checkReply c reply
  | .error cause =>
    discard (report cause).toBaseIO
    return .unavailable

end Hydra.Protocol.JobsetGateway
