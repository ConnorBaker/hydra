module

public import HydraJobsetApi.Protocol.JobsetGateway.Core
public import HydraSessions.AuthorityCall
import all HydraJobsetApi.Protocol.JobsetGateway.Core

/-! One logical caller request to an already selected jobset authority.
Replies depend on the operation and its key. A transport cut and a returned
unavailability observation both leave the effect of a trigger uncertain. -/

namespace Hydra.Protocol.JobsetGateway

open Hydra.Jobset (Command Detail)

/-- Which results the gateway can observe for the actual decoded command. -/
public abbrev Observes := (request : Command) → Result request → Prop

/-- A cut and a returned unavailability are distinct terminal observations;
retry requires a new invocation, with its own dispatch and correlation. -/
@[expose] public def retryable (command : Command) (_ : Option (Result command)) : Bool := false

/-- The single-invocation trace language includes pending calls and cuts.
The observation relation governs only actual command-indexed replies. -/
@[expose] public def callerTraces (observes : Observes) (command : Command) :=
  (AuthorityCall.caller command observes retryable).traces .ready

/-- A successful follow-up exposes the original detail and capability. -/
public theorem RestartAcceptance.readChild_exact {p n token : String}
    {parent : Jobset.Restart} {answer : Jobset.RestartResult}
    (a : RestartAcceptance p n token parent answer) {enabled logs : Bool}
    {raw : Option Jobset.RunDetail} {child : a.Child}
    (ok : a.readChild enabled raw = .ok (some (child, logs))) :
    raw = some child.val ∧ logs = enabled := by
  cases raw with
  | none => cases ok
  | some d =>
    simp only [RestartAcceptance.readChild, checkReply, operation, Operation.lookup, Option.mapM, Option.elim] at ok
    split_ifs at ok
    · simp [Functor.map, Option.map] at ok
      split at ok <;> cases ok
      exact ⟨rfl, rfl⟩
    · cases ok

/-- The reply type imposes the read key. For durable success, additionally
require an explicit identity. Authorization and history remain separate. -/
public def admissible : Observes
  | .trigger _ _ _ identity, .observed (.registered _ _ epoch) =>
    (identity.any (fun id => !id.trimAscii.isEmpty) &&
      epoch.all (fun e => !e.trimAscii.isEmpty)) = true
  | .lookupTrigger _ _ triggerId _, .observed (some (.registered _ replayed epoch)) =>
    (!triggerId.trimAscii.isEmpty && replayed &&
      epoch.all (fun e => !e.trimAscii.isEmpty)) = true
  | .restart _ _ token r, .observed (.registered id epoch _) =>
    (!token.trimAscii.isEmpty && r.valid && r.runId < id && id < UInt64.size &&
      !epoch.trimAscii.isEmpty && epoch != r.epoch) = true
  | _, _ => True

/-- Every checked service response admits a projected exchange under
the key and trigger identity restrictions. -/
public theorem checked_exchange (capabilities : DetailCapabilities) (request : Command)
    (raw : (operation request).Raw) (old : AuthorityCall.Value Command Result) :
    AuthorityCall.Exchange admissible request (checkReply capabilities request raw) old := by
  apply AuthorityCall.service_trace
  cases request with
  | restart | trigger =>
    cases raw <;> try trivial
    simp only [checkReply, operation, Operation.direct]
    split <;> simp_all [Option.elim, admissible]
  | lookupTrigger =>
    obtain _ | raw := raw
    · trivial
    cases raw <;> try trivial
    simp only [checkReply, operation, Operation.direct]
    split <;> simp_all [Option.elim, admissible]
  | _ => trivial

end Hydra.Protocol.JobsetGateway
