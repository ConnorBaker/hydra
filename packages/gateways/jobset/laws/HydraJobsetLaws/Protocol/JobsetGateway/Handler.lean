module

public import HydraJobsetSession.Protocol.JobsetGateway
public import HydraFoundationProof.WP
import all HydraJobsetApi.Protocol.JobsetGateway.Core
import all HydraJobsetSession.Protocol.JobsetGateway

/-! One decoded service invocation and correlation of completed calls.
A transport can lose the result. The current session sees the answer but not
the final IO state. Subsequent commands may observe effects of error reporting. -/

namespace Hydra.Protocol.JobsetGateway

open Hydra.Jobset (Command Service)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- The post-state on exception includes the attempt to report it. -/
public theorem handle_outcome (service : Service) (report : IO.Error → IO Unit)
    (c : Command) (s : World) :
    handle service report c s = match (operation c).invoke service s with
      | .ok raw t => .ok (checkReply (detailCapabilities service) c raw) t
      | .error cause t => .ok .unavailable ((report cause).toBaseIO t).state := by
  cases hinv : (operation c).invoke service s <;> (apply Triple.ok_of; unfold handle; vcgen <;> grind)

end

/-- The service answers visible for this invocation, hiding its final IO state. -/
public def replies (service : Service) (report : IO.Error → IO Unit) (s : World) : Observes :=
  fun c answer => ∃ t, handle service report c s = .ok answer t

end Hydra.Protocol.JobsetGateway

namespace Hydra.Protocol.JobsetGateway.Occurrence

open Hydra.Jobset (Command)

variable {ι : Type} {command : ι → Command}

/-- An answer carries its originating invocation even if commands and results repeat. -/
public abbrev Answer (command : ι → Command) := (i : ι) × Result (command i)

/-- Project one arrival onto the waiting caller. A reply for another
invocation leaves this caller waiting. A cut is an independent observation. -/
public def project [DecidableEq ι] (i : ι) (arrival : Answer command) :
    List (AuthorityCall.Event Command Result) :=
  if h : arrival.1 = i then
    [.call (command i), .response (command i) (h ▸ arrival.2)]
  else [.call (command i)]

/-- A caller can observe exactly the answer attributed to this occurrence. -/
public theorem project_iff [DecidableEq ι] (i : ι) (arrival : Answer command)
    (result : Result (command i)) :
    project i arrival = [.call (command i), .response (command i) result] ↔ arrival = ⟨i, result⟩ := by
  obtain ⟨j, answer⟩ := arrival
  by_cases same : j = i
  · subst j; simp [project]
  · simp [project, same]

/-- Projecting a justified arrival gives a local trace at every occurrence.
Only its owner completes the corresponding synchronous exchange. -/
public theorem session [DecidableEq ι] (observes : ι → Observes)
    (arrival : Answer command)
    (allowed : observes arrival.1 (command arrival.1) arrival.2) (i : ι) (old : AuthorityCall.Value Command Result) :
    project i arrival ∈ callerTraces (observes i) (command i) ∧
    ∀ result, project i arrival = [.call (command i), .response (command i) result] →
      AuthorityCall.Exchange (observes i) (command i) result old := by
  constructor
  · obtain ⟨j, answer⟩ := arrival
    by_cases same : j = i
    · subst j
      rw [(project_iff i _ answer).mpr rfl]
      exact ⟨_, AuthorityCall.response_trace allowed⟩
    · simp only [project, dite_eq_right same]
      exact ⟨_, .stepL ⟨.request, rfl⟩ .refl⟩
  · intro result seen
    rw [(project_iff _ _ _).mp seen] at allowed
    exact AuthorityCall.service_trace allowed old

end Hydra.Protocol.JobsetGateway.Occurrence
