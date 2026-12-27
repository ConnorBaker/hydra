module

public import HydraJobsetSession.Protocol.JobsetGateway.Service
public import Mathlib.Data.Set.Basic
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
    handle service report c s = match invoke service c s with
      | .ok raw t => .ok (checkReply (detailCapabilities service) c raw) t
      | .error cause t => .ok .unavailable ((report cause).toBaseIO t).state := by
  cases hinv : invoke service c s <;> (apply Triple.ok_of; unfold handle; vcgen <;> grind)

end

/-- Finite caller traces allowing loss. The response must be justified by
the observation relation. Pending calls and cuts require no response. -/
public def callerTraces (observes : Observes) (c : Command) : Set (List (Event c)) :=
  {events | (∃ last, (caller c).MTr .ready events last) ∧
    ∀ answer, .response answer ∈ events → observes c answer}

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
    List (Event (command i)) :=
  if h : arrival.1 = i then [.request, .response (h ▸ arrival.2)] else [.request]

/-- A caller can observe exactly the answer attributed to this occurrence. -/
public theorem project_iff [DecidableEq ι] (i : ι) (arrival : Answer command)
    (result : Result (command i)) :
    project i arrival = [.request, .response result] ↔ arrival = ⟨i, result⟩ := by
  obtain ⟨j, answer⟩ := arrival
  by_cases same : j = i
  · subst j; simp [project]
  · simp [project, same]

/-- Projecting a justified arrival gives a local trace at every occurrence.
Only its owner completes the corresponding synchronous exchange. -/
public theorem session [DecidableEq ι] (observes : ι → Observes)
    (arrival : Answer command)
    (allowed : observes arrival.1 (command arrival.1) arrival.2) (i : ι) (old : Value) :
    project i arrival ∈ callerTraces (observes i) (command i) ∧
    ∀ result, project i arrival = [.request, .response result] →
      ∃ final, (endpointLts (observes i)).MTr (initial (command i) old)
        [.com .caller .gateway (Value.command (command i)),
         .com .gateway .caller (Value.result (command i) result)] final ∧
        final.store .caller () = .result (command i) result ∧ ∀ role, final.net role = .nil := by
  constructor
  · obtain ⟨j, answer⟩ := arrival
    by_cases same : j = i
    · subst j
      rw [(project_iff i _ answer).mpr rfl]
      exact ⟨⟨_, response_trace _⟩, by simpa using allowed⟩
    · simp only [project, dite_eq_right same]
      exact ⟨⟨_, .stepL ⟨.request, rfl⟩ .refl⟩, by simp⟩
  · intro result seen
    rw [(project_iff _ _ _).mp seen] at allowed
    exact exchange_trace _ _ _ _ allowed

end Hydra.Protocol.JobsetGateway.Occurrence
