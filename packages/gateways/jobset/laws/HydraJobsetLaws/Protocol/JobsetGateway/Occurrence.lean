module

public import HydraJobsetLaws.Protocol.JobsetGateway.Handler
import all HydraJobsetLaws.Protocol.JobsetGateway.Handler
import all HydraJobsetSession.Protocol.JobsetGateway

/-! Correlation of completed calls. The caller numbers attempts independently
of the submission key. A retry of the same command starts a new session. -/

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
  · subst j
    simp [project]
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
