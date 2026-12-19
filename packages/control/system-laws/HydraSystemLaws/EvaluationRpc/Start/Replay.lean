module

public import HydraEvaluationLaws.Prelaunch
public import HydraEvaluationApi.Prelaunch
public import HydraSystemLaws.Profiles.ManagedObservation
public import HydraSystemLaws.EvaluationRpc.Start.Observation
import all HydraEvaluationLaws.Prelaunch
import all HydraSystemLaws.EvaluationRpc.Start.Observation

/-! Attribute a qualified replay to its own managed invocation. A receipt
alone does not identify which listener served it or any journal history. -/

namespace Hydra.Evaluator.Grpc.Start.Authority

open Hydra.Evaluator.JournalAuthority
open Legacy (Invocation Submission Entry)
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Both winner kinds permit replay. The source is scoped to the
attempt, including the invocation number, in the chosen prior history. -/
public def Retained (entries : Journal.Attempt → Entry) (request : Prelaunch.Request) : Prop :=
  entries request.attempt = some (.producer request.source) ∨
    ∃ outcome, entries request.attempt = some (.stopped request.source outcome)

/-- At one attempt, the retained winner determines every validated
request field, including the profile key and operation token. -/
public theorem Retained.unique {entries : Journal.Attempt → Entry} {first next : Prelaunch.Request}
    (old : Retained entries first) (replay : Retained entries next)
    (checked : first.validate = .ok ()) (valid : next.validate = .ok ())
    (same : first.attempt = next.attempt) : first = next := by
  apply Prelaunch.Request.eq_of_source checked valid same
  unfold Retained at old replay
  rw [same] at old
  rcases old with ordinary | ⟨_, ordinary⟩ <;> rcases replay with current | ⟨_, current⟩ <;>
    have eq := Option.some.inj (ordinary.symm.trans current)
  · exact Hydra.Evaluation.Prelaunch.Winner.producer.inj eq
  · contradiction
  · contradiction
  · exact (Hydra.Evaluation.Prelaunch.Winner.stopped.inj eq).1

variable {id server : Id} {q : Submission} {i : Invocation}
  {receipt : Receipt id Profiles.Admission} {s t : Token} {endpoint : Endpoint}
  {start : Profiles.ManagedStart} {entries : Journal.Attempt → Entry}

/-- Apply the managed admission inversion to the same invocation as the
checked reply. Interpret the decision against the pre-call entry only.
The winner may be a prelaunch seal with no producer. -/
public theorem existing_origin
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t)
    (existing : receipt.value = .existing)
    (paired : Delivered i server id q endpoint s t)
    (managed : i.worker.Managed q.request.profile start)
    (faithful : i.Faithful q (entries q.request.attempt)) :
    server = id ∧ (identity q).validate = .ok () ∧
    (∃ (profile : Profiles.Profile) (exe : String), profile.binding exe = q.binding ∧
      start q.request.attempt profile exe q.operation i.initial = .ok .replayed i.final) ∧
    Retained entries (identity q) ∧
    (∀ earlier : Prelaunch.Request, earlier.validate = .ok () →
      earlier.attempt = q.request.attempt → Retained entries earlier → earlier = identity q) := by
  obtain ⟨same, applied⟩ := (attributed (i := i) (server := server) run) paired
  rw [existing] at applied
  obtain ⟨_, _, profile, exe, binding, called⟩ := Profiles.Service.managed_admission managed applied
  have valid := (accepted_input run).1
  have retained : Retained entries (identity q) := by
    have decision := faithful _ applied
    change entries q.request.attempt = some (.producer q.source) ∨
      ∃ value, entries q.request.attempt = some (.stopped q.source value)
    rcases prior : entries q.request.attempt with _ | ⟨original | ⟨original, value⟩⟩ <;>
      simp [prior, Hydra.Evaluation.Prelaunch.begin, Profiles.Service.decision] at decision
    · exact .inl (by rw [decision])
    · exact .inr ⟨value, by rw [decision]⟩
  exact ⟨same, valid, ⟨profile, exe, binding, called⟩, retained,
    fun _ checked attempt old => old.unique retained checked valid attempt⟩

/-- An unused entry at a replacement listener rules out the claimed
delivery there, even when the client checked the replay bytes. -/
public theorem existing_unpaired
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t)
    (existing : receipt.value = .existing)
    (managed : i.worker.Managed q.request.profile start)
    (faithful : i.Faithful q (entries q.request.attempt))
    (fresh : entries q.request.attempt = none) :
    ¬ Delivered i server id q endpoint s t := by
  intro paired
  have winner := (existing_origin run existing paired managed faithful).2.2.2.1
  simp [Retained, identity, fresh] at winner

end Hydra.Evaluator.Grpc.Start.Authority
