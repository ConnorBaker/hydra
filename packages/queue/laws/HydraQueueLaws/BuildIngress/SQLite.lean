module

public import HydraQueueLaws.BuildIngress
import all HydraQueueLaws.BuildIngress
public import HydraQueue.BuildIngress.SQLite
import all HydraQueue.BuildIngress.SQLite
import all HydraCompletionApi.Completion
import all HydraQueue.BuildIngress
import all Init.System.ST
import all Init.System.IO
import HydraFoundation.EST

/-! The scoped SQLite application checks any expected key before returning
a registration. Only a successful read supplies an
answer. Persistence and response delivery require separate evidence. -/

namespace Hydra.Controller.BuildIngress.Session

open Hydra.Protocol.AuthorityCall

local notation "World" => ST.Internal.Void IO.RealWorld

variable {scope : Scope} {service : Service} {a b u v : World} {config : Lean.Json}

private theorem opened (configured : SQLite.openService config u = .ok (scope, service) v) :
    ∃ db : SQLite.Backend, service.observe = SQLite.observe db := by
  unfold SQLite.openService at configured
  obtain ⟨queue, _, _, configured⟩ := Hydra.EST.bind_ok.mp configured
  dsimp only at configured
  cases h : queue.resourceLimits <;> rw [h] at configured
  · cases configured
  obtain ⟨sqlite, _, _, configured⟩ := Hydra.EST.bind_ok.mp configured
  cases sqlite
  · cases configured
  repeat obtain ⟨_, _, _, configured⟩ := Hydra.EST.bind_ok.mp configured
  split at configured
  case isFalse => obtain ⟨_, _, thrown, _⟩ := Hydra.EST.bind_ok.mp configured; cases thrown
  obtain ⟨_, _, _, configured⟩ := Hydra.EST.bind_ok.mp configured
  split at configured
  case isFalse => obtain ⟨_, _, thrown, _⟩ := Hydra.EST.bind_ok.mp configured; cases thrown
  repeat obtain ⟨_, _, _, configured⟩ := Hydra.EST.bind_ok.mp configured
  split at configured
  case isFalse => obtain ⟨_, _, thrown, _⟩ := Hydra.EST.bind_ok.mp configured; cases thrown
  cases configured
  exact ⟨_, rfl⟩

private theorem checked_read {db : SQLite.Backend} {q : Query} {result : Observation}
    (read : SQLite.observe db q.id q.expected a = .ok result b) :
    observed q (q, result) := by
  unfold SQLite.observe at read
  obtain ⟨binding, _, _, more⟩ := Hydra.EST.bind_ok.mp read
  cases binding with
  | none => cases more; exact ⟨rfl, trivial⟩
  | some binding =>
    obtain ⟨build, key, json⟩ := binding
    dsimp only at more
    split at more
    · rename_i mismatch
      cases more
      exact ⟨rfl, fun absent => by rw [absent] at mismatch; cases mismatch⟩
    rename_i same
    have agrees : ∀ k, q.expected = some k → k = key := by
      intro k expected
      simp [expected] at same
      cases k; cases key
      simp [bne, BEq.beq, Completion.instBEqKey.beq] at same
      simp [same]
    obtain ⟨offers, _, _, more⟩ := Hydra.EST.bind_ok.mp more
    generalize db.source.splitOn ":" = rows at more
    rcases rows with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try cases more
    obtain ⟨page, _, _, more⟩ := Hydra.EST.bind_ok.mp more
    rcases page with _ | ⟨⟨_, entry, _ | grant, reads⟩, _ | _⟩ <;> try cases more
    cases grant with
    | none => cases more; exact ⟨rfl, agrees⟩
    | some g =>
      dsimp only at more
      split at more
      · cases more; exact ⟨rfl, agrees⟩
      · obtain ⟨_, _, thrown, _⟩ := Hydra.EST.bind_ok.mp more; cases thrown

/-- The configured SQLite read supplies the expected-key check for the
projected response. This proves neither persistent history nor delivery. -/
public theorem observe_answered {q : Query} {result : Observation}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (called : Invoked scope service.observe q.id q.expected result a b) (old) :
    Answered (ObservedAt scope service a b) q old [(q, result)] (q, result) := by
  obtain ⟨db, same⟩ := opened configured
  have read := called.2
  rw [same] at read
  exact answered_iff.mpr ⟨rfl, checked_read read, called⟩

end Hydra.Controller.BuildIngress.Session
