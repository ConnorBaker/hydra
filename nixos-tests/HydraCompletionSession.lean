module

public import HydraAuthoritySession.Protocol.CompletionSession

public section

namespace HydraCompletionTest

open Hydra.Protocol.CompletionSession (Message)

inductive Outcome where
  | succeeded
  | failed
  deriving BEq

inductive Observation where
  | unknown
  | pending
  | complete (outcome : Outcome)

inductive Assignment (id : UInt64) where
  | pending (issued : Message (Outcome := Outcome) .ready (.assigned id))
  | completed (outcome : Outcome) (issued : Message (Outcome := Outcome) .ready (.assigned id))
      (reported : Message (.assigned id) (.completed id outcome))

def Assignment.observe {id : UInt64} : Assignment id → Observation
  | .pending _ => .pending
  | .completed outcome _ _ => .complete outcome

structure Entry where
  requestId : UInt64
  assignmentId : UInt64
  assignment : Assignment assignmentId

abbrev History := Array Entry

inductive ReportError where
  | unknownAssignment
  | conflictingOutcome

namespace History

/-- Repeating a request key returns the original assignment, even after completion. -/
def assign (requestId : UInt64) (history : History) : Option UInt64 × History :=
  match history.find? (·.requestId == requestId) with
  | some entry => (some entry.assignmentId, history)
  | none =>
    let id := (history.size + 1).toUInt64
    if id == 0 then (none, history)
    else (some id, history.push ⟨requestId, id, .pending (.assign id)⟩)

/-- The first terminal outcome fixes the result. An identical retry is idempotent. -/
def complete (assignmentId : UInt64) (outcome : Outcome) (history : History) :
    Except ReportError Observation × History :=
  match history.find? (·.assignmentId == assignmentId) with
  | none => (.error .unknownAssignment, history)
  | some ⟨requestId, id, assignment⟩ =>
    match assignment with
    | .pending issued =>
      let finished : Entry := ⟨requestId, id, .completed outcome issued (.complete id outcome)⟩
      (.ok (.complete outcome), history.map fun entry =>
        if entry.assignmentId == id then finished else entry)
    | .completed recorded _ _ =>
      if recorded == outcome then (.ok (.complete recorded), history)
      else (.error .conflictingOutcome, history)

def observe (assignmentId : UInt64) (history : History) : Observation :=
  match history.find? (·.assignmentId == assignmentId) with
  | none => .unknown
  | some entry => entry.assignment.observe

end History

end HydraCompletionTest
