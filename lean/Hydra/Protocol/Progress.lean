module

public import Cslib.Foundations.Semantics.LTS.TraceEq

/-! A request–reply example that separates finite trace equivalence from progress. -/

namespace Hydra.Protocol.Progress

open Cslib

/-- The states start at either server and share the successful reply path. -/
public inductive State where
  | ready
  | mayDeadlock
  | replying
  | finished
  | blocked

/-- The caller's visible events. -/
public inductive Event where
  | request
  | reply

inductive Step : State → Event → State → Prop where
  | accept : Step .ready .request .replying
  | acceptAndReply : Step .mayDeadlock .request .replying
  | acceptAndBlock : Step .mayDeadlock .request .blocked
  | reply : Step .replying .reply .finished

/-- The request–reply system with one initial state per server. -/
public def exchange : LTS State Event where
  Tr := Step

private theorem traceEq : LTS.HomTraceEq exchange .ready .mayDeadlock := by
  apply Set.Subset.antisymm
  · rintro events ⟨state, steps⟩
    cases steps with
    | refl => exact ⟨_, .refl⟩
    | stepL first rest =>
        change Step _ _ _ at first
        cases first
        exact ⟨_, .stepL Step.acceptAndReply rest⟩
  · rintro events ⟨state, steps⟩
    cases steps with
    | refl => exact ⟨_, .refl⟩
    | stepL first rest =>
        change Step _ _ _ at first
        cases first with
        | acceptAndReply => exact ⟨_, .stepL Step.accept rest⟩
        | acceptAndBlock =>
            cases rest with
            | refl => exact ⟨_, .stepL Step.accept .refl⟩
            | stepL next _ =>
                change Step _ _ _ at next
                cases next

/-- The initial states have the same finite traces. All request transitions from `ready`
enable a reply, and a request transition from `mayDeadlock` reaches a terminal state. -/
public theorem traceEq_with_request_deadlock :
    LTS.HomTraceEq exchange .ready .mayDeadlock ∧
      (∀ state, exchange.Tr .ready .request state →
        ∃ afterReply, exchange.Tr state .reply afterReply) ∧
      ∃ state, exchange.Tr .mayDeadlock .request state ∧ exchange.IsTerminal state := by
  refine ⟨traceEq, ?_, .blocked, Step.acceptAndBlock, ?_⟩
  · intro state accepts
    change Step .ready .request state at accepts
    cases accepts
    exact ⟨.finished, Step.reply⟩
  · intro event state next
    change Step .blocked event state at next
    cases next

end Hydra.Protocol.Progress
