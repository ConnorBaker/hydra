module

public import HydraQueue.NamedEvaluationConsumer.JoinedRetry
public import HydraAuthorityLaws.Execution.RequestResolution.Retirement
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all HydraAdmission.RemoteEvaluationWork
import all HydraAuthorityLaws.Execution.RequestResolution
public import HydraFoundationProof.WP

namespace Hydra.Controller.NamedEvaluationConsumer.JoinedRetry

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator
open Hydra.WP Std.WP

/-- Replacing every reservation writer leaves inspection unchanged.
Read callbacks still need their provider contracts. -/
public theorem independent_of_writers (decode : ExecutionDecoder)
    (store : ResourceReservation.Store) (other : ReservedStore)
    {id : JournalAuthority.Id} (route : Protected E id)
    (q : Seal → IO Bool) (intent : Intent) (authorize : Intent → Seal → Bool) :
    inspect decode { store with authority := { store.authority with
        reserve := other.reserve, grant := other.grant,
        resolve := other.resolve, release := other.release } }
      route q intent authorize =
    inspect decode store route q intent authorize := by
  rfl

/-- Exact reads along the proposing path, in execution order. Neither a
read of the old receipt nor the stamp establishes a current physical hold. -/
public theorem proposed {id : JournalAuthority.Id} {decode : ExecutionDecoder}
    {store : ResourceReservation.Store} {route : Protected E id} {q : Seal → IO Bool}
    {intent : Intent} {authorize : Intent → Seal → Bool}
    {evidence : Seal} {call : GrantCall} {s t : World}
    (ran : inspect decode store route q intent authorize s = .ok (.proposed evidence call) t) :
    ∃ (prior next : Descriptor) (encoded : String) (a b c d e : World), ∃ exact : prior.authority = id.val,
      NamedCapacity.confirm store (.bound route) intent.old s = .ok (.ok (prior, intent.assignment)) a ∧
      intent.successor prior = .ok (next, encoded) ∧ call = intent.call encoded ∧
      store.authority.lookupGrantReceipt call.key call.operation call.request a = .ok none b ∧
      store.authority.authority call.key b = .ok (.pending (some intent.assignment)) c ∧
      observeSeal decode (descriptor := prior) (.bound route exact) intent.old intent.assignment c =
        .ok (.ok (some evidence)) d ∧
      (∃ code diagnostic, evidence.terminal.outcome = .commandFailed code diagnostic) ∧
      evidence.joined.isSome = true ∧ authorize intent evidence = true ∧ q evidence d = .ok true e ∧
      route.reader.reader.readPage next.attempt 0 1 e = .ok .unknown t := by
  unfold inspect at ran
  obtain ⟨result, a, confirmed, ran⟩ := EIO.bind_ok ran
  rcases result with error | ⟨prior, n⟩
  · have ran : (pure Inspection.refused : IO Inspection) a = .ok (.proposed evidence call) t := ran
    rw [EIO.pure_eq] at ran; cases ran
  simp only at ran
  split at ran
  case isFalse => rw [EIO.pure_eq] at ran; cases ran
  rename_i same
  subst n
  cases generated : intent.successor prior with
  | error =>
    rw [generated] at ran
    have ran : (pure Inspection.refused : IO Inspection) a = .ok (.proposed evidence call) t := ran
    rw [EIO.pure_eq] at ran; cases ran
  | ok pair =>
    rcases pair with ⟨next, encoded⟩
    rw [generated] at ran
    obtain ⟨receipt, b, lookup, ran⟩ := EIO.bind_ok ran
    cases receipt with
    | some result =>
      cases result with
      | recorded outcome =>
        cases outcome with
        | granted n =>
          by_cases h : n = intent.assignment + 1 <;> simp only [h, ↓reduceIte] at ran
          · have ran : (pure (Inspection.recorded n) : IO Inspection) b = .ok (.proposed evidence call) t := by
              simpa [h] using ran
            rw [EIO.pure_eq] at ran; cases ran
          · have ran : (pure Inspection.refused : IO Inspection) b = .ok (.proposed evidence call) t := ran
            rw [EIO.pure_eq] at ran; cases ran
        | _ =>
          have ran : (pure Inspection.refused : IO Inspection) b = .ok (.proposed evidence call) t := ran
          rw [EIO.pure_eq] at ran; cases ran
      | _ =>
        have ran : (pure Inspection.refused : IO Inspection) b = .ok (.proposed evidence call) t := ran
        rw [EIO.pure_eq] at ran; cases ran
    | none =>
      obtain ⟨stamp, c, current, ran⟩ := EIO.bind_ok ran
      split at ran
      case isFalse => rw [EIO.pure_eq] at ran; cases ran
      rename_i same
      subst stamp
      split at ran
      case isFalse => rw [EIO.pure_eq] at ran; cases ran
      rename_i same
      obtain ⟨observed, d, observedAt, ran⟩ := EIO.bind_ok ran
      rcases observed with error | (_ | observed)
      · have ran : (pure Inspection.refused : IO Inspection) d = .ok (.proposed evidence call) t := ran
        rw [EIO.pure_eq] at ran; cases ran
      · have ran : (pure Inspection.refused : IO Inspection) d = .ok (.proposed evidence call) t := ran
        rw [EIO.pure_eq] at ran; cases ran
      · cases failed : observed.terminal.outcome with
        | commandFailed code diagnostic =>
          simp only [failed] at ran
          split at ran
          case isFalse => rw [EIO.pure_eq] at ran; cases ran
          rename_i guarded
          obtain ⟨joined, allowed⟩ := Bool.and_eq_true_iff.mp guarded
          obtain ⟨quiet, e, physical, ran⟩ := EIO.bind_ok ran
          split at ran
          case isFalse => rw [EIO.pure_eq] at ran; cases ran
          rename_i permitted
          subst quiet
          obtain ⟨page, f, readAt, ran⟩ := EIO.bind_ok ran
          cases page with
          | unknown =>
            have ran : (pure (Inspection.proposed observed (intent.call encoded)) : IO Inspection) f =
                .ok (.proposed evidence call) t := ran
            rw [EIO.pure_eq] at ran; cases ran
            exact ⟨prior, next, encoded, a, b, c, d, e, same, confirmed, generated, rfl, lookup,
              current, observedAt, ⟨code, diagnostic, failed⟩, joined, allowed, physical, readAt⟩
          | _ =>
            have ran : (pure Inspection.refused : IO Inspection) f = .ok (.proposed evidence call) t := ran
            rw [EIO.pure_eq] at ran; cases ran
        | _ =>
          simp only [failed] at ran
          have ran : (pure Inspection.refused : IO Inspection) d = .ok (.proposed evidence call) t := ran
          rw [EIO.pure_eq] at ran; cases ran

open Hydra Hydra.RequestResolution

/-- The predecessor report retains the entire charged grant as provenance.
Its times must come from the provider. -/
@[expose] public def Intent.report (i : Intent) (input : Time) (started : Option Time) :
    Attempt UInt64 GrantCall Time :=
  ⟨i.old.key, i.old.request.claimant, i.assignment, i.old, input, started⟩

/-- Interpret a proposed retry in the execution and decision histories.
The provider must relate authorization to its actual failure policy and
supply the matching worker/work binding and physical history. The pending
stamp and operation freshness must still hold at comparison. This is an
abstract successor step, without a claim of atomicity across observations. -/
public theorem grants_successor {id : JournalAuthority.Id} {decode : ExecutionDecoder}
    {store : ResourceReservation.Store} {route : Protected E id} {q : Seal → IO Bool}
    {i : Intent} {authorize : Intent → Seal → Bool}
    {evidence : Seal} {call : GrantCall} {s t : World}
    (ran : inspect decode store route q i authorize s = .ok (.proposed evidence call) t)
    {Principal Demand Time Reference : Type} [Preorder Time] [DecidableEq Reference]
    (request : Request Principal Demand Time)
    (policy : Policy Principal Demand UInt64 GrantCall Time Reference Seal)
    (input : Time) (started : Option Time)
    (abstains : authorize i evidence = true → ¬policy.establishesFailure
      { request with key := i.old.key } (i.report input started) evidence)
    (execution : ExecutionAuthority.State Context)
    (history : { h : Evidenced.State UInt64 UInt64 String Reference //
      execution.authority = h.authority.authority })
    (placement : ExecutionAuthority.Policy Context Owner Worker Work Resource)
    (held : (i.old.key, i.assignment) ∈ execution.reservation.held)
    (quiet : execution.phase (i.old.key, i.assignment) = .quiescent)
    (pending : execution.authority i.old.key = .pending (some i.assignment))
    (fresh : history.val.authority.records (i.old.key, i.nextOperation) = none)
    (eligible : ExecutionAuthority.Admissible placement
      (execution.advance (i.old.key, i.assignment) .settle) (i.old.key, i.assignment.succ)) :
    let old := (i.old.key, i.assignment)
    let next := (call.key, i.assignment.succ)
    let settled := Request.settleJoined { request with key := i.old.key } policy
      (i.report input started) (.failure evidence) execution old history
    let physical := settled.1.install next call.request.expected
    let logical := settled.2.2.grant call.key call.operation call.request
    ExecutionAuthority.Step placement settled.1 physical ∧
      (logical.1, logical.2.authority.authority) =
        (.recorded (.granted next.2), physical.authority) ∧
      old ∉ physical.reservation.held ∧ next ∈ physical.reservation.held ∧
      physical.phase old = .settled := by
  obtain ⟨_, _, encoded, _, _, _, _, _, _, _, _, rfl, _, _, _, _, _, allowed, _⟩ := proposed ran
  apply Request.settleJoined_grants_successor _ _ _ _ _ _ _ placement held quiet _
    pending i.nextOperation (i.call encoded).request rfl fresh eligible
  exact .inr (by simp [Request.propose, Request.admits, abstains allowed])

end Hydra.Controller.NamedEvaluationConsumer.JoinedRetry
