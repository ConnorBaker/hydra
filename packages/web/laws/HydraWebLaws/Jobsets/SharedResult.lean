module

public import HydraWeb.Jobsets.SharedResult
public import HydraAdmission.SharedRealization
public import Init.System.IO
import all HydraAdmission.SharedRealization
import all HydraCompletionApi.AuthorizedCompletion
import all HydraWeb.Jobsets.SharedResult
import all Init.System.IO
import all Init.System.ST
import all Init.Control.Except
import HydraFoundation.EST

/-! Calls made by the shared gateway when recording a checked realization.
A successful reply from release can report an unchanged slot. The provider
accounts for durable capacity and the caller supplies evidence of quiescence. -/

namespace Hydra.Controller.SharedRealization

open Hydra.Completion

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem release_return {call : IO Bool} {s t : Token} :
    ((do discard call; pure true) : IO Bool) s = .ok true t ↔
      ∃ changed, call s = .ok changed t := by
  change EST.bind (EST.bind call (fun _ => EST.pure PUnit.unit)) (fun _ => EST.pure true) s = _ ↔ _
  unfold EST.bind
  cases call s <;> simp [EST.pure]

private theorem release_error {call : IO Bool} {s t : Token} {err : IO.Error} :
    ((do discard call; pure true) : IO Bool) s = .error err t ↔
      call s = .error err t := by
  change EST.bind (EST.bind call (fun _ => EST.pure PUnit.unit)) (fun _ => EST.pure true) s = _ ↔ _
  unfold EST.bind
  cases call s <;> simp [EST.pure]

private theorem replyAccepts (reply : Authorized.ResolveResult) :
    ((reply == .committed || reply == .alreadyCommitted) = true) ↔
      reply = .committed ∨ reply = .alreadyCommitted := by cases reply <;> decide

private theorem completed {Decision Read : Type} (lease : Lease Decision Read)
    (decision : Decision) (s t : Token) :
    lease.complete decision s = .ok true t ↔
      ∃ observation u changed,
        lease.pool.store.resolve lease.key lease.dispatch.claimant lease.dispatch.assignment decision s =
          .ok observation u ∧
        (observation = .committed ∨ observation = .alreadyCommitted) ∧
        lease.pool.store.release lease.key lease.dispatch.assignment u = .ok changed t := by
  unfold Lease.complete Pool.complete
  constructor
  · intro good
    obtain ⟨reply, u, resolved, done⟩ := EST.bind_ok.mp good
    by_cases admitted : (reply == .committed || reply == .alreadyCommitted) = true
    · rw [ite_eq_left admitted] at done
      obtain ⟨changed, call⟩ := release_return.mp done
      exact ⟨reply, u, changed, resolved, (replyAccepts reply).mp admitted, call⟩
    · rw [ite_eq_right admitted] at done
      cases done
  · rintro ⟨reply, u, changed, resolved, admitted, release⟩
    apply EST.bind_ok.mpr
    refine ⟨reply, u, resolved, ?_⟩
    rw [ite_eq_left ((replyAccepts reply).mpr admitted)]
    exact release_return.mpr ⟨changed, release⟩

private theorem completion_error {Decision Read : Type} (lease : Lease Decision Read)
    (decision : Decision) (s t : Token) (err : IO.Error) :
    lease.complete decision s = .error err t ↔
      lease.pool.store.resolve lease.key lease.dispatch.claimant lease.dispatch.assignment decision s =
        .error err t ∨
      ∃ observation u,
        lease.pool.store.resolve lease.key lease.dispatch.claimant lease.dispatch.assignment decision s =
          .ok observation u ∧
        (observation = .committed ∨ observation = .alreadyCommitted) ∧
        lease.pool.store.release lease.key lease.dispatch.assignment u = .error err t := by
  unfold Lease.complete Pool.complete
  constructor
  · intro failed
    obtain denied | ⟨reply, u, resolved, failure⟩ := EST.bind_error.mp failed
    · exact .inl denied
    · by_cases admitted : (reply == .committed || reply == .alreadyCommitted) = true
      · rw [ite_eq_left admitted] at failure
        exact .inr ⟨reply, u, resolved, (replyAccepts reply).mp admitted, release_error.mp failure⟩
      · rw [ite_eq_right admitted] at failure
        cases failure
  · rintro (denied | ⟨reply, u, resolved, admitted, release⟩)
    · exact EST.bind_error.mpr (.inl denied)
    · apply EST.bind_error.mpr
      refine .inr ⟨reply, u, resolved, ?_⟩
      rw [ite_eq_left ((replyAccepts reply).mpr admitted)]
      exact release_error.mpr release

end Hydra.Controller.SharedRealization

namespace Hydra.Web.Jobsets.SharedResult

open Hydra.Controller.SharedRealization

local notation "Token" => ST.Internal.Void IO.RealWorld

private def resolveReceipt (lease : Lease) {admission : Admission}
    (observed : ObservedRealization admission) : IO Hydra.Completion.Authorized.ResolveResult :=
  let receipt : Receipt := ⟨Binding.forDispatch lease.key lease.dispatch,
    observed.bundle.client.store, observed.result.path, observed.result.worker⟩
  lease.pool.store.resolve lease.key lease.dispatch.claimant lease.dispatch.assignment
    (.succeeded (Lean.toJson receipt).compress.toUTF8)

/-- The authority reported a commit or replay for the checked receipt.
Release of that exact assignment then returned either Boolean. -/
public def CompletionCalls (lease : Lease) {admission : Admission}
    (observed : ObservedRealization admission) (s t : Token) : Prop :=
  ∃ observation u changed,
    resolveReceipt lease observed s = .ok observation u ∧
    (observation = .committed ∨ observation = .alreadyCommitted) ∧
    lease.pool.store.release lease.key lease.dispatch.assignment u = .ok changed t

/-- A positive reply requires the matching descriptor and both calls in order. -/
public theorem complete_iff {lease : Lease} {origin : String} {ordinal : Nat}
    {admission : Admission} (observed : ObservedRealization admission) {s t : Token} :
    complete lease origin ordinal admission observed s = .ok true t ↔
      (Publication.describe origin ordinal admission).encode = lease.dispatch.descriptor ∧
        CompletionCalls lease observed s t := by
  unfold complete
  split
  · rename_i admitted
    rw [and_iff_right (beq_iff_eq.mp admitted)]
    exact completed _ _ _ _
  · rename_i denied
    simp only [beq_iff_eq] at denied
    constructor
    · intro h
      cases h
    · exact fun h => (denied h.1).elim

/-- Resolve raised an error, or reported a commit and the exact release raised it. -/
public def CompletionCallError (lease : Lease) {admission : Admission}
    (observed : ObservedRealization admission) (s t : Token) (err : IO.Error) : Prop :=
  resolveReceipt lease observed s = .error err t ∨
    ∃ observation u, resolveReceipt lease observed s = .ok observation u ∧
      (observation = .committed ∨ observation = .alreadyCommitted) ∧
      lease.pool.store.release lease.key lease.dispatch.assignment u = .error err t

/-- After the descriptor check the gateway propagates the exact call error. -/
public theorem complete_error_iff {lease : Lease} {origin : String} {ordinal : Nat}
    {admission : Admission} (observed : ObservedRealization admission) {s t : Token} {err : IO.Error}
    (matched : (Publication.describe origin ordinal admission).encode = lease.dispatch.descriptor) :
    complete lease origin ordinal admission observed s = .error err t ↔
      CompletionCallError lease observed s t err := by
  unfold complete
  split
  · exact completion_error _ _ _ _ _
  · rename_i denied
    exact (denied (beq_iff_eq.mpr matched)).elim

/-- A different work description fails at the guard with the input IO state. -/
public theorem complete_mismatch {lease : Lease} {origin : String} {ordinal : Nat}
    {admission : Admission} (observed : ObservedRealization admission) (s : Token)
    (mismatch : (Publication.describe origin ordinal admission).encode ≠ lease.dispatch.descriptor) :
    ∃ err, complete lease origin ordinal admission observed s = .error err s := by
  unfold complete
  split
  · rename_i matched
    exact (mismatch (beq_iff_eq.mp matched)).elim
  · exact ⟨_, rfl⟩

end Hydra.Web.Jobsets.SharedResult
