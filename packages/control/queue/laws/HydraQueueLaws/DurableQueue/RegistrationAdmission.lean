module

public import HydraQueue.DurableQueue.RegistrationAdmission
public import HydraQueue.DurableQueue.RegistrationPage
public import HydraQueue.DurableQueue.Capacity.Observation
public import HydraFoundationProof.WP
import all HydraQueue.DurableQueue.RegistrationAdmission
public import HydraQueueLaws.DurableQueue.RegistrationPage

namespace Hydra.Controller.DurableQueue

open Hydra.Scheduler (Snapshot)

open Hydra.Completion

open Lean (toJson)
open Hydra.WP Std.WP

namespace RegistrationAdmission

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

local notation "Journal" => GrantProposalJournal.Journal UInt64 UInt64 String

local notation "Observations" => Array (AdmissionLoop.Observation UInt64 UInt64 String)

/-- Successful authority calls carry a successful recheck at the exact
world state preceding the underlying grant. -/
public theorem guardGrant_checked {check : Call → IO Bool} {store : ReservedStore UInt64 UInt64 String Decision Read} {call : Call}
    {s t result}
    (ok : (guardGrant check store).grant call.key call.operation call.request s = .ok result t) :
    ∃ u, check call s = .ok true u ∧
      store.grant call.key call.operation call.request u = .ok result t := by
  unfold guardGrant at ok
  obtain ⟨checked, u, h, rest⟩ := EIO.bind_ok ok
  cases checked
  · simp only [Bool.false_eq_true, ↓reduceIte] at rest
    exact False.elim ((by rw [EIO.bind_throw_eq] at rest; cases rest))
  exact ⟨u, h, rest⟩

public theorem Port.grantedUsing {port : Port} {store : ReservedStore UInt64 UInt64 String Decision Read} {call : Call}
    {s t result}
    (ok : (port.guardedUsing store).grant call.key call.operation call.request s = .ok result t) :
    ∃ u, port.check call s = .ok true u ∧
      store.grant call.key call.operation call.request u = .ok result t :=
  guardGrant_checked (call := call) ok

/-- Successful grants retain the original point check followed by the
fresh eligibility check of that same proposal. -/
public theorem Port.grantedEligible {port : Port} {eligibility : Eligibility}
    {store : ReservedStore UInt64 UInt64 String Decision Read} {call : Call} {s t result}
    (ok : ((port.admission eligibility).guardedUsing store).grant
      call.key call.operation call.request s = .ok result t) :
    ∃ u v, port.check call s = .ok true u ∧ eligibility.allows call u = .ok true v ∧
      store.grant call.key call.operation call.request v = .ok result t := by
  obtain ⟨v, checked, sent⟩ := Port.grantedUsing (call := call) ok
  simp only [admission] at checked
  obtain ⟨valid, u, point, allowed⟩ := EIO.bind_ok checked
  cases valid
  · simp only [Bool.false_eq_true, ↓reduceIte] at allowed
    rw [EIO.pure_eq] at allowed; cases allowed
  exact ⟨u, v, point, allowed, sent⟩

/-- Specialize the grant recheck to ordinary completion. -/
public theorem Port.granted {port : Port} {store : ReservedStore} {call : Call}
    {s t result}
    (ok : (port.guarded store).grant call.key call.operation call.request s = .ok result t) :
    ∃ u, port.check call s = .ok true u ∧
      store.grant call.key call.operation call.request u = .ok result t :=
  Port.grantedUsing (call := call) ok

/-- Preparation receives its exact result only after the first grant
check. A successful check still permits a later denial. -/
public theorem Port.authorized {port : Port} {call : Call} {submit result a b}
    (ok : port.authorize call submit a = .ok (some result) b) :
    call.request.expected = none ∧
    ∃ u, port.check call a = .ok true u ∧ submit u = ⟨result, b⟩ := by
  unfold authorize authorizeUsing at ok
  split at ok
  · rw [EIO.pure_eq] at ok; cases ok
  rename_i first
  obtain ⟨approved, u, valid, done⟩ := EIO.bind_ok ok
  cases approved
  · simp only [Bool.false_eq_true, ↓reduceIte] at done
    rw [EIO.pure_eq] at done; cases done
  simp only [↓reduceIte] at done
  refine ⟨by simpa using first, u, valid, ?_⟩
  cases hsub : submit u with
  | mk res w =>
    rw [EIO.map_of_ok some (a := res) (t := w) (by rw [EIO.lift_BaseIO_eq, hsub])] at done
    cases done
    rfl

end RegistrationAdmission

end Hydra.Controller.DurableQueue
