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

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : World) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : World} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem lift_base_ok {ε α : Type} {x : BaseIO α} {a : α} {s t : World} :
    (x : EIO ε α) s = .ok a t ↔ x s = ⟨a, t⟩ := by
  constructor
  · intro h
    cases hx : x s with
    | mk b u =>
      have : (x : EIO ε α) s = .ok b u := by
        apply Triple.ok_of
        vcgen <;> grind
      rw [this] at h
      cases h
      rfl
  · intro h
    apply Triple.ok_of
    vcgen <;> grind

private theorem map_lift_base_ok {ε α β : Type} {f : α → β} {x : BaseIO α} {y : β} {s t : World} :
    (f <$> (x : EIO ε α)) s = .ok y t ↔ ∃ a, x s = ⟨a, t⟩ ∧ f a = y := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, hx, rfl⟩
    apply Triple.ok_of
    vcgen <;> grind

private theorem throw_bind_ne_ok {ε α β : Type} {e : ε} {f : α → EIO ε β} {b : β} {s t : World} :
    (throw e >>= f) s = .ok b t → False := by
  intro h
  apply Triple.of_ok h
  vcgen

end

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
  obtain ⟨checked, u, h, rest⟩ := bind_ok.mp ok
  cases checked
  · simp only [Bool.false_eq_true, ↓reduceIte] at rest
    exact False.elim (throw_bind_ne_ok rest)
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
  obtain ⟨valid, u, point, allowed⟩ := bind_ok.mp checked
  cases valid
  · simp only [Bool.false_eq_true, ↓reduceIte] at allowed
    rw [pure_apply] at allowed; cases allowed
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
  · rw [pure_apply] at ok; cases ok
  rename_i first
  obtain ⟨approved, u, valid, done⟩ := bind_ok.mp ok
  cases approved
  · simp only [Bool.false_eq_true, ↓reduceIte] at done
    rw [pure_apply] at done; cases done
  simp only [↓reduceIte] at done
  refine ⟨by simpa using first, u, valid, ?_⟩
  obtain ⟨res, hsub, hsome⟩ := map_lift_base_ok.mp done
  cases hsome
  exact hsub

end RegistrationAdmission

end Hydra.Controller.DurableQueue
