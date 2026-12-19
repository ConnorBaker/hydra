module

public import HydraQueueNix.DurableQueue.RealizationEligibility
public import HydraQueueNix.DurableQueue.RealizationEligibility.Config
import all HydraQueueNix.DurableQueue.RealizationEligibility.Config
public import HydraQueueNix.DurableQueue.RealizationEligibility.Registration
import all HydraQueueNix.DurableQueue.RealizationEligibility.Registration
public import HydraAdmission.AdmissionLoop
public import HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraWorker.LaunchDescriptor.Core
import all HydraCompletionApi.ResourceReservation.Json
import all Batteries.Data.Except
import HydraFoundationProof.WP
import all HydraQueueNix.DurableQueue.RealizationEligibility
public import HydraAdmissionLaws.AdmissionLoop
public import HydraQueueLaws.DurableQueue.RegistrationAdmission
public import HydraNixExecutionLaws.LaunchScope

namespace Hydra.Controller.DurableQueue.RealizationEligibility

open Hydra.Agent

open Lean (Json)

open Hydra.GrantProposal (Call)
open Hydra.WP Std.WP

public theorem same_selection {descriptor work : String} {actual expected : LaunchDescriptor.Expected}
    {scope : LaunchScope.Scope} {launch : LaunchScope.Launch scope actual}
    (binding : LaunchDescriptor.NamedCapacity.interpret descriptor = .ok (work, expected))
    (resolved : LaunchScope.resolve scope work = .ok ⟨actual, launch⟩) : actual = expected := by
  have decoded := LaunchScope.resolve_exact resolved
  unfold LaunchDescriptor.NamedCapacity.interpret at binding
  cases h : Hydra.Completion.ResourceReservation.Binding.decode descriptor with
  | error => simp [h, Bind.bind, Except.bind] at binding
  | ok grant =>
    cases g : LaunchDescriptor.decode grant.work with
    | error => simp [h, g, Bind.bind, Except.bind] at binding
    | ok value =>
      cases value with
      | legacy => simp [h, g, Bind.bind, Except.bind] at binding
      | exact retained =>
        simp [h, g, Bind.bind, Except.bind, Pure.pure, Except.pure] at binding
        obtain ⟨rfl, rfl⟩ := binding
        rw [g] at decoded
        exact (LaunchDescriptor.Descriptor.exact.inj (Except.ok.inj decoded)).symm

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem lift_bind {α β : Type} (x : BaseIO α) (f : α → IO β) (s : Token) :
    ((liftM x : IO α) >>= f) s = f (x s).val (x s).state := by
  cases hx : x s with
  | mk a u =>
    have h : (liftM x : IO α) s = .ok a u := by
      apply Triple.ok_of
      vcgen <;> grind
    rw [EIO.bind_of_ok _ h]

private theorem pure_run {α : Type} (a : α) (s : Token) :
    (pure a : IO α) s = .ok a s := by
  apply Triple.ok_of
  vcgen

private theorem lifted {α : Type} (x : BaseIO α) (s : Token) :
    (liftM x : IO α) s = .ok (x s).val (x s).state := by
  cases hx : x s with
  | mk a u =>
    apply Triple.ok_of
    vcgen <;> grind

private theorem withheld_false (call : Call UInt64 UInt64 String) (s : Token) :
    (withheld call s).val = false := by
  cases h : withheld call s with
  | mk a t =>
    dsimp only
    apply Triple.of_BaseIO h
    unfold withheld
    vcgen <;> grind

end

/-- For a realization, the check succeeds exactly when this call selects a
scope and the configured resolver on that scope returns a supported system. -/
public theorem Policy.allows_iff (policy : Policy) {first : UInt64}
    {call : Call UInt64 UInt64 String} (realization : ¬call.key.request < first) (s t : Token) :
    policy.allows first call s = .ok true t ↔
    ∃ selected : Selection policy call, policy.select call = .ok selected ∧
      ∃ prepared, policy.resolve selected.launch selected.source s = .ok prepared t := by
  unfold Policy.allows
  simp only [realization, ↓reduceIte]
  cases chosen : policy.select call with
  | error reason => simp [lifted, withheld_false]
  | ok selected =>
    simp only [Except.ok.injEq, exists_eq_left']
    cases observed : policy.resolve selected.launch selected.source s with
    | ok prepared u =>
      simp [lift_bind, EIO.toBaseIO_eq_ok.mpr observed, pure_run]
    | error reason u =>
      simp [lift_bind, lifted, EIO.toBaseIO_eq_error.mpr observed, withheld_false]

/-- In the managed service the post-reserve check selects the exact call
and observes its derivation before invoking the guarded grant. The resolver
returns evidence at the configured metadata client. The worker checks Start. -/
public theorem Managed.granted {m : Managed} {port : RegistrationAdmission.Port}
    {store : Hydra.Completion.ReservedStore UInt64 UInt64 String Decision Read}
    {call : Call UInt64 UInt64 String} {s t result}
    (ok : ((port.admission m.eligibility).guardedUsing store).grant
      call.key call.operation call.request s = .ok result t) :
    ∃ u v, ∃ selected : Selection m.policy call, ∃ prepared, port.check call s = .ok true u ∧
      m.policy.select call = .ok selected ∧
      m.policy.resolve selected.launch selected.source u = .ok prepared v ∧
      store.grant call.key call.operation call.request v = .ok result t := by
  obtain ⟨u, v, checked, allowed, grant⟩ := RegistrationAdmission.Port.grantedEligible (call := call) ok
  obtain ⟨selected, found, prepared, observed⟩ :=
    (m.policy.allows_iff (call := call) (first := 0) (by simp [UInt64.lt_iff_toNat_lt]) u v).mp allowed
  exact ⟨u, v, selected, prepared, checked, found, observed, grant⟩

end Hydra.Controller.DurableQueue.RealizationEligibility
