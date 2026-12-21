module

public import HydraQueue.DurableQueue.RealizationEnrollment
public import HydraQueueNix.DurableQueue.RealizationEligibility
public import HydraQueueNix.DurableQueue.RealizationEligibility.Config
public import HydraQueueNix.DurableQueue.RealizationEligibility.Registration
public import HydraAdmission.AdmissionLoop
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraWorker.LaunchDescriptor.Core
public import HydraFoundationProof.WP
public import HydraAdmissionLaws.LiveAdmission
public import HydraQueueLaws.DurableQueue.RegistrationAdmission
public import HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging
import all HydraNixExecution.LaunchScope
import all HydraQueueNix.DurableQueue.RealizationEligibility
import all HydraQueueNix.DurableQueue.RealizationEligibility.Config
import all HydraQueueNix.DurableQueue.RealizationEligibility.Registration
import all HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraWorker.LaunchDescriptor.Core
import HydraCompletionApi.ResourceReservation.Json
import Batteries.Data.Except

/-! Laws for realization eligibility selection, resolver checks, and policy rechecks. -/

namespace Hydra.Controller.DurableQueue.RealizationEligibility

open Hydra.Agent
open Lean (Json)
open Hydra.GrantProposal (Call)
open RealizationEnrollment (Citation)
open Hydra.WP Std.WP

public theorem same_selection {descriptor work : String} {actual expected : LaunchDescriptor.Expected}
    {scope : LaunchScope.Scope} {launch : LaunchScope.Launch scope actual}
    (binding : LaunchDescriptor.NamedCapacity.interpret descriptor = .ok (work, expected))
    (resolved : LaunchScope.resolve scope work = .ok ⟨actual, launch⟩) : actual = expected := by
  have decoded := LaunchScope.resolve_exact resolved
  unfold LaunchDescriptor.NamedCapacity.interpret at binding
  cases h : Hydra.Completion.ResourceReservation.Binding.decode descriptor <;>
    simp [h, Bind.bind, Except.bind] at binding
  rename_i grant
  cases g : LaunchDescriptor.decode grant.work <;>
    simp [g] at binding
  rename_i value
  cases value <;> simp [Pure.pure, Except.pure] at binding
  obtain ⟨rfl, rfl⟩ := binding
  rw [g] at decoded
  exact (LaunchDescriptor.Descriptor.exact.inj (Except.ok.inj decoded)).symm

private theorem withheld_false (call : Call UInt64 UInt64 String) (s : World) :
    (withheld call s).val = false := by
  cases h : withheld call s with
  | mk a t =>
    dsimp only
    apply Triple.of_BaseIO h
    unfold withheld
    set_option experimental.vcgen true in vcgen <;> grind

/-- For a realization, the check succeeds exactly when this call selects a
scope and the configured resolver on that scope returns a supported system. -/
public theorem Policy.allows_iff (policy : Policy) {first : UInt64}
    {call : Call UInt64 UInt64 String} (realization : ¬call.key.request < first) (s t : World) :
    policy.allows first call s = .ok true t ↔
    ∃ selected : Selection policy call, policy.select call = .ok selected ∧
      ∃ prepared, policy.resolve selected.launch selected.source s = .ok prepared t := by
  unfold Policy.allows
  simp only [realization, ↓reduceIte]
  cases chosen : policy.select call with
  | error reason => simp [EIO.lift_BaseIO_eq, withheld_false]
  | ok selected =>
    simp only [Except.ok.injEq, exists_eq_left']
    cases observed : policy.resolve selected.launch selected.source s with
    | ok prepared u =>
      simp [EIO.bind_eq, EIO.lift_BaseIO_eq, EIO.toBaseIO_eq_ok.mpr observed, EIO.pure_eq]
    | error reason u =>
      simp [EIO.bind_eq, EIO.lift_BaseIO_eq, EIO.toBaseIO_eq_error.mpr observed, withheld_false]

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

section
set_option experimental.vcgen true

/-- Successful observations at the two policy boundaries. The offered work and
the grant recheck use the same route, selection and metadata source. The two
observations need not return the same graph, or describe a later store view. -/
public theorem Policy.rechecked (policy : Policy) {first : UInt64}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    (realization : ¬call.key.request < first)
    {batch : Hydra.GrantProposal.Call UInt64 UInt64 String → IO Bool}
    {s t u v w z : World} (opened : policy.forOffers first s = .ok batch t)
    (offered : batch call u = .ok true v) (authorized : policy.allows first call w = .ok true z) :
    ∃ (reader : Resolver) (initial : Selection (policy.withResolver reader) call)
      (final : Selection policy call),
      (policy.withResolver reader).select call = .ok initial ∧
      policy.select call = .ok final ∧
      initial.expected = final.expected ∧ initial.scope = final.scope ∧ initial.source = final.source ∧
      (∃ prepared, reader initial.launch initial.source u = .ok prepared v) ∧
      ∃ prepared, policy.resolve final.launch final.source w = .ok prepared z := by
  have ⟨reader, hBatch⟩ : ∃ reader, batch = (policy.withResolver reader).allows first := by
    apply Triple.of_ok opened
    unfold Policy.forOffers
    vcgen
    subst_vars
    exact ⟨_, rfl⟩
  subst hBatch
  obtain ⟨a, selected, seen⟩ := ((policy.withResolver reader).allows_iff realization u v).mp offered
  obtain ⟨b, confirmed, observed⟩ := (policy.allows_iff realization w z).mp authorized
  have same := (Prod.mk.inj (Except.ok.inj (a.decoded.symm.trans b.decoded))).2
  have atOffer := a.matched
  change policy.scopes[(call.request.claimant, a.expected.profile)]? = _ at atOffer
  rw [same, b.matched] at atOffer
  exact ⟨reader, a, b, selected, confirmed, same,
    (Prod.mk.inj (Option.some.inj atOffer.symm)).1,
    (Prod.mk.inj (Option.some.inj atOffer.symm)).2, seen, observed⟩

end

/-- For a cited registration, the exact-offer check followed by a successful
system check selects the same work named by that citation. The caller must
supply the registration of the actual key and authenticate its evidence. -/
public theorem Policy.cited {first : UInt64} (policy : Policy)
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String} {s t : World}
    {intent : RealizationHandoff.SelectedIntent} {report : Citation}
    {offers : Array (LiveAdmission.Placement UInt64 UInt64 String)}
    (realization : ¬call.key.request < first)
    (enrolled : hasExactOffer (RealizationEnrollment.filter intent (some report) offers) call = true)
    (authorized : policy.allows first call s = .ok true t) :
    ∃ selected : Selection policy call, policy.select call = .ok selected ∧
      (∃ prepared, policy.resolve selected.launch selected.source s = .ok prepared t) ∧
      selected.expected.outputName = intent.origin.selection ∧
      selected.expected.derivationPath = report.derivation ∧
      selected.scope.origin.store = report.originStore ∧
      report.outputs.filter (·.1 == intent.origin.selection) =
        #[(intent.origin.selection, selected.expected.outputPath)] := by
  obtain ⟨_, _, _, _, decoded, _, _, selection, output, derivation, origin, paths⟩ :=
    (RealizationEnrollment.exact_offer_iff _ _ _ _).mp enrolled
  obtain ⟨selected, found, checked⟩ := (policy.allows_iff realization s t).mp authorized
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (decoded.symm.trans selected.decoded))
  have name := output.symm.trans selection
  refine ⟨selected, found, checked, name, derivation.symm,
    Option.some.inj (selected.launch.route.2.1.symm.trans origin), ?_⟩
  rwa [← name]

end Hydra.Controller.DurableQueue.RealizationEligibility
