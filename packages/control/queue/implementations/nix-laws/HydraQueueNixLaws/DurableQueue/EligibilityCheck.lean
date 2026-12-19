module

public import HydraQueue.DurableQueue.RealizationEnrollment
public import HydraQueueNix.DurableQueue.RealizationEligibility
import all HydraNixExecution.LaunchScope
import all HydraQueueNix.DurableQueue.RealizationEligibility
import HydraFoundationProof.WP
public import HydraQueueNixLaws.DurableQueue.RealizationEligibility

/-! A successful planning observation and authorization of the same named
call use the same launch selection, even with different metadata readers. -/

namespace Hydra.Controller.DurableQueue.RealizationEligibility

open Hydra.Agent
open RealizationEnrollment (Citation)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

end

/-- Successful observations at the two policy boundaries. The offered work and
the grant recheck use the same route, selection and metadata source. The two
observations need not return the same graph, or describe a later store view. -/
public theorem Policy.rechecked (policy : Policy) {first : UInt64}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    (realization : ¬call.key.request < first)
    {batch : Hydra.GrantProposal.Call UInt64 UInt64 String → IO Bool}
    {s t u v w z : Token} (opened : policy.forOffers first s = .ok batch t)
    (offered : batch call u = .ok true v) (authorized : policy.allows first call w = .ok true z) :
    ∃ (reader : Resolver) (initial : Selection (policy.withResolver reader) call)
      (final : Selection policy call),
      (policy.withResolver reader).select call = .ok initial ∧
      policy.select call = .ok final ∧
      initial.expected = final.expected ∧ initial.scope = final.scope ∧ initial.source = final.source ∧
      (∃ prepared, reader initial.launch initial.source u = .ok prepared v) ∧
      ∃ prepared, policy.resolve final.launch final.source w = .ok prepared z := by
  unfold Policy.forOffers at opened
  obtain ⟨reader, _, _, h⟩ := bind_ok.mp opened
  rw [pure_apply] at h
  cases h
  obtain ⟨a, selected, seen⟩ := ((policy.withResolver reader).allows_iff realization u v).mp offered
  obtain ⟨b, confirmed, observed⟩ := (policy.allows_iff realization w z).mp authorized
  have same := (Prod.mk.inj (Except.ok.inj (a.decoded.symm.trans b.decoded))).2
  have atOffer := a.matched
  change policy.scopes[(call.request.claimant, a.expected.profile)]? = _ at atOffer
  rw [same, b.matched] at atOffer
  exact ⟨reader, a, b, selected, confirmed, same,
    (Prod.mk.inj (Option.some.inj atOffer.symm)).1,
    (Prod.mk.inj (Option.some.inj atOffer.symm)).2, seen, observed⟩

/-- For a cited registration, the exact-offer check followed by a successful
system check selects the same work named by that citation. The caller must
supply the registration of the actual key and authenticate its evidence. -/
public theorem Policy.cited {first : UInt64} (policy : Policy)
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String} {s t : Token}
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
