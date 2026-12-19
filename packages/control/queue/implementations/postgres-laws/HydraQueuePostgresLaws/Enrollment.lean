module

public import HydraQueuePostgres.Enrollment
public import HydraQueue.DurableQueue.Capacity.Placements
public import HydraQueue.DurableQueue.EnrollmentPlacements
public import HydraQueue.DurableQueue.RealizationEnrollment
public import HydraQueue.DurableQueue.RegistrationBinding
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueue.NamedEvaluationConsumer
public import HydraRegistry.JobsetRunRegistry.Allocation
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraRegistryPostgres.RealizationRegistration
import all HydraQueue.DurableQueue.RealizationEnrollment
import all HydraQueue.DurableQueue.EnrollmentPlacements
import HydraFoundationProof.WP
import all HydraQueuePostgres.Enrollment
public import HydraQueueLaws.DurableQueue.RegistrationBinding

namespace Hydra.Controller.DurableQueue.PostgresEnrollment

open Hydra.Completion Hydra.Evaluator Hydra.WP Std.WP

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

local notation "Offer" => LiveAdmission.Placement UInt64 UInt64 String

/-- Successful interpretation fixes both components of the work attempt. -/
public theorem identified {call : Call} {work}
    (ok : evaluationWork call = .ok work) :
    RemoteEvaluationWork.NamedCapacity.interpret call.request.descriptor = .ok work ∧
    0 < call.key.request ∧ call.key.request ≤ lastEvaluation ∧
    call.key.generation = 0 ∧ call.request.expected = none ∧
    work.attempt.invocation = call.key.request ∧ work.attempt.number = call.key.generation := by
  unfold evaluationWork at ok
  cases parsed : RemoteEvaluationWork.NamedCapacity.interpret call.request.descriptor with
  | error _ => rw [parsed] at ok; contradiction
  | ok d =>
    rw [parsed] at ok
    simp only [bind, Except.bind] at ok
    split at ok
    · cases ok; exact ⟨rfl, by assumption⟩
    · contradiction

/-- Success requires the exact registration, one complete alternative
and both ordered rechecks. A different worker cannot supply the charges. -/
public theorem checked {read : String → IO String} {binding : RegistrationBinding}
    {limits : Array ResourceReservation.Limit} {expected : Entry}
    {id worker : String} {call : Call} {allocation : Option JobsetRunRegistry.Assignment}
    {s t : ST.Internal.Void IO.RealWorld}
    (ok : check read binding limits expected id worker call allocation s = .ok true t) :
    ∃ u offers v source w, lookup read call.key allocation s = .ok (some expected) u ∧
      expected.offers limits u = .ok offers v ∧ call.request.expected = none ∧
      (∃ p ∈ offers, p.id = id ∧ p.worker = worker ∧ p.operation = call.operation ∧
        p.claimant = call.request.claimant ∧ p.descriptor = call.request.descriptor) ∧
      binding.observe v = .ok source w ∧ binding.permitted source ∧
      binding.authorize w = .ok binding.expected t := by
  apply Triple.of_ok ok
  unfold check
  set_option experimental.vcgen true in vcgen
  rename_i valid _ u entry hlookup found offers v decoded hmatch same x verified heq
  cases found
  cases heq
  obtain ⟨source, w, observed, permitted, authorized⟩ := binding.verified verified
  simp only [matchesOffer, hasExactOffer, Bool.and_eq_true, Option.isNone_iff_eq_none,
    Array.any_eq_true, beq_iff_eq] at hmatch
  obtain ⟨initial, i, hi, ⟨op, who⟩, desc⟩ := hmatch
  obtain ⟨member, accepted⟩ := Array.mem_filter.mp (Array.getElem_mem hi)
  simp only [Bool.and_eq_true, beq_iff_eq] at accepted
  exact ⟨entry, offers, v, source, w, hlookup, decoded, initial,
    ⟨_, member, accepted.1, accepted.2, op, who, desc⟩, observed, permitted, authorized⟩

/-- Follow the actual named realization check through its by-key read
and placement decoder. The same evidence supplies the accepted placement
and any independent producer comparison, before the ledger recheck. -/
public theorem checkedRealization {read binding limits intent id worker}
    {call : Call} {allocation} {s t}
    (ok : check read binding limits (.realization intent) id worker call allocation s = .ok true t) :
    ∃ u text json rows report,
      lookup read call.key allocation s = .ok (some (.realization intent)) u ∧
      String.fromUTF8? intent.evidence = some text ∧ Lean.Json.parse text = .ok json ∧
      (Capacity.Mode.named limits).decodePlacements json = .ok rows ∧
      RealizationEnrollment.citation json = .ok report ∧ RealizationEnrollment.Attributed json ∧
      call.request.expected = none ∧
      ∃ p ∈ RealizationEnrollment.filter intent report rows,
        p.id = id ∧ p.worker = worker ∧ p.operation = call.operation ∧
        p.claimant = call.request.claimant ∧ p.descriptor = call.request.descriptor := by
  obtain ⟨u, offers, v, _, _, found, placed, fresh, ⟨p, member, name, who, op, claimant, exact⟩, _⟩ :=
    checked ok
  apply Triple.of_ok placed
  unfold Entry.offers placements
  set_option experimental.vcgen true in vcgen
  · rename_i decoded res hdec heq _
    cases heq
    dsimp only [decoded] at hdec
    cases hutf : String.fromUTF8? intent.evidence <;> rw [hutf] at hdec
    · cases hdec
    · rename_i text
      cases hparse : Lean.Json.parse text <;> simp only [hparse, bind, Except.bind] at hdec
      · cases hdec
      · rename_i json
        cases hobj : json.getObj? <;> simp only [hobj] at hdec
        · cases hdec
        · rename_i fields
          cases hjoint : (fields.contains "jointReport" ||
              (some intent).any (isJointSelection ·.origin.selection)) <;>
            simp only [hjoint, Bool.false_eq_true, ↓reduceIte] at hdec
          · cases hdec_p : (Capacity.Mode.named limits).decodePlacements json <;>
              simp only [hdec_p, Option.elim] at hdec
            · cases hdec
            · rename_i rows
              cases hcit : RealizationEnrollment.citation json <;>
                simp only [hcit, pure, Except.pure, Except.ok.injEq] at hdec
              · cases hdec
              · rename_i report
                cases hdec
                exact ⟨u, text, json, rows, report, found, rfl, hparse, hdec_p, hcit,
                  RealizationEnrollment.attributed hcit, fresh, p, member, name, who, op, claimant, exact⟩
          · cases hdec
            simp at member
  · rename_i hnil _
    cases hnil
    simp at member

/-- A successful evaluation comparison binds the work to this registration
attempt even when the stored placement was supplied explicitly. -/
public theorem checkedEvaluation {read binding limits scope request producer attempt id worker}
    {call : Call} {allocation} {s t}
    (ok : check read binding limits (.evaluation scope request producer attempt) id worker call allocation s
      = .ok true t) :
    ∃ work, evaluationWork call = .ok work ∧ work.attempt = attempt := by
  apply Triple.of_ok ok
  unfold check
  set_option experimental.vcgen true in vcgen
  have hcompat : compatible (.evaluation scope request producer attempt) call = true := by assumption
  simp only [compatible] at hcompat
  split at hcompat
  · exact ⟨_, by assumption, of_decide_eq_true hcompat⟩
  · contradiction

end Hydra.Controller.DurableQueue.PostgresEnrollment
