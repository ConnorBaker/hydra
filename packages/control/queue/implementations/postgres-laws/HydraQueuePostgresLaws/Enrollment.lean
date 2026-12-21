module

public import HydraQueuePostgres.Enrollment
public import HydraQueuePostgres.RegistrationPage
public import HydraQueuePostgres.RegistrationPage.Cursor
public import HydraQueuePostgres.Cursor
public import HydraQueue.DurableQueue.Capacity.Placements
public import HydraQueue.DurableQueue.EnrollmentPlacements
public import HydraQueue.DurableQueue.RealizationEnrollment
public import HydraQueue.DurableQueue.RegistrationBinding
public import HydraQueue.DurableQueue.RegistrationPage
public import HydraQueue.DurableQueue.RegistrationAdmission
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueue.NamedEvaluationConsumer
public import HydraRegistry.JobsetRunRegistry.Allocation
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraRegistryPostgres.RealizationRegistration
import all HydraQueue.DurableQueue.RealizationEnrollment
import all HydraQueue.DurableQueue.EnrollmentPlacements
public import HydraFoundationProof.WP
import HydraFoundationProof.Distinct
import all HydraQueuePostgres.Enrollment
import all HydraQueuePostgres.RegistrationPage
import all HydraQueuePostgres.RegistrationPage.Cursor
public import HydraQueueLaws.DurableQueue.RegistrationAdmission
public import HydraQueuePostgresLaws.Cursor

open Hydra.Completion Hydra.WP Std.WP

namespace Hydra.Controller.DurableQueue.PostgresEnrollment

open Hydra.Evaluator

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
  cases h : RemoteEvaluationWork.NamedCapacity.interpret call.request.descriptor with
  | error => simp [h, bind, Except.bind] at ok
  | ok d =>
    simp only [h, bind, Except.bind] at ok
    split at ok <;> [cases ok; contradiction]
    exact ⟨rfl, by assumption⟩

/-- Success requires the exact registration, one complete alternative
and both ordered rechecks. A different worker cannot supply the charges. -/
public theorem checked {read : String → IO String} {binding : RegistrationBinding}
    {limits : Array ResourceReservation.Limit} {expected : Entry}
    {id worker : String} {call : Call} {allocation : Option JobsetRunRegistry.Assignment}
    {s t : World}
    (ok : check read binding limits expected id worker call allocation s = .ok true t) :
    ∃ u offers v source w, lookup read call.key allocation s = .ok (some expected) u ∧
      expected.offers limits u = .ok offers v ∧ call.request.expected = none ∧
      (∃ p ∈ offers, p.id = id ∧ p.worker = worker ∧ p.operation = call.operation ∧
        p.claimant = call.request.claimant ∧ p.descriptor = call.request.descriptor) ∧
      binding.observe v = .ok source w ∧ binding.permitted source ∧
      binding.authorize w = .ok binding.expected t := by
  apply Triple.of_ok ok; unfold check; set_option experimental.vcgen true in vcgen
  rename_i valid _ u entry hlookup found offers v decoded hmatch same x verified heq
  cases found; cases heq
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
  have nonempty : offers ≠ #[] := by rintro rfl; simp at member
  obtain ⟨text, json, rows, report, hutf, hparse, hdec_p, hcit, rfl, _⟩ :=
    EnrollmentPlacements.placements_nonempty_realization nonempty placed
  exact ⟨u, text, json, rows, report, found, hutf, hparse, hdec_p, hcit,
    RealizationEnrollment.attributed hcit, fresh, p, member, name, who, op, claimant, exact⟩

/-- A successful evaluation comparison binds the work to this registration
attempt even when the stored placement was supplied explicitly. -/
public theorem checkedEvaluation {read binding limits scope request producer attempt id worker}
    {call : Call} {allocation} {s t}
    (ok : check read binding limits (.evaluation scope request producer attempt) id worker call allocation s
      = .ok true t) :
    ∃ work, evaluationWork call = .ok work ∧ work.attempt = attempt := by
  apply Triple.of_ok ok; unfold check; set_option experimental.vcgen true in vcgen
  have hcompat : compatible (.evaluation scope request producer attempt) call = true := by assumption
  simp only [compatible] at hcompat
  split at hcompat <;> [exact ⟨_, by assumption, of_decide_eq_true hcompat⟩; contradiction]

end Hydra.Controller.DurableQueue.PostgresEnrollment

namespace Hydra.Controller.DurableQueue.PostgresRegistration

/-- The returned page is exactly the shared scheduler read at this turn,
followed by the source and ledger checks at their actual IO states. -/
public theorem checked {read binding limits scopes limit observe allocation found u v}
    (ok : page read binding limits scopes limit observe allocation u = .ok found v) :
    0 < limit ∧ limit ≤ 256 ∧ scopes.toList.Nodup ∧
    ∃ a b source,
      registrationPage observe ((reader read allocation).sources (.named limits) scopes limit) u = .ok found a ∧
      binding.observe a = .ok source b ∧ binding.permitted source ∧
      binding.authorize b = .ok binding.expected v := by
  apply Triple.of_ok ok; unfold page; set_option experimental.vcgen true in vcgen
  · grind
  · grind
  · exact (Array.allDistinct_eq_true_iff_nodup _).mp (by grind)
  · subst_vars
    obtain ⟨source, b, seen, allowed, authorized⟩ := RegistrationBinding.verified (by assumption)
    exact ⟨_, _, _, by assumption, seen, allowed, authorized⟩

namespace Cursor

open Hydra.Completion.ResourceReservedPostgres
open Lean (Json FromJson ToJson fromJson? toJson)

local notation "Tx" => Hydra.Sql.Postgres.Transaction

/-- Equal accepted keys fix both authorized histories, sorted roster,
realization interval and activation, even across process restarts. -/
public theorem Scope.same {a b : Scope} (ha : a.valid) (hb : b.valid)
    (key : a.key = b.key) : a.identity = b.identity := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  exact Option.some.inj (ha.2.symm.trans ((congrArg (fun k => (decodeIdentity k).toOption) key).trans hb.2))

/-- A previously installed valid scope cannot be reopened as an unbound
roster or under a different managed admission policy using the same key. -/
public theorem Scope.same_policy {a b : Scope} (ha : a.valid) (hb : b.valid)
    (key : a.key = b.key) : a.policy = b.policy :=
  congrArg Identity.policy? (Scope.same ha hb key)

/-- Equal valid row keys force the same physical source order and
registration origins. The last column is always the realization source. -/
public theorem Scope.roster {a b : Scope} (ha : a.valid) (hb : b.valid)
    (key : a.key = b.key) :
    a.scopes.qsort (· < ·) = b.scopes.qsort (· < ·) ∧
    a.binding.expected = b.binding.expected ∧ a.binding.pinned = b.binding.pinned ∧
    a.scopes.size = b.scopes.size := by
  have h := Scope.same ha hb key
  simp only [identity, Identity.mk.injEq] at h
  obtain ⟨_, _, _, sorted, _, _, _, _, pin, _⟩ := h
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at ha hb
  refine ⟨sorted, ?_, pin, ha.1.2.symm.trans ((congrArg Array.size sorted).trans hb.1.2)⟩
  generalize a.binding.expected = x at *; generalize b.binding.expected = y at *
  rcases x with ⟨⟨_, _⟩, _⟩; rcases y with ⟨⟨_, _⟩, _⟩; simp_all

/-- A decoded position and its cuts have precisely one column for each
scope and one for realization, with an in-range next source. -/
public theorem width {s : Scope} {text position} (ok : decode s text = .ok position) :
    position.after.size = s.scopes.size + 1 ∧ position.nextSource < s.scopes.size + 1 ∧
    ∃ cuts, position.through = some cuts ∧ cuts.size = s.scopes.size + 1 := by
  unfold decode at ok; simp only [bind, Except.bind] at ok
  repeat' first | split at ok | contradiction
  rename_i cuts found check
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at check
  cases ok; exact ⟨check.1.1.1.2, check.1.2, cuts, found, check.1.1.2⟩

section
set_option experimental.vcgen true

/-- The planner sees only the unwrapped marker, but its callback still
compares the original scoped predecessor at the captured revision. -/
public theorem observed {tx : Tx} {s : Scope} {cursor : WindowCursor} {u v : World}
    (ok : observe tx s u = .ok cursor v) :
    ∃ sql reply revision saved,
      PostgresCursor.statement s.cursor = .ok sql ∧ tx sql true u = .ok reply v ∧
      PostgresCursor.snapshot s.cursor reply = .ok (revision, saved.after) ∧
      saved.after.mapM (unpack s) = .ok cursor.after ∧
      saved.advance = PostgresCursor.advance tx s.cursor revision saved.after ∧
      cursor.advance = advance s saved := by
  apply Triple.of_ok ok; unfold observe; vcgen
  rename_i hcur hv; cases hcur; cases hv
  obtain ⟨sql, reply, revision, formed, sent, decoded, bound⟩ := PostgresCursor.observed (by assumption)
  exact ⟨sql, reply, revision, _, formed, sent, decoded, by assumption, bound, rfl⟩

/-- Both responses of the comparison require a successful recheck
and a matching reply for the exact revision and enveloped marker. -/
public theorem compared {tx : Tx} {s : Scope} {cursor : WindowCursor} {u v a b : World}
    {next : String} {won : Bool}
    (ok : observe tx s u = .ok cursor v)
    (result : cursor.advance next a = .ok won b) :
    ∃ query response revision before source x y sql,
      PostgresCursor.statement s.cursor = .ok query ∧ tx query true u = .ok response v ∧
      PostgresCursor.snapshot s.cursor response = .ok (revision, before) ∧
      s.binding.observe a = .ok source x ∧ s.binding.permitted source ∧
      s.binding.authorize x = .ok s.binding.expected y ∧
      PostgresCursor.update s.cursor revision before (envelope s next) = .ok sql ∧
      tx sql false y = .ok (if won then "advanced" else "lost") b := by
  obtain ⟨query, response, revision, saved, formed, sent, decoded, _, bound, callback⟩ := observed ok
  rw [callback] at result
  apply Triple.of_ok result; unfold advance; vcgen
  rename_i hwon hb; cases hwon; cases hb; rename_i y hver hmov
  obtain ⟨source, x, seen, allowed, authorized⟩ := RegistrationBinding.verified hver
  rw [bound] at hmov
  obtain ⟨sql, update, ack⟩ := PostgresCursor.advanced hmov
  exact ⟨query, response, revision, saved.after, source, x, y, sql, formed, sent, decoded,
    seen, allowed, authorized, update, ack⟩

end

end Cursor

end Hydra.Controller.DurableQueue.PostgresRegistration
