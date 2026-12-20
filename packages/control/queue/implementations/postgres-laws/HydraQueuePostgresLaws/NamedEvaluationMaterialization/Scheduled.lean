module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraCompletionPostgres.ResourceReserved.Decision
public import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm
public import HydraCompletionPostgresLaws.ResourceReserved.Decision

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled

open Hydra.WP

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
  Hydra.WP Std.WP

open RealizationHandoff (SelectedIntent)

open ManagedWarm (Ledger Link)

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

local notation "Registry" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray

local notation "Run" => JobsetRunRegistry.Run ByteArray ByteArray

section
set_option experimental.vcgen true

/-- A successful comparison used the exact scope and token and retained
the full registration. The source must authenticate its point lookup. -/
public theorem lookedUp {e : Ledger} {trigger s run t}
    (ok : lookup e trigger s = .ok run t) :
    run = trigger.run ∧ ∃ source u, registry e s = .ok source u ∧
      source.lookup trigger.scope.toUTF8 trigger.token u = .ok (some run) t := by
  apply Triple.of_ok ok
  unfold lookup
  vcgen
  all_goals try (exfalso; grind)
  · subst_vars
    rename_i r hfields _
    cases r
    rw [show trigger.run = ⟨trigger.run.request, trigger.run.binding, trigger.run.attempt⟩ from rfl]
    simp_all
  · exact ⟨_, _, by assumption, by grind⟩

/-- A successful placement binding decode recovered UTF-8 text, JSON and a single placement. -/
public theorem decodedPlacement {binding : ByteArray} {json enrolled}
    (ok : decodePlacement binding = .ok (json, enrolled)) :
    ∃ text, String.fromUTF8? binding = some text ∧ Lean.Json.parse text = .ok json ∧
      EvaluationEnrollment.Schedule.decode json = .ok (.single enrolled) := by
  unfold decodePlacement at ok; dsimp only [Bind.bind, Except.bind] at ok
  repeat' first | split at ok | contradiction
  cases ok; exact ⟨_, by assumption, by assumption, by assumption⟩

/-- A successful placement lookup checked the exact trigger, decoded its single
placement and matched it against the requested placement. -/
public theorem lookedUpPlacement {e : Ledger} {scope : String} {token : ByteArray}
    {placement : EvaluationEnrollment.Placement} {s run registration t}
    (ok : lookupPlacement e scope token placement s = .ok (run, registration) t) :
    ∃ reg u text enrolled,
      registry e s = .ok reg u ∧
      reg.lookup scope.toUTF8 token u = .ok (some run) t ∧
      String.fromUTF8? run.binding = some text ∧ Lean.Json.parse text = .ok registration ∧
      EvaluationEnrollment.Schedule.decode registration = .ok (.single enrolled) ∧
      (Lean.toJson enrolled == Lean.toJson placement) = true := by
  apply Triple.of_ok ok; unfold lookupPlacement; vcgen
  subst_vars
  obtain ⟨hrun, hreg⟩ := Prod.mk.inj (by assumption : (_, _) = (run, _))
  subst hrun hreg
  obtain ⟨text, h1, h2, h3⟩ := decodedPlacement (by assumption)
  exact ⟨_, _, text, _, by assumption, by assumption, h1, h2, h3, by assumption⟩

private theorem offered {l : ManagedWarm.Transfer grouped} {scope run s offer t}
    (ok : offerFor l scope run s = .ok offer t) :
    ∃ u, (PostgresEnrollment.Entry.evaluation scope.toUTF8 run.request run.binding run.attempt).offers
      l.evaluator.config.limits u = .ok #[offer] t := by
  apply Triple.of_ok ok
  unfold offerFor
  vcgen
  rename_i hlist heq htok
  subst htok
  rw [heq] at hlist
  have eq := Array.toList_inj.mp (hlist : offers.toList = (#[_]).toList)
  subst eq
  exact ⟨_, by assumption⟩

/-- The caller cannot substitute a launch, generation or parent after
the trigger comparison. The exact registration is the expectation. -/
public theorem proposedAt {l : ManagedWarm.Transfer grouped} {trigger} {id : JournalAuthority.Id} {claimant}
    {s call original t} (ok : proposalAt l trigger id claimant s = .ok (call, original) t) :
    let run := trigger.run
    (call.request.claimant = claimant ∧ ∃ work, PostgresEnrollment.evaluationWork call = .ok work ∧
      work.authority = id.val ∧ work.authority = l.rule.authority ∧ work.profile = l.rule.profile) ∧
    (∃ u, lookup l.evaluator trigger s = .ok run u) ∧
    ∃ offer v w, original.entry.offers l.evaluator.config.limits v = .ok #[offer] w ∧
      call = ⟨⟨run.attempt.invocation, run.attempt.number⟩, offer.operation,
        ⟨offer.claimant, none, offer.descriptor⟩⟩ ∧
      original = ⟨.evaluation trigger.scope.toUTF8 run.request run.binding run.attempt,
        offer.id, offer.worker⟩ := by
  apply Triple.of_ok ok
  unfold proposalAt
  vcgen
  all_goals try (exfalso; grind)
  · simp only [Bool.and_eq_true, beq_iff_eq] at *
    grind
  · obtain ⟨hcall, _⟩ := Prod.mk.inj (by assumption : (_, _) = (_, original))
    simp only [Bool.and_eq_true, beq_iff_eq] at *
    rw [← hcall]
    exact ⟨_, by assumption, by grind, by grind, by grind⟩
  · obtain ⟨same, _⟩ := lookedUp (by assumption)
    subst same
    exact ⟨_, by assumption⟩
  · obtain ⟨_, _⟩ := Prod.mk.inj (by assumption : (_, _) = (_, original))
    obtain ⟨same, _⟩ := lookedUp (by assumption)
    subst same
    obtain ⟨_, seen⟩ := offered (by assumption)
    subst_vars
    exact ⟨_, _, _, seen, rfl, rfl⟩

/-- The caller cannot substitute a launch, generation or parent after
the trigger comparison. The exact registration is the expectation. -/
public theorem proposed {l : ManagedWarm.Transfer grouped} {trigger} {id : JournalAuthority.Id} {route : Protected ε id}
    {s call original t} (ok : proposal l trigger route s = .ok (call, original) t) :
    let run := trigger.run
    (∃ u, lookup l.evaluator trigger s = .ok run u) ∧
    ∃ offer v w, original.entry.offers l.evaluator.config.limits v = .ok #[offer] w ∧
      call = ⟨⟨run.attempt.invocation, run.attempt.number⟩, offer.operation,
        ⟨offer.claimant, none, offer.descriptor⟩⟩ ∧
      original = ⟨.evaluation trigger.scope.toUTF8 run.request run.binding run.attempt,
        offer.id, offer.worker⟩ :=
  (proposedAt ok).2

/-- A positive observation uses the exact proposal derived from this trigger,
the corresponding original winner and the independently retained enrollment. -/
public theorem observed {l : ManagedWarm.Transfer grouped} {trigger} {id : JournalAuthority.Id} {route : Protected ε id}
    {s grant t} (ok : observe l trigger route s = .ok (some grant) t) :
    let e := l.evaluator
    let c := e.config
    grant.authority = id.val ∧ grant.assignment = 0 ∧
    ∃ original u view v, proposal l trigger route s = .ok (grant.call, original) u ∧
      ResourceReservedPostgres.Decision.read
        (PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer c))
        c.pin c.pool c.limits grant.call .ordinary u = .ok view v ∧
      view.receipt = some (.recorded (.granted 0)) ∧
      view.winner.map (·.row.call) = some grant.call ∧
      PostgresAdmission.Identity.recover e.source e.writer c grant.call v = .ok (some original) t := by
  apply Triple.of_ok ok
  unfold observe
  vcgen
  all_goals try (exfalso; grind)
  · grind
  · grind
  · subst_vars
    rename_i hrecov hcond hgrant
    obtain ⟨rfl⟩ := Option.some.inj hgrant
    obtain ⟨hrec, hwin, rfl⟩ := hcond
    exact ⟨_, _, _, _, by assumption, by assumption, hrec, hwin, hrecov⟩

/-- One successful delivery contains an observation and the managed transfer
for exactly that same grant and protected route. -/
public theorem delivered {l : Link} {render trigger} {id : JournalAuthority.Id} {route : Protected ε id}
    {s result t} (ok : deliver l render trigger route s = .ok result t) :
    ∃ grant u, observe l trigger route s = .ok (some grant) u ∧
      ManagedWarm.deliver l render grant route u = .ok result t := by
  apply Triple.of_ok ok
  unfold deliver
  vcgen
  subst_vars
  exact ⟨_, _, by assumption, by assumption⟩

end

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled
