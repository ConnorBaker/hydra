module

public import HydraQueuePostgres.NamedEvaluationConsumer
public import HydraQueuePostgres.NamedEvaluationConsumer.Policy
public import HydraQueuePostgres.HeldRound.Cursor
import all HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraQueue.NamedEvaluationConsumer
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationConsumer
import all HydraQueuePostgres.NamedEvaluationConsumer.Policy
public import HydraQueuePostgresLaws.HeldRound
public import HydraQueuePostgresLaws.RegistrationAdmission

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres

open Hydra.Evaluator Hydra.Completion Hydra.Controller.DurableQueue RemoteEvaluationWork
  Hydra.WP Std.WP

local notation "Config" => PostgresAdmission.Identity.Config

local notation "Tx" => Hydra.Sql.Postgres.Transaction

/-- Selection recovers a protected route in the roster, matching the
authority and claimant of this first assignment. -/
public theorem selected {routes : Array (Endpoint ε)} {call assignment endpoint}
    (ok : select routes call assignment = .ok endpoint) :
    ∃ work id, ∃ route : Protected ε id, PostgresEnrollment.evaluationWork call = .ok work ∧
      assignment = 0 ∧ endpoint ∈ routes ∧ endpoint = .bound route ∧
      endpoint.authority = work.authority ∧ endpoint.claimant = call.request.claimant := by
  unfold select at ok
  cases checked : PostgresEnrollment.evaluationWork call with
  | error _ => rw [checked] at ok; contradiction
  | ok work =>
    rw [checked] at ok
    simp only [bind, Except.bind] at ok
    split at ok
    case isFalse => contradiction
    split at ok
    case h_2 => contradiction
    rename_i found
    split at ok
    case h_2 => contradiction
    split at ok
    case isFalse => contradiction
    rename_i claimant
    cases ok
    exact ⟨work, _, _, rfl, by assumption, Array.mem_of_find?_eq_some found, rfl,
      by have matched := Array.find?_some found; exact eq_of_beq matched, claimant⟩

section
set_option experimental.vcgen true

/-- Successful policy selection inspected the exact raw binding returned by
the guarded enrollment read. The mode cannot substitute a current default. -/
public theorem policy_selected {source writer : Tx}
    {c : Config} {call assignment mode selected} {s t : World}
    (ok : policyAt source writer c call assignment mode s = .ok selected t) :
    ∃ item scope request binding attempt u,
      PostgresAdmission.Identity.checkedEnrollment source writer c call s = .ok (some item) u ∧
      item.entry = .evaluation scope request binding attempt ∧
      (mode = .legacy ∧ FailureRule.read binding = .ok none ∧ selected.isNone ∨
        ∃ rule, mode = .retained ∧ FailureRule.read binding = .ok (some rule) ∧ selected = some rule.port) := by
  apply Triple.of_ok ok
  unfold policyAt
  vcgen
  all_goals try (exfalso; grind)
  all_goals
    subst_vars
    exact ⟨_, _, _, _, _, _, by assumption, by assumption, by grind⟩

/-- Every successful visit compared the retained registration immediately
before invoking the common consumer on the identical call and assignment. -/
public theorem visited {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent store row mode a b}
    (ok : visitWithPolicy source writer c routes decode quiescent store row mode a = .ok () b) :
    ∃ endpoint policy u, select routes row.call row.assignment = .ok endpoint ∧
      policyAt source writer c row.call row.assignment mode a = .ok policy u ∧
      advanceWithPolicy decode store endpoint row.call row.assignment quiescent false policy u = .ok () b := by
  apply Triple.of_ok ok
  unfold visitWithPolicy
  vcgen
  exact ⟨_, _, _, by assumption, by assumption, by grind⟩

/-- After retained enrollment, a waiting or settled seal ends the actual
visit at the common settlement call. Neither branch attempts Start. -/
public theorem sealed_visit {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent store row mode policy endpoint settlement s u t}
    (chosen : select routes row.call row.assignment = .ok endpoint)
    (enrolled : policyAt source writer c row.call row.assignment mode s = .ok policy u)
    (observed : NamedCapacity.settleSupersededWithPolicy decode store endpoint row.call row.assignment quiescent false policy u =
      .ok (.ok settlement) t)
    (sealed : settlement ≠ .open) :
    visitWithPolicy source writer c routes decode quiescent store row mode s = .ok () t := by
  apply Triple.ok_of
  unfold visitWithPolicy advanceWithPolicy
  rw [chosen]
  vcgen <;> grind

/-- A rejected selection stops before reading either history or contacting
an evaluator, including for a mismatched invocation in a held row. -/
public theorem refused {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {row : HeldRound.Grant (role routes) c.pin} {reason}
    (bad : select routes row.call row.assignment = .error reason)
    (decode quiescent store mode) :
    visitWithPolicy source writer c routes decode quiescent store row mode = throw (IO.userError reason) := by
  funext s
  have lhs : visitWithPolicy source writer c routes decode quiescent store row mode s =
      .error (IO.userError reason) s := by
    apply Triple.error_of
    unfold visitWithPolicy
    rw [bad]
    vcgen <;> first | grind | simp_all [toString]
  have rhs : (throw (IO.userError reason) : IO Unit) s = .error (IO.userError reason) s := by
    apply Triple.error_of
    vcgen
  exact lhs.trans rhs.symm

/-- If policy selection fails after route selection, no evaluator visit
starts and the error retains the state returned by that observation. -/
public theorem policy_refused {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent store row mode endpoint cause s t}
    (chosen : select routes row.call row.assignment = .ok endpoint)
    (unavailable : policyAt source writer c row.call row.assignment mode s = .error cause t) :
    visitWithPolicy source writer c routes decode quiescent store row mode s = .error cause t := by
  apply Triple.error_of
  unfold visitWithPolicy
  rw [chosen]
  vcgen <;> grind

/-- A successful pass checked the source and reverse binding before
opening the original evaluation cursor and pool through one ledger adapter.
The shared round verifies the binding again after joining its visits. -/
public theorem reopened {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent batch mode a b}
    (ok : runOnceWithPolicy source writer c routes decode quiescent batch mode a = .ok () b) :
    ∃ tx u v held w store x,
      validate routes a = .ok () u ∧
      (PostgresAdmission.Identity.scope source writer c).binding.verify u = .ok () v ∧
      HeldRound.Postgres.Cursor.openSource tx ⟨role routes, c.pin, c.pool, c.limits, .ordinary⟩ batch v =
        .ok held w ∧
      ResourceReservedPostgres.openWith tx c.pool c.limits w = .ok store x ∧
      HeldRound.run held (fun row => visitWithPolicy source writer c routes decode quiescent store row mode)
        (PostgresAdmission.Identity.scope source writer c).binding.verify true x = .ok () b := by
  apply Triple.of_ok ok
  unfold runOnceWithPolicy
  vcgen
  exact ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by grind⟩

end

end Hydra.Controller.NamedEvaluationConsumer.Postgres
