module

public import HydraQueuePostgres.NamedEvaluationConsumer
public import HydraQueuePostgres.NamedEvaluationConsumer.Retry
public import HydraQueuePostgres.HeldRound
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Eligibility
public import HydraCompletionPostgres.ResourceReserved
public import HydraEvaluation.IetsJournal.Reader
public import HydraSqlApi.Identifier
public import HydraRegistryPostgres.RealizationRegistration
import all HydraQueuePostgres.RegistrationAdmission
import all HydraQueuePostgres.RegistrationPage
import all HydraQueue.NamedEvaluationConsumer
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationConsumer
import all HydraQueuePostgres.NamedEvaluationConsumer.Retry
public import HydraQueuePostgresLaws.JointRealizationConsumer

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres

set_option experimental.vcgen true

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
  simp only [select, Except.unless_throw_ok_iff, Except.bind_ok_iff] at ok
  obtain ⟨work, checked, assignment, ok⟩ := ok
  split at ok; case h_2 => contradiction
  rename_i found
  split at ok; case h_2 => contradiction
  obtain ⟨claimant, returned⟩ := Except.unless_throw_ok_iff.mp ok
  cases returned
  have authority := Array.find?_some found
  exact ⟨work, _, _, checked, assignment, Array.mem_of_find?_eq_some found, rfl, eq_of_beq authority, claimant⟩

/-- Every successful visit compared the retained registration immediately
before invoking the common consumer on the identical call and assignment. -/
public theorem visited {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent store row mode probe a b}
    (ok : visitWithPolicy source writer c routes decode quiescent store row mode probe a = .ok () b) :
    ∃ endpoint policy u, select routes row.call row.assignment = .ok endpoint ∧
      policyAt source writer c row.call row.assignment mode a = .ok policy u ∧
      advanceWithPolicy decode store endpoint row.call row.assignment quiescent false policy probe u = .ok () b := by
  apply Triple.of_ok ok; unfold visitWithPolicy; vcgen
  exact ⟨_, _, _, by assumption, by assumption, by grind⟩

/-- A rejected selection stops before reading either history or contacting
an evaluator, including for a mismatched invocation in a held row. -/
public theorem refused {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {row : HeldRound.Grant (role routes) c.pin} {reason}
    (bad : select routes row.call row.assignment = .error reason)
    (decode quiescent store mode) (probe := false) :
    visitWithPolicy source writer c routes decode quiescent store row mode probe = throw (IO.userError reason) := by
  unfold visitWithPolicy
  rw [bad, IO.ofExcept_eq]
  funext s; rw [EIO.throw_eq]; exact EIO.bind_throw_eq ..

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
  apply Triple.of_ok ok; unfold runOnceWithPolicy; vcgen
  exact ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by grind⟩

namespace Retry

open Lean (FromJson ToJson)

/-- Every retry answer follows a checked observation of the original
abstaining registration, including a historical successor receipt answer. -/
public theorem accepted {id : JournalAuthority.Id} {source writer : Tx} {c : Config} {route : Protected ε id}
    {decode quiescent intent authorize result} {s t : World}
    (ran : run source writer c route decode quiescent intent authorize s = .ok result t) :
    ∃ item u, predecessor source writer c intent s = .ok item u := by
  apply Triple.of_ok ran; unfold run; vcgen <;> exact ⟨_, _, by assumption⟩

/-- A confirmed predecessor obtains abstention and retry permission from
the exact enrollment compared with the protected source. -/
public theorem retained_policy {source writer : Tx} {c : Config}
    {intent item} {s t : World}
    (ok : predecessor source writer c intent s = .ok item t) :
    ∃ scope request binding attempt u,
      PostgresAdmission.Identity.checkedEnrollment source writer c intent.old s = .ok (some item) u ∧
      item.entry = .evaluation scope request binding attempt ∧ FailureRule.read binding = .ok (some .abstain) ∧
      JoinedRetry.Eligibility.verify binding = .ok () := by
  apply Triple.of_ok ok; unfold predecessor; vcgen; subst_vars
  exact ⟨_, _, _, _, _, by assumption, by assumption, by grind, by assumption⟩

/-- A successful retry used the fresh proposal, with the original policy
rechecked, and obtained a positive compare result from the guarded adapter.
SQL atomicity and fidelity of the provider's locked inventory are external
premises. The callback cannot stand in for a successor launch. -/
public theorem transferred {id : JournalAuthority.Id} {source writer : Tx} {c : Config} {route : Protected ε id}
    {decode quiescent intent authorize assignment} {s t : World}
    (ran : run source writer c route decode quiescent intent authorize s = .ok (.transferred assignment) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    assignment = intent.assignment.succ ∧ ∃ item store evidence next u v w x y guard citation,
      predecessor source writer c intent s = .ok item u ∧
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity u = .ok store v ∧
      JoinedRetry.inspect decode store route quiescent intent authorize v = .ok (.proposed evidence next) w ∧
      predecessor source writer c intent w = .ok item x ∧
      cite source writer c intent item evidence next = .ok citation ∧
      ResourceReservedPostgres.turnoverWhen tx c.pool c.limits c.pin.identity intent.old intent.assignment next guard citation y =
        .ok true t := by
  apply Triple.of_ok ran; unfold run transfer transaction; vcgen; all_goals try (exfalso; grind)
  · grind
  · subst_vars; dsimp +zetaDelta at *
    exact ⟨_, _, _, _, _, _, _, _, _, unchanged _, _,
      by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩

/-- Every successful recovery reads the paired receipts and presents the
protected citation as the same retry intent's typed evidence. -/
public theorem recovered {source writer : Tx} {c : Config} {intent evidence} {s t : World}
    (ran : recover source writer c intent s = .ok (some evidence) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ item raw u v w,
      predecessor source writer c intent s = .ok item u ∧
      NamedCapacity.interpret intent.old.request.descriptor = .ok evidence.failure.failure.val.descriptor ∧
      ResourceReservedPostgres.readTurnoverReceipt tx c.pool c.limits c.pin.identity
        intent.old intent.assignment evidence.successor v = .ok (some raw) w := by
  apply Triple.of_ok ran; unfold recover; vcgen; all_goals try (exfalso; grind)
  subst_vars; rename_i h1 _
  rw [← Option.some.inj h1, evidence.property.2, evidence.property.1]; unfold transaction at *; grind

/-- A replay first observed an exact successful conditional grant and then
recovered its typed historical evidence from the same retained intent. -/
public theorem recorded {id : JournalAuthority.Id} {source writer : Tx} {c : Config} {route : Protected ε id}
    {decode quiescent intent authorize assignment} {s t : World}
    (ran : run source writer c route decode quiescent intent authorize s = .ok (.recorded assignment) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ item store evidence u v w,
      predecessor source writer c intent s = .ok item u ∧
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity u = .ok store v ∧
      JoinedRetry.inspect decode store route quiescent intent authorize v = .ok (.recorded assignment) w ∧
      recover source writer c intent w = .ok (some evidence) t := by
  apply Triple.of_ok ran; unfold run; vcgen; all_goals try (exfalso; grind)
  subst_vars; dsimp +zetaDelta at *; unfold transaction at *
  rename_i hrec _ _; cases hrec
  exact ⟨_, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption⟩

namespace Successor

/-- The selected endpoint is bound to the original authority and sends the
exact successor and assignment on the original claimant's route. -/
public theorem selected {routes : Array (Endpoint ε)} {pin : LedgerLineage}
    {intent : JoinedRetry.Intent} {history : Provenance intent} {row : HeldRound.Grant (role routes) pin}
    {endpoint} (chosen : select routes history row = some endpoint) :
    row.call = history.successor ∧ row.assignment = intent.assignment.succ ∧
    ∃ id, ∃ route : Protected ε id,
      endpoint ∈ routes ∧ endpoint = .bound route ∧
      endpoint.authority = history.failure.failure.val.descriptor.authority ∧ endpoint.claimant = row.call.request.claimant := by
  unfold select at chosen
  simp only [guard, Bool.and_eq_true, beq_iff_eq] at chosen
  split at chosen; case isFalse => contradiction
  rename_i same
  simp only [pure_bind] at chosen
  split at chosen; case h_2 => contradiction
  rename_i candidate filtered
  cases candidate with
  | legacy => contradiction
  | bound protectedRoute =>
    dsimp only at chosen
    split at chosen; case isFalse => contradiction
    cases chosen
    have ⟨member, authority⟩ := Array.mem_filter.mp (Array.mem_toList_iff.mp
      (List.mem_iff_append.mpr ⟨[], [], filtered⟩))
    exact ⟨same.1, same.2, _, protectedRoute, member, rfl, eq_of_beq authority, ‹_›⟩

/-- A completed visit passed the exact retained successor and current
dispatch to the common consumer under the inherited abstention rule. -/
public theorem visited {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent intent} {row : HeldRound.Grant (role routes) c.pin} {s t : World}
    (ok : visit source writer c routes decode quiescent intent row s = .ok true t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ history endpoint store u v w,
      recover source writer c intent s = .ok (some history) u ∧
      select routes history row = some endpoint ∧
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity u = .ok store v ∧
      store.authority.dispatch row.call.key v = .ok (some (dispatch row)) w ∧
      advanceWithPolicy decode store endpoint row.call row.assignment quiescent false
        (some fun _ => pure .abstain) false w = .ok () t := by
  apply Triple.of_ok ok; unfold visit transaction; vcgen
  simp only [beq_iff_eq] at *; subst_vars; dsimp +zetaDelta at *
  exact ⟨_, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption⟩

namespace Retirement

private theorem toOption_some {α ε : Type} {x : Except ε α} {a : α} :
    x.toOption = some a ↔ x = .ok a := by cases x <;> simp [Except.toOption]

/-- Trace a positive retirement observation to the exact prelaunch
response and attributed terminal. An occupied attempt additionally needs
the independent whole-attempt check. -/
public theorem confirmed {id : JournalAuthority.Id} {route : Protected ε id}
    {work authority decode quiescent call assignment evidence} {s t : World}
    (ok : confirm route work authority decode quiescent call assignment s = .ok (some evidence) t) :
    ∃ reply report u v,
      (request work).validate = .ok () ∧
      route.prelaunch (request work) s = .ok (.ok reply) u ∧
      observeSeal decode (.bound route authority) call assignment u = .ok (.ok (some report)) v ∧
      (match evidence with
      | .fenced => (reply.value = .created ∨ reply.value = .replayed) ∧ sealedUnused report = true ∧ v = t
      | .joined => reply.value = .occupied ∧ sealedJoined report = true ∧ quiescent report v = .ok true t) := by
  apply Triple.of_OptionT_some ok; unfold confirm guard; vcgen [Spec.lift_OptionT]
  all_goals
    subst_vars
    simp only [OptionT.run_mk, EIO.map_ok_iff, Option.join_eq_some_iff, toOption_some, exists_eq_right] at *
    refine ⟨_, _, _, _, ‹_›, ‹_›, ‹_›, ?_⟩
  · exact ⟨.inl ‹_›, ‹_›, rfl⟩
  · exact ⟨.inr ‹_›, ‹_›, rfl⟩
  · exact ⟨‹_›, ‹_›, ‹_›⟩

/-- Every release follows a checked exact successor, an independently
authorized cancellation, confirmed retirement, and the exact cancellation
decision. The physical and ledger callbacks must serve their protected histories. -/
public theorem retired {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent authorized intent} {row : HeldRound.Grant (role routes) c.pin}
    {s t : World} {evidence decision released}
    (ok : cancel source writer c routes decode quiescent authorized intent row s =
      .ok (.retired evidence decision released) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ history id, ∃ (route : Protected ε id) (work : Descriptor),
      ∃ (exact : work.authority = id.val), ∃ store a b d e f g,
      recover source writer c intent s = .ok (some history) a ∧
      select routes history row = some (.bound route) ∧
      authorized row.call row.assignment a = .ok true b ∧
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity b = .ok store d ∧
      NamedCapacity.confirm store (.bound route) row.call d = .ok (.ok (work, row.assignment)) e ∧
      confirm route work exact decode quiescent row.call row.assignment e = .ok (some evidence) f ∧
      store.authority.resolve row.call.key route.claimant row.assignment .cancelled f = .ok decision.val g ∧
      store.authority.release row.call.key row.assignment g = .ok released t := by
  apply Triple.of_ok ok; unfold cancel; vcgen; all_goals try (exfalso; grind)
  rename_i hres htok; cases hres; simp only [beq_iff_eq] at *; subst_vars; dsimp [transaction] at *
  exact ⟨_, _, _, _, by assumption, _, _, _, _, _, _, _, by assumption, by assumption,
    by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩

end Retirement

end Successor

end Retry

end Hydra.Controller.NamedEvaluationConsumer.Postgres
