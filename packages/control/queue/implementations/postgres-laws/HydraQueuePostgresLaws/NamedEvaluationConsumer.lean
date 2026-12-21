module

public import HydraQueuePostgres.NamedEvaluationConsumer
public import HydraQueuePostgres.NamedEvaluationConsumer.Policy
public import HydraQueuePostgres.NamedEvaluationConsumer.Retry
public import HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor
public import HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor.Retirement
public import HydraQueuePostgres.HeldRound.Cursor
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Eligibility
public import HydraCompletionPostgres.ResourceReserved.Turnover
public import HydraEvaluation.IetsJournal.Reader
public import HydraSqlApi.Identifier
public import HydraRegistryPostgres.RealizationRegistration
import all HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraQueuePostgres.RegistrationPage.Cursor
import all HydraQueue.NamedEvaluationConsumer
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationConsumer
import all HydraQueuePostgres.NamedEvaluationConsumer.Policy
import all HydraQueuePostgres.NamedEvaluationConsumer.Retry
import all HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor
import all HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor.Retirement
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
  unfold select at ok
  cases checked : PostgresEnrollment.evaluationWork call with
  | error => rw [checked] at ok; contradiction
  | ok work =>
    rw [checked] at ok; simp only [bind, Except.bind] at ok
    split at ok
    case isFalse => contradiction
    split at ok
    case h_2 => contradiction
    rename_i found
    split at ok
    case h_2 => contradiction
    split at ok
    case isFalse => contradiction
    rename_i claimant; cases ok
    exact ⟨work, _, _, rfl, by assumption, Array.mem_of_find?_eq_some found, rfl,
      by have matched := Array.find?_some found; exact eq_of_beq matched, claimant⟩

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
  apply Triple.of_ok ok; unfold policyAt; vcgen
  all_goals try (exfalso; grind)
  all_goals subst_vars; exact ⟨_, _, _, _, _, _, by assumption, by assumption, by grind⟩

/-- Every successful visit compared the retained registration immediately
before invoking the common consumer on the identical call and assignment. -/
public theorem visited {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent store row mode a b}
    (ok : visitWithPolicy source writer c routes decode quiescent store row mode a = .ok () b) :
    ∃ endpoint policy u, select routes row.call row.assignment = .ok endpoint ∧
      policyAt source writer c row.call row.assignment mode a = .ok policy u ∧
      advanceWithPolicy decode store endpoint row.call row.assignment quiescent false policy u = .ok () b := by
  apply Triple.of_ok ok; unfold visitWithPolicy; vcgen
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
  apply Triple.ok_of; unfold visitWithPolicy advanceWithPolicy; rw [chosen]; vcgen <;> grind

/-- A rejected selection stops before reading either history or contacting
an evaluator, including for a mismatched invocation in a held row. -/
public theorem refused {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {row : HeldRound.Grant (role routes) c.pin} {reason}
    (bad : select routes row.call row.assignment = .error reason)
    (decode quiescent store mode) :
    visitWithPolicy source writer c routes decode quiescent store row mode = throw (IO.userError reason) := by
  funext s
  have lhs : visitWithPolicy source writer c routes decode quiescent store row mode s = .error (IO.userError reason) s := by
    apply Triple.error_of; unfold visitWithPolicy; rw [bad]; vcgen <;> first | grind | simp_all [toString]
  have rhs : (throw (IO.userError reason) : IO Unit) s = .error (IO.userError reason) s := by apply Triple.error_of; vcgen
  exact lhs.trans rhs.symm

/-- If policy selection fails after route selection, no evaluator visit
starts and the error retains the state returned by that observation. -/
public theorem policy_refused {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent store row mode endpoint cause s t}
    (chosen : select routes row.call row.assignment = .ok endpoint)
    (unavailable : policyAt source writer c row.call row.assignment mode s = .error cause t) :
    visitWithPolicy source writer c routes decode quiescent store row mode s = .error cause t := by
  apply Triple.error_of; unfold visitWithPolicy; rw [chosen]; vcgen <;> grind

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

/-- A missing or changed original policy ends even a historical retry at
the failed predecessor check. No inspection or turnover follows. -/
public theorem refused_at_predecessor {id : JournalAuthority.Id} {source writer : Tx} {c : Config}
    {route : Protected ε id} {decode quiescent intent authorize cause} {s t : World}
    (denied : predecessor source writer c intent s = .error cause t) :
    run source writer c route decode quiescent intent authorize s = .error cause t := by
  apply Triple.error_of; unfold run; vcgen <;> grind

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

/-- A cold reader accepting the same enrollment and obtaining the cited bytes
from the paired receipts returns the exact proposed successor and inspected
seal. Protected receipt continuity and attribution of the observation to
the real command remain external. -/
public theorem cited_recovers {originalSource originalWriter source writer : Tx}
    {c : Config} {intent item observed next raw} {s u t : World}
    (cited : cite originalSource originalWriter c intent item observed next = .ok raw)
    (accepted : predecessor source writer c intent s = .ok item u)
    (read :
      let roster := PostgresAdmission.Identity.scope source writer c
      let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
      ResourceReservedPostgres.readTurnoverReceipt tx c.pool c.limits c.pin.identity
        intent.old intent.assignment next u = .ok (some raw) t) :
    ∃ evidence, recover source writer c intent s = .ok (some evidence) t ∧
      evidence.successor = next ∧ evidence.failure.failure.val = observed := by
  unfold cite at cited; simp only [bind, Except.bind] at cited
  repeat' first | split at cited | contradiction | cases cited
  rename_i desc heq1 _ _ v' heq2 _ v actual _ matchesProposal
  rw [← actual.1, v.property.1] at read; refine ⟨v.val, ?_, actual⟩; unfold recover
  erw [EIO.bind_of_ok _ accepted, EIO.bind_of_ok _ (IO.ofExcept_ok_iff.mpr ⟨heq1, rfl⟩),
    EIO.bind_of_ok _ (IO.ofExcept_ok_iff.mpr ⟨heq2, rfl⟩), EIO.bind_of_ok _ read]
  dsimp only; erw [EIO.bind_of_ok _ (IO.ofExcept_ok_iff.mpr ⟨matchesProposal, rfl⟩)]; exact EIO.pure_eq (some v.val) t

/-- A confirmed transfer uses the abstaining registration's exact proposal.
Replacement connections recovering the same enrollment and protected receipt
obtain this proposal's failure and successor without re-inspecting the journal. -/
public theorem transferred_recovers {id : JournalAuthority.Id} {source writer : Tx} {c : Config}
    {route : Protected ε id} {decode quiescent intent authorize assignment} {s t : World}
    (ran : run source writer c route decode quiescent intent authorize s = .ok (.transferred assignment) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ item scope request binding attempt u store v w observed next guard raw y,
      PostgresAdmission.Identity.checkedEnrollment source writer c intent.old s = .ok (some item) u ∧
      item.entry = .evaluation scope request binding attempt ∧
      FailureRule.read binding = .ok (some .abstain) ∧ JoinedRetry.Eligibility.verify binding = .ok () ∧
      JoinedRetry.inspect decode store route quiescent intent authorize v = .ok (.proposed observed next) w ∧
      cite source writer c intent item observed next = .ok raw ∧
      ResourceReservedPostgres.turnoverWhen tx c.pool c.limits c.pin.identity
        intent.old intent.assignment next guard raw y = .ok true t ∧
      ∀ source' writer' a b d,
        let roster' := PostgresAdmission.Identity.scope source' writer' c
        let tx' := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer' roster') roster'
        predecessor source' writer' c intent a = .ok item b →
        ResourceReservedPostgres.readTurnoverReceipt tx' c.pool c.limits c.pin.identity
          intent.old intent.assignment next b = .ok (some raw) d →
        ∃ evidence, recover source' writer' c intent a = .ok (some evidence) d ∧
          evidence.successor = next ∧ evidence.failure.failure.val = observed := by
  obtain ⟨_, item, store, observed, next, _, v, w, _, y, guard, raw,
    accepted, _, inspected, _, cited, won⟩ := transferred ran
  obtain ⟨scope, request, binding, attempt, u, checked, entry, policy, eligible⟩ := retained_policy accepted
  exact ⟨item, scope, request, binding, attempt, u, store, v, w, observed, next, guard, raw, y,
    checked, entry, policy, eligible, inspected, cited, won, fun _ _ _ _ _ => cited_recovers cited⟩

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
  have matched : (row.call == history.successor && row.assignment == intent.assignment.succ) = true := by
    cases h : (row.call == history.successor && row.assignment == intent.assignment.succ)
    · simp [h, guard, Alternative.failure] at chosen
    · rfl
  simp only [matched] at chosen; dsimp [guard] at chosen
  split at chosen
  · rename_i candidate filtered
    cases candidate with
    | legacy => cases chosen
    | bound same =>
      simp only at chosen; split at chosen
      · rename_i who; cases chosen
        have inFilter : (.bound same : Endpoint ε) ∈ routes.filter (·.authority == history.failure.failure.val.descriptor.authority) :=
          Array.mem_toList_iff.mp (by rw [filtered]; simp)
        have ⟨member, authority⟩ := Array.mem_filter.mp inFilter
        exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp matched).1, eq_of_beq (Bool.and_eq_true_iff.mp matched).2,
          _, same, member, rfl, eq_of_beq authority, eq_of_beq who⟩
      · contradiction
  · contradiction

/-- Without a historical pair the visitor cannot select a route, read
the dispatch or call a producer. -/
public theorem no_transfer {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent intent} {row : HeldRound.Grant (role routes) c.pin} {s t : World}
    (history : recover source writer c intent s = .ok none t) :
    visit source writer c routes decode quiescent intent row s = .ok false t := by
  apply Triple.ok_of; unfold visit; vcgen <;> grind

/-- An exact historical pair survives release. A missing current dispatch
ends a visit at the live read, before it can enter the producer path. -/
public theorem not_current {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent intent} {row : HeldRound.Grant (role routes) c.pin}
    {s u v t : World} {history endpoint store current}
    (retained : recover source writer c intent s = .ok (some history) u)
    (chosen : select routes history row = some endpoint)
    (opened : let roster := PostgresAdmission.Identity.scope source writer c
      let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity u = .ok store v)
    (seen : store.authority.dispatch row.call.key v = .ok current t)
    (stale : current ≠ some (dispatch row)) :
    visit source writer c routes decode quiescent intent row s = .ok false t := by
  apply Triple.ok_of; unfold visit transaction; vcgen <;> simp only [beq_iff_eq] at * <;> grind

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
        (some fun _ => pure .abstain) w = .ok () t := by
  apply Triple.of_ok ok; unfold visit transaction; vcgen
  simp only [beq_iff_eq] at *; subst_vars; dsimp +zetaDelta at *
  exact ⟨_, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption⟩

namespace Retirement

private theorem map_some_ok {ε α β : Type} {f : α → Option β} {x : EIO ε α} {b : β} {s t : World}
    (h : (OptionT.mk (f <$> x)).run s = .ok (some b) t) :
    ∃ a, x s = .ok a t ∧ f a = some b := by
  change (f <$> x) s = .ok (some b) t at h
  rw [map_eq_pure_bind] at h; obtain ⟨a, _, hx, hp⟩ := EIO.bind_ok h; obtain ⟨hf, rfl⟩ := EIO.pure_ok hp; exact ⟨a, hx, hf⟩

private theorem prelaunch_seal_ok {ε α β γ δ : Type} [ToString ε]
    {v : Except ε PUnit} {p : EIO IO.Error (Except α β)} {q : EIO IO.Error (Except γ (Option δ))}
    {a : PUnit} {s u1 u2 u3 : World} {reply : β} {report : δ}
    (h1 : (OptionT.lift (IO.ofExcept v)).run s = .ok (some a) u1)
    (h2 : (OptionT.mk (m := EIO IO.Error) (Except.toOption <$> p)).run u1 = .ok (some reply) u2)
    (h3 : (OptionT.mk (m := EIO IO.Error) ((fun r => (Except.toOption r).join) <$> q)).run u2 =
      .ok (some report) u3) :
    v = .ok () ∧ p s = .ok (.ok reply) u2 ∧ q u2 = .ok (.ok (some report)) u3 := by
  obtain ⟨hval, rfl⟩ := IO.ofExcept_ok (OptionT.lift_some h1)
  obtain ⟨r1, h2', h2eq⟩ := map_some_ok h2; rcases r1 with _ | _ <;> simp [Except.toOption] at h2eq; cases h2eq
  obtain ⟨r2, h3', h3eq⟩ := map_some_ok h3; rcases r2 with _ | (_ | _) <;> simp [Except.toOption] at h3eq; cases h3eq
  exact ⟨hval, h2', h3'⟩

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
  apply Triple.of_OptionT_some ok; unfold confirm; vcgen; all_goals try (exfalso; grind)
  all_goals try exact False.elim (OptionT.fail_EIO_some_absurd ‹_›)
  all_goals subst_vars; obtain ⟨hval, h2', h3'⟩ := prelaunch_seal_ok ‹_› ‹_› ‹_›
  · obtain ⟨hguard, rfl⟩ := OptionT.guard_some (ε := IO.Error) ‹_›; exact ⟨_, _, _, _, hval, h2', h3', .inl ‹_›, hguard, rfl⟩
  · obtain ⟨hguard, rfl⟩ := OptionT.guard_some (ε := IO.Error) ‹_›; exact ⟨_, _, _, _, hval, h2', h3', .inr ‹_›, hguard, rfl⟩
  · obtain ⟨hguard1, htok1⟩ := OptionT.guard_some (ε := IO.Error) (p := sealedJoined _ = true) ‹_›
    obtain ⟨hb, htok2⟩ := OptionT.guard_some (ε := IO.Error) (p := _ = true) ‹_›
    subst htok1 htok2 hb; exact ⟨_, _, _, _, hval, h2', h3', ‹_›, hguard1, ‹_›⟩

/-- If Begin won, the same response cannot witness an unused fence.
A positive retirement has to observe whole-attempt quiescence. -/
public theorem occupied_requires_join {id : JournalAuthority.Id} {route : Protected ε id}
    {work authority decode quiescent call assignment evidence} {s u t : World} {reply}
    (observed : route.prelaunch (request work) s = .ok (.ok reply) u)
    (occupied : reply.value = .occupied)
    (ok : confirm route work authority decode quiescent call assignment s = .ok (some evidence) t) :
    evidence = .joined ∧ ∃ report v,
      observeSeal decode (.bound route authority) call assignment u = .ok (.ok (some report)) v ∧
      sealedJoined report = true ∧ quiescent report v = .ok true t := by
  obtain ⟨actual, report, a, v, _, same, terminal, facts⟩ := confirmed ok
  cases observed.symm.trans same; cases evidence <;> [simp [occupied] at facts; exact ⟨rfl, report, v, terminal, facts.2⟩]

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
