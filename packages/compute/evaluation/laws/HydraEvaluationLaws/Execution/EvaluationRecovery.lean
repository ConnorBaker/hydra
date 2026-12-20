module

public import HydraIngestion.EvaluationFailover
public import HydraAuthorityLaws.Execution.GrantAuthorization
public import HydraAuthority.InvocationNamespace
public import HydraEvaluationLaws.Execution.ShardReportIdentity
public import HydraAuthorityLaws.StandingDemand
public import HydraAuthority.WorkerRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraIngestion.EvaluationJournal
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.ReservedGrant
import all HydraCompletionApi.Reservation
import all HydraAuthority.WorkerExecution
import all HydraIngestion.ReportDelivery
import all HydraIngestion.ReportStream
import all HydraAuthorityLaws.StandingDemand

/-!
# Recovery of interrupted evaluations

The replacement comparison installs a new dispatch without deciding whether
the original producer died. It retains all current holds and adds the requested
allocations. A positive charge requires a policy that demands one. The current
snapshot alone cannot exclude earlier release and reuse. A journal needs a
separate identity rule and a separate observation of closure.
-/

namespace Hydra.Evaluation.Recovery

open Completion ReservedGrant

/-- Within one retained journal, erase the allocator and encode each
assignment by its invocation and proposed attempt number. Each invocation
has its own finite sequence of assignments. Strict increase between neighbors
prevents reuse anywhere in the sequence. Registry owners must retain one
such sequence per invocation, including after promotion. -/
public theorem attempt_injective {Owner Invocation Number Grant : Type*} [Preorder Number]
    (ranges : Owner → Set Invocation)
    (separate : Set.univ.PairwiseDisjoint ranges)
    (last : (Σ owner, ranges owner) → Nat)
    (grants : ∀ run, Fin (last run + 1) → Grant)
    (number : Grant → Number)
    (higher : ∀ run (i : Fin (last run)),
      number (grants run i.castSucc) < number (grants run i.succ)) :
    Function.Injective fun issued : Σ run, Fin (last run + 1) =>
      (InvocationNamespace.key issued.1, number (grants issued.1 issued.2)) := by
  rintro ⟨left, i⟩ ⟨right, j⟩ same
  have owners : left = right :=
    (InvocationNamespace.key_injective_iff ranges).mpr separate (congrArg Prod.fst same)
  subst right
  have increasing : StrictMono (fun i => number (grants left i)) :=
    Fin.strictMono_iff_lt_succ.mpr (higher left)
  exact congrArg (Sigma.mk left) (increasing.injective (congrArg Prod.snd same))

section

variable {Allocation Context Operation Claimant Claim Work Resource Quantity : Type*}
  [DecidableEq Allocation] [DecidableEq Operation] [DecidableEq Claimant]
  [DecidableEq Claim] [DecidableEq Work]
  [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity] [DecidableLE Quantity]

local notation "S" => State Allocation Context Operation Claimant Claim Work
local notation "Call" => GrantProposal.Call Operation Claimant (Placement Allocation Claim Work)

/-- Replace the live dispatch by comparing its exact assignment. The
authority installs the next dispatch and retains the old holds and both
receipts. Retrying the old grant cannot undo the replacement. This law
makes no assumption about the fate of the original producer. -/
public theorem replacement_granted (limit : Context → Resource → Quantity)
    (charge : Context → Allocation → Resource → Quantity)
    (authorized eligible :
      Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
    [DecidableRel authorized] [DecidableRel eligible]
    (s : S) (old next : Call) (assignment : Authorized.Assignment)
    (live : GrantAuthorization.Live s.reservation.context old assignment s)
    (same : next.key = old.key)
    (expected : next.request.expected = some assignment)
    (fresh : s.completion.records (next.key, next.operation) = none)
    (fits : s.reservation.admissible limit charge authorized eligible
      (State.reservationProposal next.key next.request)) :
    let effect := s.reserveGrant limit charge authorized eligible next.key next.operation next.request
    effect.1 = .grant (.recorded (.granted (assignment + 1))) ∧
      GrantAuthorization.Live s.reservation.context next (assignment + 1) effect.2 ∧
      Disjoint old.request.descriptor.allocations.toFinset next.request.descriptor.allocations.toFinset ∧
      effect.2.reservation.held = s.reservation.held ∪ next.request.descriptor.allocations.toFinset ∧
      effect.2.completion.records (old.key, old.operation) = some ⟨old.request, .granted assignment⟩ ∧
      effect.2.reserveGrant limit charge authorized eligible old.key old.operation old.request =
        (.grant (.recorded (.granted assignment)), effect.2) := by
  intro effect
  have current := s.completion.pending_dispatch_authority old.key live.2.1
  have assign : (s.completion.authority.assign next.key next.request.expected).1 =
      some (assignment + 1) := by
    simp [Authorized.State.assign, same, current, expected]
  have granted : effect.1 = .grant (.recorded (.granted (assignment + 1))) :=
    (s.fresh_grant_iff limit charge authorized eligible next.key next.operation next.request _
      fresh).mpr ⟨fits, assign⟩
  have installed := s.fresh_grant_installs limit charge authorized eligible next.key next.operation
    next.request _ fresh granted
  have distinct : (old.key, old.operation) ≠ (next.key, next.operation) := by
    intro equal
    have recorded := live.1
    rw [equal, fresh] at recorded
    contradiction
  have retained : effect.2.completion.records (old.key, old.operation) =
      some ⟨old.request, .granted assignment⟩ := by
    have accepted := (s.reservation.reserve_succeeds_iff limit charge authorized eligible _).mpr fits
    have compared := congrArg Prod.fst
      (s.completion.fresh_grant_refines next.key next.operation next.request fresh)
    dsimp only at compared
    simp only [effect, State.reserveGrant, fresh, accepted, compared, assign, Option.elim_some,
      ite_true]
    simp [GrantRecovery.State.grant, fresh, GrantRecovery.State.remember,
      Hydra.Semantics.WithReceipts.updateKey, distinct, live.1]
  exact ⟨granted, GrantAuthorization.live_through_history limit charge authorized eligible
    s next _ [] fresh granted (by simp), live.fresh_disjoint limit charge authorized eligible fresh granted,
    congrArg Reservation.State.held installed.1, retained,
    effect.2.replay limit charge authorized eligible _ _ _ _ retained⟩

/-- Two callers can read the same predecessor before racing to replace it.
Once the next dispatch is live, a different fresh operation comparing the
old assignment cannot obtain a grant for this key. -/
public theorem stale_comparison_refused (limit : Context → Resource → Quantity)
    (charge : Context → Allocation → Resource → Quantity)
    (authorized eligible :
      Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
    [DecidableRel authorized] [DecidableRel eligible]
    {s : S} {next rival : Call} {old : Authorized.Assignment}
    (live : GrantAuthorization.Live s.reservation.context next (old + 1) s)
    (same : rival.key = next.key) (expected : rival.request.expected = some old)
    (fresh : s.completion.records (rival.key, rival.operation) = none) :
    ∀ assignment, (s.reserveGrant limit charge authorized eligible rival.key rival.operation rival.request).1 ≠
      .grant (.recorded (.granted assignment)) := by
  intro assignment granted
  have assigned := ((s.fresh_grant_iff limit charge authorized eligible rival.key rival.operation
    rival.request assignment fresh).mp granted).2
  have current := s.completion.pending_dispatch_authority next.key live.2.1
  simp [Authorized.State.assign, same, current, expected] at assigned

end

/-- Under a policy consulting the current assignment for fresh reports,
an exact retry by the superseded producer recovers its original citation.
A previously unseen event from it cannot establish another citation.
The comparison and admission need one coherent authority observation. -/
public theorem superseded_reports {Name Fact Allocation Context Operation Claimant Claim Work : Type*}
    [DecidableEq Name] [DecidableEq Fact] [DecidableEq Allocation]
    {s : State Allocation Context Operation Claimant Claim Work}
    {next : GrantProposal.Call Operation Claimant (Placement Allocation Claim Work)}
    {old : Authorized.Assignment}
    (live : GrantAuthorization.Live s.reservation.context next (old + 1) s)
    (history : ShardReportIdentity.State Key Name (Key × Authorized.Assignment) Fact)
    (accepted canonical late : ShardReportIdentity.Report Key Name (Key × Authorized.Assignment) Fact)
    (recorded : history.receipts accepted.address = some ⟨accepted, canonical⟩)
    (unseen : history.receipts late.address = none)
    (original : accepted.parent = next.key) (recordedProducer : accepted.producer = (next.key, old))
    (sameKey : late.parent = next.key) (superseded : late.producer = (next.key, old)) :
    let permitted := fun report : ShardReportIdentity.Report Key Name (Key × Authorized.Assignment) Fact =>
      decide (report.producer.1 = report.parent ∧
        s.completion.authority report.parent = .pending (some report.producer.2))
    permitted accepted = false ∧ history.admit accepted (permitted accepted) = (.accepted canonical, history) ∧
    history.admit late (permitted late) = (.unauthorized, history) := by
  intro permitted
  refine ⟨?_, history.admit_exact_replay _ _ _ recorded, ?_⟩
  · have current := s.completion.pending_dispatch_authority next.key live.2.1
    simp [permitted, original, current, recordedProducer]
  have current := s.completion.pending_dispatch_authority next.key live.2.1
  have denied : permitted late = false := by simp [permitted, sameKey, current, superseded]
  rw [denied]
  exact history.admit_unauthorized late unseen

/-- A distinct journal identity isolates the entire old inbox, including
its open marker and every report position, from any number of events on the
new attempt or unrelated attempts. -/
public theorem other_attempts_preserve {Attempt Name Job Diagnostic Terminal : Type*}
    [DecidableEq Attempt] [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (old : Attempt)
    (checkpoint : Evaluator.ReportDelivery.State Name Job Diagnostic Terminal)
    (past extra : List (Attempt × Evaluator.ReportDelivery.Event Name Job Diagnostic Terminal))
    (other : ∀ item ∈ extra, item.1 ≠ old) :
    Journal.replay old checkpoint (past ++ extra) = Journal.replay old checkpoint past := by
  rw [Journal.replay_append]
  unfold Journal.replay
  rw [(List.filterMap_eq_nil_iff (l := extra)).mpr (by
    rintro ⟨attempt, event⟩ member
    exact ite_eq_right (other _ member))]
  rfl

/-- The first execution holds one unit. With the same arrival and
comparison the replacement is refused in a one-unit pool. Two units
allow a simultaneous charge with an exact historical receipt on retry. -/
public theorem replacement_capacity :
    let old : GrantProposal.Call Nat Unit (Placement Nat Unit Nat) :=
      ⟨⟨0, 0⟩, 0, ⟨(), none, ⟨(), [0], 0⟩⟩⟩
    let next := { old with
      operation := 1, request.expected := some 0,
      request.descriptor.allocations := [1], request.descriptor.work := 1 }
    let initial : State Nat Unit Nat Unit Unit Nat :=
      ⟨⟨∅, ()⟩, GrantRecovery.State.empty.reserve old.key⟩
    let grant := fun (units : Nat) (s : State Nat Unit Nat Unit Unit Nat)
        (call : GrantProposal.Call Nat Unit (Placement Nat Unit Nat)) =>
      s.reserveGrant (fun _ (_ : Unit) => units) (fun _ _ _ => 1)
        (fun _ _ => True) (fun _ _ => True) call.key call.operation call.request
    let one := grant 1 initial old
    let two := grant 2 initial old
    let replaced := grant 2 two.2 next
    one.1 = .grant (.recorded (.granted 0)) ∧ one.2.reservation.held = {0} ∧
      grant 1 one.2 next = (.reservationRefused, one.2) ∧
      two.1 = .grant (.recorded (.granted 0)) ∧
      replaced.1 = .grant (.recorded (.granted 1)) ∧
      replaced.2.reservation.held = {0, 1} ∧
      replaced.2.completion.pendingDispatch old.key = some ⟨1, (), 1, next.request.descriptor⟩ ∧
      grant 2 replaced.2 old = (.grant (.recorded (.granted 0)), replaced.2) := by
  intro old next initial grant one two replaced
  exact ⟨rfl, rfl, rfl, rfl, rfl, by decide +revert, rfl, rfl⟩

/-- Three fresh grants with disjoint allocations can alternate between two
journal attempt numbers. Inequality only with the immediately preceding
number leaves the third grant using the first producer's journal. -/
public theorem assignment_does_not_freshen_attempt :
    let first : GrantProposal.Call Nat Unit (Placement Nat Unit Nat) :=
      ⟨⟨0, 0⟩, 0, ⟨(), none, ⟨(), [0], 0⟩⟩⟩
    let second := { first with
      operation := 1, request.expected := some 0,
      request.descriptor.allocations := [1], request.descriptor.work := 1 }
    let third := { first with
      operation := 2, request.expected := some 1,
      request.descriptor.allocations := [2] }
    let initial : State Nat Unit Nat Unit Unit Nat :=
      ⟨⟨∅, ()⟩, GrantRecovery.State.empty.reserve first.key⟩
    let grant := fun (s : State Nat Unit Nat Unit Unit Nat)
        (call : GrantProposal.Call Nat Unit (Placement Nat Unit Nat)) =>
      s.reserveGrant (fun _ (_ : Unit) => (3 : Nat)) (fun _ _ _ => 1)
        (fun _ _ => True) (fun _ _ => True) call.key call.operation call.request
    let a := grant initial first
    let b := grant a.2 second
    let c := grant b.2 third
    a.1 = .grant (.recorded (.granted 0)) ∧ b.1 = .grant (.recorded (.granted 1)) ∧
      c.1 = .grant (.recorded (.granted 2)) ∧
      first.request.descriptor.work ≠ second.request.descriptor.work ∧
      second.request.descriptor.work ≠ third.request.descriptor.work ∧
      first.request.descriptor.work = third.request.descriptor.work := by
  exact ⟨rfl, rfl, rfl, by decide, by decide, rfl⟩

/-- Once both results qualify as evidence, adding a second observation
for the same source occurrence and effective inputs discharges no further
requests under the source-only standing policy. This does not identify
their job reports or make an open prefix a qualifying terminal result. -/
public theorem same_inputs_same_standing {Request Id Input Provenance Name Job Diagnostic : Type*}
    (permitted : Request → Set (Id × Input)) (accepted : Set Request)
    (known : Set (Result Id Input Provenance Name Job Diagnostic))
    (old next : Result Id Input Provenance Name Job Diagnostic) (historical : old ∈ known)
    (occurrence : next.source.id = old.source.id)
    (inputs : next.source.effectiveInputs = old.source.effectiveInputs) :
    StandingDemand.outstanding permitted accepted (known ∪ {next}) =
      StandingDemand.outstanding permitted accepted known := by
  rw [StandingDemand.outstanding_union, Set.inter_eq_left]
  intro request remains
  refine ⟨remains.1, ?_⟩
  rintro ⟨candidate, singleton, allowed⟩
  obtain rfl : candidate = next := singleton
  rw [occurrence, inputs] at allowed
  exact remains.2 ⟨old, historical, allowed⟩

open WorkerExecution
open Evaluator.ReportStream (Reports)

/-- Project an interleaving onto its report inbox. The producer can emit a
positive report and remain active, or become quiescent without delivering
a terminal. No decision based on that inbox can distinguish those two
histories, even though settlement has different effects. -/
public theorem open_prefix_does_not_decide_quiescence :
    let Trace := List (WorkerExecution.Event Unit ⊕ Evaluator.ReportDelivery.Event Unit Unit Unit Unit)
    let inbox := fun history : Trace =>
      Evaluator.ReportDelivery.State.initial.run (history.filterMap Sum.getRight?)
    let phase := fun history : Trace =>
      (history.filterMap Sum.getLeft?).foldl Phase.advance .held
    let running : Trace := [.inl .begin, .inl .start, .inr (.report 0 () (.ok ()))]
    let interrupted := running ++ [.inl .confirmQuiescence]
    inbox running = inbox interrupted ∧
      (inbox running).reports.positions[0]? = some ((), .ok ()) ∧
      (inbox running).marker = none ∧
      (phase running).outstanding ∧
      ((phase running).advance (.settle : WorkerExecution.Event Unit)).holds ∧
      ¬ ((phase interrupted).advance (.settle : WorkerExecution.Event Unit)).holds ∧
      ¬ ∃ quiet : Evaluator.ReportDelivery.State Unit Unit Unit Unit → Prop,
        ∀ history ∈ [running, interrupted], quiet (inbox history) ↔ phase history = .quiescent := by
  intro Trace inbox phase running interrupted
  refine ⟨rfl, ?_, rfl, .inl trivial, ?_, ?_, ?_⟩
  · exact Reports.receive_fresh Reports.empty none 0 () (.ok ()) rfl
      (by simp [Reports.empty]) (by simp [Reports.empty])
  · exact show Phase.active ≠ .settled by decide
  · exact fun held => held rfl
  · rintro ⟨quiet, decides⟩
    have closed := (decides interrupted (by simp)).mpr rfl
    have impossible : Phase.active = .quiescent := (decides running (by simp)).mp closed
    contradiction

end Hydra.Evaluation.Recovery
