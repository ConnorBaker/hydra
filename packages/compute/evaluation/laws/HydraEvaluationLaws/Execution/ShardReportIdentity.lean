module

public import HydraEvaluationLaws.Execution.ShardAuthority
public import HydraIngestion.EvaluationFailover
public import HydraAuthorityLaws.Execution.GrantAuthorization
public import HydraAuthority.InvocationNamespace
public import HydraAuthorityLaws.Execution.RequestResolution
public import HydraAuthority.WorkerRecovery
public import HydraAuthority.AuthorityPromotion
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Basic
import all HydraCompletionApi.AuthorizedCompletion
import all HydraIngestion.EvaluationJournal
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.ReservedGrant
import all HydraCompletionApi.Reservation
import all HydraAuthority.WorkerExecution
import all HydraIngestion.ReportDelivery
import all HydraIngestion.ReportStream
import all HydraAuthorityLaws.Execution.RequestResolution

/-!
# Citations from replacement shards

One positive answer belongs to a parent evaluation and a full name. The
first accepted answer fixes its citation. A replacement may report the same
fact from another journal, while the first citation remains the evidence for
all realizations selected from that answer.

The admission guard is the authority's check at the effect. It covers the
current assignment, scope, and effective input. A historical receipt can
be read without a current assignment. It supplies no authority for a fresh
event or for dispatch. The supplied producer identity names the exact journal,
including distinctions between authorities and replacement attempts.
-/

namespace Hydra.Evaluation.ShardReportIdentity

/-- An attributed positive report. The fact is the normalized answer under
its accepted input context. Producer-local details stay in its citation. -/
public structure Report (Parent Name Producer Fact : Type*) where
  /-- The parent invocation bound to the producer. -/
  parent : Parent
  /-- The full job name in the parent's namespace. -/
  name : Name
  /-- The immutable identity of this producer's journal. -/
  producer : Producer
  /-- A committed position within that journal. -/
  ordinal : Nat
  /-- The normalized positive observation. -/
  fact : Fact
  deriving DecidableEq, Repr

variable {Parent Name Producer Fact : Type*}

/-- The key at which a parent observes a positive answer. -/
public def Report.logicalKey (report : Report Parent Name Producer Fact) : Parent × Name :=
  (report.parent, report.name)

/-- The key at which the receiver observes a report receipt. -/
public def Report.address (report : Report Parent Name Producer Fact) : Producer × Nat :=
  (report.producer, report.ordinal)

/-- What was presented at a physical position and which canonical answer was
returned for it. Both values survive exact retry. -/
public structure Receipt (Parent Name Producer Fact : Type*) where
  /-- The report committed at the physical position. -/
  submitted : Report Parent Name Producer Fact
  /-- The original report selected by the parent. -/
  canonical : Report Parent Name Producer Fact
  deriving DecidableEq, Repr

/-- The report decision, independently of any work selection or grant. -/
public inductive Reply (Parent Name Producer Fact : Type*) where
  /-- The parent retained this original report. -/
  | accepted (canonical : Report Parent Name Producer Fact)
  /-- A stored position or known name disagrees with this submission. -/
  | conflict
  /-- An unrecorded submission has lost its authority or fails the guard. -/
  | unauthorized
  deriving DecidableEq, Repr

/-- The parent's observations and the receipts used to replay them. -/
public structure State (Parent Name Producer Fact : Type*) where
  /-- The first accepted answer at each logical report key. -/
  canonical : Parent × Name → Option (Report Parent Name Producer Fact)
  /-- The exact accepted receipt at each physical report address. -/
  receipts : Producer × Nat → Option (Receipt Parent Name Producer Fact)

namespace State

/-- A parent with no observed reports and an empty physical history. -/
public def empty : State Parent Name Producer Fact := ⟨fun _ => none, fun _ => none⟩

variable [DecidableEq Parent] [DecidableEq Name] [DecidableEq Producer] [DecidableEq Fact]

/-- Recover an exact historical receipt before consulting the guard. A newly
authorized and compatible report installs its own receipt. Only the first
report at the logical key installs the canonical answer. -/
public def admit (state : State Parent Name Producer Fact)
    (report : Report Parent Name Producer Fact) (authorized : Bool) :
    Reply Parent Name Producer Fact × State Parent Name Producer Fact :=
  match state.receipts report.address with
  | some prior =>
    if prior.submitted = report then (.accepted prior.canonical, state)
    else (.conflict, state)
  | none =>
    if !authorized then (.unauthorized, state)
    else
      match state.canonical report.logicalKey with
      | some prior =>
        if prior.fact = report.fact then
          (.accepted prior,
            ⟨state.canonical, Function.update state.receipts report.address (some ⟨report, prior⟩)⟩)
        else (.conflict, state)
      | none =>
        (.accepted report,
          ⟨Function.update state.canonical report.logicalKey (some report),
            Function.update state.receipts report.address (some ⟨report, report⟩)⟩)

/-- An exact receipt replays without changing authority or observations. -/
public theorem admit_exact_replay (state : State Parent Name Producer Fact)
    (report canonical : Report Parent Name Producer Fact) (authorized : Bool)
    (recorded : state.receipts report.address = some ⟨report, canonical⟩) :
    state.admit report authorized = (.accepted canonical, state) := by
  simp [admit, recorded]

/-- The receiver rejects a changed submission at an occupied physical address. -/
public theorem admit_address_conflict (state : State Parent Name Producer Fact)
    (report : Report Parent Name Producer Fact) (prior : Receipt Parent Name Producer Fact)
    (authorized : Bool) (recorded : state.receipts report.address = some prior)
    (different : prior.submitted ≠ report) :
    state.admit report authorized = (.conflict, state) := by
  simp [admit, recorded, different]

/-- A new physical event without current authority changes neither map. -/
public theorem admit_unauthorized (state : State Parent Name Producer Fact)
    (report : Report Parent Name Producer Fact) (unseen : state.receipts report.address = none) :
    state.admit report false = (.unauthorized, state) := by
  simp [admit, unseen]

/-- A first authorized report fixes the canonical citation and returns it. -/
public theorem admit_first (state : State Parent Name Producer Fact)
    (report : Report Parent Name Producer Fact) (fresh : state.receipts report.address = none)
    (unknown : state.canonical report.logicalKey = none) :
    let next := state.admit report true
    next.1 = .accepted report ∧
      next.2.canonical report.logicalKey = some report ∧
      next.2.receipts report.address = some ⟨report, report⟩ := by
  simp [admit, fresh, unknown]

/-- A compatible replacement returns the first citation and records a separate
physical receipt for the replacement. -/
public theorem admit_compatible (state : State Parent Name Producer Fact)
    (report canonical : Report Parent Name Producer Fact)
    (fresh : state.receipts report.address = none)
    (known : state.canonical report.logicalKey = some canonical) (agrees : canonical.fact = report.fact) :
    let next := state.admit report true
    next.1 = .accepted canonical ∧ next.2.canonical = state.canonical ∧
      next.2.receipts report.address = some ⟨report, canonical⟩ := by
  simp [admit, fresh, known, agrees]

/-- A different fact at the same logical key cannot replace an accepted report. -/
public theorem admit_fact_conflict (state : State Parent Name Producer Fact)
    (report canonical : Report Parent Name Producer Fact)
    (fresh : state.receipts report.address = none)
    (known : state.canonical report.logicalKey = some canonical) (disagrees : canonical.fact ≠ report.fact) :
    state.admit report true = (.conflict, state) := by
  simp [admit, fresh, known, disagrees]

/-- A canonical report is stored under its logical key and has its original
physical receipt. Each receipt links its exact addressed submission to the
canonical report for that same fact. -/
public def Valid (state : State Parent Name Producer Fact) : Prop :=
  (∀ key canonical, state.canonical key = some canonical →
    canonical.logicalKey = key ∧ state.receipts canonical.address = some ⟨canonical, canonical⟩) ∧
  ∀ address receipt, state.receipts address = some receipt →
    receipt.submitted.address = address ∧
      state.canonical receipt.submitted.logicalKey = some receipt.canonical ∧
      receipt.canonical.fact = receipt.submitted.fact

omit [DecidableEq Parent] [DecidableEq Name] [DecidableEq Producer] [DecidableEq Fact] in
public theorem valid_empty : (empty : State Parent Name Producer Fact).Valid := by
  simp [Valid, empty]

/-- Every previously accepted logical or physical observation stays readable. -/
public def Extends (before after : State Parent Name Producer Fact) : Prop :=
  (∀ key report, before.canonical key = some report → after.canonical key = some report) ∧
  ∀ key receipt, before.receipts key = some receipt → after.receipts key = some receipt

omit [DecidableEq Parent] [DecidableEq Name] [DecidableEq Producer] [DecidableEq Fact] in
public theorem Extends.trans {first middle last : State Parent Name Producer Fact}
    (left : first.Extends middle) (right : middle.Extends last) : first.Extends last :=
  ⟨fun key value known => right.1 key value (left.1 key value known),
    fun key value known => right.2 key value (left.2 key value known)⟩

/-- Guarded admission only adds previously absent observations. -/
public theorem admit_extends (state : State Parent Name Producer Fact)
    (report : Report Parent Name Producer Fact) (authorized : Bool) :
    state.Extends (state.admit report authorized).2 := by
  unfold admit
  refine ⟨fun k r h => ?_, fun a r h => ?_⟩ <;> repeat (first | split | simp_all [Function.update_apply])
  all_goals grind

/-- Admission preserves the interpretation of both indexes and their common
citation. In particular, a held receipt cannot point at a later replacement. -/
public theorem admit_preserves_valid (state : State Parent Name Producer Fact)
    (report : Report Parent Name Producer Fact) (authorized : Bool) (valid : state.Valid) :
    (state.admit report authorized).2.Valid := by
  have ext := state.admit_extends report authorized
  cases occupied : state.receipts report.address with
  | some prior => by_cases h : prior.submitted = report <;> simpa [admit, occupied, h] using valid
  | none =>
    cases authorized
    · simpa [admit, occupied] using valid
    · cases recalled : state.canonical report.logicalKey with
      | some canonical =>
        by_cases agrees : canonical.fact = report.fact
        · simp only [admit, occupied, recalled, agrees, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at ext ⊢
          refine ⟨fun k c h => ⟨(valid.1 k c h).1, ext.2 _ _ (valid.1 k c h).2⟩, fun a r h => ?_⟩
          by_cases same : a = report.address <;> dsimp only at h
          · subst a; simp_all; subst r; exact ⟨rfl, recalled, agrees⟩
          · rw [Function.update_of_ne same] at h; exact valid.2 a r h
        · simpa [admit, occupied, recalled, agrees] using valid
      | none =>
        simp only [admit, occupied, recalled, Bool.not_true, Bool.false_eq_true, ite_false] at ext ⊢
        refine ⟨fun k c h => ?_, fun a r h => ?_⟩ <;> dsimp only at h
        · by_cases same : k = report.logicalKey <;> [subst k; rw [Function.update_of_ne same] at h]
          · simp only [Function.update_self, Option.some.injEq] at h; subst c; exact ⟨rfl, Function.update_self _ _ _⟩
          · exact ⟨(valid.1 k c h).1, ext.2 _ _ (valid.1 k c h).2⟩
        · by_cases same : a = report.address <;> [subst a; rw [Function.update_of_ne same] at h]
          · simp only [Function.update_self, Option.some.injEq] at h; subst r; exact ⟨rfl, Function.update_self _ _ _, rfl⟩
          · obtain ⟨sa, c, sf⟩ := valid.2 a r h; exact ⟨sa, ext.1 _ _ c, sf⟩

/-- An accepted reply cites the observed first report for its input fact.
The new receipt and the original receipt can both be recovered by address. -/
public theorem accepted_cites (state : State Parent Name Producer Fact)
    (report canonical : Report Parent Name Producer Fact) (authorized : Bool)
    (valid : state.Valid) (accepted : (state.admit report authorized).1 = .accepted canonical) :
    canonical.logicalKey = report.logicalKey ∧ canonical.fact = report.fact ∧
      (state.admit report authorized).2.canonical report.logicalKey = some canonical ∧
      (state.admit report authorized).2.receipts report.address = some ⟨report, canonical⟩ ∧
      (state.admit report authorized).2.receipts canonical.address = some ⟨canonical, canonical⟩ := by
  have receipt : (state.admit report authorized).2.receipts report.address = some ⟨report, canonical⟩ := by
    unfold admit at accepted ⊢
    cases occupied : state.receipts report.address with
    | some prior => by_cases exactReport : prior.submitted = report <;> simp_all; cases prior; cases accepted; cases exactReport; rfl
    | none =>
      cases authorized
      · simp [occupied] at accepted
      · cases recalled : state.canonical report.logicalKey with
        | none => simp_all
        | some original => by_cases agrees : original.fact = report.fact <;> simp_all
  have nextValid := state.admit_preserves_valid report authorized valid
  obtain ⟨_, observed, agrees⟩ := nextValid.2 _ _ receipt
  obtain ⟨sameKey, firstReceipt⟩ := nextValid.1 _ _ observed
  exact ⟨sameKey, agrees, observed, receipt, firstReceipt⟩

/-- A transition records one observation under the guard evaluated at that effect. -/
public inductive Step : State Parent Name Producer Fact → State Parent Name Producer Fact → Prop
  | admit (state : State Parent Name Producer Fact) (report : Report Parent Name Producer Fact)
      (authorized : Bool) : Step state (state.admit report authorized).2

/-- Later accepted or rejected reports preserve all earlier observations. The
guard can change along the history, for example when a producer is replaced. -/
public theorem extends_of_steps {before after : State Parent Name Producer Fact}
    (steps : Relation.ReflTransGen Step before after) : before.Extends after := by
  induction steps with
  | refl => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | tail _ step ih => cases step; exact ih.trans (admit_extends _ _ _)

/-- Well-formed histories remain well-formed over any finite changes of
authority and reports. -/
public theorem valid_of_steps {before after : State Parent Name Producer Fact}
    (steps : Relation.ReflTransGen Step before after) (valid : before.Valid) : after.Valid := by
  induction steps with
  | refl => exact valid
  | tail _ step ih => cases step; exact admit_preserves_valid _ _ _ ih

/-- A producer can recover its original receipt after a lost reply, even when
a replacement has already supplied other accepted events. -/
public theorem replay_after_replacement {before after : State Parent Name Producer Fact}
    (steps : Relation.ReflTransGen Step before after)
    (report canonical : Report Parent Name Producer Fact)
    (recorded : before.receipts report.address = some ⟨report, canonical⟩) :
    after.admit report false = (.accepted canonical, after) :=
  after.admit_exact_replay report canonical false ((extends_of_steps steps).2 _ _ recorded)

end State

/-- An authorized replacement may start its journal at the same ordinal as
its predecessor. The physical receipts remain distinct and both return the
first citation. A new event from the old
producer is refused, and changing the parent at an occupied address conflicts. -/
public theorem replacement_example :
    let first : Report Nat (List String) Nat Nat := ⟨10, ["ci", "job"], 2, 0, 12⟩
    let replacement := { first with producer := 3 }
    let stale := { first with ordinal := 1 }
    let altered := { first with parent := 20 }
    let initial : State Nat (List String) Nat Nat := .empty
    let offered := initial.admit first true
    let moved := offered.2.admit replacement true
    moved.1 = .accepted first ∧
      (moved.2.admit first false).1 = .accepted first ∧
      (moved.2.admit replacement false).1 = .accepted first ∧
      (moved.2.admit stale false).1 = .unauthorized ∧
      (moved.2.admit altered true).1 = .conflict := by
  decide

end Hydra.Evaluation.ShardReportIdentity

/-!
# Authorizing named reports at a shard frontier

The frontier justifies new positive evidence. It does not change the meaning
of receipts when it replaces a child. Each transition below examines the
frontier at the proposed admission effect. The runtime must implement that
check and effect against one coherent authority state.
-/

namespace Hydra.Evaluation.ShardReportAuthority

open ShardAuthority (Assignment Obligation Policy)

/-- The producing obligation and exact assignment. The worker identity here
identifies its provisioned journal, including the authority that names it. -/
public abbrev Producer (Id Worker : Type*) := Id × Assignment Worker

variable {Operation Id Worker Scope Certificate Parent Name Fact : Type*}

/-- This report can make a fresh observation for the declared parent. The
input predicate relates its evidence to the parent and the authenticated
producer binding. The frontier supplies the current assignment and scope. -/
public def Authorized
    (authority : ShardAuthority.State Operation Id Worker Scope Certificate Name)
    (denote : Scope → Set Name) (parent : Parent)
    (boundInput : ShardReportIdentity.Report Parent Name (Producer Id Worker) Fact → Prop)
    (report : ShardReportIdentity.Report Parent Name (Producer Id Worker) Fact) : Prop :=
  report.parent = parent ∧ boundInput report ∧
    authority.authorized report.producer.1 report.producer.2 ∧
      ∃ obligation, authority.frontier report.producer.1 = some obligation ∧
        report.name ∈ denote obligation.scope

variable [DecidableEq Parent] [DecidableEq Name] [DecidableEq Id] [DecidableEq Worker] [DecidableEq Fact]

/-- Check the frontier for a new event and retain its canonical citation.
Exact retries use a previously committed receipt. -/
public noncomputable def admit
    (authority : ShardAuthority.State Operation Id Worker Scope Certificate Name)
    (denote : Scope → Set Name) (parent : Parent)
    (boundInput : ShardReportIdentity.Report Parent Name (Producer Id Worker) Fact → Prop)
    (history : ShardReportIdentity.State Parent Name (Producer Id Worker) Fact)
    (report : ShardReportIdentity.Report Parent Name (Producer Id Worker) Fact) :
    ShardReportIdentity.Reply Parent Name (Producer Id Worker) Fact ×
      ShardReportIdentity.State Parent Name (Producer Id Worker) Fact := by
  classical
  exact if report.parent = parent then
    history.admit report (decide (Authorized authority denote parent boundInput report))
  else (.unauthorized, history)

/-- The current frontier guard changes neither the receipt nor the history
returned by exact replay. -/
public theorem replay_receipt
    (authority : ShardAuthority.State Operation Id Worker Scope Certificate Name)
    (denote : Scope → Set Name) (parent : Parent)
    (boundInput : ShardReportIdentity.Report Parent Name (Producer Id Worker) Fact → Prop)
    (history : ShardReportIdentity.State Parent Name (Producer Id Worker) Fact)
    (report canonical : ShardReportIdentity.Report Parent Name (Producer Id Worker) Fact)
    (withinParent : report.parent = parent)
    (recorded : history.receipts report.address = some ⟨report, canonical⟩) :
    admit authority denote parent boundInput history report = (.accepted canonical, history) := by
  unfold admit; simp only [ite_eq_left withinParent]
  exact history.admit_exact_replay report canonical _ recorded

/-- A previously unseen event from an unassigned or fenced producer makes no
change to the immutable evidence history, even if its answer matches a known
job. -/
public theorem refuse_fenced
    (authority : ShardAuthority.State Operation Id Worker Scope Certificate Name)
    (denote : Scope → Set Name) (parent : Parent)
    (boundInput : ShardReportIdentity.Report Parent Name (Producer Id Worker) Fact → Prop)
    (history : ShardReportIdentity.State Parent Name (Producer Id Worker) Fact)
    (report : ShardReportIdentity.Report Parent Name (Producer Id Worker) Fact)
    (fresh : history.receipts report.address = none)
    (fenced : ¬ authority.authorized report.producer.1 report.producer.2) :
    admit authority denote parent boundInput history report = (.unauthorized, history) := by
  classical
  have denied : ¬ Authorized authority denote parent boundInput report := fun allowed => fenced allowed.2.2.1
  unfold admit; rw [decide_eq_false denied, history.admit_unauthorized report fresh]; simp

/-- A newly accepted event is bound to the declared parent and input, and
lies within the active child's delegated scope. -/
public theorem fresh_accepted_authorized
    (authority : ShardAuthority.State Operation Id Worker Scope Certificate Name)
    (denote : Scope → Set Name) (parent : Parent)
    (boundInput : ShardReportIdentity.Report Parent Name (Producer Id Worker) Fact → Prop)
    (history : ShardReportIdentity.State Parent Name (Producer Id Worker) Fact)
    (report canonical : ShardReportIdentity.Report Parent Name (Producer Id Worker) Fact)
    (fresh : history.receipts report.address = none)
    (accepted : (admit authority denote parent boundInput history report).1 = .accepted canonical) :
    Authorized authority denote parent boundInput report := by
  classical
  by_contra denied
  unfold admit at accepted; rw [decide_eq_false denied, history.admit_unauthorized report fresh] at accepted; simp at accepted

/-- Installing a new assignment fences unseen reports from every superseded
epoch of that obligation. A reply lost before the fresh claim remains
recoverable with `replay_receipt`. No new work can cite the rejected event. -/
public theorem claim_fences_reports [DecidableEq Operation]
    (authority : ShardAuthority.State Operation Id Worker Scope Certificate Name)
    (policy : Policy Id Worker Scope Certificate Name)
    (operation : Operation) (id : Id) (expected : Nat) (worker : Worker)
    (freshClaim : authority.records operation = none)
    (obligation : Obligation Scope Worker) (found : authority.frontier id = some obligation)
    (current : obligation.epoch = expected)
    (parent : Parent)
    (boundInput : ShardReportIdentity.Report Parent Name (Producer Id Worker) Fact → Prop)
    (history : ShardReportIdentity.State Parent Name (Producer Id Worker) Fact)
    (report : ShardReportIdentity.Report Parent Name (Producer Id Worker) Fact)
    (freshReport : history.receipts report.address = none)
    (sameScope : report.producer.1 = id) (older : report.producer.2.epoch ≤ expected) :
    let next := (authority.perform policy operation (.claim id expected worker)).2
    admit next policy.denote parent boundInput history report = (.unauthorized, history) := by
  refine refuse_fenced _ _ parent boundInput history report freshReport ?_
  rw [sameScope]
  exact (authority.claim_fences policy operation id expected worker freshClaim obligation found current).2.2 _ older

end Hydra.Evaluation.ShardReportAuthority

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
  have assign : (s.completion.authority.assign next.key next.request.expected).1 = some (assignment + 1) := by
    simp [Authorized.State.assign, same, s.completion.pending_dispatch_authority old.key live.2.1, expected]
  have granted : effect.1 = .grant (.recorded (.granted (assignment + 1))) :=
    (s.fresh_grant_iff limit charge authorized eligible next.key next.operation next.request _ fresh).mpr ⟨fits, assign⟩
  have installed := s.fresh_grant_installs limit charge authorized eligible next.key next.operation next.request _ fresh granted
  have distinct : (old.key, old.operation) ≠ (next.key, next.operation) := fun eq => by
    have r := live.1; rw [eq, fresh] at r; contradiction
  have retained : effect.2.completion.records (old.key, old.operation) = some ⟨old.request, .granted assignment⟩ := by
    have acc := (s.reservation.reserve_succeeds_iff limit charge authorized eligible _).mpr fits
    simp [effect, State.reserveGrant, fresh, acc, assign, GrantRecovery.State.grant,
      GrantRecovery.State.remember, Hydra.Semantics.WithReceipts.updateKey, distinct, live.1]
  exact ⟨granted, GrantAuthorization.live_through_history limit charge authorized eligible s next _ [] fresh granted (by simp),
    live.fresh_disjoint limit charge authorized eligible fresh granted, congrArg Reservation.State.held installed.1, retained,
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
  simp [Authorized.State.assign, same, s.completion.pending_dispatch_authority next.key live.2.1, expected] at assigned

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
  have current := s.completion.pending_dispatch_authority next.key live.2.1
  exact ⟨by simp [permitted, original, current, recordedProducer], history.admit_exact_replay _ _ _ recorded,
    by rw [show permitted late = false by simp [permitted, sameKey, current, superseded]]; exact history.admit_unauthorized late unseen⟩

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
  rw [(List.filterMap_eq_nil_iff (l := extra)).mpr fun ⟨_, _⟩ member => ite_eq_right (other _ member)]; rfl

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
      grant 2 replaced.2 old = (.grant (.recorded (.granted 0)), replaced.2) :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide +revert, rfl, rfl⟩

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
      first.request.descriptor.work = third.request.descriptor.work :=
  ⟨rfl, rfl, rfl, by decide, by decide, rfl⟩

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
  exact fun _ remains => ⟨remains.1, fun ⟨_, rfl, allowed⟩ => remains.2 ⟨old, historical,
    by rwa [← occurrence, ← inputs]⟩⟩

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
  refine ⟨rfl, Reports.receive_fresh Reports.empty none 0 () (.ok ()) rfl (by simp [Reports.empty]) (by simp [Reports.empty]),
    rfl, .inl trivial, show Phase.active ≠ .settled by decide, fun held => held rfl, fun ⟨_, decides⟩ => ?_⟩
  have h : Phase.active = .quiescent := (decides running (by simp)).mp ((decides interrupted (by simp)).mpr rfl)
  contradiction

end Hydra.Evaluation.Recovery

namespace Hydra.AuthorityPromotion

section Evaluation

open Hydra.Evaluation
open Hydra.Evaluator.ReportDelivery (Event)
open Hydra.Evaluator.ReportStream (EndMarker)

variable {Invocation Id Key Provenance Name Job Diagnostic Terminal : Type*}
  [DecidableEq Invocation] [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]

/-- An authoritative read retains the accepted evaluation report at its exact
position and observes the same named result after any covered history. -/
public theorem evaluation_report_survives
    {before after : State (Invocation × Event Name Job Diagnostic Terminal)}
    (history : Relation.ReflTransGen State.Step before after)
    {epoch : Nat} {snapshot : List (Invocation × Event Name Job Diagnostic Terminal)}
    (served : after.CanServe epoch snapshot) (invocation : Invocation)
    (checkpoint : Hydra.Evaluator.ReportDelivery.State Name Job Diagnostic Terminal)
    (source : InputObservation Id Key Provenance) (position : Nat) (name : Name)
    (answer : Except Diagnostic Job)
    (accepted : (Journal.replay invocation checkpoint before.protectedLog).reports.positions[position]? =
      some (name, answer)) :
    let recovered := Journal.replay invocation checkpoint snapshot
    recovered.reports.positions[position]? = some (name, answer) ∧
      (recovered.project source).discovery.lookup name = answer.recOn Outcome.error Outcome.present ∧
      recovered.deliver (.report position name answer) = recovered ∧
      recovered.actions (.report position name answer) = [] :=
  Journal.Failover.acknowledged_report_survives invocation checkpoint List.prefix_rfl
    List.prefix_rfl (State.served_prefix_of_steps history served) source position name answer accepted

/-- Once protection covers a retained terminal marker and its full report
range, a later authoritative read reconstructs the same evaluation inbox. -/
public theorem evaluation_seal_survives
    {before after : State (Invocation × Event Name Job Diagnostic Terminal)}
    (history : Relation.ReflTransGen State.Step before after)
    {epoch : Nat} {snapshot : List (Invocation × Event Name Job Diagnostic Terminal)}
    (served : after.CanServe epoch snapshot) (invocation : Invocation)
    (checkpoint : Hydra.Evaluator.ReportDelivery.State Name Job Diagnostic Terminal)
    (marker : EndMarker Name Terminal)
    (retained : (Journal.replay invocation checkpoint before.protectedLog).marker = some marker)
    (complete : (Journal.replay invocation checkpoint before.protectedLog).reports.Complete
      marker.reportCount) :
    Journal.replay invocation checkpoint snapshot = Journal.replay invocation checkpoint before.protectedLog :=
  Journal.Failover.acknowledged_seal_survives invocation checkpoint List.prefix_rfl
    List.prefix_rfl (State.served_prefix_of_steps history served) marker retained complete

end Evaluation

end Hydra.AuthorityPromotion
