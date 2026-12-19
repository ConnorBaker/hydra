module

public import HydraEvaluationLaws.Execution.ShardAuthority
public import HydraEvaluationLaws.Execution.ShardReportIdentity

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
  unfold admit
  simp only [ite_eq_left withinParent]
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
  have denied : ¬ Authorized authority denote parent boundInput report :=
    fun allowed => fenced allowed.2.2.1
  unfold admit
  rw [decide_eq_false denied]
  rw [history.admit_unauthorized report fresh]
  simp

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
  unfold admit at accepted
  rw [decide_eq_false denied, history.admit_unauthorized report fresh] at accepted
  simp at accepted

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
  exact (authority.claim_fences policy operation id expected worker freshClaim obligation found current).2.2
    report.producer.2 older

end Hydra.Evaluation.ShardReportAuthority
