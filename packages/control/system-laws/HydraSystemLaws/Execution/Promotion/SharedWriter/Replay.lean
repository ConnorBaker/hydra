module

public import HydraSystemLaws.Execution.Promotion.SharedWriter.Supervisor
import Mathlib.Data.List.Infix

/-! Interpret each route on one interleaved commit history per physical
incarnation. A position is a byte boundary. Gaps need no dummy entries.
A provider must supply complete, authenticated histories and map each
committed transaction to its journal effects in commit order. -/

namespace Hydra.Completion.Promotion.SharedWriter

/-- One transaction, visible as a whole at its ending position. -/
public structure Batch (Entry : Type*) where
  /-- Position immediately after the commit record. -/
  stop : Nat
  /-- Ordered effects attributed to each logical scope. -/
  effects : List (String × Entry)
  deriving DecidableEq

variable {Entry : Type*}

/-- All complete commits through a given offset. -/
@[expose] public def through (log : List (Batch Entry)) (offset : Nat) :=
  log.filter fun b => decide (b.stop ≤ offset)

/-- Read the journal of one route, preserving order within each transaction. -/
@[expose] public def project (log : List (Batch Entry)) (scope : String) (p : Position) : List Entry :=
  (through log p.offset).flatMap fun b =>
    b.effects.filterMap fun (name, entry) => if name = scope then some entry else none

private theorem smaller {a b : Nat} (le : a ≤ b) (log : List (Batch Entry)) :
    through (through log b) a = through log a := by
  unfold through
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases h : x.stop ≤ a
  · simp [h, h.trans le]
  · simp [h]

/-- Agreement through a common boundary implies agreement at every earlier
cut, even if it falls in a gap or inside the next transaction. -/
public theorem project_eq {source target : List (Batch Entry)} {common cut : Position}
    (same : through source common.offset = through target common.offset)
    (covered : common.Covers cut) (scope : String) :
    project source scope cut = project target scope cut := by
  have exactCut := congrArg (fun log => through log cut.offset) same
  simp only [smaller covered.2] at exactCut
  simp only [project, exactCut]

private theorem through_prefix {log : List (Batch Entry)}
    (ordered : log.Pairwise fun x y => x.stop < y.stop)
    {a b : Nat} (le : a ≤ b) : through log a <+: through log b := by
  induction log with
  | nil => exact List.prefix_rfl
  | cons x xs ih =>
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp ordered
    by_cases included : x.stop ≤ a
    · obtain ⟨suffix, eq⟩ := ih tail
      refine ⟨suffix, ?_⟩
      simpa [through, included, included.trans le] using congrArg (List.cons x) eq
    · have empty : through (x :: xs) a = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        rcases List.mem_cons.mp hy with rfl | mem
        · simpa using included
        · exact fun h => included ((before y mem).le.trans (of_decide_eq_true h))
      rw [empty]
      exact List.nil_prefix

/-- Position coverage yields an actual prefix in every projection. -/
public theorem project_prefix {log : List (Batch Entry)}
    (ordered : log.Pairwise fun x y => x.stop < y.stop)
    (scope : String) {applied required : Position} (covers : applied.Covers required) :
    project log scope required <+: project log scope applied :=
  (through_prefix ordered covers.2).flatMap _

/-- A complete applied history of one physical process up to the stated cut. -/
public structure Stream (Entry : Type*) where
  /-- Last applied position on the interpreted lineage. -/
  applied : Position
  /-- Committed effects, including all routes in the switch. -/
  log : List (Batch Entry)
  /-- Commit positions increase in execution order. -/
  ordered : log.Pairwise fun x y => x.stop < y.stop
  /-- No uncommitted future effect is included. -/
  bounded : ∀ b ∈ log, b.stop ≤ applied.offset

variable {s : Switch}

/-- One physical correspondence for the entire consumed switch. Authenticate
the histories against the pinned processes and establish the shared prefix
independently of the numeric comparisons. The streams may diverge later. -/
public structure Replay (d : Consumed s) (Entry : Type*) where
  /-- Applied streams indexed by incarnation pin. -/
  history : String → Stream Entry
  /-- Boundary through which the two histories agree. -/
  common : Position
  /-- The source reaches the common boundary. -/
  source : (history s.binding.sourcePin).applied.Covers common
  /-- The candidate also reaches the common boundary. -/
  target : (history s.binding.targetPin).applied.Covers common
  /-- Equality of the complete interleaved prefix, before projection. -/
  same : through (history s.binding.sourcePin).log common.offset =
    through (history s.binding.targetPin).log common.offset
  /-- The common prefix protects every retained route cutoff. -/
  gates : ∀ e ∈ s.evidence, common.Covers (d.cuts e.request.scope).gate.watermark
  /-- All retained standby observations refer to this candidate stream. -/
  standby : ∀ e ∈ s.evidence, (history s.binding.targetPin).applied.Covers e.replayed.applied

namespace Replay

variable {d : Consumed s}

/-- Each closed authority interprets its protected log on the old incarnation. -/
public def Closed (r : Replay d Entry) (closed : Request → AuthorityHandoff.State Entry) : Prop :=
  ∀ e ∈ s.evidence,
    (closed e.request).admission = .fenced ∧
    (closed e.request).authority.writer.epoch = e.request.expected.epoch ∧
    (closed e.request).authority.protectedLog =
      project (r.history s.binding.sourcePin).log e.request.scope (d.cuts e.request.scope).gate.watermark

private theorem transferred {r : Replay d Entry} {closed : Request → AuthorityHandoff.State Entry}
    (old : r.Closed closed) {e : Ready} (present : e ∈ s.evidence) :
    (closed e.request).authority.protectedLog =
      project (r.history s.binding.targetPin).log e.request.scope (d.cuts e.request.scope).gate.watermark :=
  (old e present).2.2.trans (project_eq r.same (r.gates e present) _)

/-- All retained routes can promote at their own standby observations on
the same candidate. The candidate's applied stream covers each observation. -/
public theorem covers (r : Replay d Entry) {closed : Request → AuthorityHandoff.State Entry}
    (old : r.Closed closed) :
    ∀ q ∈ d.observed.plan.routes, ∃ e ∈ s.evidence, e.request = q ∧
      (d.cuts q.scope).route = .pending q ∧
      (d.cuts q.scope).exclusion = some ⟨q⟩ ∧
      (∀ scope writer pos, ((d.cuts q.scope).gate.authorize scope writer pos).1 = false) ∧
      (r.history s.binding.targetPin).applied.Covers e.replayed.applied ∧
      (closed q).authority.CanPromote
        ⟨q.candidate.epoch, project (r.history s.binding.targetPin).log q.scope e.replayed.applied⟩ := by
  intro q member
  obtain ⟨e, he, eq, pending, excluded, denied, eligible⟩ := d.covers closed
    (fun req => project (r.history s.binding.targetPin).log req.scope)
    (fun e h => (old e h).1) (fun e h => (old e h).2.1)
    (fun _ h => transferred old h)
    (fun req => project_prefix (r.history s.binding.targetPin).ordered req.scope) q member
  exact ⟨e, he, eq, pending, excluded, denied, r.standby e he, eligible⟩

/-- The same candidate history interprets a later confirmation. A read
protected on the predecessor survives publication and later handoffs. -/
public theorem publish (r : Replay d Entry) {closed : Request → AuthorityHandoff.State Entry}
    (old : r.Closed closed) {seen : Binding} {writer : Observation} {p : VerifiedPromotion}
    (ok : d.recover seen writer = some p)
    (applied : (r.history seen.targetPin).applied.Covers writer.applied)
    {before : AuthorityHandoff.State Entry} {snapshot : List Entry}
    (read : before.CanAuthorize p.ready.request.expected.epoch snapshot)
    (drain : Relation.ReflTransGen AuthorityHandoff.State.Step
      (before.authorize _ _ read) (closed p.ready.request)) :
    p.ready.request ∈ seen.plan.routes ∧
    (d.cuts p.ready.request.scope).route = .pending p.ready.request ∧
    ∃ next, (closed p.ready.request).Step next ∧ next.route = some p.ready.request.candidate.epoch ∧
      next.CanAuthorize p.ready.request.candidate.epoch
        (project (r.history seen.targetPin).log p.ready.request.scope writer.applied) ∧
      snapshot <+: project (r.history seen.targetPin).log p.ready.request.scope
        (r.history seen.targetPin).applied ∧
      ∀ later, Relation.ReflTransGen AuthorityHandoff.State.Step (closed p.ready.request) later →
        ¬ later.CanUse p.ready.request.expected.epoch ∧
        ∀ epoch current, later.CanAuthorize epoch current → snapshot <+: current := by
  obtain ⟨_, _, pin, member, _⟩ := Consumed.recovered ok
  obtain ⟨fenced, epoch, _⟩ := old _ member
  obtain ⟨route, pending, next, step, live, auth, kept⟩ :=
    Consumed.publish ok read drain fenced epoch
      (project (r.history seen.targetPin).log p.ready.request.scope)
      (by rw [pin]; exact transferred old member)
      (project_prefix (r.history seen.targetPin).ordered _)
  have prefixAtWriter := (kept next (.single step)).2 _ _ auth
  exact ⟨route, pending, next, step, live, auth, prefixAtWriter.trans
    (project_prefix (r.history seen.targetPin).ordered _ applied), kept⟩

end Replay

/-- A later flush on a sibling can agree on the first route yet omit the
second route's protected entry. The fork precedes its cutoff. -/
public theorem short_fork :
    let source : List (Batch Nat) := [⟨16, [("a", 1)]⟩, ⟨32, [("b", 2)]⟩]
    let sibling : List (Batch Nat) := [⟨16, [("a", 1)]⟩, ⟨64, [("b", 3)]⟩]
    let cut : Position := ⟨"cluster", 32⟩
    let flushed : Position := ⟨"cluster", 64⟩
    (source.Pairwise fun x y => x.stop < y.stop) ∧
    (sibling.Pairwise fun x y => x.stop < y.stop) ∧
    through source 16 = through sibling 16 ∧ flushed.Covers cut ∧
    project source "a" cut = project sibling "a" flushed ∧
    through source cut.offset ≠ through sibling cut.offset ∧
    ¬ project source "b" cut <+: project sibling "b" flushed := by decide

/-- Filtering a reordered history by increasing offsets can prepend an
entry to a journal whose earlier projection was already visible. -/
public theorem reordered :
    let log : List (Batch Nat) := [⟨64, [("a", 2)]⟩, ⟨32, [("a", 1)]⟩]
    let a : Position := ⟨"cluster", 32⟩
    let b : Position := ⟨"cluster", 64⟩
    b.Covers a ∧ ¬ project log "a" a <+: project log "a" b := by decide

end Hydra.Completion.Promotion.SharedWriter
