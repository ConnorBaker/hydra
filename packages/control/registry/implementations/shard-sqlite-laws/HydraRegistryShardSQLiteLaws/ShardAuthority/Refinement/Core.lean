module

public import HydraRegistryShardSQLite.IetsCoverage
public import HydraRegistryShardSQLite.IetsRun
public import HydraRegistryShardSQLite.Sealing
public import HydraEvaluationLaws.Remote.Poll
public import HydraEvaluationLaws.Execution.DistributedEvaluation
public import HydraEvaluationLaws.Execution.ShardAuthority
public import HydraFoundationProof.WP
import HydraEvaluationApi.Journal
import HydraFoundationProof.Distinct
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas
import all HydraRegistryShardSQLite.IetsCoverage
import all HydraRegistryShardSQLite.Sealing

/-!
# Common interpretation of finite Iets report families

A settled replay can justify a first citation from a different assignment.
The shared interpretation comes from a law on the permitted results.
Local validity alone does not impose that law.
-/

namespace Hydra.Controller.ShardAuthority.Sealing

open SQLite (Assignment Entry Parent)

/-- The executable lookup presents exactly the report and coverage semantics
of its observation. -/
private theorem Observation.lookup_denotes (observation : Observation)
    (member : Parent → String → List String → Bool) (name : List String) :
    observation.lookup member name = (observation.discovery member).lookup name := by
  classical
  cases found : observation.canonical.find? (·.name == name) <;>
    simp [lookup, discovery, Hydra.Evaluation.Discovery.lookup, found]
  split <;> rename_i h <;> simp [h]

/-- Within this observation API an absence entails both successful coverage
of the queried name and lack of any retained positive citation for that name. -/
public theorem Observation.lookup_absent_iff (observation : Observation)
    (member : Parent → String → List String → Bool) (name : List String) :
    observation.lookup member name = .absent ↔
      observation.canonical.find? (·.name == name) = none ∧
        ∃ parent coverage, observation.receipt = some ⟨parent, .succeeded coverage⟩ ∧
          member parent coverage.evidence name = true := by
  rw [lookup_denotes, Hydra.Evaluation.Discovery.lookup_absent_iff]
  simp only [discovery, Option.map_eq_none_iff, Set.mem_ofPred_eq]
  cases receipt : observation.receipt with
  | none => simp [covers, receipt]
  | some value => rcases value with ⟨parent, outcome⟩; cases outcome <;> simp [covers, receipt, and_assoc]

private theorem withFirst_eq {α Key β : Type} [BEq Key] [Hashable Key] [LawfulBEq Key]
    (xs : Array α) (key : α → Key) (q : Nat) (use : (Key → Option α) → β) :
    withFirst xs key q use = use (fun k => xs.find? (key · == k)) := by
  unfold withFirst
  split
  · rfl
  · exact congrArg use (funext (Array.getElem?_firstByKey xs key))

private theorem groupByKey_eq_filter {α Key : Type} [BEq Key] [Hashable Key] [LawfulBEq Key]
    (xs : Array α) (key : α → Key) (k : Key) :
    (xs.groupByKey key)[k]?.getD #[] = xs.filter (key · == k) := by
  simp only [Array.groupByKey, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  cases xs with | mk xs =>
    simp only [List.foldl_toArray, List.filter_toArray]
    induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton xs x ih => by_cases e : key x = k <;> simp [Std.HashMap.getElem?_alter, e, ih]

private theorem settlementBinding {entry : Entry} {shard : String} {assignment : Assignment}
    (found : settledUnder entry = some (shard, assignment)) :
    shard = entry.obligation.id ∧ assignment.epoch = entry.epoch ∧
      some assignment.worker = entry.worker ∧
      ∃ covered evidence successors, entry.terminal = some (.settle shard assignment covered evidence successors) := by
  cases terminal : entry.terminal with
  | none => simp [settledUnder, terminal] at found
  | some command => cases command with
    | claim | abandon => simp [settledUnder, terminal] at found
    | settle => simp only [settledUnder, terminal] at found; split at found <;> simp_all

/-- Reconcile the exact first replay and the complete ordered subsequence,
not just membership of its reports. -/
private theorem checked_entry {observation : Observation} {coverage : Coverage} {certified : CertifiedCoverage}
    (accepted : observation.certify coverage = some certified) {entry : Entry}
    (retained : entry ∈ observation.frontier.entries) :
    ∃ child : ChildReplay, settledUnder entry = some (child.citation.shard, child.citation.assignment) ∧
      coverage.children.find? (fun c => (c.citation.shard, c.citation.assignment) ==
        (child.citation.shard, child.citation.assignment)) = some child ∧
      child.parent = observation.frontier.parent ∧ child.obligation = entry.obligation ∧
      child.positives = (observation.physical.filter fun report =>
        (report.shard, report.assignment) == (child.citation.shard, child.citation.assignment)).mergeSort
          (fun left right => left.ordinal ≤ right.ordinal) := by
  simp [Observation.certify, Option.bind_eq_some_iff, -Array.all_eq_true,
    Array.all_eq_true_iff_forall_mem, Option.any_eq_true, withFirst_eq] at accepted
  obtain ⟨shard, assignment, settled, child, first, ⟨parent, scope⟩, rows⟩ := accepted.2.1 entry retained
  have key := Array.find?_some first
  rw [beq_iff_eq] at key
  simp only [Thunk.get, groupByKey_eq_filter, ite_self] at rows
  exact ⟨child, key.symm ▸ settled, key.symm ▸ first, parent, scope, key.symm ▸ rows.symm⟩

/-- Each retained obligation has an exact replay candidate with precisely the
positive reports accepted for that physical authority. -/
public theorem Observation.certify_reconciles_positives {observation : Observation}
    {coverage : Coverage} {certified : CertifiedCoverage}
    (accepted : observation.certify coverage = some certified) {entry : Entry}
    (retained : entry ∈ observation.frontier.entries) :
    ∃ child ∈ coverage.children, child.parent = observation.frontier.parent ∧
      child.obligation = entry.obligation ∧ child.citation.shard = entry.obligation.id ∧
      child.citation.assignment.epoch = entry.epoch ∧
      some child.citation.assignment.worker = entry.worker ∧
      ∀ report, report ∈ child.positives ↔ report ∈ observation.physical ∧
        report.shard = child.citation.shard ∧ report.assignment = child.citation.assignment := by
  obtain ⟨child, settled, first, parent, scope, rows⟩ := checked_entry accepted retained
  obtain ⟨shard, epoch, worker, _⟩ := settlementBinding settled
  refine ⟨child, Array.mem_of_find?_eq_some first, parent, scope, shard, epoch, worker, fun report => ?_⟩
  simp only [rows, Array.mem_mergeSort, Array.mem_filter, beq_iff_eq, Prod.mk.injEq]

end Hydra.Controller.ShardAuthority.Sealing

namespace Hydra.Controller.ShardAuthority.IetsCoverage

open Hydra.Evaluator
open SQLite (Entry Obligation Parent Report)

private theorem withMembership_eq {α Key β : Type} [BEq Key] [Hashable Key] [LawfulBEq Key]
    (rows : Array α) (key : α → Option Key) (queries : Nat) (use : (Key → Bool) → β) :
    withMembership rows key queries use = use (fun k => rows.any (key · == some k)) := by
  unfold withMembership
  split
  · rfl
  · apply congrArg use
    funext k
    apply Bool.eq_iff_iff.mpr
    simp [Thunk.get, -Array.any_eq_true, Array.any_eq_true']

private theorem noMissing (missing : Option Expected) (x y : String) :
    missing.elim (.inl x) (fun job => .inr job.name) = (Sum.inl y : String ⊕ List String) ↔
      missing = none ∧ x = y := by cases missing <;> simp

private theorem Manifest.certify_covers {m : Manifest} {obs : Sealing.Observation} {evidence : String}
    (closed : m.certify obs = some evidence) {name : List String} :
    m.member obs.frontier.parent evidence name = true ↔ ∃ job ∈ m.required, job.name = name := by
  simp [Manifest.certify, Manifest.assess, Option.bind_eq_some_iff, noMissing] at closed
  simp [Manifest.member, closed.1, ← closed.2.2, -Array.any_eq_true, Array.any_eq_true']

/-- A covered name has a first citation and agrees with its expected fact if
the manifest specified one. A missing required name therefore prevents a seal. -/
public theorem Manifest.certify_requires_positive {manifest : Manifest}
    {observation : Sealing.Observation} {evidence : String} {name : List String}
    (closed : manifest.certify observation = some evidence)
    (covered : manifest.member observation.frontier.parent evidence name = true) :
    ∃ (required : Expected) (report : Report), required ∈ manifest.required ∧ required.name = name ∧
      observation.canonical.find? (·.name == name) = some report ∧ report.parent = observation.frontier.parent ∧
      (∀ fact, required.fact = some fact → report.fact = fact) ∧
      ∃ (latest : Report) (entry : Entry) (scope settlement : String) (successors : Array Obligation),
        latest ∈ observation.physical ∧ latest.parent = observation.frontier.parent ∧
        latest.name = name ∧ latest.fact = report.fact ∧ entry ∈ observation.frontier.entries ∧
        entry.terminal = some (.settle latest.shard latest.assignment scope settlement successors) := by
  obtain ⟨required, mem, eq⟩ := (certify_covers closed).mp covered
  simp [Manifest.certify, Manifest.assess, Option.bind_eq_some_iff, noMissing,
    Sealing.withFirst_eq, withMembership_eq, -Array.any_eq_true, Array.any_eq_true',
    Option.any_eq_true, Option.all_eq_true] at closed
  obtain ⟨report, found, ⟨parent, agreed⟩, physical⟩ := closed.2.1 required mem
  obtain ⟨latest, rows, ⟨⟨entry, present, current⟩, bound⟩, named, fact⟩ := physical
  obtain ⟨_, _, _, scope, evidence, next, terminal⟩ := Sealing.settlementBinding current
  exact ⟨required, report, mem, eq, eq ▸ found, parent, agreed,
    latest, entry, scope, evidence, next, rows, bound, named.trans eq, fact, present, terminal⟩

end Hydra.Controller.ShardAuthority.IetsCoverage

namespace Hydra.Controller.ShardAuthority.Refinement

open Hydra.Evaluator Hydra.Evaluation
open IetsCoverage (Manifest)
open IetsRun (Config)
open Sealing (Observation ChildReplay)
variable {E : Type} {c : Config E}

/-- Retain normalized job facts, without their physical origin. -/
public abbrev Answer := List String → Outcome String Iets.Diagnostic

/-- Permitted answers for one accepted input, snapshot and context. -/
public abbrev Semantics := ParallelEvaluation.Input → Set Answer

/-- Compare positives without requiring diagnostic equality. -/
public def Preserves (left right : Answer) : Prop :=
  ∀ name fact, left name = .present fact → right name = .present fact

/-- A validated prefix or replay, independently read from an assigned journal. -/
public structure JournalView (config : Config E) where
  scope : SQLite.Obligation
  chunk : Fin config.geometry.count
  worker : IetsRun.Worker
  assignment : SQLite.Assignment
  cursor : ParallelEvaluation.Cursor

/-- Match the configured producer and exact cursor binding. The caller must
authenticate the route and establish authority at admission. -/
public def JournalView.Bound (view : JournalView c) : Prop :=
  let producer := ParallelEvaluation.attributionFor c.input view.chunk view.worker.attempt
    view.worker.profile view.worker.authority view.worker.originStore
  c.input.invocation = c.parent.id ∧ c.chunkFor view.scope = some view.chunk ∧
    view.assignment.worker = Materialize.workerIdentity producer ∧
    view.cursor.attempt = producer.attempt ∧ view.cursor.source = producer.binding

/-- The actual replay projection at a physical ordinal. -/
public def JournalView.Emits (view : JournalView c) (ordinal : Nat) (name : List String) (fact : String) : Prop :=
  ∃ row ∈ view.cursor.received[ordinal]?, row.report?.bind (Materialize.positiveProjection ∘ Prod.fst) = some (name, fact)

/-- Owner check and local evaluator premise. Each prefix can independently
choose a permitted answer explaining all of its positives. -/
public def JournalView.Sound (view : JournalView c) (allowed : Semantics) : Prop :=
  view.Bound ∧ ∃ reference ∈ allowed c.input,
    ∀ i name fact, view.Emits i name fact → c.geometry.owner name = view.chunk ∧ reference name = .present fact

/-- Exact citation including the historical assignment. -/
public def JournalView.Cites (view : JournalView c) (report : SQLite.Report) : Prop :=
  report.parent = c.parent ∧ report.shard = view.scope.id ∧ report.assignment = view.assignment ∧ view.Emits report.ordinal report.name report.fact

end Hydra.Controller.ShardAuthority.Refinement
