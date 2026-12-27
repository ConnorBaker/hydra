module

public import HydraRegistryShardSQLite.IetsCoverage
public import HydraRegistryShardSQLite.IetsRun
public import HydraRegistryShardSQLite.Sealing
public import HydraEvaluationLaws.Remote.Poll
public import HydraEvaluationLaws.Execution.DistributedEvaluation
public import HydraEvaluationLaws.Execution.ShardAuthority
public import HydraFoundationProof.WP
import Batteries.Lean.LawfulMonad
import Init.Internal.Order.While
import all HydraEvaluation.IetsJournal.Reader
import all HydraEvaluationApi.Journal
import all HydraEvaluationApi.Remote
import all HydraEvaluationShards.ParallelEvaluation
import all HydraRegistryShardSQLite.IetsCoverage
import all HydraRegistryShardSQLite.IetsRun
import all HydraRegistryShardSQLite.ReplayCheckpoint
import all HydraRegistryShardSQLite.Registry
import all HydraRegistryShardSQLite.Sealing
import all HydraRegistryShards.ShardAuthority.Materialize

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
  let discovery := observation.discovery member
  have foundReport : discovery.report name = (observation.canonical.find? (·.name == name)).map Except.ok := rfl
  cases found : observation.canonical.find? (·.name == name) with
  | some report => simp [lookup, found, discovery, ← (discovery.lookup_present_iff name report).mpr (by simp [foundReport, found])]
  | none =>
    have unreported : discovery.report name = none := by simp [foundReport, found]
    by_cases hasCoverage : covers observation member name = true
    · have := (discovery.lookup_absent_iff name).mpr ⟨unreported, hasCoverage⟩; change observation.lookup member name = discovery.lookup name; simp [lookup, found, hasCoverage, this]
    · change observation.lookup member name = discovery.lookup name
      cases observed : discovery.lookup name with
      | present report => have := (discovery.lookup_present_iff name report).mp observed; simp [unreported] at this
      | absent => exact (hasCoverage ((discovery.lookup_absent_iff name).mp observed).2).elim
      | error e => exact e.elim
      | unknown => simp [lookup, found, hasCoverage]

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

private theorem checked_entry {observation : Observation} {coverage : Coverage} {certified : CertifiedCoverage}
    (accepted : observation.certify coverage = some certified) {entry : Entry}
    (retained : entry ∈ observation.frontier.entries) : matchesEntry observation coverage entry = true := by
  have checked : observation.frontier.entries.all (matchesEntry observation coverage) = true := by
    simp only [Observation.certify] at accepted
    split at accepted <;> [exact (Bool.and_eq_true_iff.mp ‹_›).2; contradiction]
  obtain ⟨i, bound, atIndex⟩ := Array.mem_iff_getElem.mp retained; rw [← atIndex]; exact Array.all_eq_true.mp checked i bound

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
  have matched := checked_entry accepted retained
  cases settlement : settledUnder entry with
  | none => simp [matchesEntry, settlement] at matched
  | some assignment =>
    obtain ⟨child, witness, exactMatch⟩ := (Option.any_eq_true _ _).mp
      (by simpa [matchesEntry, settlement] using matched : (coverage.children.find? (sameChild assignment.1 assignment.2)).any (matchesChild observation entry) = true)
    have fields := Bool.and_eq_true_iff.mp exactMatch; have binding := Bool.and_eq_true_iff.mp fields.1
    have exactChild := Array.find?_some witness; simp only [sameChild, Bool.and_eq_true_iff, beq_iff_eq] at exactChild
    obtain ⟨shard, epoch, worker, _⟩ := settlementBinding settlement
    refine ⟨child, Array.mem_of_find?_eq_some witness, beq_iff_eq.mp binding.1, beq_iff_eq.mp binding.2,
      exactChild.1.trans shard, exactChild.2 ▸ epoch, exactChild.2 ▸ worker, fun report => ?_⟩
    rw [← beq_iff_eq.mp fields.2, Array.mem_mergeSort, Array.mem_filter]; simp only [Bool.and_eq_true_iff, beq_iff_eq]

end Hydra.Controller.ShardAuthority.Sealing

namespace Hydra.Controller.ShardAuthority.IetsCoverage

open Hydra.Evaluator
open SQLite (Entry Obligation Parent Report)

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
  have allRetained : manifest.required.all (retained observation) = true := by
    unfold Manifest.certify at closed; split at closed <;> [exact (Bool.and_eq_true_iff.mp ‹_›).2; contradiction]
  obtain ⟨i, bound, requiredAt⟩ := Array.any_eq_true.mp (by unfold Manifest.member at covered; exact (Bool.and_eq_true_iff.mp covered).2)
  have sameName : manifest.required[i].name = name := beq_iff_eq.mp requiredAt
  have retainedAt := Array.all_eq_true.mp allRetained i bound; unfold retained at retainedAt
  cases found : observation.canonical.find? (·.name == manifest.required[i].name) with
  | none => simp [found] at retainedAt
  | some report =>
    rw [found] at retainedAt; have fields := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp retainedAt).1; rw [sameName] at found
    refine ⟨manifest.required[i], report, Array.getElem_mem bound, sameName, found, beq_iff_eq.mp fields.1,
      fun fact specified => by have c := fields.2; simp only [specified, Option.all_some, beq_iff_eq] at c; exact c.symm, ?_⟩
    obtain ⟨j, inPhysical, physicalAt⟩ := Array.any_eq_true.mp (Bool.and_eq_true_iff.mp retainedAt).2
    simp only [sameName, Bool.and_eq_true_iff, beq_iff_eq] at physicalAt
    obtain ⟨k, inEntries, current⟩ := Array.any_eq_true.mp physicalAt.2
    let latest := observation.physical[j]; let entry := observation.frontier.entries[k]; change settledFor latest entry = true at current
    cases terminal : entry.terminal with
    | none => simp [settledFor, terminal] at current
    | some command => cases command with
      | claim | abandon => simp [settledFor, terminal] at current
      | settle id assignment scope settlement successors =>
        simp only [settledFor, terminal, Bool.and_eq_true_iff, beq_iff_eq] at current; obtain ⟨⟨⟨⟨sameShard, _⟩, sameAssignment⟩, _⟩, _⟩ := current
        exact ⟨latest, entry, scope, settlement, successors, Array.getElem_mem inPhysical, physicalAt.1.1.1,
          physicalAt.1.1.2, physicalAt.1.2, Array.getElem_mem inEntries, by simpa only [sameShard, sameAssignment] using terminal⟩

end Hydra.Controller.ShardAuthority.IetsCoverage

namespace Hydra.Controller.ShardAuthority.Refinement

open Hydra.Evaluator Hydra.Evaluation Hydra.WP Std.WP
open IetsCoverage (Manifest)
open IetsRun (Config)
open Sealing (Observation ChildReplay)
open scoped Hydra.WP
set_option experimental.vcgen true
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

section
open ReplayCheckpoint

/-- The actual checkpoint lookup for the marker and ordinal-zero projection
of this page returned an in-range cursor. This may be the default zero
when the checkpoint row is absent. -/
public def CheckpointLoad (store : Store) (request : Request) (positives : Array SQLite.Report)
    (count : Nat) (outcome : String) (u : World) : Prop :=
  ∃ start v, load store ⟨request, count, outcome⟩ positives u = .ok (some start) v ∧ start ≤ count

/-- A resumed page passed the installed row inspector, and the store's
compare-and-advance call returned true for its projected positives. -/
public def PageAdvance {Event Outcome : Type} (store : Store) (request : Request) (count : Nat) (outcome : String)
    (inspect : Event → Option (Option (List String × String))) (page : Journal.Page ByteArray Event Outcome) (u v : World) : Prop :=
  ∃ positives, checkedPositives request inspect page = some positives ∧
    advance store ⟨request, count, outcome⟩ page.start (page.start + page.reports.size) positives u = .ok true v

/-- A finite suffix of actual page reads and acknowledged checkpoint
advances, stopping at the terminal count. -/
public inductive ReplayPages {Event Outcome : Type} (store : Store) (request : Request)
    (reader : Journal.Reader ByteArray Event Outcome) (attempt : Journal.Attempt) (source : ByteArray) (count : Nat)
    (outcome : String) (marker : Outcome → Option String) (inspect : Event → Option (Option (List String × String)))
    (limit : Nat) : Nat → World → World → Prop where
  /-- At the terminal count there is no further page read or advance. -/
  | done {s : World} : ReplayPages store request reader attempt source count outcome marker inspect limit count s s
  /-- Read a nonempty contiguous page, reconcile its positives and continue at the next ordinal. -/
  | page {start : Nat} {s u v t : World} {page : Journal.Page ByteArray Event Outcome} {terminal : Journal.Terminal Outcome}
      (read : reader.readPage attempt start (min limit (count - start)) s = .ok (.page page) u)
      (producer : page.attempt = attempt) (input : page.source = source) (offset : page.start = start)
      (progress : 0 < page.reports.size) (bounded : page.reports.size ≤ min limit (count - start))
      (ordinals : (page.reports.zipIdx.all fun (row, i) => row.ordinal == start + i) = true)
      (closed : page.terminal = some terminal) (size : terminal.reportCount = count)
      (same : marker terminal.outcome = some outcome) (advanced : PageAdvance store request count outcome inspect page u v)
      (tail : ReplayPages store request reader attempt source count outcome marker inspect limit (start + page.reports.size) v t) :
      ReplayPages store request reader attempt source count outcome marker inspect limit start s t

/-- The probe lookup returned this particular cursor and state. -/
public def CursorLoaded (store : Store) (request : Request) (count : Nat) (outcome : String)
    (probe : Array SQLite.Report) (start : Nat) (s u : World) : Prop :=
  load store ⟨request, count, outcome⟩ probe s = .ok (some start) u

/-- The final checkpoint query returned this witness. -/
public def WitnessReturned (store : Store) (request : Request) (count : Nat) (outcome : String)
    (witness : Verified) (v t : World) : Prop :=
  ReplayCheckpoint.completed store ⟨request, count, outcome⟩ v = .ok (.verified witness) t

/-- Exact bounds and state transitions of one verified pass on a nonempty journal. -/
@[expose] public def VerifiedSuffix {Event Outcome : Type} (store : Store) (request : Request)
    (reader : Journal.Reader ByteArray Event Outcome) (attempt : Journal.Attempt) (source : ByteArray) (count : Nat)
    (outcome : String) (marker : Outcome → Option String) (inspect : Event → Option (Option (List String × String)))
    (limit budget : Nat) (probe : Array SQLite.Report) (witness : Verified) (s t : World) : Prop :=
  ∃ start u v, CursorLoaded store request count outcome probe start s u ∧ start ≤ count ∧ count ≤ start + budget ∧
    ReplayPages store request reader attempt source count outcome marker inspect limit start u v ∧
    WitnessReturned store request count outcome witness v t ∧ witness.request = request ∧ witness.count = count

end

end Hydra.Controller.ShardAuthority.Refinement
