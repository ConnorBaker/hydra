module

public import HydraRegistryShardSQLite.IetsCoverage
public import HydraRegistryShardSQLite.IetsRun
public import HydraRegistryShardSQLite.Sealing
public import HydraEvaluationLaws.Remote.PageHistory
public import HydraEvaluationLaws.Execution.DistributedEvaluation
public import HydraEvaluationLaws.ShardAuthority.Positive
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
public theorem Observation.lookup_denotes (observation : Observation)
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
    · have lookupAbsent := (discovery.lookup_absent_iff name).mpr ⟨unreported, hasCoverage⟩
      change observation.lookup member name = discovery.lookup name
      simp [lookup, found, hasCoverage, lookupAbsent]
    · change observation.lookup member name = discovery.lookup name
      cases observed : discovery.lookup name with
      | present report => have := (discovery.lookup_present_iff name report).mp observed; simp [unreported] at this
      | absent => exact (hasCoverage ((discovery.lookup_absent_iff name).mp observed).2).elim
      | error diagnostic => exact diagnostic.elim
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

/-- An unmet request policy preserves uncertainty about any unreported name. -/
public theorem Observation.lookup_unsatisfied_unknown (observation : Observation)
    (member : Parent → String → List String → Bool) (name : List String)
    {parent : Parent} {reason : String} {children : Array Citation}
    (receipt : observation.receipt = some ⟨parent, .unsatisfied reason children⟩)
    (unreported : observation.canonical.find? (·.name == name) = none) :
    observation.lookup member name = .unknown := by simp [lookup, covers, receipt, unreported]

private theorem settlementBinding {entry : Entry} {shard : String} {assignment : Assignment}
    (found : settledUnder entry = some (shard, assignment)) :
    shard = entry.obligation.id ∧ assignment.epoch = entry.epoch ∧
      some assignment.worker = entry.worker ∧
      ∃ covered evidence successors, entry.terminal = some (.settle shard assignment covered evidence successors) := by
  cases terminal : entry.terminal with
  | none => simp [settledUnder, terminal] at found
  | some command => cases command with
    | claim | abandon => simp [settledUnder, terminal] at found
    | settle _ _ _ _ _ => simp only [settledUnder, terminal] at found; split at found <;> simp_all

private theorem checked_entry {observation : Observation} {coverage : Coverage} {certified : CertifiedCoverage}
    (accepted : observation.certify coverage = some certified) {entry : Entry}
    (retained : entry ∈ observation.frontier.entries) : matchesEntry observation coverage entry = true := by
  have checked : observation.frontier.entries.all (matchesEntry observation coverage) = true := by
    simp only [Observation.certify] at accepted; split at accepted
    · exact (Bool.and_eq_true_iff.mp (by assumption)).2
    · contradiction
  obtain ⟨i, bound, atIndex⟩ := Array.mem_iff_getElem.mp retained
  rw [← atIndex]; exact Array.all_eq_true.mp checked i bound

/-- A checked candidate witnessed a settlement for each retained obligation.
An unresolved obligation or abandonment cannot count as coverage. -/
public theorem Observation.certify_requires_settlement {observation : Observation}
    {coverage : Coverage} {certified : CertifiedCoverage}
    (accepted : observation.certify coverage = some certified) {entry : Entry}
    (retained : entry ∈ observation.frontier.entries) :
    ∃ id assignment covered evidence successors,
      entry.terminal = some (.settle id assignment covered evidence successors) := by
  have matched := checked_entry accepted retained
  cases settlement : settledUnder entry with
  | none => simp [matchesEntry, settlement] at matched
  | some scope => obtain ⟨_, _, _, c, e, s, t⟩ := settlementBinding settlement; exact ⟨scope.1, scope.2, c, e, s, t⟩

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
    have fields := Bool.and_eq_true_iff.mp exactMatch
    have binding := Bool.and_eq_true_iff.mp fields.1
    have exactChild := Array.find?_some witness; simp only [sameChild, Bool.and_eq_true_iff, beq_iff_eq] at exactChild
    obtain ⟨shard, epoch, worker, _⟩ := settlementBinding settlement
    refine ⟨child, Array.mem_of_find?_eq_some witness, beq_iff_eq.mp binding.1, beq_iff_eq.mp binding.2,
      exactChild.1.trans shard, exactChild.2 ▸ epoch, exactChild.2 ▸ worker, fun report => ?_⟩
    rw [← beq_iff_eq.mp fields.2, Array.mem_mergeSort, Array.mem_filter]; simp only [Bool.and_eq_true_iff, beq_iff_eq]

end Hydra.Controller.ShardAuthority.Sealing

namespace Hydra.Controller.ShardAuthority.IetsCoverage

open Hydra.Evaluator
open SQLite (Entry Obligation Parent Report)

/-- The manifest's complete-report policy can be checked on consecutive pages. -/
public theorem Manifest.complete_append (manifest : Manifest) (parent : Parent) (scope : Obligation)
    (left right : Array (Iets.Report × String)) (outcome : IetsJournal.TerminalOutcome) :
    manifest.complete parent scope (left ++ right) outcome =
      (manifest.complete parent scope left outcome && manifest.complete parent scope right outcome) := by
  simp [Manifest.complete, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

/-- An unmet name belongs to the original manifest and precludes a positive
certificate from the same evidence. This decision asserts no job absence. -/
public theorem Manifest.unsatisfied_refuses_certificate {manifest : Manifest}
    {observation : Sealing.Observation} {name : List String}
    (failed : manifest.unsatisfied observation = some name) :
    (∃ expected ∈ manifest.required, expected.name = name) ∧ manifest.certify observation = none := by
  unfold Manifest.unsatisfied at failed; split at failed
  · obtain ⟨expected, found, rfl⟩ := Option.map_eq_some_iff.mp failed
    have unmet := Array.find?_some found; have inManifest := Array.mem_of_find?_eq_some found
    obtain ⟨i, bound, index⟩ := Array.mem_iff_getElem.mp inManifest
    have incomplete : manifest.required.all (retained observation) = false := Bool.eq_false_iff.mpr fun cov => by
      have m := Array.all_eq_true.mp cov i bound; rw [index] at m; simp [m] at unmet
    exact ⟨⟨expected, inManifest, rfl⟩, by simp [Manifest.certify, incomplete]⟩
  · contradiction

/-- Once bound to the manifest, an immutable inventory supplies a positive
certificate exactly when no required positive is left unsatisfied. -/
public theorem Manifest.unsatisfied_none_iff {manifest : Manifest} {observation : Sealing.Observation}
    (bound : observation.frontier.parent.root.scope = manifest.evidence) :
    manifest.unsatisfied observation = none ↔ manifest.certify observation = some manifest.evidence := by
  simp only [Manifest.unsatisfied, Manifest.certify, bound, beq_self_eq_true, ite_true,
    Option.map_eq_none_iff, Array.find?_eq_none]
  refine ⟨fun noneUnmet => by simp [Array.all_eq_true_iff_forall_mem.mpr fun e r => by simpa using noneUnmet e r],
    fun certified expected required => ?_⟩
  split at certified
  · simpa using Array.all_eq_true_iff_forall_mem.mp (by assumption : manifest.required.all (retained observation) = true) expected required
  · contradiction

/-- A covered name has a first citation and agrees with its expected fact if
the manifest specified one. A missing required name therefore prevents a seal. -/
public theorem Manifest.certify_requires_positive {manifest : Manifest}
    {observation : Sealing.Observation} {evidence : String} {name : List String}
    (closed : manifest.certify observation = some evidence)
    (covered : manifest.member observation.frontier.parent evidence name = true) :
    ∃ (required : Expected) (report : Report), required ∈ manifest.required ∧ required.name = name ∧
      observation.canonical.find? (·.name == name) = some report ∧
      report.parent = observation.frontier.parent ∧
      (∀ fact, required.fact = some fact → report.fact = fact) ∧
      ∃ (latest : Report) (entry : Entry) (scope settlement : String) (successors : Array Obligation),
        latest ∈ observation.physical ∧ latest.parent = observation.frontier.parent ∧
        latest.name = name ∧ latest.fact = report.fact ∧ entry ∈ observation.frontier.entries ∧
        entry.terminal = some (.settle latest.shard latest.assignment scope settlement successors) := by
  have allRetained : manifest.required.all (retained observation) = true := by
    unfold Manifest.certify at closed; split at closed
    · exact (Bool.and_eq_true_iff.mp (by assumption)).2
    · contradiction
  obtain ⟨i, bound, requiredAt⟩ := Array.any_eq_true.mp (by unfold Manifest.member at covered; exact (Bool.and_eq_true_iff.mp covered).2)
  have sameName : manifest.required[i].name = name := beq_iff_eq.mp requiredAt
  have retainedAt := Array.all_eq_true.mp allRetained i bound; unfold retained at retainedAt
  cases found : observation.canonical.find? (·.name == manifest.required[i].name) with
  | none => simp [found] at retainedAt
  | some report =>
    rw [found] at retainedAt
    have fields := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp retainedAt).1
    rw [sameName] at found
    refine ⟨manifest.required[i], report, Array.getElem_mem bound, sameName, found, beq_iff_eq.mp fields.1,
      fun fact specified => by have c := fields.2; simp only [specified, Option.all_some, beq_iff_eq] at c; exact c.symm, ?_⟩
    obtain ⟨j, inPhysical, physicalAt⟩ := Array.any_eq_true.mp (Bool.and_eq_true_iff.mp retainedAt).2
    simp only [sameName, Bool.and_eq_true_iff, beq_iff_eq] at physicalAt
    obtain ⟨k, inEntries, current⟩ := Array.any_eq_true.mp physicalAt.2
    let latest := observation.physical[j]; let entry := observation.frontier.entries[k]
    change settledFor latest entry = true at current
    cases terminal : entry.terminal with
    | none => simp [settledFor, terminal] at current
    | some command => cases command with
      | claim | abandon => simp [settledFor, terminal] at current
      | settle id assignment scope settlement successors =>
        simp only [settledFor, terminal, Bool.and_eq_true_iff, beq_iff_eq] at current
        obtain ⟨⟨⟨⟨sameShard, _⟩, sameAssignment⟩, _⟩, _⟩ := current
        exact ⟨latest, entry, scope, settlement, successors, Array.getElem_mem inPhysical, physicalAt.1.1.1,
          physicalAt.1.1.2, physicalAt.1.2, Array.getElem_mem inEntries, by simpa only [sameShard, sameAssignment] using terminal⟩

/-- A seal backed by this certificate cannot report a name absent. Membership
asserts that the name is required, and the certificate requires its citation. -/
public theorem Manifest.lookup_ne_absent {manifest : Manifest} {observation : Sealing.Observation}
    {coverage : Sealing.CertifiedCoverage} {name : List String}
    (closed : manifest.certify observation = some coverage.evidence)
    (sealed : observation.receipt = some ⟨observation.frontier.parent, .succeeded coverage⟩) :
    observation.lookup manifest.member name ≠ .absent := by
  intro absent
  obtain ⟨missing, _, _, receipt, covered⟩ := (observation.lookup_absent_iff manifest.member name).mp absent
  rw [sealed] at receipt; cases receipt
  obtain ⟨_, _, _, _, reported, _⟩ := Manifest.certify_requires_positive closed covered
  rw [reported] at missing; contradiction

/-- A diagnostic at any ancestor of a required name blocks coverage even
when the diagnostic's producer would not own the descendant. -/
public theorem Manifest.complete_refuses_requested_prefix {manifest : Manifest} {parent : Parent}
    {scope : Obligation} {rows : Array (Iets.Report × String)} {outcome : IetsJournal.TerminalOutcome}
    {path : List String} {diagnostic : Iets.Diagnostic} {raw : String} {required : Expected}
    (observed : (⟨path, .error diagnostic⟩, raw) ∈ rows) (requested : required ∈ manifest.required)
    (ancestor : path <+: required.name) : manifest.complete parent scope rows outcome = false := by
  apply Bool.eq_false_iff.mpr; intro closed
  obtain ⟨i, inRows, row⟩ := Array.mem_iff_getElem.mp observed
  obtain ⟨j, inManifest, expected⟩ := Array.mem_iff_getElem.mp requested
  have failed := Array.all_eq_true.mp (Bool.and_eq_true_iff.mp closed).2 i inRows; rw [row] at failed
  have hasPrefix : (manifest.required.any fun expected => path.isPrefixOf expected.name) = true :=
    Array.any_eq_true.mpr ⟨j, inManifest, by simpa [expected] using List.isPrefixOf_iff_prefix.mpr ancestor⟩
  simp [Manifest.allowsReport, hasPrefix] at failed

end Hydra.Controller.ShardAuthority.IetsCoverage

namespace Hydra.Controller.ShardAuthority.IetsRun

open Hydra.Evaluator
open Hydra.Evaluator.ShardPlanner (Geometry)

/-- Each retained name is requested exactly on its owning chunk. -/
public theorem mem_selectedJobs (geometry : Geometry) (chunk : Fin geometry.count)
    (manifest : IetsCoverage.Manifest) (path : List String) :
    path ∈ IetsInventoryJournal.requiredPaths (selectedJobs geometry chunk manifest) ↔
      (∃ expected ∈ manifest.required, expected.name = path) ∧ geometry.owner path = chunk := by
  simp [IetsInventoryJournal.mem_requiredPaths, selectedJobs]
  exact ⟨fun ⟨e, ⟨l, o⟩, eq⟩ => ⟨⟨e, l, eq.symm⟩, eq ▸ o⟩, fun ⟨⟨e, l, eq⟩, o⟩ => ⟨e, ⟨l, eq ▸ o⟩, eq.symm⟩⟩

end Hydra.Controller.ShardAuthority.IetsRun

namespace Hydra.Controller.ShardAuthority.Refinement

open Hydra.Evaluator Hydra.Evaluation
open Hydra.WP Std.WP
open scoped Hydra.WP
set_option experimental.vcgen true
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
public def JournalView.Emits (view : JournalView c) (ordinal : Nat)
    (name : List String) (fact : String) : Prop :=
  ∃ row ∈ view.cursor.received[ordinal]?,
    row.report?.bind (Materialize.positiveProjection ∘ Prod.fst) = some (name, fact)

/-- Owner check and local evaluator premise. Each prefix can independently
choose a permitted answer explaining all of its positives. -/
public def JournalView.Sound (view : JournalView c) (allowed : Semantics) : Prop :=
  view.Bound ∧ ∃ reference ∈ allowed c.input,
    ∀ i name fact, view.Emits i name fact →
      c.geometry.owner name = view.chunk ∧ reference name = .present fact

/-- Exact citation including the historical assignment. -/
public def JournalView.Cites (view : JournalView c) (report : SQLite.Report) : Prop :=
  report.parent = c.parent ∧ report.shard = view.scope.id ∧
    report.assignment = view.assignment ∧ view.Emits report.ordinal report.name report.fact

public def ReportChecked (config : Config E) (scope : SQLite.Obligation) (report : SQLite.Report)
    (s t : World) : Prop :=
  Materialize.checkReport config.reader scope report s = .ok true t

variable {scope : SQLite.Obligation} {r : SQLite.Report} {s t : World}

private theorem route_fields {assignment : SQLite.Assignment} {route : IetsRun.Route c.geometry} (found : c.route scope assignment = .ok route) :
    c.chunkFor scope = some route.chunk ∧ JournalBinding.Identity.parse assignment.worker = .ok route.identity ∧
    Materialize.workerIdentity route.origin = assignment.worker ∧ route.worker.authority = route.identity.authority ∧
    route.worker.attempt = route.identity.producerAttempt ∧ route.worker.originStore = route.identity.originStore ∧
    route.origin = ParallelEvaluation.attributionFor c.input route.chunk route.worker.attempt
      route.worker.profile route.worker.authority route.worker.originStore := by
  simp only [IetsRun.Config.route, bind, Except.bind] at found; repeat split at found <;> try contradiction
  cases found; exact ⟨by assumption, by assumption, beq_iff_eq.mp (by assumption), rfl, rfl, rfl, rfl⟩

section
open ReplayCheckpoint

/-- The actual checkpoint lookup for the marker and ordinal-zero projection
of this page returned an in-range cursor. This may be the default zero
when the checkpoint row is absent. -/
public def CheckpointLoad (store : Store) (request : Request) (positives : Array SQLite.Report)
    (count : Nat) (outcome : String) (u : World) : Prop :=
  ∃ start v, load store ⟨request, count, outcome⟩ positives u = .ok (some start) v ∧ start ≤ count

private theorem bound_page {Event Outcome : Type} {reader : Journal.Reader ByteArray Event Outcome}
    {attempt : Journal.Attempt} {source : ByteArray} {start limit : Nat}
    {page : Journal.Page ByteArray Event Outcome} {terminal : Journal.Terminal Outcome}
    (checked : readBound reader attempt source start limit s = .ok (some page) t) (closed : page.terminal = some terminal) :
    reader.readPage attempt start limit s = .ok (.page page) t ∧ page.attempt = attempt ∧
    page.source = source ∧ page.start = start ∧ page.reports.size ≤ limit ∧
    (decide (start + page.reports.size ≤ terminal.reportCount) && (start == terminal.reportCount || !page.reports.isEmpty)) = true ∧
    (page.reports.zipIdx.all fun (row, i) => row.ordinal == start + i) = true := by
  apply Triple.of_ok checked; unfold readBound; vcgen <;> simp_all [Bool.and_eq_true]

private theorem probe {Event Outcome : Type} {reader : Journal.Reader ByteArray Event Outcome} {attempt : Journal.Attempt}
    {source : ByteArray} {page : Journal.Page ByteArray Event Outcome} {terminal : Journal.Terminal Outcome}
    (closed : page.terminal = some terminal) (ok : readBound reader attempt source 0 1 s = .ok (some page) t) :
    reader.readPage attempt 0 1 s = .ok (.page page) t ∧ page.attempt = attempt ∧ page.source = source ∧ page.start = 0 ∧
      ((terminal.reportCount = 0 ∧ page.reports = #[]) ∨ (0 < terminal.reportCount ∧ ∃ row, page.reports = #[⟨0, row⟩])) := by
  obtain ⟨read, child, input, zero, size, bound, seq⟩ := bound_page ok closed; refine ⟨read, child, input, zero, ?_⟩
  generalize eq : page.reports = arr at seq bound size; rcases arr with ⟨_ | ⟨⟨ordinal, row⟩, _ | rest⟩⟩
  · simp at bound; exact .inl ⟨bound.symm, rfl⟩
  · simp at bound seq; exact .inr ⟨bound, row, by rw [seq]⟩
  · simp at size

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

/-- A resumed page with a misplaced report cannot contribute to a verified
suffix, even when its payload and marker would pass inspection. -/
public theorem ReplayPages.reject_misnumbered {Event Outcome : Type} {store : Store} {request : Request}
    {reader : Journal.Reader ByteArray Event Outcome} {attempt : Journal.Attempt} {source : ByteArray}
    {count limit start : Nat} {outcome : String} {marker : Outcome → Option String}
    {inspect : Event → Option (Option (List String × String))} {page : Journal.Page ByteArray Event Outcome} {u : World}
    (pending : start < count) (read : reader.readPage attempt start (min limit (count - start)) s = .ok (.page page) u)
    (wrong : (page.reports.zipIdx.all fun (row, i) => row.ordinal == start + i) = false) :
    ¬ ReplayPages store request reader attempt source count outcome marker inspect limit start s t := by
  intro pages; cases pages with
  | done => exact Nat.lt_irrefl _ pending
  | page actual _ _ _ _ _ ordinals => cases read.symm.trans actual; exact Bool.false_ne_true (wrong.symm.trans ordinals)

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

/-- An empty journal still requires an acknowledged compare-and-advance
at zero between the cursor lookup and the final witness query. -/
public def EmptyPass (store : Store) (request : Request) (outcome : String) (witness : Verified) (s t : World) : Prop :=
  ∃ u v, CursorLoaded store request 0 outcome #[] 0 s u ∧ advance store ⟨request, 0, outcome⟩ 0 0 #[] u = .ok true v ∧
    WitnessReturned store request 0 outcome witness v t ∧ witness.request = request ∧ witness.count = 0

private theorem returned_fields {store : Store} {request : Request} {count : Nat} {outcome : String} {witness : Verified}
    (complete : WitnessReturned store request count outcome witness s t) : witness.request = request ∧ witness.count = count := by
  unfold WitnessReturned at complete; apply Triple.of_ok complete; unfold ReplayCheckpoint.completed; vcgen <;> grind

/-- Pausing and verification both require a fresh first-page check,
including when a retained cursor has already reached the terminal count. -/
public theorem checkpoint_probe {Event Outcome : Type}
    {store : Store} {request : Request} {pageLimit budget : Nat} {result : ReplayCheckpoint.Result}
    {resolve : JournalBinding.Identity → IO (Option (Journal.Reader ByteArray Event Outcome))}
    {marker : Outcome → Option String} {inspect : Event → Option (Option (List String × String))}
    (run : store.verify request resolve marker inspect pageLimit budget s = .ok result t)
    (available : result ≠ .unavailable) :
    (∃ covered evidence children, request.settlement =
      .settle request.obligation.id request.assignment covered evidence children) ∧
    0 < pageLimit ∧ ∃ identity source reader page terminal outcome positives u v,
      JournalBinding.Identity.parse request.assignment.worker = .ok identity ∧
      identity.source = some source ∧ resolve identity s = .ok (some reader) u ∧
      reader.readPage identity.producerAttempt 0 1 u = .ok (.page page) v ∧
      page.attempt = identity.producerAttempt ∧ page.source = source ∧ page.start = 0 ∧
      page.terminal = some terminal ∧ marker terminal.outcome = some outcome ∧
      ((terminal.reportCount = 0 ∧ page.reports = #[] ∧ positives = #[]) ∨
       (0 < terminal.reportCount ∧ ∃ row job, page.reports = #[⟨0, row⟩] ∧
         inspect row = some job ∧ positives = (job.map fun (name, fact) =>
           ⟨request.parent, request.obligation.id, request.assignment, 0, name, fact⟩).toArray)) ∧
      CheckpointLoad store request positives terminal.reportCount outcome v ∧
      (∀ witness, result = .verified witness → terminal.reportCount = 0 →
        EmptyPass store request outcome witness v t) ∧
      ∀ witness, result = .verified witness → 0 < terminal.reportCount →
        VerifiedSuffix store request reader identity.producerAttempt source terminal.reportCount
          outcome marker inspect pageLimit budget positives witness v t := by
  let body (reader : Journal.Reader ByteArray Event Outcome) (identity : JournalBinding.Identity)
      (source : ByteArray) (count : Nat) (outcome : String) (stop : Nat) :
      Unit → Option ReplayCheckpoint.Result × Nat → IO (ForInStep (Option ReplayCheckpoint.Result × Nat)) := fun _ acc => do
    let next := acc.2
    if next < stop then do
      let some p ← readBound reader identity.producerAttempt source next (min pageLimit (stop - next)) | return .done (some .unavailable, next)
      let some obs := p.terminal | return .done (some .unavailable, next)
      unless obs.reportCount == count && marker obs.outcome == some outcome do return .done (some .unavailable, next)
      let some pos := checkedPositives request inspect p | return .done (some .unavailable, next)
      if (← advance store ⟨request, count, outcome⟩ next (next + p.reports.size) pos) then return .yield (none, next + p.reports.size)
      return .done (some .unavailable, next)
    else return .done (none, next)
  have hprobe : ∃ (covered evidence : String) (children : Array SQLite.Obligation)
      (identity : JournalBinding.Identity) (source : ByteArray) (reader : Journal.Reader ByteArray Event Outcome)
      (page : Journal.Page ByteArray Event Outcome) (terminal : Journal.Terminal Outcome)
      (outcome : String) (positives : Array SQLite.Report) (start : Nat) (u v w : World),
      request.settlement = .settle request.obligation.id request.assignment covered evidence children ∧
      0 < pageLimit ∧ JournalBinding.Identity.parse request.assignment.worker = .ok identity ∧
      identity.source = some source ∧ resolve identity s = .ok (some reader) u ∧
      readBound reader identity.producerAttempt source 0 1 u = .ok (some page) v ∧
      page.terminal = some terminal ∧ marker terminal.outcome = some outcome ∧
      checkedPositives request inspect page = some positives ∧
      load store ⟨request, terminal.reportCount, outcome⟩ positives v = .ok (some start) w ∧
      start ≤ terminal.reportCount ∧
      (terminal.reportCount = 0 ∧ (∀ witness, result = .verified witness →
          ∃ v1, advance store ⟨request, 0, outcome⟩ 0 0 #[] w = .ok true v1 ∧
            ReplayCheckpoint.completed store ⟨request, 0, outcome⟩ v1 = .ok (.verified witness) t) ∨
       0 < terminal.reportCount ∧ ∃ acc finish,
          (@ForIn.forIn IO Lean.Loop Unit (@Lean.instForInLoopUnitOfMonad IO (@instMonadEIO IO.Error))
            (Option ReplayCheckpoint.Result × Nat) Lean.Loop.mk (none, start)
            (body reader identity source terminal.reportCount outcome (min terminal.reportCount (start + budget)))) w = .ok acc finish ∧
          (match acc.1 with
          | some r => pure r
          | none =>
            if acc.2 == terminal.reportCount then
              ReplayCheckpoint.completed store ⟨request, terminal.reportCount, outcome⟩
            else return .paused ⟨acc.2, terminal.reportCount⟩) finish = .ok result t) := by
    unfold Store.verify at run
    generalize hfor : (@ForIn.forIn IO Lean.Loop Unit _ (Option ReplayCheckpoint.Result × Nat) : _) = loopFn at run
    apply Triple.of_ok run; vcgen
    all_goals first
      | (subst_vars; exact absurd rfl available)
      | (dsimp +zetaDelta only at *
         simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
         clear run; simp_all only
         refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, (by trivial), rfl, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
           (by simp_all only; rfl), (by simp_all only), ?_⟩
         · first
             | (left; refine ⟨‹_›, fun w hw => by subst hw; exact ⟨_, (by simp_all only; rfl), (by simp_all only)⟩⟩)
             | (right; refine ⟨Nat.pos_of_ne_zero ‹_›, _, _, (by simpa only [body] using ‹_›),
                  (by simp_all only; (try simp only [ite_true, ite_false]); first | assumption | exact Hydra.WP.EIO.pure_eq _ _)⟩))
  obtain ⟨covered, evidence, children, identity, source, reader, page, terminal, outcome, positives,
    start, u, v, w, hsettle, positive, parsed, src, lookup, checked, closed, marked, projected, loaded, le, rest⟩ := hprobe
  obtain ⟨observed, child, input, zero, shape⟩ := probe closed checked
  refine ⟨⟨covered, evidence, children, hsettle⟩, positive, identity, source, reader, page, terminal, outcome,
    positives, u, v, parsed, src, lookup, observed, child, input, zero, closed, marked, ?_, ⟨_, _, loaded, le⟩, ?_⟩
  · unfold checkedPositives at projected; rcases shape with ⟨empty, rows⟩ | ⟨positive, row, rows⟩
    · simp [rows] at projected; exact .inl ⟨empty, rows, projected⟩
    · rw [rows] at projected; cases job : inspect row with
      | none => simp [job] at projected
      | some res => refine .inr ⟨positive, row, res, rows, job, ?_⟩; cases res <;> simp [job] at projected <;> subst_vars <;> rfl
  constructor
  · rintro witness rfl empty; obtain rfl : start = 0 := by omega
    rcases shape with ⟨_, rows⟩ | ⟨_, _⟩
    · rcases rest with ⟨_, hzero⟩ | ⟨_, _⟩
      · obtain ⟨v1, advanced, done⟩ := hzero witness rfl
        unfold checkedPositives at projected; simp [rows] at projected; rw [empty, projected] at loaded
        exact ⟨_, _, loaded, advanced, done, returned_fields done⟩
      · omega
    · omega
  rintro witness rfl nonempty
  rcases rest with ⟨_, _⟩ | ⟨_, acc, finish, loop, final⟩; · omega
  generalize hstop : min terminal.reportCount (start + budget) = stop at loop
  have hi : stop ≤ terminal.reportCount := hstop ▸ min_le_left _ _; have lo : start ≤ stop := by omega
  refine ⟨start, w, finish, loaded, le, ?_⟩
  suffices stop = terminal.reportCount ∧ ReplayPages store request reader identity.producerAttempt source terminal.reportCount outcome marker inspect pageLimit start w finish ∧ ReplayCheckpoint.completed store ⟨request, terminal.reportCount, outcome⟩ finish = .ok (.verified witness) t by
    obtain ⟨eq, pages, complete⟩ := this; exact ⟨by omega, pages, complete, returned_fields complete⟩
  clear hstop loaded le; induction fuel : stop - start using Nat.strong_induction_on generalizing start w with
  | ind n ih =>
    dsimp only [ForIn.forIn, Lean.instForInLoopUnitOfMonad] at loop
    erw [Lean.Loop.forIn_eq_of_monadTail] at loop
    generalize hfor : (@Lean.Loop.forIn (Option ReplayCheckpoint.Result × Nat) IO inferInstance : _) = loopFn at loop
    have hstep : (acc.1 = some .unavailable ∧ w = finish) ∨ (start ≥ stop ∧ w = finish ∧ acc = (none, start)) ∨
        ∃ next z y pos, start < stop ∧
          readBound reader identity.producerAttempt source start (min pageLimit (stop - start)) w = .ok (some next) z ∧
          ∃ last, next.terminal = some last ∧ last.reportCount = terminal.reportCount ∧
          marker last.outcome = some outcome ∧ checkedPositives request inspect next = some pos ∧
          advance store ⟨request, terminal.reportCount, outcome⟩ start (start + next.reports.size) pos z = .ok true y ∧
          loopFn Lean.Loop.mk (none, start + next.reports.size)
            (body reader identity source terminal.reportCount outcome stop) y = .ok acc finish := by
      apply Triple.of_ok loop; unfold body; vcgen
      all_goals
        clear loop ih run; subst_vars; first
          | (dsimp only at final; cases (Hydra.WP.EIO.pure_ok final).1)
          | (right; left; constructor; omega; constructor <;> rfl)
          | (simp only [Bool.and_eq_true, beq_iff_eq] at *; right; right
             refine ⟨_, _, _, _, ‹_›, (by simp_all only; rfl), _, ‹_›, (by simp_all only), (by simp_all only), ‹_›, (by simp_all only; rfl), (by simp_all only)⟩)
    rcases hstep with ⟨hunav, rfl⟩ | ⟨hle, rfl, rfl⟩ | ⟨next, z, y, pos, hlt, observedPage, last, term, hcnt, hmark, jobs, advanced, tail⟩
    · rw [hunav] at final; dsimp only at final; cases (Hydra.WP.EIO.pure_ok final).1
    · dsimp only at final; split at final <;> try exact absurd (Hydra.WP.EIO.pure_ok final).1 (by simp)
      rename_i hfin; have hst : stop = terminal.reportCount := by have := beq_iff_eq.mp hfin; omega
      rw [hst, show start = terminal.reportCount from beq_iff_eq.mp hfin] at *; exact ⟨rfl, .done, final⟩
    · rw [← hfor] at tail
      obtain ⟨readNext, producer, sourceEq, offset, size, bound, seq⟩ := bound_page observedPage term
      have unfinished : start ≠ last.reportCount := by omega
      simp [unfinished] at bound; have progress : 0 < next.reports.size := by simpa [Nat.pos_iff_ne_zero] using bound.2
      obtain ⟨eq, pages, complete⟩ := ih (stop - (start + next.reports.size)) (by omega) _ _ tail (by omega) rfl
      rw [eq] at readNext size
      exact ⟨eq, .page readNext producer sourceEq offset progress size seq term hcnt hmark
        ⟨pos, jobs, by rw [offset]; exact advanced⟩ pages, complete⟩

open Remote.PageHistory IetsJournal

/-- Read an ordinary report at its stored ordinal, retaining the original line. -/
@[expose] public def DecodedRow (raw : Journal.ReportAt ByteArray)
    (typed : Journal.ReportAt ParallelEvaluation.Row) : Prop :=
  ∃ report line, decodeReport raw.report = .ok (report, line) ∧
    typed = ⟨raw.ordinal, .report report line⟩

/-- A successful ordinary read with a terminal preserves the raw page's
coordinates, order and count and decodes each row and the marker. -/
public theorem ordinary_page
    {raw : Journal.Reader ByteArray ByteArray ByteArray}
    {chunk : Fin c.geometry.count} {origin : ParallelEvaluation.Attribution}
    {attempt : Journal.Attempt} {start limit : Nat}
    {page : Journal.Page ByteArray ParallelEvaluation.Row TerminalOutcome}
    {terminal : Journal.Terminal TerminalOutcome}
    (ordinary : c.input.inventoryRowLimit = none)
    (read : (ParallelEvaluation.readerFor c.input chunk origin raw).readPage attempt start limit s =
      .ok (.page page) t) (closed : page.terminal = some terminal) :
    ∃ rows bytes observed,
      raw.readPage attempt start limit s = .ok (.page ⟨page.attempt, page.source, page.start, rows,
        some ⟨terminal.reportCount, bytes⟩⟩) t ∧
      rows.toList.Forall₂ DecodedRow page.reports.toList ∧
      decodeObservedTerminal page.attempt page.source bytes = .ok observed ∧
      terminal.outcome = observed.outcome := by
  simp only [ParallelEvaluation.readerFor, ordinary, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    readWith, payloadDecoder, Remote.PayloadDecoder.reader] at read
  have houter : ∃ p : Journal.Page ByteArray ByteArray ByteArray, ∃ u rs w m,
      raw.readPage attempt start limit s = .ok (.page p) u ∧
      (p.reports.mapM fun (entry : Journal.ReportAt ByteArray) => do
        let report ← IO.ofExcept ((Except.mapError fun error =>
          s!"cannot read Iets report at ordinal {entry.ordinal}: {error}") do
          let __x ← decodeReport entry.report
          pure (ParallelEvaluation.Row.report __x.1 __x.2))
        return (⟨entry.ordinal, report⟩ : Journal.ReportAt ParallelEvaluation.Row)) u = .ok rs w ∧
      (p.terminal.mapM fun (marker : Journal.Terminal ByteArray) => do
        let outcome ← IO.ofExcept (do
          let outcome ← ((fun outcome : ObservedTerminal => outcome.outcome) <$>
            decodeObservedTerminal p.attempt p.source marker.outcome).mapError fun error =>
              s!"cannot read Iets terminal observation: {error}"
          unless outcome.validReportCount marker.reportCount do throw "a prelaunch refusal must have zero reports"
          return outcome)
        return (⟨marker.reportCount, outcome⟩ : Journal.Terminal TerminalOutcome)) w = .ok m t ∧
      page = ⟨p.attempt, p.source, p.start, rs, m⟩ := by
    generalize hmap : (@Array.mapM (Journal.ReportAt ByteArray) (Journal.ReportAt ParallelEvaluation.Row) IO _ : _) = mapFn at read
    apply Triple.of_ok read; vcgen <;> simp_all
  obtain ⟨p, u, rs, w, m, first, decoded, observed, rfl⟩ := houter
  dsimp only at closed; subst m
  obtain ⟨hsz, hi, rfl⟩ := Hydra.WP.Array.mapM_EIO_ok DecodedRow (fun x y u v d => by
    cases hd : decodeReport x.report with
    | error => rw [hd] at d; simp only [Except.mapError, Hydra.WP.IO.ofExcept_eq] at d; exact (Hydra.WP.EIO.throw_bind_ok_absurd d).elim
    | ok pair =>
      obtain ⟨report, line⟩ := pair; rw [hd] at d; simp only [Except.mapError] at d
      apply Triple.of_ok d; vcgen <;> simp_all [DecodedRow]) decoded
  have rows : p.reports.toList.Forall₂ DecodedRow rs.toList :=
    List.forall₂_iff_get.mpr ⟨hsz, fun i hx hy => by simpa only [List.get_eq_getElem, Array.getElem_toList] using hi i hx hy⟩
  cases term : p.terminal with
  | none => rw [term] at observed; cases (Hydra.WP.EIO.pure_ok observed).1
  | some marker =>
    rw [term] at observed; dsimp only [Option.mapM] at observed; rw [map_eq_pure_bind] at observed
    have hobs : ∃ obs, decodeObservedTerminal p.attempt p.source marker.outcome = .ok obs ∧
        terminal = ⟨marker.reportCount, obs.outcome⟩ ∧ u = t := by
      apply Triple.of_ok observed; vcgen
      cases he : decodeObservedTerminal p.attempt p.source marker.outcome with
      | error => simp [he, Except.mapError, bind, Except.bind] at *
      | ok obs =>
        refine ⟨obs, rfl, ?_⟩
        simp [he, Except.mapError, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at *
        split at * <;> simp_all
    obtain ⟨obs, he, htermEq, rfl⟩ := hobs; cases htermEq
    refine ⟨p.reports, marker.outcome, obs, ?_, rows, he, rfl⟩
    rw [first]; cases p; cases term; rfl

/-- For one assigned attempt, every successful raw page comes from a
served snapshot at the cut. Pages may be shorter than requested. -/
@[expose] public def ServedPages (state : Hydra.AuthorityPromotion.State Entry)
    (raw : Journal.Reader ByteArray ByteArray ByteArray) (attempt : Journal.Attempt) : Prop :=
  ∀ start limit (s t : World) page,
    raw.readPage attempt start limit s = .ok (.page page) t →
    ∃ snap, Served state attempt snap ∧ page.source = snap.source ∧
      page.reports.toList.map (·.report) <+: snap.rows.drop start ∧ page.terminal = snap.terminal

/-- Bytes actually read by an ordinary resumed pass, in order. The same
store acknowledgments link the raw calls to the decoded pages. -/
public inductive ByteSuffix (store : Store) (request : Request)
    (raw : Journal.Reader ByteArray ByteArray ByteArray)
    (attempt : Journal.Attempt) (source : ByteArray) (count : Nat) (closed : ByteArray)
    (outcome : String) (marker : TerminalOutcome → Option String)
    (inspect : ParallelEvaluation.Row → Option (Option (List String × String)))
    (limit : Nat) : Nat → World → World → List ByteArray → Prop where
  /-- At a completed cursor this pass reads no further bytes. -/
  | done {s : World} : ByteSuffix store request raw attempt source count closed outcome marker inspect
      limit count s s []
  /-- Decode one raw page in order and resume after its last row. -/
  | page {start : Nat} {s u v t : World} {remaining : List ByteArray}
      {rows : Array (Journal.ReportAt ByteArray)} {typed : Array (Journal.ReportAt ParallelEvaluation.Row)}
      {observed : ObservedTerminal}
      (read : raw.readPage attempt start (min limit (count - start)) s = .ok (.page
        ⟨attempt, source, start, rows, some ⟨count, closed⟩⟩) u)
      (decoded : rows.toList.Forall₂ DecodedRow typed.toList)
      (progress : 0 < typed.size) (bounded : typed.size ≤ min limit (count - start))
      (ordinals : (typed.zipIdx.all fun (row, i) => row.ordinal == start + i) = true)
      (sealRead : decodeObservedTerminal attempt source closed = .ok observed)
      (accepted : marker observed.outcome = some outcome)
      (advanced : PageAdvance store request count outcome inspect
        ⟨attempt, source, start, typed, some ⟨count, observed.outcome⟩⟩ u v)
      (tail : ByteSuffix store request raw attempt source count closed outcome marker inspect
        limit (start + typed.size) v t remaining) :
      ByteSuffix store request raw attempt source count closed outcome marker inspect limit start s t
        (rows.toList.map (·.report) ++ remaining)

/-- A protected sealed history fixes every resumed byte and terminal when
the ordinary reader's raw calls are served above the same cut. -/
public theorem ReplayPages.protected_suffix
    {store : Store} {request : Request} {raw : Journal.Reader ByteArray ByteArray ByteArray}
    {chunk : Fin c.geometry.count} {origin : ParallelEvaluation.Attribution}
    {attempt : Journal.Attempt} {state : Hydra.AuthorityPromotion.State Entry}
    {source closed : ByteArray} {rows : List ByteArray} {outcome : String}
    {marker : TerminalOutcome → Option String}
    {inspect : ParallelEvaluation.Row → Option (Option (List String × String))}
    {start limit : Nat}
    (ordinary : c.input.inventoryRowLimit = none)
    (protectedAt : Covered state attempt ⟨source, rows, some closed⟩)
    (provider : ServedPages state raw attempt)
    (pages : ReplayPages store request (ParallelEvaluation.readerFor c.input chunk origin raw)
      attempt source rows.length outcome marker inspect limit start s t) :
    ByteSuffix store request raw attempt source rows.length closed outcome marker inspect
      limit start s t (rows.drop start) := by
  induction pages with
  | done => rw [List.drop_length]; exact .done
  | @page start s u v t page terminal read producer input offset progress bounded ordinals term size accepted advanced tail ih =>
    obtain ⟨payload, bytes, obs, first, decoded, he, value⟩ := ordinary_page (c := c) ordinary read term
    obtain ⟨snap, served, _, prefixRows, sealEq⟩ := provider _ _ _ _ _ first; have fixed := (monotone protectedAt served).sealed rfl; subst snap
    simp only [Snapshot.terminal, Option.map, Option.some.injEq, Journal.Terminal.mk.injEq] at sealEq; obtain ⟨_, rfl⟩ := sealEq
    have sameLength := decoded.length_eq; simp only [Array.length_toList] at sameLength
    have window := List.prefix_iff_eq_take.mp prefixRows; simp only [List.length_map, Array.length_toList, sameLength] at window
    rw [← (by rw [window, ← List.drop_drop, List.take_append_drop] : payload.toList.map (·.report) ++ rows.drop (start + page.reports.size) = rows.drop start)]
    rw [producer, input, offset, size] at first; rw [producer, input] at he; rw [value] at accepted; refine .page first decoded progress bounded ordinals he accepted ?_ ih
    have sealValue : terminal = ⟨rows.length, obs.outcome⟩ := by rw [← size, ← value]
    exact (by rw [← producer, ← input, ← offset, ← sealValue, ← term] : page = ⟨attempt, source, start, page.reports, some ⟨rows.length, obs.outcome⟩⟩) ▸ advanced

/-- At the ordinary checkpoint call inside replayChecked, a sealed nonempty
history protects the exact first JSONL record and the marker used to load
the cursor. The deployment supplies protection and the raw probe association. -/
public theorem checkpoint_report
    {store : Store} {request : Request} {pageLimit budget : Nat} {result : ReplayCheckpoint.Result}
    {raw : Journal.Reader ByteArray ByteArray ByteArray}
    {chunk : Fin c.geometry.count} {origin : ParallelEvaluation.Attribution}
    {identity : JournalBinding.Identity} {state : Hydra.AuthorityPromotion.State Entry}
    {source bytes closed : ByteArray} {rest : List ByteArray}
    {marker : TerminalOutcome → Option String}
    {inspect : ParallelEvaluation.Row → Option (Option (List String × String))}
    (ordinary : c.input.inventoryRowLimit = none)
    (protectedAt : Covered state identity.producerAttempt ⟨source, bytes :: rest, some closed⟩)
    (provider : Probe state raw identity.producerAttempt s)
    (run : store.verify request (fun key => pure (if key == identity then
      some (ParallelEvaluation.readerFor c.input chunk origin raw) else none))
      marker inspect pageLimit budget s = .ok result t)
    (available : result ≠ .unavailable) :
    JournalBinding.Identity.parse request.assignment.worker = .ok identity ∧
    identity.source = some source ∧ ∃ report line observed job outcome v,
      raw.readPage identity.producerAttempt 0 1 s = .ok (.page
        ⟨identity.producerAttempt, source, 0, #[⟨0, bytes⟩], some ⟨rest.length + 1, closed⟩⟩) v ∧
      decodeReport bytes = .ok (report, line) ∧
      decodeObservedTerminal identity.producerAttempt source closed = .ok observed ∧
      inspect (.report report line) = some job ∧ marker observed.outcome = some outcome ∧
      CheckpointLoad store request (job.map fun (name, fact) =>
        ⟨request.parent, request.obligation.id, request.assignment, 0, name, fact⟩).toArray
        (rest.length + 1) outcome v ∧
      ∀ witness, result = .verified witness →
        VerifiedSuffix store request (ParallelEvaluation.readerFor c.input chunk origin raw)
          identity.producerAttempt source (rest.length + 1) outcome marker inspect pageLimit budget
          (job.map fun (name, fact) =>
            ⟨request.parent, request.obligation.id, request.assignment, 0, name, fact⟩).toArray
          witness v t := by
  obtain ⟨_, _, id0, source', reader, page, terminal, outcome, positives, u, v, parsed, src, lookup, read, same, binding, zero, term, mark, shape, loaded, _, suffix⟩ := checkpoint_probe run available
  split at lookup <;> try (cases (Hydra.WP.EIO.pure_ok lookup).1; done)
  rename_i found; obtain ⟨hl, hu⟩ := Hydra.WP.EIO.pure_ok lookup; cases beq_iff_eq.mp found; cases Option.some.inj hl; subst u
  obtain ⟨payload, _, obs, first, decoded, he, value⟩ := ordinary_page (c := c) ordinary read term
  obtain ⟨snap, served, src', rows, marker'⟩ := provider _ _ first; have fixed := (monotone protectedAt served).sealed rfl; subst snap
  rcases payload with ⟨_ | ⟨⟨i, row'⟩, _ | rest'⟩⟩ <;> simp at rows; dsimp only [Snapshot.terminal, Option.map, List.length_cons] at src' marker'; cases rows
  obtain ⟨count, close⟩ := Journal.Terminal.mk.inj (Option.some.inj marker'); rw [same, src', zero, count, close] at first; rw [same, src', close] at he
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at decoded; obtain ⟨typed, _, ⟨report, line, hd, rfl⟩, rfl, records⟩ := decoded
  have hterm : terminal = ⟨rest.length + 1, obs.outcome⟩ := Option.some.inj (term.symm.trans (by rw [term, ← count, ← value] : page.terminal = some ⟨rest.length + 1, obs.outcome⟩))
  rw [hterm] at mark loaded suffix; rw [hterm, Array.toList_inj.mp records] at shape
  rcases shape with ⟨empty, _⟩ | ⟨_, row, job, one, inspected, hpos⟩
  · cases empty
  cases one; rw [hpos] at loaded suffix
  refine ⟨parsed, src.trans (congrArg some (binding.symm.trans src')), report, line, obs, job, outcome, v, first, hd, he, inspected, mark, loaded, ?_⟩
  rw [← src', binding]; exact fun witness verified => suffix witness verified (Nat.succ_pos _)

/-- A covered result from the decision callback used by openSQLite with
ordinary checkpointing enabled. This starts at the callback, before any
subsequent attempt to commit its decision. -/
public def CoveredDecision (config : Config E) (store : Store) (manifest : Manifest) (obs : Observation)
    (coverage : Sealing.Coverage) (s t : World) : Prop :=
  config.input.inventoryRowLimit = none ∧ config.incrementalManifest = some manifest ∧
  config.checkDecision (some (store, manifest)) obs s = .ok (.covered coverage) t

/-- One iteration of the configured ordinary verifier. A connection must
be obtained for the retained identity at this occurrence of the entry. -/
@[expose] public def CheckpointCall (config : Config E) (store : Store) (manifest : Manifest)
    (obs : Observation) (entry : SQLite.Entry) (child : ChildReplay) (s t : World) : Prop :=
  ∃ assignment a b next chunk identity origin calls u witness,
    let settlement := SQLite.Command.settle entry.obligation.id assignment a b next
    let request : Request := ⟨obs.frontier.parent, entry.obligation, assignment, settlement, "hydra.iets.ordinary-manifest-replay.v2"⟩
    let marker := fun outcome => if manifest.complete obs.frontier.parent entry.obligation #[] outcome then some "completed" else none
    let inspect := fun (row : ParallelEvaluation.Row) => do
      let (r, _) ← row.report?; guard (ParallelEvaluation.reportInScope config.geometry chunk r && manifest.allowsReport r)
      return Materialize.positiveProjection r
    entry.terminal = some settlement ∧ config.chunkFor entry.obligation = some chunk ∧
    JournalBinding.Identity.parse assignment.worker = .ok identity ∧ Materialize.workerIdentity origin = assignment.worker ∧
    (∃ profile, origin = ParallelEvaluation.attributionFor config.input chunk identity.producerAttempt
      profile identity.authority identity.originStore) ∧
    config.connect identity s = .ok (some calls) u ∧
    store.verify request (fun key => pure (if key == identity then some (ParallelEvaluation.readerFor config.input chunk origin calls.reader) else none))
      marker inspect (min config.pageReports (calls.maxPageReports.getD config.pageReports)) config.replayReports u = .ok (.verified witness) t ∧
    obs.checkpointReplay witness = some child

/-- Ordered replay of the observed frontier. Each occurrence consumes the
output state of its predecessor and contributes exactly one child. -/
public inductive FrontierCalls (config : Config E) (store : Store) (manifest : Manifest)
    (obs : Observation) : List SQLite.Entry → List ChildReplay → World → World → Prop where
  /-- No entries require no calls. -/
  | nil {s : World} : FrontierCalls config store manifest obs [] [] s s
  /-- A verified occurrence is followed by the remaining calls. -/
  | cons {entry entries child children s u t} (call : CheckpointCall config store manifest obs entry child s u)
      (tail : FrontierCalls config store manifest obs entries children u t) :
      FrontierCalls config store manifest obs (entry :: entries) (child :: children) s t

/-- The covered ordinary callback verifies the entire supplied frontier
in order, before asking the configured certificate policy. -/
public theorem covered_frontier {store : Store} {manifest : Manifest}
    {obs : Observation} {coverage : Sealing.Coverage}
    (decision : CoveredDecision c store manifest obs coverage s t) :
    obs.frontier.parent = c.parent ∧ ∃ w,
      FrontierCalls c store manifest obs obs.frontier.entries.toList coverage.children.toList s w ∧
      c.certify obs w = .ok (some coverage.evidence) t := by
  obtain ⟨_, _, callback⟩ := decision
  have hdec : ∃ children selected w,
      c.replayChecked obs (some (store, manifest)) s = .ok (.ok (children, selected)) w ∧
      selected = true ∧ c.certify obs w = .ok (some coverage.evidence) t ∧
      coverage.children = children := by
    apply Triple.of_ok callback; unfold IetsRun.Config.checkDecision; vcgen <;> simp_all
    cases ‹_ = coverage›; simp_all
  obtain ⟨children, selected, w, run, hsel, certify, hchildEq⟩ := hdec
  subst selected; rw [hchildEq]
  unfold IetsRun.Config.replayChecked IetsRun.Config.replayCheckedM at run
  rw [Hydra.WP.ReaderT.run_read_bind] at run; dsimp only at run
  split at run <;> try (obtain ⟨_, he⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error run; cases he)
  rename_i parent; simp at parent; refine ⟨parent.1, w, ?_, certify⟩
  clear callback hchildEq certify; rw [← Array.forIn_toList] at run
  generalize obs.frontier.entries.toList = entries at run ⊢
  generalize hp : (#[] : Array ChildReplay) = prefixChildren at run
  suffices ∃ suffixChildren, children.toList = prefixChildren.toList ++ suffixChildren ∧
      FrontierCalls c store manifest obs entries suffixChildren s w by
    obtain ⟨suffixChildren, eq, calls⟩ := this; simp [← hp] at eq; exact eq.symm ▸ calls
  clear hp; induction entries generalizing prefixChildren s with
  | nil =>
    simp only [List.forIn_nil, pure_bind, Std.HashMap.isEmpty_empty, ↓reduceIte,
      Hydra.WP.ReaderT.run_pure, Hydra.WP.ExceptT.run_pure] at run
    obtain ⟨hp, rfl⟩ := Hydra.WP.EIO.pure_ok run
    cases (Prod.mk.inj (Except.ok.inj hp)).1; exact ⟨[], by simp, .nil⟩
  | cons entry entries ih =>
    rw [Hydra.WP.ReaderT.run_bind] at run; obtain ⟨acc, z, loop, finish⟩ := Hydra.WP.ExceptT.bind_ok run
    rw [List.forIn_cons, Hydra.WP.ReaderT.run_bind] at loop; obtain ⟨step, y, action, yielded⟩ := Hydra.WP.ExceptT.bind_ok loop
    have hstep : ∃ shard assignment a b next route calls u witness child,
        entry.terminal = some (.settle shard assignment a b next) ∧ shard = entry.obligation.id ∧
        c.route entry.obligation assignment = .ok route ∧
        c.connect route.identity s = .ok (some calls) u ∧
        store.verify ⟨obs.frontier.parent, entry.obligation, assignment,
            .settle shard assignment a b next, "hydra.iets.ordinary-manifest-replay.v2"⟩
          (fun identity => pure (if identity == route.identity then
            some (ParallelEvaluation.readerFor c.input route.chunk route.origin calls.reader) else none))
          (fun outcome => if manifest.complete obs.frontier.parent entry.obligation #[] outcome then
            some "completed" else none)
          (fun row => do
            let (r, _) ← row.report?
            guard (ParallelEvaluation.reportInScope c.geometry route.chunk r && manifest.allowsReport r)
            return Materialize.positiveProjection r)
          (min c.pageReports (calls.maxPageReports.getD c.pageReports)) c.replayReports u =
            .ok (.verified witness) y ∧
        obs.checkpointReplay witness = some child ∧
        step = .yield (prefixChildren.push child, {}, {}) := by
      cases settled : entry.terminal with
      | none => rw [settled] at action; obtain ⟨_, he⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error action; cases he
      | some terminal =>
        rw [settled] at action; cases terminal with
        | claim | abandon => obtain ⟨_, he⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error action; cases he
        | settle shard assignment a b next =>
          dsimp only at action; split at action
          · rename_i shardEq; have : shard = entry.obligation.id := beq_iff_eq.mp shardEq; subst shard
            cases routeEq : c.route entry.obligation assignment with
            | error => rw [routeEq] at action; obtain ⟨_, he⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error action; cases he
            | ok route =>
              rw [routeEq] at action; rw [Hydra.WP.ReaderT.run_bind] at action
              obtain ⟨cs, u, connect0, rest⟩ := Hydra.WP.ExceptT.bind_ok action
              have connect := Hydra.WP.ExceptT.lift_ok_iff.mp connect0
              rcases cs with _ | calls
              · obtain ⟨_, he⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error rest; cases he
              · rw [Hydra.WP.ReaderT.run_bind] at rest
                obtain ⟨ver, y, verify0, after⟩ := Hydra.WP.ExceptT.bind_ok rest
                have verify := Hydra.WP.ExceptT.lift_ok_iff.mp verify0
                cases ver with
                | unavailable | paused => obtain ⟨_, he⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error after; cases he
                | verified witness =>
                  dsimp only at after
                  cases check : obs.checkpointReplay witness with
                  | none => rw [check] at after; obtain ⟨_, he⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error after; cases he
                  | some child =>
                    rw [check, Hydra.WP.ReaderT.run_pure, Hydra.WP.ExceptT.run_pure] at after
                    obtain ⟨ha, rfl⟩ := Hydra.WP.EIO.pure_ok after; cases ha
                    exact ⟨entry.obligation.id, assignment, a, b, next, route, calls, u, witness, child, rfl, rfl, routeEq, connect, verify, check, rfl⟩
          · obtain ⟨_, he⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error action; cases he
    obtain ⟨shard, assignment, a, b, next, route, calls, u, witness, child, settled, rfl,
      routeEq, connect, verify, check, hstepEq⟩ := hstep
    subst hstepEq
    obtain ⟨chunk, parsed, worker, authority, attempt, originStore, origin⟩ := route_fields routeEq
    obtain ⟨suffixChildren, eq, tail⟩ := ih (s := y) (prefixChildren.push child)
      (by rw [Hydra.WP.ReaderT.run_bind]; exact Hydra.WP.ExceptT.bind_ok_iff.mpr ⟨acc, z, yielded, finish⟩)
    exact ⟨child :: suffixChildren, by simpa using eq,
      .cons ⟨assignment, a, b, next, route.chunk, route.identity, route.origin, calls, u, witness,
        settled, chunk, parsed, worker, ⟨route.worker.profile, by rw [origin, authority, attempt, originStore]⟩,
        connect, verify, check⟩ tail⟩

/-- Repeated entries are counted once per occurrence. -/
public theorem FrontierCalls.length {store : Store} {manifest : Manifest} {obs : Observation}
    {entries : List SQLite.Entry} {children : List ChildReplay} (calls : FrontierCalls c store manifest obs entries children s t) :
    children.length = entries.length := by induction calls <;> simp_all

/-- Every supplied entry has a child verified by a call at some intermediate state. -/
public theorem FrontierCalls.listed {store : Store} {manifest : Manifest} {obs : Observation}
    {entries : List SQLite.Entry} {children : List ChildReplay} {entry : SQLite.Entry}
    (calls : FrontierCalls c store manifest obs entries children s t) (member : entry ∈ entries) :
    ∃ child ∈ children, ∃ u v, CheckpointCall c store manifest obs entry child u v := by
  induction calls with
  | nil => cases member
  | cons call _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, List.mem_cons_self, _, _, call⟩
    · obtain ⟨child, found, u, v, verified⟩ := ih later; exact ⟨child, List.mem_cons_of_mem _ found, u, v, verified⟩

/-- A covered decision requires a compatible producer at every listed
settlement, including entries after a completed checkpoint. -/
public theorem covered_requires_producer {store : Store} {manifest : Manifest} {obs : Observation}
    {coverage : Sealing.Coverage} {entry : SQLite.Entry} {assignment : SQLite.Assignment} {a b : String}
    {next : Array SQLite.Obligation} (decision : CoveredDecision c store manifest obs coverage s t)
    (listed : entry ∈ obs.frontier.entries) (settled : entry.terminal = some (.settle entry.obligation.id assignment a b next)) :
    ∃ chunk identity profile calls u v, c.chunkFor entry.obligation = some chunk ∧
      JournalBinding.Identity.parse assignment.worker = .ok identity ∧
      Materialize.workerIdentity (ParallelEvaluation.attributionFor c.input chunk identity.producerAttempt
        profile identity.authority identity.originStore) = assignment.worker ∧
      c.connect identity u = .ok (some calls) v := by
  obtain ⟨_, _, replay, _⟩ := covered_frontier decision
  obtain ⟨_, _, _, _, _, _, _, _, chunk, identity, origin, calls, _, _, terminal, scope, parsed, worker, ⟨profile, rfl⟩, connect, _, _⟩ := replay.listed (by simpa using listed)
  cases settled.symm.trans terminal; exact ⟨chunk, identity, profile, calls, _, _, scope, parsed, worker, connect⟩

/-- Every settled occurrence has a child whose citation uses the exact
configured parent, settled assignment, parsed producer and freshly probed
terminal count. Even a zero count needs a successful empty advance. -/
public theorem covered_citation {store : Store} {manifest : Manifest} {obs : Observation} {coverage : Sealing.Coverage}
    {entry : SQLite.Entry} {assignment : SQLite.Assignment} {a b : String} {next : Array SQLite.Obligation}
    (decision : CoveredDecision c store manifest obs coverage s t) (listed : entry ∈ obs.frontier.entries)
    (settled : entry.terminal = some (.settle entry.obligation.id assignment a b next)) :
    let request : Request := ⟨c.parent, entry.obligation, assignment, .settle entry.obligation.id assignment a b next, "hydra.iets.ordinary-manifest-replay.v2"⟩
    ∃ child ∈ coverage.children, ∃ chunk, ∃ identity : JournalBinding.Identity, ∃ profile calls start u v finish page terminal witness source,
      let origin := ParallelEvaluation.attributionFor c.input chunk identity.producerAttempt profile identity.authority identity.originStore
      CheckpointCall c store manifest obs entry child start finish ∧ c.chunkFor entry.obligation = some chunk ∧
      JournalBinding.Identity.parse assignment.worker = .ok identity ∧ identity.source = some source ∧
      Materialize.workerIdentity origin = assignment.worker ∧ c.connect identity start = .ok (some calls) u ∧
      (ParallelEvaluation.readerFor c.input chunk origin calls.reader).readPage identity.producerAttempt 0 1 u = .ok (.page page) v ∧
      page.attempt = identity.producerAttempt ∧ page.source = source ∧ page.start = 0 ∧ page.terminal = some terminal ∧
      manifest.complete c.parent entry.obligation #[] terminal.outcome ∧
      (terminal.reportCount = 0 → EmptyPass store request "completed" witness v finish) ∧
      witness.request = request ∧ witness.count = terminal.reportCount ∧ obs.checkpointReplay witness = some child ∧
      child.parent = c.parent ∧ child.obligation = entry.obligation ∧
      child.citation = ⟨entry.obligation.id, assignment, identity.invocation, identity.attempt, terminal.reportCount⟩ ∧
      child.positives = witness.positives := by
  obtain ⟨parent, _, replay, _⟩ := covered_frontier decision; obtain ⟨child, member, start, finish, call⟩ := replay.listed (by simpa using listed)
  obtain ⟨_, _, _, _, chunk, identity, origin, calls, u, witness, terminal, scope, parsed, worker, ⟨profile, rfl⟩, connect, verify, check⟩ := id call
  cases settled.symm.trans terminal; rw [parent] at verify
  obtain ⟨_, _, id0, source, reader, page, terminal', outcome, _, u', v, _, src, lookup, read, attempt, binding, zero, term, mark, _, _, empty, suffix⟩ := checkpoint_probe verify (by intro h; cases h)
  split at lookup <;> try (cases (Hydra.WP.EIO.pure_ok lookup).1; done)
  rename_i found; obtain ⟨hl, hu⟩ := Hydra.WP.EIO.pure_ok lookup; cases beq_iff_eq.mp found; cases Option.some.inj hl; subst u'
  simp at mark; obtain ⟨completed, hcomp⟩ := mark; rw [← hcomp] at empty
  let request : Request := ⟨c.parent, entry.obligation, assignment, .settle entry.obligation.id assignment a b next, "hydra.iets.ordinary-manifest-replay.v2"⟩
  have exactFields : witness.request = request ∧ witness.count = terminal'.reportCount := by
    by_cases h : terminal'.reportCount = 0
    · obtain ⟨_, _, _, _, _, req, count⟩ := empty witness rfl h; exact ⟨req, count.trans h.symm⟩
    · obtain ⟨_, _, _, _, _, _, _, _, fields⟩ := suffix witness rfl (Nat.pos_of_ne_zero h); exact fields
  refine ⟨child, by simpa using member, chunk, identity, profile, calls, start, u, v, finish, page, terminal', witness, source, call, scope, parsed, src, worker, connect, read, attempt, binding, zero, term, completed, empty witness rfl, exactFields.1, exactFields.2, check, ?_⟩
  simp only [Observation.checkpointReplay, exactFields.1, request, parsed, Except.toOption, Option.bind, bind, guard] at check
  split at check <;> try (cases check; done)
  have hchild := (Option.some.inj check).symm; exact ⟨congrArg (·.parent) hchild, congrArg (·.obligation) hchild, (congrArg (·.citation) hchild).trans (by rw [exactFields.2]), congrArg (·.positives) hchild⟩

/-- At any listed occurrence with a nonempty protected journal, recover
the raw opening probe and exact typed suffix at the connection's own state. -/
public theorem CheckpointCall.observed {store : Store} {manifest : Manifest} {obs : Observation} {entry : SQLite.Entry}
    {child : ChildReplay} {assignment : SQLite.Assignment} {a b : String} {next : Array SQLite.Obligation}
    {state : Hydra.AuthorityPromotion.State Entry} {source bytes closed : ByteArray} {rest : List ByteArray}
    (ordinary : c.input.inventoryRowLimit = none) (settled : entry.terminal = some (.settle entry.obligation.id assignment a b next))
    (authority : ∀ identity calls u, JournalBinding.Identity.parse assignment.worker = .ok identity →
      c.connect identity s = .ok (some calls) u → Covered state identity.producerAttempt ⟨source, bytes :: rest, some closed⟩ ∧
      Probe state calls.reader identity.producerAttempt u)
    (call : CheckpointCall c store manifest obs entry child s t) :
    let request : Request := ⟨obs.frontier.parent, entry.obligation, assignment, .settle entry.obligation.id assignment a b next, "hydra.iets.ordinary-manifest-replay.v2"⟩
    let marker := fun outcome => if manifest.complete obs.frontier.parent entry.obligation #[] outcome then some "completed" else none
    ∃ chunk identity origin calls u v report line observed witness,
      let inspect := fun (row : ParallelEvaluation.Row) => do
        let (r, _) ← row.report?; guard (ParallelEvaluation.reportInScope c.geometry chunk r && manifest.allowsReport r); return Materialize.positiveProjection r
      c.chunkFor entry.obligation = some chunk ∧ JournalBinding.Identity.parse assignment.worker = .ok identity ∧
      identity.source = some source ∧ c.connect identity s = .ok (some calls) u ∧ Materialize.workerIdentity origin = assignment.worker ∧
      store.verify request (fun key => pure (if key == identity then some (ParallelEvaluation.readerFor c.input chunk origin calls.reader) else none))
        marker inspect (min c.pageReports (calls.maxPageReports.getD c.pageReports)) c.replayReports u = .ok (.verified witness) t ∧
      calls.reader.readPage identity.producerAttempt 0 1 u = .ok (.page
        ⟨identity.producerAttempt, source, 0, #[⟨0, bytes⟩], some ⟨rest.length + 1, closed⟩⟩) v ∧
      decodeReport bytes = .ok (report, line) ∧ decodeObservedTerminal identity.producerAttempt source closed = .ok observed ∧
      ParallelEvaluation.reportInScope c.geometry chunk report ∧ manifest.allowsReport report ∧
      manifest.complete obs.frontier.parent entry.obligation #[] observed.outcome ∧
      CheckpointLoad store request ((Materialize.positiveProjection report).map fun (name, fact) =>
        ⟨obs.frontier.parent, entry.obligation.id, assignment, 0, name, fact⟩).toArray (rest.length + 1) "completed" v ∧
      VerifiedSuffix store request (ParallelEvaluation.readerFor c.input chunk origin calls.reader) identity.producerAttempt source
        (rest.length + 1) "completed" marker inspect (min c.pageReports (calls.maxPageReports.getD c.pageReports)) c.replayReports
        ((Materialize.positiveProjection report).map fun (name, fact) =>
          ⟨obs.frontier.parent, entry.obligation.id, assignment, 0, name, fact⟩).toArray witness v t ∧
      obs.checkpointReplay witness = some child := by
  obtain ⟨_, _, _, _, chunk, identity, origin, calls, u, witness, terminal, scope, parsed, worker, ⟨profile, originEq⟩, connect, verify, check⟩ := call
  cases settled.symm.trans terminal; obtain ⟨protectedAt, provider⟩ := authority _ _ _ parsed connect
  obtain ⟨_, src, report, line, observed, job, outcome, v, first, decoded, termDecoded, inspected, marked, loaded, suffix⟩ :=
    checkpoint_report ordinary protectedAt provider verify (by intro h; cases h)
  simp [ParallelEvaluation.Row.report?, guard] at inspected; simp at marked; obtain ⟨completed, hcomp⟩ := marked
  split at inspected <;> try (cases inspected; done)
  rename_i allowed; have hjob := Option.some.inj inspected; have suffix' := suffix witness rfl; rw [← hcomp, ← hjob] at loaded suffix'
  exact ⟨chunk, identity, origin, calls, u, v, report, line, observed, witness, scope, parsed, src, connect, worker, verify, first, decoded, termDecoded, allowed.1, allowed.2, completed, loaded, suffix', check⟩

/-- With one settled shard and a protected nonempty sealed journal, the
covered callback result requires the configured connection, a verified replay
and a successful certificate. The deployment
associates that connection with the protected producer history. -/
public theorem covered_checkpoint {store : Store} {manifest : Manifest} {obs : Observation} {entry : SQLite.Entry}
    {coverage : Sealing.Coverage} {assignment : SQLite.Assignment} {a b : String} {next : Array SQLite.Obligation}
    {state : Hydra.AuthorityPromotion.State Entry} {source bytes closed : ByteArray} {rest : List ByteArray}
    (one : obs.frontier.entries = #[entry]) (settled : entry.terminal = some (.settle entry.obligation.id assignment a b next))
    (authority : ∀ identity calls u, JournalBinding.Identity.parse assignment.worker = .ok identity →
      c.connect identity s = .ok (some calls) u → Covered state identity.producerAttempt ⟨source, bytes :: rest, some closed⟩ ∧
      Probe state calls.reader identity.producerAttempt u)
    (decision : CoveredDecision c store manifest obs coverage s t) :
    let request : Request := ⟨obs.frontier.parent, entry.obligation, assignment, .settle entry.obligation.id assignment a b next, "hydra.iets.ordinary-manifest-replay.v2"⟩
    let marker := fun outcome => if manifest.complete obs.frontier.parent entry.obligation #[] outcome then some "completed" else none
    obs.frontier.parent = c.parent ∧
    ∃ chunk identity origin calls u v report line observed witness child w,
      let inspect := fun (row : ParallelEvaluation.Row) => do
        let (r, _) ← row.report?; guard (ParallelEvaluation.reportInScope c.geometry chunk r && manifest.allowsReport r); return Materialize.positiveProjection r
      c.chunkFor entry.obligation = some chunk ∧ JournalBinding.Identity.parse assignment.worker = .ok identity ∧
      identity.source = some source ∧ c.connect identity s = .ok (some calls) u ∧ Materialize.workerIdentity origin = assignment.worker ∧
      store.verify request (fun key => pure (if key == identity then some (ParallelEvaluation.readerFor c.input chunk origin calls.reader) else none))
        marker inspect (min c.pageReports (calls.maxPageReports.getD c.pageReports)) c.replayReports u = .ok (.verified witness) w ∧
      calls.reader.readPage identity.producerAttempt 0 1 u = .ok (.page
        ⟨identity.producerAttempt, source, 0, #[⟨0, bytes⟩], some ⟨rest.length + 1, closed⟩⟩) v ∧
      decodeReport bytes = .ok (report, line) ∧ decodeObservedTerminal identity.producerAttempt source closed = .ok observed ∧
      ParallelEvaluation.reportInScope c.geometry chunk report ∧ manifest.allowsReport report ∧
      manifest.complete obs.frontier.parent entry.obligation #[] observed.outcome ∧
      CheckpointLoad store request ((Materialize.positiveProjection report).map fun (name, fact) =>
        ⟨obs.frontier.parent, entry.obligation.id, assignment, 0, name, fact⟩).toArray (rest.length + 1) "completed" v ∧
      VerifiedSuffix store request (ParallelEvaluation.readerFor c.input chunk origin calls.reader) identity.producerAttempt source
        (rest.length + 1) "completed" marker inspect (min c.pageReports (calls.maxPageReports.getD c.pageReports)) c.replayReports
        ((Materialize.positiveProjection report).map fun (name, fact) =>
          ⟨obs.frontier.parent, entry.obligation.id, assignment, 0, name, fact⟩).toArray witness v w ∧
      obs.checkpointReplay witness = some child ∧ coverage.children = #[child] ∧ c.certify obs w = .ok (some coverage.evidence) t := by
  obtain ⟨parent, w, calls, certify⟩ := covered_frontier decision; rw [one] at calls; generalize children : coverage.children.toList = cs at calls
  cases calls with
  | cons call tail =>
    cases tail
    obtain ⟨chunk, identity, origin, calls', u, v, report, line, observed, witness, scope, parsed, src, connect, worker, verify, first, decoded, termDecoded, allowed, accepted, completed, loaded, suffix, check⟩ :=
      call.observed decision.1 settled authority
    exact ⟨parent, chunk, identity, origin, calls', u, v, report, line, observed, witness, _, w, scope, parsed, src, connect, worker, verify, first, decoded, termDecoded, allowed, accepted, completed, loaded, suffix, check, Array.toList_inj.mp children, certify⟩
end

/-- A successful fresh check reads the assigned producer at the cited ordinal.
The observed row, including its original JSONL text, justifies a citation in
any historical prefix retaining that row under the checked binding. Authentic
storage and the existence of such a prefix remain provider obligations.
The submitted event needs to agree on the projected fact only. -/
public theorem checked_citation (ok : ReportChecked c scope r s t) :
    ∃ (chunk : Fin c.geometry.count) (worker : IetsRun.Worker) (row : ParallelEvaluation.Row),
      let origin := ParallelEvaluation.attributionFor c.input chunk worker.attempt
        worker.profile worker.authority worker.originStore
      r.parent = c.parent ∧ scope.id = r.shard ∧ c.chunkFor scope = some chunk ∧
      row.report?.bind (Materialize.positiveProjection ∘ Prod.fst) = some (r.name, r.fact) ∧
      c.geometry.owner r.name = chunk ∧ Materialize.workerIdentity origin = r.assignment.worker ∧
      (∃ identity calls u page,
        JournalBinding.Identity.parse r.assignment.worker = .ok identity ∧
        worker.authority = identity.authority ∧ worker.attempt = identity.producerAttempt ∧
        worker.originStore = identity.originStore ∧
        c.connect identity s = .ok (some calls) u ∧
        (ParallelEvaluation.readerFor c.input chunk origin calls.reader).readPage worker.attempt r.ordinal 1 u =
          .ok (.page page) t ∧
        page.attempt = worker.attempt ∧ page.source = origin.binding ∧ page.start = r.ordinal ∧
        page.reports = #[⟨r.ordinal, row⟩] ∧
        ∀ terminal ∈ page.terminal, r.ordinal < terminal.reportCount) ∧
      ∀ cursor : ParallelEvaluation.Cursor,
        cursor.attempt = worker.attempt →
        cursor.source = origin.binding →
        cursor.received[r.ordinal]? = some row →
        let view : JournalView c := ⟨scope, chunk, worker, r.assignment, cursor⟩
        view.Bound ∧ view.Cites r := by
  have hcheck : ∃ journal u page row,
      c.reader r.parent scope r.assignment s = .ok (some journal) u ∧
      scope.id = r.shard ∧ journal.matches r.parent r.assignment = true ∧
      journal.owns scope r.name = true ∧
      journal.reader.readPage journal.origin.attempt r.ordinal 1 u = .ok (.page page) t ∧
      page.attempt = journal.origin.attempt ∧ page.source = journal.origin.binding ∧
      page.start = r.ordinal ∧
      (page.terminal.any fun terminal => decide (terminal.reportCount ≤ r.ordinal)) = false ∧
      page.reports = #[row] ∧ row.ordinal = r.ordinal ∧
      (row.report.report?.bind (Materialize.positiveProjection ∘ Prod.fst)) = some (r.name, r.fact) := by
    unfold ReportChecked Materialize.checkReport at ok
    obtain ⟨j, u, resolved, read⟩ := Hydra.WP.EIO.bind_ok ok
    rcases j with _ | journal <;> try cases (Hydra.WP.EIO.pure_ok read).1
    dsimp only at read; split at read <;> try cases (Hydra.WP.EIO.pure_ok read).1
    obtain ⟨reply, v, received, checked⟩ := Hydra.WP.EIO.bind_ok read
    rcases reply with _ | _ | _ | page <;> dsimp only at checked <;> try exact False.elim (Hydra.WP.EIO.throw_ok_absurd checked)
    split at checked <;> try cases (Hydra.WP.EIO.pure_ok checked).1
    split at checked <;> try cases (Hydra.WP.EIO.pure_ok checked).1
    generalize hrows : page.reports = arr at checked
    rcases arr with ⟨_ | ⟨row, _ | ⟨y, ys⟩⟩⟩ <;> try
      (change (throw (IO.userError "expected one committed evaluator journal row") :
        EIO IO.Error Bool) v = .ok true t at checked; exact False.elim (Hydra.WP.EIO.throw_ok_absurd checked))
    rename_i checks header limit; obtain ⟨observed, rfl⟩ := Hydra.WP.EIO.pure_ok checked
    simp only [Bool.and_eq_true, beq_iff_eq] at checks observed header
    exact ⟨journal, u, page, row, resolved, checks.1.1, checks.1.2, checks.2, received,
      header.1.1, header.1.2, header.2, Bool.eq_false_iff.mpr limit, hrows, observed.1, observed.2⟩
  obtain ⟨journal, u, page, row, hres, shard, matches_, owns, received, ha, hb, hs, limit, rows, hord, hproj⟩ := hcheck
  have hreader : ∃ calls, ∃ route : IetsRun.Route c.geometry,
      r.parent = c.parent ∧ c.route scope r.assignment = .ok route ∧
      c.connect route.identity s = .ok (some calls) u ∧
      journal = ⟨c.input, route.origin,
        fun obligation name => obligation == scope && c.geometry.owner name == route.chunk,
        ParallelEvaluation.readerFor c.input route.chunk route.origin calls.reader⟩ := by
    unfold IetsRun.Config.reader IetsRun.Config.readerM at hres
    rw [Hydra.WP.OptionT.readerT_read_bind, Hydra.WP.OptionT.run_bind, Hydra.WP.ReaderT.run_bind] at hres
    obtain ⟨u1, w1, hg, h1⟩ := Hydra.WP.EIO.bind_ok hres
    rcases u1 with _ | ⟨⟩
    · cases (Hydra.WP.EIO.pure_ok h1).1
    · dsimp only [OptionT.run, ReaderT.run, OptionT.fail, OptionT.pure, OptionT.mk, OptionT.instAlternative, Alternative.failure, guard] at hg
      split at hg <;> obtain ⟨hgu, rfl⟩ := Hydra.WP.EIO.pure_ok hg
      · cases hgu
        cases hroute : c.route scope r.assignment with
        | error => rw [hroute] at h1; dsimp only [OptionT.run, ReaderT.run, OptionT.fail, OptionT.mk, OptionT.instAlternative, Alternative.failure] at h1; cases (Hydra.WP.EIO.pure_ok h1).1
        | ok route =>
          rw [hroute] at h1; dsimp only at h1; rw [Hydra.WP.OptionT.run_bind, Hydra.WP.ReaderT.run_bind] at h1
          obtain ⟨u2, w2, hconn, h2⟩ := Hydra.WP.EIO.bind_ok h1
          rcases u2 with _ | calls
          · cases (Hydra.WP.EIO.pure_ok h2).1
          · dsimp only [OptionT.run, ReaderT.run, OptionT.pure, OptionT.mk, Pure.pure, Applicative.toPure, Monad.toApplicative, OptionT.instMonad, ReaderT.instMonad, ReaderT.pure] at h2
            obtain ⟨hjeq, rfl⟩ := Hydra.WP.EIO.pure_ok h2; cases Option.some.inj hjeq
            dsimp only [OptionT.run, ReaderT.run, OptionT.lift, OptionT.instMonadLift, liftM, MonadLift.monadLift, MonadLiftT.monadLift, instMonadLiftTOfMonadLift, ReaderT.instMonadLift, instMonadLiftT, id, Functor.map, Applicative.toFunctor, Monad.toApplicative, ReaderT.instMonad, ReaderT.instApplicativeOfMonad, ReaderT.instFunctorOfMonad, OptionT.mk, Bind.bind, Monad.toBind, ReaderT.bind, Pure.pure, Applicative.toPure, ReaderT.pure] at hconn
            obtain ⟨calls', w', hc, hdone⟩ := Hydra.WP.EIO.bind_ok hconn
            obtain ⟨hceq, rfl⟩ := Hydra.WP.EIO.pure_ok hdone; cases Option.some.inj hceq
            have hc' : c.connect route.identity s = .ok (some calls) w' := by
              obtain ⟨optC, w'', hconn0, hmatch⟩ := Hydra.WP.EIO.bind_ok hc
              rcases optC with _ | c0
              · exact False.elim (Hydra.WP.EIO.throw_ok_absurd hmatch)
              · obtain ⟨hce, rfl⟩ := Hydra.WP.EIO.pure_ok hmatch; cases hce; exact hconn0
            exact ⟨calls, route, ‹_›, rfl, hc', rfl⟩
      · cases hgu
  obtain ⟨calls, route, parent, routeEq, connect, rfl⟩ := hreader
  simp only [Materialize.ReportReader.matches, Bool.and_eq_true, beq_iff_eq] at matches_ owns
  obtain ⟨⟨⟨⟨⟨invocation, _⟩, _⟩, _⟩, _⟩, assigned⟩ := matches_
  obtain ⟨partition, parsed, _, authority, number, store, origin⟩ := route_fields routeEq
  rw [origin] at assigned received ha hb
  refine ⟨route.chunk, route.worker, row.report, parent, shard, partition, hproj, owns.2, assigned,
    ⟨_, _, _, _, parsed, authority, number, store, connect, received, by rw [ha]; rfl,
      by rw [hb], hs, by rw [rows, ← hord],
      fun terminal member => by rw [Option.mem_def.mp member] at limit; simpa using limit⟩,
    fun cursor attempt source rowAt =>
      ⟨⟨parent ▸ invocation, partition, assigned.symm, attempt, source⟩, parent, shard.symm, rfl,
        row.report, rowAt, hproj⟩⟩

/-- One attempt to admit the submitted physical report through the SQLite
port configured by the controller. The returned report can be an earlier
producer's canonical citation. -/
public def ReportCall (config : Config E) (exe db : System.FilePath) (report : SQLite.Report)
    (reply : SQLite.ReportResult) (s t : World) : Prop :=
  SQLite.acceptReport exe db (some (Materialize.checkReport config.reader)) report none s = .ok reply t

namespace ReportCall
variable {exe db : System.FilePath} {canonical : SQLite.Report}

/-- The installed controller uses this exact report call on the store path
returned by initialization. The service may reopen an existing database. -/
public theorem installed {path : System.FilePath} {realizations : Materialize.RegistrationRegistry}
    {service : IetsRun.Service E} {a b : World}
    (opened : IetsRun.openSQLite exe path c realizations a = .ok service b) :
    ∃ db, ∀ report reply s t, service.authority.acceptReport report s = .ok reply t ↔
      ReportCall c exe db report reply s t := by
  have hport : ∃ port u, SQLite.openRegistry exe path c.settle
      (some (Materialize.checkReport c.reader)) (some c.checkClaim) none a = .ok port u ∧
      service.authority = port := by
    apply Triple.of_ok opened; unfold IetsRun.openSQLite; vcgen
    all_goals (subst_vars; exact ⟨_, _, ‹_›, rfl⟩)
  obtain ⟨port, u, hreg, hauth⟩ := hport
  have hdb : ∃ db, port.acceptReport = fun report =>
      SQLite.acceptReport exe db (some (Materialize.checkReport c.reader)) report none := by
    apply Triple.of_ok hreg; unfold SQLite.openRegistry; vcgen; cases ‹_ = port›; exact ⟨_, rfl⟩
  obtain ⟨db, heq⟩ := hdb
  exact ⟨db, fun report reply s t => by simp [ReportCall, hauth, heq]⟩

/-- The physical receipt lookup, before any producer read. -/
public def Lookup (exe db : System.FilePath) (report : SQLite.Report)
    (reply : Option SQLite.ReportResult) (s t : World) : Prop :=
  SQLite.lookupReport exe db report none s = .ok reply t

/-- The controller consulted the live scope and its configured verifier. -/
public def ScopeCheck (config : Config E) (exe db : System.FilePath) (report : SQLite.Report)
    (scope : String) (s t : World) : Prop :=
  SQLite.reportScope exe db (some (Materialize.checkReport config.reader)) report none s =
    .ok (some scope) t

/-- The observed result of the guarded write, including any concurrent winner.
A returned tag alone supplies no proof of durability or history continuity. -/
public def Decision (exe db : System.FilePath) (report : SQLite.Report) (scope : Option String)
    (reply : SQLite.ReportResult) (s t : World) : Prop :=
  SQLite.commitReport exe db report scope none s = .ok reply t

/-- A prior receipt can be recovered even with an unrelated or unavailable
producer configuration. No fresh check or subsequent write is needed. -/
public theorem replay (hit : Lookup exe db r (some (.replayed canonical)) s t)
    (config : Config E) : ReportCall config exe db r (.replayed canonical) s t := by
  unfold ReportCall SQLite.acceptReport; exact Hydra.WP.EIO.bind_ok_iff.mpr ⟨_, t, hit, Hydra.WP.EIO.pure_eq _ _⟩

/-- Two properties of the SQLite queries and their decoded responses are
explicit premises. Lookup never announces a fresh recording. The transaction
cannot record a fresh row without a checked scope. Replay remains possible
at either step. The journal check concerns the submitted physical citation. -/
public theorem recorded
    (lookupNeverRecords : ∀ u, ¬ Lookup exe db r (some (.recorded canonical)) s u)
    (scopeRequired : ∀ u, ¬ Decision exe db r none (.recorded canonical) u t)
    (returned : ReportCall c exe db r (.recorded canonical) s t) :
    ∃ u v w scope,
      Lookup exe db r none s u ∧ ScopeCheck c exe db r scope u w ∧
      ReportChecked c ⟨r.shard, scope⟩ r v w ∧
      Decision exe db r (some scope) (.recorded canonical) w t := by
  have hrec : ∃ u w scope,
      Lookup exe db r none s u ∧ ScopeCheck c exe db r scope u w ∧
      Decision exe db r (some scope) (.recorded canonical) w t := by
    unfold ReportCall at returned
    apply Triple.of_ok returned; unfold SQLite.acceptReport; vcgen
    · subst_vars; exact (lookupNeverRecords _ ‹_›).elim
    · cases hpr : ‹Option SQLite.ReportResult› with
      | some p => exact False.elim (‹∀ prior, _ = some prior → False› p hpr)
      | none =>
        cases hsc : ‹Option String› with
        | none => subst_vars; exact (scopeRequired _ ‹_›).elim
        | some scope => subst_vars; exact ⟨_, _, _, ‹_›, ‹_›, ‹_›⟩
  obtain ⟨u, w, scope, lookup, verifiedScope, written⟩ := hrec
  have hscope : ∃ v, ReportChecked c ⟨r.shard, scope⟩ r v w := by
    have hsc := verifiedScope
    unfold ScopeCheck SQLite.reportScope SQLite.reportScopeM at hsc
    rw [Hydra.WP.OptionT.readerT_mk_some_bind, Hydra.WP.OptionT.readerT_read_bind, Hydra.WP.OptionT.run_bind,
      Hydra.WP.ReaderT.run_bind, Hydra.WP.OptionT.readerT_monadLift_io_run] at hsc
    obtain ⟨optL, w1, _, h1⟩ := Hydra.WP.EIO.bind_ok hsc; rcases optL with _ | line; · cases (Hydra.WP.EIO.pure_ok h1).1
    dsimp only at h1; rw [Hydra.WP.OptionT.run_bind, Hydra.WP.ReaderT.run_bind] at h1
    obtain ⟨optG, w2, hg1, h2⟩ := Hydra.WP.EIO.bind_ok h1; rcases optG with _ | ⟨⟩; · cases (Hydra.WP.EIO.pure_ok h2).1
    dsimp only at h2; rw [Hydra.WP.OptionT.run_bind, Hydra.WP.ReaderT.run_bind] at h2
    dsimp only [OptionT.run, ReaderT.run, OptionT.lift, OptionT.instMonadLift, liftM, MonadLift.monadLift, MonadLiftT.monadLift, instMonadLiftTOfMonadLift, ReaderT.instMonadLift, instMonadLiftT, id, Functor.map, Applicative.toFunctor, Monad.toApplicative, ReaderT.instMonad, ReaderT.instApplicativeOfMonad, ReaderT.instFunctorOfMonad, OptionT.mk] at h2
    obtain ⟨optD, w3, _, h3⟩ := Hydra.WP.EIO.bind_ok h2; rcases optD with _ | sc; · cases (Hydra.WP.EIO.pure_ok h3).1
    dsimp only [OptionT.run, ReaderT.run, OptionT.bind, ReaderT.bind, OptionT.fail, OptionT.pure, ReaderT.pure, OptionT.mk, OptionT.lift, OptionT.instMonad, ReaderT.instMonad, ReaderT.instApplicativeOfMonad, ReaderT.instFunctorOfMonad, OptionT.instMonadLift, OptionT.instAlternative, Applicative.toFunctor, Applicative.toPure, Monad.toApplicative, Monad.toBind, Pure.pure, Bind.bind, Functor.map, Alternative.failure, liftM, MonadLift.monadLift, MonadLiftT.monadLift, instMonadLiftTOfMonadLift, ReaderT.instMonadLift, instMonadLiftT, id, guard] at h3
    obtain ⟨optV, w4, hv, h4⟩ := Hydra.WP.EIO.bind_ok h3
    obtain ⟨b, w4', hchk, hb⟩ := Hydra.WP.EIO.bind_ok hv; obtain ⟨hbeq, rfl⟩ := Hydra.WP.EIO.pure_ok hb; cases hbeq
    obtain ⟨optG2, w5, hg2, h5⟩ := Hydra.WP.EIO.bind_ok h4; rcases optG2 with _ | ⟨⟩
    · cases (Hydra.WP.EIO.pure_ok h5).1
    · split at hg2 <;> obtain ⟨hg2eq, rfl⟩ := Hydra.WP.EIO.pure_ok hg2
      · cases hg2eq; obtain ⟨hseq, rfl⟩ := Hydra.WP.EIO.pure_ok h5; cases Option.some.inj hseq; exact ⟨w3, by simp_all [ReportChecked]⟩
      · cases hg2eq
  obtain ⟨v, observed⟩ := hscope
  exact ⟨u, v, w, scope, lookup, verifiedScope, observed, written⟩
end ReportCall

/-- Positive facts observed across reads, independent of order, multiplicity
and the availability of terminal markers. -/
public def positives (views : List (JournalView c)) : Set (List String × String) :=
  {p | ∃ view ∈ views, ∃ i, view.Emits i p.1 p.2}
variable {views : List (JournalView c)} {allowed : Semantics}

/-- Pairwise extension inside the permitted family suffices for a common
interpretation of any finite collection of independently valid prefixes. -/
public theorem common (possible : (allowed c.input).Nonempty) (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed) : ∃ reference ∈ allowed c.input, ∀ p ∈ positives views, reference p.1 = .present p.2 := by
  obtain ⟨answer, permitted, explains⟩ := common_of_directed (observed := fun view name fact => ∃ i, view.Emits i name fact) (views := views) possible combine
    (fun view member => let ⟨_, ref, permitted, emits⟩ := valid view member; ⟨ref, permitted, fun name fact ⟨i, found⟩ => (emits i name fact found).2⟩)
  exact ⟨answer, permitted, fun _ ⟨view, member, found⟩ => explains view member _ _ found⟩

/-- Contradictory duplicates refute the premises, including within one journal. -/
public theorem consistent (possible : (allowed c.input).Nonempty) (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed) : Set.InjOn Prod.fst (positives views) := by
  obtain ⟨_, _, ref⟩ := common possible combine valid; rintro ⟨x, a⟩ ha ⟨y, b⟩ hb (h : x = y)
  subst y; exact Prod.ext rfl (Outcome.present.inj ((ref _ ha).symm.trans (ref _ hb)))
variable {obs : Observation} {coverage : Sealing.Coverage} {cert : Sealing.CertifiedCoverage} {m : Manifest}
private theorem assignment_eq {a b : SQLite.Assignment} (h : a.epoch = b.epoch) (w : some a.worker = some b.worker) : a = b := by cases a; cases b; simp_all
/-- Recover the exact child for an entry's settlement. -/
private theorem reconciled (checked : obs.certify coverage = some cert) {entry : SQLite.Entry} (member : entry ∈ obs.frontier.entries)
    {report : SQLite.Report} (physical : report ∈ obs.physical) {s e : String} {children : Array SQLite.Obligation}
    (terminal : entry.terminal = some (.settle report.shard report.assignment s e children)) :
    ∃ child ∈ coverage.children, report ∈ child.positives := by
  have matched := Sealing.checked_entry checked member; obtain ⟨child, found, _, _, shard, epoch, worker, contains⟩ := Sealing.Observation.certify_reconciles_positives checked member
  refine ⟨child, found, (contains report).mpr ⟨physical, ?_⟩⟩
  cases settlement : Sealing.settledUnder entry with
  | none => simp [Sealing.matchesEntry, settlement] at matched
  | some p =>
    obtain ⟨ident, stamp, writer, _, _, _, settled⟩ := Sealing.settlementBinding settlement; rw [terminal] at settled; have same := SQLite.Command.settle.inj (Option.some.inj settled)
    exact ⟨same.1.trans (ident.trans shard.symm), same.2.1.trans (assignment_eq (stamp.trans epoch.symm) (writer.trans worker.symm))⟩
/-- Physical replay correspondence required for each child. Connect retained
ordinals and assignments to the completed cursor independently of the
meaning of the jobs. -/
public def JournalView.Replays (view : JournalView c) (child : ChildReplay) : Prop :=
  child.parent = c.parent ∧ child.obligation = view.scope ∧ child.citation.shard = view.scope.id ∧
    child.citation.assignment = view.assignment ∧ child.citation.invocation = view.cursor.attempt.invocation ∧
    child.citation.attempt = view.cursor.attempt.number ∧ child.citation.reportCount = view.cursor.next ∧
    view.cursor.outcome = some .completed ∧ ∀ row ∈ child.positives, view.Cites row

/-- Scope of the finite request. -/
public def requested (manifest : Manifest) : Set (List String) := {name | ∃ item ∈ manifest.required, item.name = name}

/-- Erase only the citation on a present report. -/
public def lookup (manifest : Manifest) (observation : Observation) : Answer :=
  fun name => match observation.lookup manifest.member name with
    | .present row => .present row.fact | .absent => .absent | .unknown => .unknown | .error e => nomatch e

/-- Required facts survive even when the settled replay and first citation
come from distinct assignments. -/
public theorem recovered (closed : m.certify obs = some cert.evidence) (checked : obs.certify coverage = some cert)
    (backed : ∀ child ∈ coverage.children, ∃ view ∈ views, view.Replays child) {name : List String} (required : name ∈ requested m) :
    ∃ first latest : SQLite.Report, obs.lookup m.member name = .present first ∧ first.parent = obs.frontier.parent ∧
      latest ∈ obs.physical ∧ latest.name = name ∧ latest.fact = first.fact ∧
      (∃ entry ∈ obs.frontier.entries, ∃ s e successors, entry.terminal = some (.settle latest.shard latest.assignment s e successors)) ∧
      ∃ child ∈ coverage.children, latest ∈ child.positives ∧ ∃ view ∈ views, view.Replays child ∧ view.Cites latest := by
  have bound : obs.frontier.parent.root.scope = m.evidence ∧ cert.evidence = m.evidence := by
    unfold Manifest.certify at closed; split at closed <;> try contradiction
    exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp (by assumption)).1, (Option.some.inj closed).symm⟩
  have covered : m.member obs.frontier.parent cert.evidence name = true := by
    obtain ⟨job, mem, same⟩ := required; simp only [Manifest.member, bound.1, bound.2, beq_self_eq_true, Bool.true_and]
    obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp mem; exact Array.any_eq_true.mpr ⟨i, h, beq_iff_eq.mpr same⟩
  obtain ⟨_, first, _, _, found, parent, _, latest, entry, _, _, _, physical, _, key, fact, member, terminal⟩ := Manifest.certify_requires_positive closed covered
  obtain ⟨child, hc, hr⟩ := reconciled checked member physical terminal; obtain ⟨view, hv, evidence⟩ := backed child hc; have ⟨_, _, _, _, _, _, _, _, witnessed⟩ := evidence
  exact ⟨first, latest, by simp [Sealing.Observation.lookup, found], parent, physical, key, fact, ⟨entry, member, _, _, _, terminal⟩, child, hc, hr, view, hv, evidence, witnessed latest hr⟩

/-- Reconcile the executable first-citation lookup and the merged positive
graph with one permitted answer throughout the finite positive manifest.
The witnesses may include superseded attempts and concurrent prefixes. -/
public theorem completed (possible : (allowed c.input).Nonempty) (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed) (parent : obs.frontier.parent = c.parent)
    (closed : m.certify obs = some cert.evidence) (checked : obs.certify coverage = some cert)
    (backed : ∀ child ∈ coverage.children, ∃ view ∈ views, view.Replays child) :
    ∃ reference ∈ allowed c.input, Set.EqOn (lookup m obs) reference (requested m) ∧
      (∀ p ∈ positives views, reference p.1 = .present p.2) ∧
      ∀ name ∈ requested m, ∃ first : SQLite.Report, obs.lookup m.member name = .present first ∧
        first.parent = c.parent ∧ ∀ fact, (name, fact) ∈ positives views ↔ fact = first.fact := by
  obtain ⟨ref, permitted, explains⟩ := common possible combine valid
  have witnesses : ∀ name ∈ requested m, ∃ first : SQLite.Report, obs.lookup m.member name = .present first ∧ first.parent = c.parent ∧ (name, first.fact) ∈ positives views := by
    intro name required; obtain ⟨first, latest, answer, bound, _, same, fact, _, _, _, _, view, hv, _, cites⟩ := recovered closed checked backed required
    have emits := cites.2.2.2; rw [same, fact] at emits; exact ⟨first, answer, bound.trans parent, view, hv, latest.ordinal, emits⟩
  refine ⟨ref, permitted, fun name hn => ?_, explains, fun name hn => ?_⟩
  · obtain ⟨first, answer, _, positive⟩ := witnesses name hn; simp [lookup, answer, explains _ positive]
  · obtain ⟨first, answer, bound, positive⟩ := witnesses name hn; exact ⟨first, answer, bound, fun fact => ⟨fun found => Outcome.present.inj ((explains _ found).symm.trans (explains _ positive)), fun eq => eq.symm ▸ positive⟩⟩

/-- A positive can be interpreted before a successful receipt. The caller
links canonical rows to validated journal prefixes or replays. -/
public theorem open_refinement (possible : (allowed c.input).Nonempty) (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed) (unsealed : obs.receipt = none)
    (cited : ∀ row ∈ obs.canonical, ∃ view ∈ views, view.Cites row) (manifest : Manifest) :
    ∃ reference ∈ allowed c.input, Distributed.knownGraph (lookup manifest obs) Set.univ ⊆ Distributed.knownGraph reference Set.univ := by
  obtain ⟨ref, permitted, explains⟩ := common possible combine valid; refine ⟨ref, permitted, ?_⟩
  rintro ⟨name, answer⟩ member; obtain ⟨scope, rfl, known⟩ := Distributed.mem_knownGraph_iff.mp member
  refine Distributed.mem_knownGraph_iff.mpr ⟨scope, ?_, known⟩
  cases h : obs.canonical.find? (·.name == name) with
  | none => exact (known (by simp [lookup, Sealing.Observation.lookup, h, Sealing.covers, unsealed])).elim
  | some row =>
    obtain ⟨view, hv, _, _, _, emits⟩ := cited row (Array.mem_of_find?_eq_some h)
    have hname : row.name = name := beq_iff_eq.mp (Array.find?_some (a := row) h)
    rw [hname] at emits
    simp [lookup, Sealing.Observation.lookup, h, explains (name, row.fact) ⟨view, hv, row.ordinal, emits⟩]

/-- Missing requested positives prevent joint certification. -/
public theorem missing (backed : ∀ child ∈ coverage.children, ∃ view ∈ views, view.Replays child)
    {name : List String} (required : name ∈ requested m) (silent : ∀ fact, (name, fact) ∉ positives views) :
    ¬ ∃ candidate : Sealing.CertifiedCoverage, m.certify obs = some candidate.evidence ∧ obs.certify coverage = some candidate := by
  rintro ⟨candidate, closed, checked⟩; obtain ⟨_, latest, _, _, _, same, _, _, _, _, _, view, hv, _, cites⟩ := recovered closed checked backed required
  have emits := cites.2.2.2; rw [same] at emits; exact silent _ ⟨view, hv, latest.ordinal, emits⟩

/-- A positive announced before a takeover and the eventual normalized
lookup agree on the requested name. The family must include both the
historical prefix and the successful replacement replays. -/
public theorem replacement (possible : (allowed c.input).Nonempty) (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed) (parent : obs.frontier.parent = c.parent)
    (closed : m.certify obs = some cert.evidence) (checked : obs.certify coverage = some cert)
    (backed : ∀ child ∈ coverage.children, ∃ view ∈ views, view.Replays child) {before : Observation}
    {name : List String} {old : SQLite.Report} (required : name ∈ requested m)
    (visible : before.lookup m.member name = .present old) (historical : ∃ view ∈ views, view.Cites old) :
    lookup m obs name = lookup m before name := by
  obtain ⟨_, _, exactOn, explains, _⟩ := completed possible combine valid parent closed checked backed; obtain ⟨view, hv, _, _, _, emits⟩ := historical
  rw [Sealing.Observation.lookup_denotes, Discovery.lookup_present_iff, Sealing.Observation.discovery] at visible
  obtain ⟨row, found, eq⟩ := Option.map_eq_some_iff.mp visible; cases eq
  have hname : old.name = name := beq_iff_eq.mp (Array.find?_some (a := old) found)
  rw [hname] at emits; rw [exactOn required]
  exact (explains (name, old.fact) ⟨view, hv, old.ordinal, emits⟩).trans (by simp [lookup, Sealing.Observation.lookup, found])

/-- Two disjoint positives, each permitted on its own, need not be
permitted together. Neither name is disputed by another positive. -/
public theorem independent_is_insufficient :
    ∃ left right : Answer, left ["a"] = .present "A" ∧ right ["b"] = .present "B" ∧
      left ["b"] = .unknown ∧ right ["a"] = .unknown ∧
      ¬ ∃ ref ∈ ({left,right} : Set Answer), ref ["a"] = .present "A" ∧ ref ["b"] = .present "B" := by
  let left : Answer := fun n => if n = ["a"] then .present "A" else .unknown; let right : Answer := fun n => if n = ["b"] then .present "B" else .unknown
  refine ⟨left, right, rfl, rfl, rfl, rfl, ?_⟩; rintro ⟨ref, member, a, b⟩
  rcases Set.mem_insert_iff.mp member with rfl | h <;> try cases b
  rw [Set.mem_singleton_iff.mp h] at a; cases a

end Hydra.Controller.ShardAuthority.Refinement
