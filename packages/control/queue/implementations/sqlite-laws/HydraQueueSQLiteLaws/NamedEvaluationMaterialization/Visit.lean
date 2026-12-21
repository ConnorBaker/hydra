module

public import HydraQueueSQLite.NamedEvaluationMaterialization
public import HydraQueueSQLite.NamedEvaluationMaterialization.Journal
public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.OpenPrefix
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
public import HydraAdmission.RemoteEvaluationWork.NamedCapacity
public import HydraEvaluation.IetsInventoryProfile.Binding
public import HydraSqlSQLite.Client
public import HydraSqlApi.Batch
public import HydraSqlSQLiteLaws.Client
public import HydraEvaluationLaws.Remote.Poll
public import HydraFoundationProof.WP
public import Mathlib.Order.Filter.AtTopBot.Basic
import HydraFoundationProof.Distinct
import all HydraEvaluationApi.Journal
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueueLaws.Registry.ReportMaterialization.Recovery
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.OpenPrefix
import all HydraIngestion.Ingestion
import all HydraIngestion.EvaluationIngestion
import all HydraQueue.ReportMaterialization.Core
import all HydraQueueSQLite.NamedEvaluationMaterialization
import all HydraQueueSQLite.NamedEvaluationMaterialization.Journal
import all HydraQueue.NamedEvaluationMaterialization.Codec
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraRegistryLaws.Protocol.ReportMaterialization

/-! What has happened when the named consumer returns normally or aborts from
one grant visit? Distinguishes a returned append from an idle visit, recovers
prior-name agreement from SQLite response cells, and tracks interrupted or
rejected registrations before checkpoint submission. Interpreting these calls
as durable effects requires a separate account of storage and authority. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.WP Std.WP

open Hydra.Completion (Key)
open Hydra.Completion.ResourceReservation (Limit Store)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Controller.ReportMaterialization
open Hydra.Controller.ReportMaterialization.Runtime (Rounds registerRows_returns appendRow)

local notation "Writer" => RealizationHandoff.Registry Attempt (List String) String ByteArray
local notation "Event" => Iets.Report × String
local notation "Table" => Ingestion.ReportTable GrantCall ByteArray String Iets.Job Iets.Diagnostic IetsJournal.TerminalOutcome
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Pending" => Item (Except String ByteArray)
local notation "Citation" => Core.AcceptedReport GrantCall ByteArray String Iets.Job

variable {ε : Type} {s t : World} {store : Store} {endpoint : Endpoint ε} {grant : RecordedGrant}
    {work : Descriptor} {registry : Writer} {journal : SQLite.Journal}

set_option experimental.vcgen true

private theorem confirmed_work {w : Descriptor} {assignment}
    (read : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (confirmed : NamedCapacity.confirm store endpoint grant.call s = .ok (.ok (w, assignment)) t) :
    w = work := by
  unfold NamedCapacity.confirm confirmUsing checkedUsing at confirmed
  rw [read] at confirmed; obtain ⟨val, _, checked, done⟩ := EIO.bind_ok confirmed
  obtain ⟨hval, rfl⟩ := EIO.pure_ok done
  cases val with | error => cases hval | ok val =>
  cases hval; apply Triple.of_ExceptT_ok checked; vcgen; simp_all; grind

/-- The realization registry groups outputs by logical request and generation. -/
@[expose] public def parent (grant : RecordedGrant) : Attempt :=
  ⟨grant.call.key.request, grant.call.key.generation⟩

/-- Change only the attempt to the parent and install the extracted bytes.
The citation ordinal, segmented name and selected output remain unchanged. -/
@[expose] public def rekey (grant : RecordedGrant) (item : Pending) (bytes : ByteArray) :
    Item ByteArray :=
  ⟨{item.origin with attempt := parent grant}, item.ordinal, bytes⟩

/-- An ordered sequence of positive calls to the underlying registry, with
one evidence check per request. This projection forgets the keys. -/
public inductive Confirmed (registry : Writer) (grant : RecordedGrant) (producer : Attempt)
    (s : World) : List Pending → World → Prop where
  /-- An empty request list consumes no registry actions. -/
  | nil : Confirmed registry grant producer s [] s
  /-- Check the producer and evidence before submitting the parent intent. -/
  | push {earlier u t item bytes key} (prior : Confirmed registry grant producer s earlier u)
      (source : item.origin.attempt = producer) (built : item.evidence = .ok bytes)
      (receipt : registry.ensure (rekey grant item bytes) u = .ok (.registered key) t) :
      Confirmed registry grant producer s (earlier ++ [item]) t

private theorem attempt_eq {a b : Attempt} (h : (a == b) = true) : a = b := by
  cases a; cases b; change ((_ == _) && (_ == _)) = true at h; simp_all

private theorem positive {pairs : List (Pending × Key)} {producer : Attempt}
    (rounds : Rounds (attributedRegistry registry (parent grant) producer) (fun _ _ => pure ()) s pairs t) :
    Confirmed registry grant producer s (pairs.map Prod.fst) t := by
  induction rounds with
  | nil => exact .nil
  | @push _ u _ _ item key _ registered returned ih =>
    obtain ⟨_, eq⟩ := EIO.pure_ok returned; cases eq
    rw [List.map_append, List.map_cons, List.map_nil]
    suffices ∀ v, (attributedRegistry registry (parent grant) producer).ensure item u = .ok (.registered key) v →
        Confirmed registry grant producer s (List.map Prod.fst _ ++ [item]) v from this _ registered
    intro v reg
    have ⟨hprod, bytes, built, receipt⟩ : (item.origin.attempt == producer) = true ∧ ∃ bytes, item.evidence = .ok bytes ∧
        registry.ensure (rekey grant item bytes) u = .ok (.registered key) v := by
      apply Triple.of_ok reg; unfold attributedRegistry; vcgen
      · assumption
      · exact ⟨_, by assumption, by subst_vars; assumption⟩
    exact .push ih (attempt_eq hprod) built receipt

/-- An empty table for the confirmed grant and journal source. -/
@[expose] public def initial (grant : RecordedGrant) (work : Descriptor) : Table :=
  Ingestion.ReportTable.initial ⟨grant.call, work.source, work.authority⟩

/-- Restore a prior answer for a name on the fresh page. -/
@[expose] public def restore (prior : Table) (row : ReportAt Event) : Table :=
  (prior.offer row.report.1.name row.report.1.result).2

/-- The queue's own placement and evidence encoder, including its failures. -/
public def build (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant) :
    Citation → String → Except String ByteArray := evidence limits rules grant

/-- The row classifier runs over the restored table with the selected
producer's rules and the original grant's evidence builder. -/
@[expose] public def Classified (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) (prior rows : SQLite.Rows) (items : List Pending) : Prop :=
  ∃ next, rows.toList.foldlM (appendRow (fun row : Event => (row.1.name, row.1.result))
    observeJob work.attempt (fun c : Citation => selectedOutputs rules c.name c.job)
    (build limits rules grant)) (prior.toList.foldl restore (initial grant work), []) = some (next, items)

/-- Outcome of submitting a page and its registration evidence. This
projection forgets the concrete receipt array when only IO order matters. -/
@[expose] public def AppendResult (journal : SQLite.Journal) (grant : RecordedGrant) (pos : SQLite.Position)
    (rows : SQLite.Rows) (terminal : Option (Journal.Terminal IetsJournal.TerminalOutcome))
    (s : World) (result : EST.Out IO.Error IO.RealWorld Unit) : Prop :=
  ∃ evidence, journal.append grant pos rows terminal evidence s = result

/-- The prior read, positive registrations and append are adjacent in IO
order. The append receives exactly the observed frontier, rows and marker. -/
@[expose] public def Appended (journal : SQLite.Journal) (registry : Writer)
    (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) (pos : SQLite.Position) (page : Batch) (s t : World) : Prop :=
  ∃ prior u items v, journal.prior grant page.reports s = .ok prior u ∧
    (∀ row ∈ prior, row.ordinal < pos.next) ∧ Classified limits rules grant work prior page.reports items ∧
    Confirmed registry grant work.attempt u items v ∧ AppendResult journal grant pos page.reports page.terminal v (.ok () t)

/-- Submit precisely the pairs returned by the registration loop with
the guarded parent inventory for this grant. -/
public def SubmittedAs (sqlite : System.FilePath) (registrations : RegistrationSource)
    (journal : SQLite.Journal) (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior : SQLite.Rows) (pos : SQLite.Position)
    (page : Batch) (s t : World) (result : EST.Out IO.Error IO.RealWorld Unit) (evidence : SQLite.Coverage) : Prop :=
  ∃ after pairs, Core.registerRows (fun row : Iets.Report × String => (row.1.name, row.1.result)) observeJob
      (attributedRegistry registry (parent grant) work.attempt) work.attempt
      (prior.toList.foldl restore (initial grant work)) page.reports
      (fun c => selectedOutputs rules c.name c.job) (build limits rules grant) (fun _ _ => pure ()) s =
        .ok (.ok (after, pairs)) t ∧
    evidence = coverage registrations sqlite grant pairs ∧ journal.append grant pos page.reports page.terminal evidence t = result

/-- Keep the registration result bound to the append, hiding its payload. -/
@[expose] public def Submitted (sqlite : System.FilePath) (registrations : RegistrationSource)
    (journal : SQLite.Journal) (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior : SQLite.Rows) (pos : SQLite.Position)
    (page : Batch) (s t : World) (result : EST.Out IO.Error IO.RealWorld Unit) : Prop :=
  ∃ evidence, SubmittedAs sqlite registrations journal registry limits rules grant work prior pos page s t result evidence

/-- A normal return of the actual private action launched per grant by
openRounds. This predicate makes no assertion about scheduling that action. -/
public def Returned (sqlite : System.FilePath) (registrations : RegistrationSource) (store : Store)
    (resolve : String → Option (Endpoint ε)) (journal : SQLite.Journal) (registry : Writer)
    (limits : Array Limit) (config : Config) (grant : RecordedGrant) (s t : World) : Prop :=
  ∃ more, advance sqlite registrations store resolve journal registry limits config grant s = .ok more t

/-- The actual enrollment check returned normally for the filtered rules. -/
public def Checked (sqlite : System.FilePath) (registrations : RegistrationSource) (grant : RecordedGrant)
    (rules : Array Rule) (s t : World) : Prop :=
  checkSelections sqlite registrations grant rules s = .ok () t

/-- The actual page poll was unknown, empty and unmarked, or led to
a returned append. Even a page with just a marker follows the last branch. -/
@[expose] public def Observation (endpoint : Endpoint ε) (journal : SQLite.Journal)
    (grant : RecordedGrant) (work : Descriptor) (limit : Nat) (s t : World)
    (accepted : SQLite.Position → Batch → World → World → Prop) : Prop :=
  ∃ pos u result v, journal.position grant s = .ok pos u ∧
    Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source
      pos.next pos.terminal limit u = .ok result v ∧
    ((result = .error .unknownAttempt ∧ v = t) ∨ ∃ page, result = .ok page ∧
      ((page.reports.isEmpty = true ∧ page.terminal = none ∧ v = t) ∨
        ((page.reports.isEmpty && page.terminal.isNone) = false ∧ accepted pos page v t)))

/-- Observe only the classification and parent calls for the accepted page. -/
@[expose] public def Observed (endpoint : Endpoint ε) (journal : SQLite.Journal) (registry : Writer)
    (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor)
    (limit : Nat) (s t : World) : Prop :=
  Observation endpoint journal grant work limit s t (Appended journal registry limits rules grant work)

/-- Keep the actual registration result passed to the checkpoint. -/
@[expose] public def Accepted (sqlite : System.FilePath) (registrations : RegistrationSource)
    (journal : SQLite.Journal) (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (pos : SQLite.Position) (page : Batch) (s t : World) : Prop :=
  ∃ prior u v, journal.prior grant page.reports s = .ok prior u ∧ (∀ row ∈ prior, row.ordinal < pos.next) ∧
    Submitted sqlite registrations journal registry limits rules grant work prior pos page u v (.ok () t)

variable {sqlite : System.FilePath} {registrations : RegistrationSource} {resolve : String → Option (Endpoint ε)}
  {limits : Array Limit} {config : Config}

/-- The retained enrollment has an explicit selections array. Record the actual
lookup and preserve every decoded segmented name and output, including repeats. -/
public def SelectionRead (sqlite : System.FilePath) (registrations : RegistrationSource) (grant : RecordedGrant)
    (requested : List (List String × String)) (s t : World) : Prop :=
  ∃ key run text value, ∃ (entries : Array Selection),
    SQLiteJobsetRunRegistry.byInvocationUsing (registrations.read sqlite) grant.call.key.request s = .ok (some (key, run)) t ∧
    String.fromUTF8? run.binding = some text ∧ Lean.Json.parse text = .ok value ∧
    Selection.read value = .ok (some entries) ∧ requested = entries.toList.map fun entry => (entry.name, entry.output)

private def selectionKey (r : Rule) : List String × String := (r.name, r.output)

private theorem distinct_selections (h : validation limits config = .ok ()) :
    ((rulesFor config.selections work).toList.map selectionKey).Nodup := by
  unfold validation at h; dsimp only at h; split at h
  · rename_i guard
    have d := (List.allDistinct_eq_true_iff_nodup _).mp (Bool.and_eq_true_iff.mp guard).2
    rw [List.Nodup, List.pairwise_map] at d; rw [rulesFor, Array.toList_filter, List.Nodup, List.pairwise_map]
    exact (d.filter _).imp_of_mem fun ha hb ne same => by simp_all [selectionKey]
  · cases h

private theorem selections_match (rules : Array Rule) (entries : Array Selection)
    (unique : (rules.toList.map selectionKey).Nodup) :
    (entries.size == rules.size &&
      rules.all fun r => entries.contains ⟨r.name, r.output⟩) = true ↔
      (rules.toList.map selectionKey).Perm (entries.toList.map fun e => (e.name, e.output)) := by
  have contains (r : Rule) : entries.contains ⟨r.name, r.output⟩ = true ↔
      selectionKey r ∈ entries.toList.map fun e => (e.name, e.output) := by
    rw [Array.contains_iff_exists_mem_beq, List.mem_map]
    exact exists_congr fun ⟨n, o⟩ => by
      change _ ∧ (r.name == n && r.output == o) = true ↔ _
      simp only [selectionKey, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq, Array.mem_toList_iff]; simp [eq_comm]
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', contains]
  exact ⟨fun ⟨len, all⟩ => List.Subperm.perm_of_length_le (List.subperm_of_subset unique fun x m => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp m; exact all r (Array.mem_toList_iff.mp hr)) (by simp [len]),
    fun p => ⟨by simpa using p.length_eq.symm, fun r hr =>
      p.subset (List.mem_map.mpr ⟨r, Array.mem_toList_iff.mpr hr, rfl⟩)⟩⟩

/-- With a policy accepted by the round opener, the enrollment check for a
producer succeeds exactly for a permutation of its configured selections.
Only the enrollment lookup can advance the IO state. -/
public theorem checked_iff_perm {ledger pool maximum batch round a b u requested rules}
    (opened : openRounds sqlite ledger registrations.path pool store limits maximum batch config resolve a = .ok round b)
    (filtered : rules = config.selections.filter (fun r => r.authority == work.authority && r.profile == work.profile))
    (read : SelectionRead sqlite registrations grant requested s u) :
    Checked sqlite registrations grant rules s t ↔ (rules.toList.map fun r => (r.name, r.output)).Perm requested ∧ u = t := by
  unfold openRounds openRoundsUsing at opened; obtain ⟨⟨⟩, _, check, _⟩ := EIO.bind_ok opened
  have unique := distinct_selections (work := work) (IO.ofExcept_ok check).1
  change rules = rulesFor config.selections work at filtered; rw [← filtered] at unique
  obtain ⟨_, _, _, _, entries, lookup, utf8, json, parsed, rfl⟩ := read
  change _ ↔ (rules.toList.map selectionKey).Perm _ ∧ _; rw [← selections_match rules entries unique]
  unfold Checked checkSelections
  refine ⟨fun returned => ?_, fun ⟨ok, rfl⟩ => EIO.bind_ok_iff.mpr ⟨_, _, lookup, by
    simp only [verifySelections, utf8, json, bind, Except.bind, parsed]; rw [ite_eq_left ok]; erw [IO.ofExcept_ok_eq, EIO.pure_eq]⟩⟩
  obtain ⟨_, _, found, done⟩ := EIO.bind_ok returned; rw [lookup] at found; cases found
  obtain ⟨accepted, rfl⟩ := IO.ofExcept_ok done
  simp only [verifySelections, utf8, json, bind, Except.bind, parsed] at accepted
  split at accepted <;> [exact ⟨‹_›, rfl⟩; contradiction]

/-- Invert the private visit at its input and output IO states. An empty
policy finishes separately. A selected producer needs the matching route,
confirmed descriptor and assignment before the consumer reads the journal. -/
public theorem returned_submission (done : Returned sqlite registrations store resolve journal registry limits config grant s t) :
    ∃ work rules u, NamedCapacity.interpret grant.call.request.descriptor = .ok work ∧
      rules = config.selections.filter (fun rule => rule.authority == work.authority && rule.profile == work.profile) ∧
      Checked sqlite registrations grant rules s u ∧
      ((rules.isEmpty = true ∧ journal.finishUnselected grant u = .ok () t) ∨
        (rules.isEmpty = false ∧ ∃ endpoint v, resolve work.authority = some endpoint ∧
          NamedCapacity.confirm store endpoint grant.call u = .ok (.ok (work, grant.assignment)) v ∧
          IetsInventoryProfile.ofBinding work.profileBinding = .ok none ∧
          Observation endpoint journal grant work (config.reportPage.getD 32) v t
            (Accepted sqlite registrations journal registry limits rules grant work))) := by
  obtain ⟨_, done⟩ := done
  apply Triple.of_ok done; unfold advance advanceUsing; vcgen
  · rename_i prior_world _
    exact fun pref _ tbl s1 => (∀ row ∈ pref, row.ordinal < position.next) ∧ tbl = pref.foldl restore table ∧ s1 = prior_world
  all_goals try (subst_vars; have := confirmed_work (by assumption) (by assumption); obtain rfl : _ = grant.assignment := eq_of_beq (by assumption); subst_vars)
  · subst_vars; exact ⟨_, _, _, by assumption, rfl, by simpa [Checked, rulesFor] using ‹checkSelections _ _ _ _ _ = _›,
      .inl ⟨by assumption, by simpa using ‹journal.finishUnselected _ _ = _›⟩⟩
  · exact ⟨_, _, _, by assumption, rfl, by simpa [Checked, rulesFor] using ‹checkSelections _ _ _ _ _ = _›,
      .inr ⟨Bool.eq_false_iff.mpr (by assumption), _, _, by assumption, by assumption, by grind [Option.isNone_iff_eq_none],
        _, _, _, _, by assumption, by assumption, .inl ⟨rfl, rfl⟩⟩⟩
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (by assumption : (_ && _) = true)
    exact ⟨_, _, _, by assumption, rfl, by simpa [Checked, rulesFor] using ‹checkSelections _ _ _ _ _ = _›,
      .inr ⟨Bool.eq_false_iff.mpr (by assumption), _, _, by assumption, by assumption, by grind [Option.isNone_iff_eq_none],
        _, _, _, _, by assumption, by assumption, .inr ⟨_, rfl, .inl ⟨h1, by simpa using h2, rfl⟩⟩⟩⟩
  · simp
  · obtain ⟨bounds, rfl, rfl⟩ := (by assumption : (∀ row ∈ _, _) ∧ _ ∧ _)
    exact ⟨_, _, _, by assumption, rfl, by simpa [Checked, rulesFor] using ‹checkSelections _ _ _ _ _ = _›,
      .inr ⟨Bool.eq_false_iff.mpr (by assumption), _, _, by assumption, by assumption, by grind [Option.isNone_iff_eq_none],
        _, _, _, _, by assumption, by assumption, .inr ⟨_, rfl, .inr ⟨Bool.eq_false_iff.mpr (by assumption),
          _, _, _, by assumption, by simpa using bounds, _, _, _,
          by have hreg := ‹Core.registerRows _ _ _ _ _ _ _ _ _ _ = _›; dsimp +zetaDelta at hreg
             rw [show (fun x : Event => match x with | (report, _) => (report.name, report.result)) =
               (fun row : Event => (row.1.name, row.1.result)) by funext ⟨_, _⟩; rfl] at hreg
             simpa [parent, initial, rulesFor, build] using hreg,
          rfl, by simpa using ‹journal.append _ _ _ _ _ _ = _›⟩⟩⟩⟩
  · simp_all; grind [restore]

/-- Forget the encoded checkpoint evidence, retaining the ordered calls. -/
public theorem Accepted.appended {rules : Array Rule} {pos : SQLite.Position} {page : Batch}
    (done : Accepted sqlite registrations journal registry limits rules grant work pos page s t) :
    Appended journal registry limits rules grant work pos page s t := by
  obtain ⟨prior, u, v, previous, bounds, _, after, pairs, registered, rfl, appended⟩ := done
  obtain ⟨fold, rounds⟩ := registerRows_returns _ _ _ _ _ _ _ _ _ _ _ registered
  exact ⟨prior, u, _, v, previous, bounds, ⟨after, fold⟩, positive rounds, _, appended⟩

/-- Project the full submission to the registration and checkpoint trace. -/
public theorem returned (done : Returned sqlite registrations store resolve journal registry limits config grant s t) :
    ∃ work rules u, NamedCapacity.interpret grant.call.request.descriptor = .ok work ∧
      rules = config.selections.filter (fun rule => rule.authority == work.authority && rule.profile == work.profile) ∧
      Checked sqlite registrations grant rules s u ∧
      ((rules.isEmpty = true ∧ journal.finishUnselected grant u = .ok () t) ∨
        (rules.isEmpty = false ∧ ∃ endpoint v, resolve work.authority = some endpoint ∧
          NamedCapacity.confirm store endpoint grant.call u = .ok (.ok (work, grant.assignment)) v ∧
          IetsInventoryProfile.ofBinding work.profileBinding = .ok none ∧
          Observed endpoint journal registry limits rules grant work (config.reportPage.getD 32) v t)) := by
  obtain ⟨_, _, _, parsed, filtered, checked, path⟩ := returned_submission done
  exact ⟨_, _, _, parsed, filtered, checked, path.imp_right fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, s⟩ =>
    ⟨a, b, c, d, e, f, g, h, i, j, k, l, s.imp_right fun ⟨p, q, r⟩ =>
      ⟨p, q, r.imp_right fun ⟨m, n⟩ => ⟨m, n.appended⟩⟩⟩⟩

local notation "Row" => ReportAt (Iets.Report × String)
local notation "Names" => List (List String)
variable {names : Names} {rules : Array Rule}

/-- Requests of a single previously unseen positive answer. The original
job and ordinal supply evidence even if an output path is unresolved. -/
@[expose] public def demand (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) (seen : Names) (row : Row) : List Pending :=
  let name := row.report.1.name
  if name ∈ seen then [] else
  match row.report.1.result with
  | .error _ => []
  | .ok job =>
    (selectedOutputs rules name job).toList.map fun output =>
      ⟨⟨work.attempt, name, output⟩, row.ordinal,
        build limits rules grant ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩,
          row.ordinal, name, job⟩ output⟩

/-- Compute the ordered requests directly from prior names and the fresh
rows. Every answer occupies its name, including diagnostics. -/
@[expose] public def due (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) : Names → List Row → List Pending
  | _, [] => []
  | seen, row :: rest => demand limits rules grant work seen row ++
      due limits rules grant work (row.report.1.name :: seen) rest

private def Tracks (grant : RecordedGrant) (work : Descriptor) (table : Table) (names : Names) : Prop :=
  table.phase = .open ∧ table.source = ⟨grant.call, work.source, work.authority⟩ ∧
  ∀ n, table.reports[n]? = none ↔ n ∉ names

private theorem restored (rows : List Row) :
    Tracks grant work (rows.foldl restore (initial grant work)) (rows.map (·.report.1.name)) := by
  induction rows using List.reverseRecOn with
  | nil => simp [Tracks, initial, Ingestion.ReportTable.initial]
  | append_singleton rs row ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append]
    obtain ⟨phase, source, domain⟩ := ih
    generalize rs.foldl restore (initial grant work) = table at *
    cases old : table.reports[row.report.1.name]? with
    | none =>
      simp only [Tracks, restore, Ingestion.ReportTable.offer, phase, old, Evaluation.Phase.offerDisposition]
      exact ⟨rfl, source, fun n => by by_cases same : row.report.1.name = n <;> simp [Std.HashMap.getElem?_insert, same, domain, Ne.symm]⟩
    | some _ =>
      have same : restore table row = table := by
        simp [restore, Ingestion.ReportTable.offer, phase, old, Evaluation.Phase.offerDisposition]; split <;> simp
      have present := domain row.report.1.name; rw [old] at present
      rw [same]
      exact ⟨phase, source, fun n => by rw [domain]; simp at present; simp; grind⟩

private theorem folded_due {state after : Table} {acc items : List Pending} {rows : List Row}
    (start : Tracks grant work state names)
    (fold : rows.foldlM (appendRow (fun row : Event => (row.1.name, row.1.result))
      observeJob work.attempt (fun c : Citation => selectedOutputs rules c.name c.job)
      (build limits rules grant)) (state, acc) = some (after, items)) :
    items = acc ++ due limits rules grant work names rows := by
  induction rows generalizing state names acc with
  | nil => cases fold; simp [due]
  | cons row rest ih =>
    rw [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at fold
    obtain ⟨_, one, tail⟩ := fold; unfold appendRow at one
    cases sel : Core.selectRow observeJob work.attempt state ⟨row.ordinal, row.report.1.name, row.report.1.result⟩ with
    | error => simp [sel, Except.toOption] at one
    | ok result =>
      obtain ⟨next, cited⟩ := result; simp only [sel, Except.toOption] at one; obtain ⟨rfl, rfl⟩ := one
      obtain ⟨phase, source, _⟩ := OpenPrefix.advance sel start.1 []
      rw [@ih (row.report.1.name :: names) _ _ ⟨phase, source.trans start.2.1, fun n => by rw [(OpenPrefix.advance sel start.1 n).2.2, start.2.2]; simp [ne_comm, and_comm]⟩ tail, due, List.append_assoc]; congr 2
      cases cited with
      | none =>
        by_cases seen : row.report.1.name ∈ names
        · simp [Runtime.requests, demand, seen]
        · have fresh := (start.2.2 _).mpr seen
          simp [Core.selectRow, Ingestion.ReportTable.offer, start.1, fresh, Evaluation.Phase.offerDisposition] at sel
          cases h : row.report.1.result <;> simp_all [Runtime.requests, demand, Except.toOption]
      | some _ =>
        obtain ⟨_, absent, _, good, eq⟩ := (OpenPrefix.cited_iff ..).mp ⟨next, sel⟩
        unfold Runtime.requests demand; dsimp only at good absent eq
        have notMem : row.report.1.name ∉ names := (start.2.2 _).mp absent
        rw [good, eq, start.2.1]; simp [notMem, Core.AcceptedReport.intent]

/-- On successful classification only prior name membership determines
which fresh rows contribute requests. Conflicting answers can still prevent
classification from succeeding. -/
public theorem Classified.exact {prior rows : SQLite.Rows} {items : List Pending}
    (read : Classified limits rules grant work prior rows items) :
    items = due limits rules grant work (prior.toList.map (·.report.1.name)) rows.toList := by
  obtain ⟨_, fold⟩ := read; simpa using folded_due (restored _) fold

/-- Agreement on names capable of contributing requests on this page
suffices. Neither the order of prior rows nor unrelated names matter. -/
public theorem due_congr {seen known : Names} {rows : List Row}
    (aligned : ∀ row ∈ rows, demand limits rules grant work [] row ≠ [] →
      (row.report.1.name ∈ seen ↔ row.report.1.name ∈ known)) :
    due limits rules grant work seen rows = due limits rules grant work known rows := by
  induction rows generalizing seen known with
  | nil => rfl
  | cons row rows ih =>
    rw [due, due]; congr 1
    · by_cases h : demand limits rules grant work [] row = [] <;> [simp_all [demand]; simp [demand, aligned row (by simp) h]]
    · exact ih fun x mem ne => by simp only [List.mem_cons, aligned x (List.mem_cons_of_mem _ mem) ne]

/-- Splitting a page leaves the ordered requests unchanged if the second
part remembers the names from the first and keeps the original ordinals. -/
public theorem due_append (known : Names) (first second : List Row) :
    due limits rules grant work known (first ++ second) =
      due limits rules grant work known first ++ due limits rules grant work (known ++ first.map (·.report.1.name)) second := by
  induction first generalizing known with
  | nil => simp [due]
  | cons row rest ih => rw [List.cons_append, due, due, ih, List.append_assoc]; congr 2; exact due_congr fun x _ _ => by simp [or_left_comm]

/-- Given agreement with the independent prefix on relevant names, every
request due on this page had a positive underlying registration before
append. The theorem assumes no equality of keys between visits. -/
public theorem Appended.confirmed {pos : SQLite.Position} {page : Batch}
    (done : Appended journal registry limits rules grant work pos page s t) (known : Names)
    (aligned : ∀ prior u, journal.prior grant page.reports s = .ok prior u → (∀ row ∈ prior, row.ordinal < pos.next) →
      ∀ row ∈ page.reports.toList, demand limits rules grant work [] row ≠ [] →
        (row.report.1.name ∈ prior.toList.map (·.report.1.name) ↔ row.report.1.name ∈ known)) :
    ∃ prior u v, journal.prior grant page.reports s = .ok prior u ∧
      Confirmed registry grant work.attempt u (due limits rules grant work known page.reports.toList) v ∧
      AppendResult journal grant pos page.reports page.terminal v (.ok () t) := by
  obtain ⟨prior, u, _, v, read, bounds, classified, receipts, append⟩ := done
  rw [classified.exact, due_congr (aligned prior u read bounds)] at receipts; exact ⟨prior, u, v, read, receipts, append⟩

/-- Locate a successful registration for a due request, including the
actual evidence bytes and remapped parent identity. -/
public theorem Confirmed.receipt {items : List Pending} {item : Pending} {producer : Attempt}
    (done : Confirmed registry grant producer s items t) (selected : item ∈ items) :
    item.origin.attempt = producer ∧ ∃ bytes key u v, item.evidence = .ok bytes ∧
      registry.ensure (rekey grant item bytes) u = .ok (.registered key) v := by
  induction done with
  | nil => contradiction
  | push _ source built registered ih =>
    exact (List.mem_append.mp selected).elim ih (fun h => by obtain rfl := List.mem_singleton.mp h; exact ⟨source, _, _, _, _, built, registered⟩)

/-- At frontier one an invented matching answer at ordinal zero passes
the ordinal bound and suppresses all requests from this selected answer.
An independent prefix without this name would require a registration. -/
public theorem false_prior (event : Event) (selected : demand limits rules grant work [] ⟨1, event⟩ ≠ []) :
    (∀ row ∈ (#[⟨0, event⟩] : SQLite.Rows), row.ordinal < 1) ∧
    Classified limits rules grant work #[⟨0, event⟩] #[⟨1, event⟩] [] ∧ due limits rules grant work [] [⟨1, event⟩] ≠ [] := by
  refine ⟨by simp, ⟨restore (initial grant work) ⟨0, event⟩, ?_⟩, by simpa [due]⟩
  have sel : Core.selectRow observeJob work.attempt (restore (initial grant work) ⟨0, event⟩)
      ⟨1, event.1.name, event.1.result⟩ = .ok (restore (initial grant work) ⟨0, event⟩, none) := by
    simp [restore, initial, Ingestion.ReportTable.initial, Ingestion.ReportTable.offer, Core.selectRow, Evaluation.Phase.offerDisposition]
  change appendRow (fun row : Event => (row.1.name, row.1.result)) observeJob work.attempt
    (fun c : Citation => selectedOutputs rules c.name c.job) (build limits rules grant)
    (restore (initial grant work) ⟨0, event⟩, []) ⟨1, event⟩ >>= pure = some _
  simp [appendRow, sel, Except.toOption, Runtime.requests]

/-- Registration opening uses the supplied reservation identity when
validating the queue and constructing the registry transaction guard. -/
public def SourceOpened (sqlite ledger path : System.FilePath) (pool : String) (limits : Array Limit)
    (maximum : UInt64) (lineage : Hydra.Completion.LedgerLineage) (s t : World) : Prop :=
  ∃ source, openSource sqlite ledger path pool limits maximum lineage false s = .ok source t

/-- A successful opener took its identity from the reservation authority.
It supplied that same identity to registration verification, the journal
and the scan cursor, with the configured selection bytes at both opens. -/
public theorem round_scope {ledger path pool maximum batch round a b}
    (opened : openRounds sqlite ledger path pool store limits maximum batch config resolve a = .ok round b) :
    let policy := (Lean.toJson config.selections).compress.toUTF8
    ∃ lineage s t u journal observe, store.authority.lineage = some lineage ∧
      SourceOpened sqlite ledger path pool limits maximum lineage s t ∧
      SQLite.openJournal sqlite ledger ⟨lineage, policy⟩ maximum t = .ok journal u ∧
      DurableQueue.SQLiteCursor.openReportSweep sqlite ledger lineage policy u = .ok observe b := by
  unfold openRounds openRoundsUsing at opened; apply Triple.of_ok opened; vcgen; simp_all
  exact ⟨_, _, ⟨_, ‹_›⟩, _, ⟨_, ‹_›⟩, _, ‹_›⟩

section Prior

open Hydra.Completion

variable {s t : World} {journal : SQLite.Journal} {registry : Writer} {limits : Array Limit}
    {rules : Array Rule} {work : Descriptor} {grant : RecordedGrant}
    {sqlite ledger : System.FilePath} {page : Batch} {before : SQLite.Position}

/-- A handle returned by the SQLite journal opener. It exposes the
reservation identity and selection policy used by its operations. -/
@[expose] public def Opened (sqlite ledger : System.FilePath) (journal : SQLite.Journal) : Prop :=
  ∃ maximum scope s t, SQLite.openJournal sqlite ledger scope maximum s = .ok journal t

/-- Each operation uses the paths and policy of the successful opener. -/
private theorem Opened.handle (opened : Opened sqlite ledger journal) :
    ∃ maximum scope, journal = SQLite.handle sqlite ledger scope maximum := by
  obtain ⟨maximum, scope, _, _, handle⟩ := opened
  apply Triple.of_ok handle; unfold SQLite.openJournal; vcgen; grind

/-- The exact query sent to the SQLite adapter for a nonempty page. -/
public def priorQuery (grant : RecordedGrant) (rows : SQLite.Rows) : String :=
  let names := String.intercalate "," (rows.toList.map fun row => s!"({SQLite.nameLiteral row.report.1})")
  s!"
    WITH sought(target) AS (VALUES {names})
    SELECT (SELECT ordinal || ':' || lower(hex(report)) FROM hydra_queue_report_rows
      WHERE {SQLite.key grant} AND name = target ORDER BY length(ordinal), ordinal LIMIT 1)
    FROM sought;"

/-- One nonblank SQLite result line, decoded without any table lookup. -/
@[expose] public def Cell (line : String) (row : Row) : Prop :=
  line.isEmpty = false ∧ ∃ ordinal report bytes,
    line.splitOn ":" = [ordinal, report] ∧ ordinal.toNat? = some row.ordinal ∧
    Hydra.Sql.decodeBlob report = some bytes ∧ IetsJournal.decodeReport bytes = .ok row.report

private theorem lines_exact {step : String → SQLite.Rows → IO (ForInStep SQLite.Rows)}
    (hstep : ∀ line answers s res u, step line answers s = .ok res u →
      (line.isEmpty = true ∧ res = .yield answers ∧ s = u) ∨
      (line.isEmpty = false ∧ ∃ ordinal report ord bytes value,
        line.splitOn ":" = [ordinal, report] ∧ ordinal.toNat? = some ord ∧ Hydra.Sql.decodeBlob report = some bytes ∧
        IetsJournal.decodeReport bytes = .ok value ∧ res = .yield (answers.push ⟨ord, value⟩) ∧ s = u))
    {lines : List String} {start prior : SQLite.Rows} (parsed : forIn lines start step s = .ok prior t) (row : Row) :
    row ∈ prior ↔ row ∈ start ∨ ∃ line ∈ lines, Cell line row := by
  induction lines generalizing start s with
  | nil => rw [List.forIn_nil] at parsed; obtain ⟨rfl, _⟩ := EIO.pure_ok parsed; simp
  | cons line lines ih =>
    rw [List.forIn_cons] at parsed; obtain ⟨step', u, one, tail⟩ := EIO.bind_ok parsed
    rcases hstep line start s step' u one with
      ⟨blank, rfl, rfl⟩ | ⟨nonblank, ordinal, report, ord, bytes, value, splitLine, number, blob, dec, rfl, rfl⟩
    · rw [ih tail]; have missing : ¬ Cell line row := by simp only [Cell, blank]; simp
      simp [missing]
    · rw [ih tail]; obtain ⟨_, _⟩ := row; simp only [Cell]; grind

/-- The exact original grant and pinned policy are checked together with this query. -/
public def GrantRead (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant)
    (sql : String) (s : World) (result : String) (t : World) : Prop :=
  SQLite.readGrant sqlite ledger scope grant sql s = .ok result t

/-- Relate the actual journal read to its batch and the cells parsed from
stdout. An empty page bypasses SQLite entirely. -/
public theorem Opened.prior {rows prior : SQLite.Rows} (opened : Opened sqlite ledger journal)
    (read : journal.prior grant rows s = .ok prior t) (nonempty : rows.isEmpty = false) :
    ∃ result u, GrantRead sqlite ledger journal.scope grant (priorQuery grant rows) s result u ∧
      ∀ row, row ∈ prior ↔ ∃ line ∈ result.splitOn "\n", Cell line row := by
  obtain ⟨_, scope, rfl⟩ := opened.handle
  change SQLite.prior sqlite ledger scope grant rows s = .ok prior t at read
  unfold SQLite.prior at read; simp only [nonempty, Bool.false_eq_true, ↓reduceIte] at read
  obtain ⟨result, v, query, parse⟩ := EIO.bind_ok read
  obtain ⟨_, _, lines, returned⟩ := EIO.bind_ok parse; obtain ⟨rfl, _⟩ := EIO.pure_ok returned
  exact ⟨result, v, query, fun row => by
    simpa using lines_exact (lines := result.splitOn "\n") (start := #[])
      (fun _ _ _ _ _ h => by apply Triple.of_ok h; vcgen <;> simp_all) lines row⟩

/-- External prior-query contract at this visit. The SQL answer is taken
from the given replayed prefix, possibly extended before the statement
runs. The decoded nonblank cells must cover exactly the first
matching rows of the requested names. Repetition, missing blank cells and order of rows
are immaterial. -/
@[expose] public def Lookup (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant)
    (prefixRows : List Row) (next : Nat) (rows : SQLite.Rows) (s : World) : Prop :=
  rows.isEmpty = false → ∀ result t, GrantRead sqlite ledger scope grant (priorQuery grant rows) s result t →
    ∃ suffix : List Row, (∀ row ∈ suffix, next ≤ row.ordinal) ∧
      ∀ row, (∃ line ∈ result.splitOn "\n", Cell line row) ↔
        ∃ request ∈ rows.toList, (prefixRows ++ suffix).find? (fun entry => entry.report.1.name == request.report.1.name) = some row

variable {prefixRows : List Row} {next : Nat} {rows prior : SQLite.Rows}

/-- The page may restore only part of the past and may race a concurrent
append. In a successful visit, the actual ordinal check rules out an
answer contributed solely by a later suffix. -/
public theorem Lookup.agrees (lookup : Lookup sqlite ledger journal.scope grant prefixRows next rows s)
    (opened : Opened sqlite ledger journal) (read : journal.prior grant rows s = .ok prior t)
    (bound : ∀ row ∈ prior, row.ordinal < next) (request : Row) (asked : request ∈ rows.toList) :
    request.report.1.name ∈ prior.toList.map (·.report.1.name) ↔
    request.report.1.name ∈ prefixRows.map (·.report.1.name) := by
  have ne : rows.isEmpty = false := Array.isEmpty_eq_false_iff.mpr (by have := List.ne_nil_of_mem asked; simpa using this)
  obtain ⟨result, u, query, parsed⟩ := opened.prior read ne
  obtain ⟨suffix, later, cells⟩ := lookup ne result u query
  constructor <;> rintro present <;> obtain ⟨row, mem, eq⟩ := List.mem_map.mp present
  · have h := Array.mem_toList_iff.mp mem
    obtain ⟨_, _, found⟩ := (cells row).mp ((parsed row).mp h)
    exact (List.mem_append.mp (List.mem_of_find?_eq_some found)).elim
      (fun old => List.mem_map.mpr ⟨row, old, eq⟩) (fun new => absurd (later row new) (Nat.not_le.mpr (bound row h)))
  · cases found : (prefixRows ++ suffix).find? (fun entry => entry.report.1.name == request.report.1.name) with
    | none => have bad := List.find?_eq_none.mp found row (List.mem_append_left _ mem); simp [eq] at bad
    | some answer =>
      have b : (answer.report.1.name == request.report.1.name) = true :=
        List.find?_some (p := fun entry : Row => entry.report.1.name == request.report.1.name) found
      exact List.mem_map.mpr ⟨answer, Array.mem_toList_iff.mpr ((parsed answer).mpr ((cells answer).mpr ⟨request, asked, found⟩)), eq_of_beq b⟩

/-- A successful SQLite visit made the same ordered registration calls as
a full replay restricted to this page. Durable effects and agreement of
keys across retries remain external. -/
public theorem Appended.replayed (done : Appended journal registry limits rules grant work before page s t)
    (opened : Opened sqlite ledger journal)
    (lookup : Lookup sqlite ledger journal.scope grant prefixRows before.next page.reports s) :
    ∃ prior u v, journal.prior grant page.reports s = .ok prior u ∧
      Confirmed registry grant work.attempt u
        (due limits rules grant work (prefixRows.map (·.report.1.name)) page.reports.toList) v ∧
      AppendResult journal grant before page.reports page.terminal v (.ok () t) :=
  done.confirmed _ fun _ _ read bound row asked _ => lookup.agrees opened read bound row asked

/-- The visits chosen to explain the observed prefix of a single grant.
The frontier and marker of each returned append must feed the next visit.
Handles may be reopened between visits. Identify the retained history
and the producer separately. Hidden commits require additional evidence. -/
public inductive Replay (sqlite ledger : System.FilePath) (registry : Writer)
    (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor) :
    List Row → SQLite.Position → Prop where
  /-- Begin at ordinal zero. -/
  | empty : Replay sqlite ledger registry limits rules grant work [] ⟨0, none⟩
  /-- One returned append, including the actual query at the prior-read state. -/
  | append {prefixRows : List Row} {before : SQLite.Position} {journal : SQLite.Journal} {page : Batch} {s t : World}
      (history : Replay sqlite ledger registry limits rules grant work prefixRows before)
      (opened : Opened sqlite ledger journal) (lookup : Lookup sqlite ledger journal.scope grant prefixRows before.next page.reports s)
      (done : Appended journal registry limits rules grant work before page s t) :
      Replay sqlite ledger registry limits rules grant work (prefixRows ++ page.reports.toList)
        ⟨before.next + page.reports.size, page.terminal⟩

/-- Each demand from the one-pass replay has an actual positive receipt
among the contributing visits. -/
public theorem Replay.receipt {item : Pending}
    (history : Replay sqlite ledger registry limits rules grant work prefixRows before)
    (selected : item ∈ due limits rules grant work [] prefixRows) :
    item.origin.attempt = work.attempt ∧ ∃ bytes key u v, item.evidence = .ok bytes ∧
      registry.ensure (rekey grant item bytes) u = .ok (.registered key) v := by
  induction history with
  | empty => simp [due] at selected
  | append history opened lookup done ih =>
    rw [due_append, List.nil_append, List.mem_append] at selected
    exact selected.elim ih fun fresh => (done.replayed opened lookup).choose_spec.choose_spec.choose_spec.2.1.receipt fresh

private def index (next : Nat) (row : Row) (indices : Std.Legacy.Range) :
    IO (ForInStep Std.Legacy.Range) := do
  match Std.Stream.next? indices with
  | none => pure (.done indices)
  | some (i, rest) =>
    unless row.ordinal == next + i do throw (IO.userError "nonconsecutive evaluator report page")
    pure (.yield rest)

private theorem ordinals {xs : List Row} {i stop next : Nat} {last : Std.Legacy.Range}
    (size : i + xs.length = stop) (checked : forIn xs [i:stop] (index next) s = .ok last t) :
    xs.map (·.ordinal) = List.range' (next + i) xs.length ∧ s = t := by
  induction xs generalizing i s with
  | nil => rw [List.forIn_nil] at checked; obtain ⟨rfl, rfl⟩ := EIO.pure_ok checked; simp
  | cons row xs ih =>
    rw [List.forIn_cons] at checked; obtain ⟨step, u, first, more⟩ := EIO.bind_ok checked
    have lt : i < stop := by simp at size; omega
    have hstep : (row.ordinal == next + i) = true ∧ step = .yield [i+1:stop] ∧ u = s := by
      apply Triple.of_ok first; unfold index
      rw [show Std.Stream.next? [i:stop] = some (i, [i+1:stop]) by simp [Std.Stream.next?, lt]]
      vcgen <;> try (exfalso; grind)
      all_goals (subst_vars; first | assumption | rfl)
    obtain ⟨heq, rfl, rfl⟩ := hstep; have rest := ih (i := i+1) (by simp at size; omega) more
    exact ⟨by simp [List.range'_succ, eq_of_beq heq, rest.1, Nat.add_assoc], rest.2⟩

private theorem interruption {observe : IO (Option SQLite.Position)} {cause : IO.Error} :
    SQLite.interrupted observe cause s ≠ .ok () t := by
  intro h; unfold SQLite.interrupted at h; apply Triple.of_ok h; vcgen

/-- A returned SQLite append passed the actual per-row ordinal guard. -/
public theorem Opened.consecutive (opened : Opened sqlite ledger journal)
    (done : AppendResult journal grant before page.reports page.terminal s (.ok () t)) :
    page.reports.toList.map (·.ordinal) = List.range' before.next page.reports.size := by
  obtain ⟨_, scope, rfl⟩ := opened.handle; obtain ⟨evidence, done⟩ := done
  change SQLite.append sqlite ledger scope grant before page.reports page.terminal evidence s = .ok () t at done
  unfold SQLite.append at done
  cases action : SQLite.writePage sqlite ledger scope grant before page.reports page.terminal evidence s with
  | error => erw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ s), EIO.toBaseIO_eq_error.mpr action] at done; exact absurd done interruption
  | ok =>
    unfold SQLite.writePage at action; obtain ⟨_, _, test, _⟩ := EIO.bind_ok action
    rw [← Array.forIn_toList] at test; simpa using (ordinals (by simp) test).1

/-- The replayed prefix has exactly one row at each ordinal below the
frontier. This says nothing about future SQL snapshots. -/
public theorem Replay.ordinals
    (history : Replay sqlite ledger registry limits rules grant work prefixRows before) :
    prefixRows.map (·.ordinal) = List.range before.next := by
  induction history with
  | empty => rfl
  | @append xs pos handle batch u v _ opened _ done ih =>
    obtain ⟨_, _, _, _, _, _, _, _, write⟩ := done
    rw [List.map_append, ih, opened.consecutive (page := batch) write]
    simpa [List.range_eq_range'] using (List.range'_append (s := 0) (m := pos.next) (n := batch.reports.size) (step := 1))

/-- A first answer at ordinal zero suppresses this selected duplicate on
resumption. Without that row the empty request list is impossible. -/
public theorem omitted (event : Iets.Report × String)
    (selected : demand limits rules grant work [] ⟨1, event⟩ ≠ []) :
    Classified limits rules grant work #[⟨0, event⟩] #[⟨1, event⟩] [] ∧
    ¬ Classified limits rules grant work #[] #[⟨1, event⟩] [] := by
  obtain ⟨_, duplicate, renewed⟩ := false_prior event selected
  exact ⟨duplicate, fun fresh => renewed fresh.exact.symm⟩

section Progress

open Hydra.Protocol.EvaluationPages (Cursor)
open Filter

local notation "Marker" => Journal.Terminal IetsJournal.TerminalOutcome

variable {ε : Type} {s u v t : World} {endpoint : Endpoint ε} {limit : Nat} {marker : Marker}

/-- A successful poll carrying a new or retained seal cannot take the
idle branch of the selected visit. With no rows left it appends the
marker alone. With unread rows it supplies at least one of them. -/
public theorem Observed.sealed_page (done : Observed endpoint journal registry limits rules grant work limit s t)
    (start : journal.position grant s = .ok before u)
    (poll : Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal limit u = .ok (.ok page) v) (known : page.terminal = some marker) :
    Appended journal registry limits rules grant work before page v t ∧
    before.next + page.reports.size ≤ marker.reportCount ∧ (before.next < marker.reportCount → 0 < page.reports.size) := by
  obtain ⟨_, _, _, _, position, seen, cases⟩ := done
  rw [start] at position; cases position; rw [poll] at seen; cases seen
  rcases cases with ⟨_, _⟩ | ⟨_, h, idle | ⟨_, applied⟩⟩
  · contradiction
  · cases h; simp [known] at idle
  cases h; obtain ⟨_, _, _, accepted, rfl⟩ := Remote.Poll.fresh (before := ⟨work.attempt, work.source, before.next, before.terminal⟩) poll
  exact ⟨applied, accepted.withinTerminal marker known, accepted.includesUnread marker known⟩

/-- The frontier accounts for every row and for the exact outcome. -/
@[expose] public def Complete (marker : Marker) (pos : SQLite.Position) : Prop :=
  pos.next = marker.reportCount ∧ pos.terminal = some marker

/-- Even at the exclusive count, an unmarked checkpoint leaves the
terminal observation outstanding. This includes a zero-report attempt. -/
public theorem unmarked_incomplete (marker : Marker) :
    ¬Complete marker ⟨marker.reportCount, none⟩ := by
  simp [Complete]

/-- A selected visit in a trace. Record just the calls needed to relate
the actual poll to the returned append. Handles can change on restart. -/
public structure Contact (ε : Type) where
  /-- Route used for this visit. -/
  endpoint : Endpoint ε
  /-- Report checkpoint handle used by the worker. -/
  journal : SQLite.Journal
  /-- Requested report limit. -/
  limit : Nat
  /-- Validated page, including any retained marker. -/
  page : Batch
  /-- IO state before the checkpoint lookup. -/
  start : World
  /-- IO state before polling the evaluator. -/
  read : World
  /-- IO state after the poll and before first-answer lookup. -/
  prior : World
  /-- IO state after the selected visit returned. -/
  finish : World

/-- The visit observed a page at this exact durable position. Its
effective terminal may have come from the previously saved position. -/
@[expose] public def Contact.Sealed (c : Contact ε) (registry : Writer) (limits : Array Limit)
    (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor) (pos : SQLite.Position) (marker : Marker) : Prop :=
  Observed c.endpoint c.journal registry limits rules grant work c.limit c.start c.finish ∧
  c.journal.position grant c.start = .ok pos c.read ∧
  Remote.pollFresh (admittedReader c.journal grant work pos c.endpoint.reader) work.attempt work.source
    pos.next pos.terminal c.limit c.read = .ok (.ok c.page) c.prior ∧ c.page.terminal = some marker

/-- If the grant stays unfinished, require arbitrarily late successful
visits with its seal. Persist those returned appends in the same history.
Other steps may stall or advance farther. No time bound follows. -/
public theorem eventually_complete {pos : Nat → SQLite.Position} {contact : Nat → Contact ε → Prop}
    (bounded : ∀ i, (pos i).next ≤ marker.reportCount) (forward : Monotone fun i => (pos i).next)
    (retained : ∀ i, (pos i).terminal = some marker → (pos (i+1)).terminal = some marker)
    (fair : (∀ i, ¬Complete marker (pos i)) → ∃ᶠ i in atTop, ∃ c, contact i c)
    (observed : ∀ i c, contact i c → c.Sealed registry limits rules grant work (pos i) marker)
    (stored : ∀ i c, contact i c → ∀ w,
      AppendResult c.journal grant (pos i) c.page.reports c.page.terminal w (.ok () c.finish) →
      (pos i).next + c.page.reports.size ≤ (pos (i+1)).next ∧ (pos (i+1)).terminal = c.page.terminal) :
    ∀ᶠ i in atTop, Complete marker (pos i) := by
  classical
  suffices ∃ i, Complete marker (pos i) by
    obtain ⟨i, hi⟩ := this; apply eventually_atTop.mpr
    refine ⟨i, fun j later => ⟨Nat.le_antisymm (bounded j) (hi.1 ▸ forward later), ?_⟩⟩
    induction j, later using Nat.le_induction with | base => exact hi.2 | succ j _ ih => exact retained j ih
  by_contra! pending
  let reached : Nat → Prop := fun n => ∃ i, (pos i).next = n
  obtain ⟨i, _⟩ := Nat.findGreatest_spec (P := reached) (bounded 0) ⟨0, rfl⟩
  obtain ⟨j, later, c, asked⟩ := frequently_atTop.mp (fair pending) i
  obtain ⟨visit, start, poll, known⟩ := observed j c asked
  obtain ⟨⟨_, _, _, _, _, _, _, _, committed⟩, _, step⟩ := visit.sealed_page start poll known
  obtain ⟨_, markerSaved⟩ := stored j c asked _ committed
  have peak := Nat.le_findGreatest (P := reached) (bounded (j+1)) ⟨j+1, rfl⟩
  have beforePeak : (pos i).next ≤ (pos j).next := forward later
  apply pending (j+1); refine ⟨?_, markerSaved.trans known⟩
  have atMost := bounded (j+1); by_contra ne; have := step (by omega); omega

end Progress

end Prior

section Interrupted

variable {s t : World} {registry : Writer} {limits : Array Limit} {rules : Array Rule}
    {work : Descriptor} {grant : RecordedGrant} {prior rows : SQLite.Rows} {n : Nat} {cause : IO.Error}

/-- The registration phase of a selected visit, after confirmation,
polling and the ordinal guard on restored rows. -/
public def Interrupted (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior rows : SQLite.Rows) (s t : World) (n : Nat) (cause : IO.Error) : Prop :=
  Core.registerRows (fun row : Iets.Report × String => (row.1.name, row.1.result)) observeJob
    (attributedRegistry registry (parent grant) work.attempt) work.attempt (prior.toList.foldl restore (initial grant work)) rows
    (fun c => selectedOutputs rules c.name c.job) (build limits rules grant) (fun _ _ => pure ()) s = .ok (.error (.registrationIO n cause)) t

private theorem attempt_refl (a : Journal.Attempt) : (a == a) = true := by cases a; change ((_ == _) && (_ == _)) = true; simp

private theorem attributed_ok {item : Pending} {u : World} {r} (prod : item.origin.attempt = work.attempt)
    (h : (attributedRegistry registry (parent grant) work.attempt).ensure item u = .ok r t) :
    ∃ bytes, item.evidence = .ok bytes ∧ registry.ensure (rekey grant item bytes) u = .ok r t := by
  apply Triple.of_ok h; unfold attributedRegistry; simp only [prod, attempt_refl, ↓reduceIte]; vcgen
  exact ⟨_, by assumption, by subst_vars; assumption⟩

private theorem Interrupted.classified (failed : Interrupted registry limits rules grant work prior rows s t n cause) :
    ∃ first, ∃ row : Journal.ReportAt (Iets.Report × String), ∃ later earlier, ∃ item : Pending, ∃ rest u,
      rows.toList = first ++ row :: later ∧ row.ordinal = n ∧ item.ordinal = n ∧
      Classified limits rules grant work prior (first ++ [row]).toArray (earlier ++ item :: rest) ∧
      Confirmed registry grant work.attempt s earlier u ∧
      ((∃ reason, item.evidence = .error reason ∧ cause = IO.userError reason ∧ u = t) ∨
        ∃ bytes, item.evidence = .ok bytes ∧ registry.ensure (rekey grant item bytes) u = .error cause t) := by
  unfold Interrupted at failed
  obtain ⟨_, item, rest, first, row, later, _, next, u, split, atRow, atItem, producer, previous, _, last, rounds, lost⟩ := Runtime.registerRows_lost _ _ _ _ _ _ _ _ _ _ _ failed
  refine ⟨first, row, later, _, item, rest, u, split, atRow, atItem, ⟨next, by simp only [List.foldlM_append, previous, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, last]; rfl⟩, positive rounds, ?_⟩
  apply Triple.of_error lost; unfold attributedRegistry; simp only [producer, attempt_refl, ↓reduceIte]; vcgen <;> [exact .inr ⟨_, by assumption, by subst_vars; assumption⟩; exact .inl ⟨_, by assumption, by subst_vars; rfl, by subst_vars; rfl⟩]

/-- The confirmed parent calls form the ordered prefix before the interrupted
selection. Local evidence rejection leaves the token unchanged. Otherwise
the underlying registry threw while ensuring the exact parent intent. -/
public theorem Interrupted.requests (failed : Interrupted registry limits rules grant work prior rows s t n cause) :
    ∃ first, ∃ row : Journal.ReportAt (Iets.Report × String), ∃ later earlier, ∃ item : Pending, ∃ rest u,
      rows.toList = first ++ row :: later ∧ row.ordinal = n ∧ item.ordinal = n ∧
      due limits rules grant work (prior.toList.map (·.report.1.name)) (first ++ [row]) = earlier ++ item :: rest ∧
      Confirmed registry grant work.attempt s earlier u ∧
      ((∃ reason, item.evidence = .error reason ∧ cause = IO.userError reason ∧ u = t) ∨
        ∃ bytes, item.evidence = .ok bytes ∧ registry.ensure (rekey grant item bytes) u = .error cause t) := by
  obtain ⟨first, row, later, earlier, item, rest, u, split, atRow, atItem, fold, calls, stop⟩ := failed.classified
  exact ⟨first, row, later, earlier, item, rest, u, split, atRow, atItem, by simpa using fold.exact.symm, calls, stop⟩

private theorem confirmed_at {items earlier : List Pending} {item : Pending}
    (done : Confirmed registry grant work.attempt s items t)
    (selected : earlier ++ [item] <+: items) :
    ∃ u v bytes key, Confirmed registry grant work.attempt s earlier u ∧
      item.evidence = .ok bytes ∧ registry.ensure (rekey grant item bytes) u = .ok (.registered key) v := by
  induction done with
  | nil => simp at selected
  | push prior _ built receipt ih =>
    obtain ⟨tail, eq⟩ := selected
    cases tail using List.reverseRecOn with
    | nil => rw [List.append_nil] at eq; obtain ⟨rfl, ⟨⟩⟩ := List.append_inj' eq rfl; exact ⟨_, _, _, _, prior, built, receipt⟩
    | append_singleton rest _ => rw [← List.append_assoc] at eq; exact ih ⟨rest, List.append_inj_left' eq rfl⟩

/-- A successful append through the failed row rules out local evidence
rejection. Both passes confirmed the same selection prefix. The underlying
call which threw and the one which returned use identical parent evidence.
No seal or agreement beyond this row is needed. The error does not tell
whether the first call committed or what key it might have allocated. -/
public theorem Interrupted.retry {journal : SQLite.Journal} {other : Writer} {x y : World}
    {pos : SQLite.Position} {page : Batch}
    (failed : Interrupted registry limits rules grant work prior rows s t n cause)
    (done : Appended journal other limits rules grant work pos page x y)
    (through : ∀ first row later, rows.toList = first ++ row :: later → row.ordinal = n → first ++ [row] <+: page.reports.toList)
    (agree : ∀ seen u, journal.prior grant page.reports x = .ok seen u → (∀ row ∈ seen, row.ordinal < pos.next) →
      ∀ first row later, rows.toList = first ++ row :: later → row.ordinal = n →
      ∀ r ∈ first ++ [row], demand limits rules grant work [] r ≠ [] →
        (r.report.1.name ∈ seen.toList.map (·.report.1.name) ↔ r.report.1.name ∈ prior.toList.map (·.report.1.name))) :
    ∃ earlier, ∃ item : Pending, ∃ bytes key u v w z seen,
      earlier ++ [item] <+: due limits rules grant work (prior.toList.map (·.report.1.name)) rows.toList ∧
      item.ordinal = n ∧ item.evidence = .ok bytes ∧ Confirmed registry grant work.attempt s earlier u ∧
      registry.ensure (rekey grant item bytes) u = .error cause t ∧ journal.prior grant page.reports x = .ok seen v ∧
      Confirmed other grant work.attempt v earlier w ∧ other.ensure (rekey grant item bytes) w = .ok (.registered key) z := by
  obtain ⟨first, row, later, earlier, item, _, u, split, index, atItem, order, confirmed, failure⟩ := failed.requests
  obtain ⟨seen, v, _, _, observed, bounds, classified, replay, _⟩ := done
  obtain ⟨_, eq⟩ := through first row later split index
  rw [classified.exact, ← eq, due_append, due_congr (agree seen v observed bounds first row later split index), order] at replay
  obtain ⟨w, z, bytes, key, before, built, receipt⟩ := confirmed_at replay (earlier := earlier) (item := item) (by simp)
  rcases failure with ⟨_, rejected, _⟩ | ⟨_, ok, lost⟩
  · simp [built] at rejected
  · cases built.symm.trans ok; exact ⟨earlier, item, bytes, key, u, v, w, z, seen,
      by rw [split, show first ++ row :: later = (first ++ [row]) ++ later by simp, due_append, order]; simp,
      atItem, built, confirmed, lost, observed, before, receipt⟩

local notation "Model" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray

private theorem represented {view : World → Model → Prop} {initial : Model} {items : List Pending}
    (calls : Confirmed registry grant work.attempt s items t)
    (start : view s initial) (sound : Runtime.Reflects view registry (fun _ _ => pure ())) :
    ∃ final, view t final ∧ Runtime.Keeps initial final := by
  induction calls with
  | nil => exact ⟨initial, start, fun _ _ known => known⟩
  | push _ _ _ receipt ih =>
    obtain ⟨_, here, prior⟩ := ih; obtain ⟨after, done, kept, _⟩ := sound _ _ _ _ _ _ here receipt (EIO.pure_eq _ _)
    exact ⟨after, done, fun i k h => kept i k (prior i k h)⟩

/-- Replay a registration interrupted after a hidden positive transition.
Both prior queries answer against the same replayed rows. The registry
history links the lost call to the return of the retry's prior query.
That premise is additional evidence, never inferred from an IO exception.
The retry may read a different suffix after the interrupted row. -/
public theorem Interrupted.recovered {sqlite ledger : System.FilePath}
    {old journal : SQLite.Journal} {other : Writer} {a x y : World}
    {pos : SQLite.Position} {page : Batch} {prefixRows : List Row}
    {view nextView : World → Model → Prop} {initial : Model} {known : Hydra.Completion.Key}
    (history : Replay sqlite ledger other limits rules grant work prefixRows pos)
    (opened : Opened sqlite ledger old) (lookup : Lookup sqlite ledger old.scope grant prefixRows pos.next rows a)
    (read : old.prior grant rows a = .ok prior s) (bounds : ∀ row ∈ prior, row.ordinal < pos.next)
    (failed : Interrupted registry limits rules grant work prior rows s t n cause)
    (reopened : Opened sqlite ledger journal) (again : Lookup sqlite ledger journal.scope grant prefixRows pos.next page.reports x)
    (done : Appended journal other limits rules grant work pos page x y)
    (through : ∀ first row later, rows.toList = first ++ row :: later → row.ordinal = n → first ++ [row] <+: page.reports.toList)
    (start : view s initial) (sound : Runtime.Reflects view registry (fun _ _ => pure ())) (resumed : Runtime.Reflects nextView other (fun _ _ => pure ()))
    (commit : ∀ earlier (item : Pending) bytes u seen v before,
      earlier ++ [item] <+: due limits rules grant work (prior.toList.map (·.report.1.name)) rows.toList →
      item.ordinal = n → item.evidence = .ok bytes → Confirmed registry grant work.attempt s earlier u → view u before →
      registry.ensure (rekey grant item bytes) u = .error cause t → journal.prior grant page.reports x = .ok seen v →
      ∃ calls upper next later, (Runtime.history before calls).ensure upper (rekey grant item bytes) = (.registered known, next) ∧ nextView v (Runtime.history next later)) :
    Replay sqlite ledger other limits rules grant work (prefixRows ++ page.reports.toList) ⟨pos.next + page.reports.size, page.terminal⟩ ∧
    ∃ earlier, ∃ item : Pending, ∃ bytes u v w z,
      earlier ++ [item] <+: due limits rules grant work (prior.toList.map (·.report.1.name)) rows.toList ∧
      item.ordinal = n ∧ item.evidence = .ok bytes ∧ Confirmed registry grant work.attempt s earlier u ∧
      registry.ensure (rekey grant item bytes) u = .error cause t ∧ Confirmed other grant work.attempt v earlier w ∧ other.ensure (rekey grant item bytes) w = .ok (.registered known) z := by
  refine ⟨.append history reopened again done, ?_⟩
  have agree : ∀ seen u, journal.prior grant page.reports x = .ok seen u → (∀ row ∈ seen, row.ordinal < pos.next) →
      ∀ first row later, rows.toList = first ++ row :: later → row.ordinal = n →
      ∀ r ∈ first ++ [row], demand limits rules grant work [] r ≠ [] → (r.report.1.name ∈ seen.toList.map (·.report.1.name) ↔ r.report.1.name ∈ prior.toList.map (·.report.1.name)) :=
    fun _ _ readAgain bound first row later split number r mem _ =>
      (again.agrees reopened readAgain bound r ((through first row later split number).subset mem)).trans
        (lookup.agrees opened read bounds r (split ▸ List.mem_append.mpr (by rcases List.mem_append.mp mem with h | h <;> [exact .inl h; exact .inr (by simp_all)]))).symm
  obtain ⟨earlier, item, bytes, _, u, v, w, z, seen, dueNow, number, built, previous, lost, priorRead, repeated, success⟩ := failed.retry done through agree
  obtain ⟨before, valid, _⟩ := represented previous start sound
  obtain ⟨calls, upper, next, later, hidden, linked⟩ := commit earlier item bytes u seen v before dueNow number built previous valid lost priorRead
  obtain ⟨state, present, kept⟩ := represented repeated linked resumed
  obtain ⟨_, _, more, found⟩ := resumed w z z state _ _ present success (EIO.pure_eq _ _)
  have same := more _ _ (kept _ _ (Runtime.hidden_receipt calls hidden later).2)
  unfold Hydra.Protocol.ReportMaterialization.recorded at same found; cases same.symm.trans found
  exact ⟨earlier, item, bytes, u, v, w, z, dueNow, number, built, previous, lost, repeated, success⟩

private theorem restored_at {pos : SQLite.Position} {step : Row → Table → IO (ForInStep Table)}
    (hstep : ∀ row table, row.ordinal < pos.next → step row table s = .ok (.yield (restore table row)) s)
    (bounds : ∀ row ∈ prior, row.ordinal < pos.next) :
    forIn prior (initial grant work) step s = .ok (prior.toList.foldl restore (initial grant work)) s := by
  rw [← Array.forIn_toList]; simp only [← Array.mem_toList_iff] at bounds
  generalize prior.toList = xs at *; generalize initial grant work = table
  induction xs generalizing table with
  | nil => rw [List.forIn_nil]; exact EIO.pure_eq _ _
  | cons row xs ih => obtain ⟨lt, rest⟩ := List.forall_mem_cons.mp bounds; rw [List.forIn_cons, EIO.bind_of_ok _ (hstep row table lt)]; exact ih rest _

/-- The registration loop returned normally, including evidence construction,
before the consumer submitted this page to the checkpoint journal. -/
public def Registered (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior rows : SQLite.Rows) (s t : World) : Prop :=
  ∃ after pairs,
    Core.registerRows (fun row : Iets.Report × String => (row.1.name, row.1.result)) observeJob
      (attributedRegistry registry (parent grant) work.attempt) work.attempt
      (prior.toList.foldl restore (initial grant work)) rows
      (fun c => selectedOutputs rules c.name c.job) (build limits rules grant) (fun _ _ => pure ()) s =
        .ok (.ok (after, pairs)) t

local notation "ParentPair" => Item ByteArray × Hydra.Completion.Key

/-- Restore the producer on the citation while preserving the ordinal,
evidence and key that the parent registry acknowledged. -/
@[expose] public def producerPair (producer : Journal.Attempt) (pair : ParentPair) :
    Pending × Hydra.Completion.Key :=
  (⟨{pair.1.origin with attempt := producer}, pair.1.ordinal, .ok pair.1.evidence⟩, pair.2)

/-- A checkpoint receipt omits the parent because the inventory is
restricted to that parent. Its evidence is the exact encoded citation. -/
@[expose] public def encodeReceipt (pair : ParentPair) : SQLite.Receipt :=
  ⟨pair.1.origin.name, pair.1.origin.selection, pair.1.ordinal, Hydra.Sql.encodeBlob pair.1.evidence,
    pair.2.request, pair.2.generation⟩

private theorem attributed_rounds {pairs : List (Pending × Hydra.Completion.Key)}
    (rounds : Runtime.Rounds (attributedRegistry registry (parent grant) work.attempt) (fun _ _ => pure ()) s pairs t) :
    ∃ parents, Runtime.Rounds registry (fun _ _ => pure ()) s parents t ∧
      (∀ p ∈ parents, p.1.origin.attempt = parent grant) ∧ pairs = parents.map (producerPair work.attempt) := by
  induction rounds with
  | nil => exact ⟨[], .nil, by simp, rfl⟩
  | @push _ _ _ _ item _ _ registered returned ih =>
    obtain ⟨_, rfl⟩ := EIO.pure_ok returned
    have hprod : (item.origin.attempt == work.attempt) = true := by apply Triple.of_ok registered; unfold attributedRegistry; vcgen; grind
    obtain ⟨_, _, receipt⟩ := attributed_ok (attempt_eq hprod) registered
    obtain ⟨parents, prior, attributed, same⟩ := ih
    refine ⟨_, .push prior receipt (EIO.pure_eq _ _), fun p h => (List.mem_append.mp h).elim (attributed p) (fun h => by obtain rfl := List.mem_singleton.mp h; rfl), ?_⟩
    rw [same, List.map_append, List.map_singleton]; cases item with | mk origin _ _ => cases origin; simp_all [producerPair, rekey]

private theorem mapped_receipts {sqlite : System.FilePath} {registrations : RegistrationSource}
    {pairs : Array (Pending × Hydra.Completion.Key)} {parents : List ParentPair}
    (same : pairs.toList = parents.map (producerPair work.attempt)) :
    (coverage registrations sqlite grant pairs).fresh = .ok (parents.map encodeReceipt).toArray := by
  let encode := fun (pair : Pending × Hydra.Completion.Key) => do
    let bytes ← pair.1.evidence; pure (receipt (rekey grant pair.1 bytes) pair.2)
  have exactList (ps : List ParentPair) : (ps.map (producerPair work.attempt)).mapM encode = .ok (ps.map encodeReceipt) := by
    induction ps with | nil => rfl | cons _ _ ih => rw [List.map_cons, List.mapM_cons, ih]; rfl
  change pairs.mapM encode = _; rw [Array.mapM_eq_mapM_toList, same, exactList]; rfl

/-- The actual observation used for a grant's parent inventory. -/
public def Inventory (sqlite : System.FilePath) (registrations : RegistrationSource)
    (grant : RecordedGrant) (observed : Array SQLite.Receipt) (s t : World) : Prop :=
  registrations.inventory sqlite grant s = .ok observed t

/-- Preserve the keys from the registration loop through submission even
if the journal subsequently raises an error. No registry model is needed. -/
public theorem SubmittedAs.encoded {sqlite : System.FilePath} {registrations : RegistrationSource}
    {journal : SQLite.Journal} {pos : SQLite.Position} {page : Batch}
    {result : EST.Out IO.Error IO.RealWorld Unit} {evidence : SQLite.Coverage}
    (done : SubmittedAs sqlite registrations journal registry limits rules grant work prior pos page s t result evidence) :
    ∃ parents, Runtime.Rounds registry (fun _ _ => pure ()) s parents t ∧
      (∀ p ∈ parents, p.1.origin.attempt = parent grant) ∧
      (parents.map (producerPair work.attempt)).map Prod.fst =
        due limits rules grant work (prior.toList.map (·.report.1.name)) page.reports.toList ∧
      journal.append grant pos page.reports page.terminal evidence t = result ∧
      evidence.fresh = .ok (parents.map encodeReceipt).toArray ∧
      ∀ observed u v, evidence.observe u = .ok observed v → Inventory sqlite registrations grant observed u v := by
  obtain ⟨after, pairs, loop, rfl, wrote⟩ := done
  obtain ⟨fold, rounds⟩ := Runtime.registerRows_returns _ _ _ _ _ _ _ _ _ _ _ loop
  obtain ⟨parents, calls, source, same⟩ := attributed_rounds rounds
  exact ⟨_, calls, source, by rw [← same, Classified.exact ⟨after, fold⟩], wrote, mapped_receipts same, fun _ _ _ h => h⟩

/-- Project the positively confirmed calls to the parent request and the
actual key returned at each occurrence. -/
private theorem Confirmed.parentRounds {items : List Pending}
    (done : Confirmed registry grant work.attempt s items t) :
    ∃ pairs, Runtime.Rounds registry (fun _ _ => pure ()) s pairs t ∧ pairs.length = items.length ∧
      pairs.map Prod.fst = items.filterMap (fun i => i.evidence.toOption.map (rekey grant i)) := by
  induction done with
  | nil => exact ⟨[], .nil, rfl, rfl⟩
  | @push _ _ _ _ _ _ _ _ built receipt ih =>
    obtain ⟨pairs, calls, count, same⟩ := ih
    exact ⟨_, .push calls receipt (EIO.pure_eq _ _), by simp [count], by simp [same, built, Except.toOption]⟩

/-- Registration receipts are available before any checkpoint response.
Each selected occurrence contributes one parent intent and key. This uses
the prior answers actually supplied to the loop. -/
public theorem Registered.receipts (done : Registered registry limits rules grant work prior rows s t) :
    let items := due limits rules grant work (prior.toList.map (·.report.1.name)) rows.toList
    ∃ pairs, Runtime.Rounds registry (fun _ _ => pure ()) s pairs t ∧ pairs.length = items.length ∧
      pairs.map Prod.fst = items.filterMap (fun i => i.evidence.toOption.map (rekey grant i)) := by
  obtain ⟨after, pairs, loop⟩ := done
  obtain ⟨fold, rounds⟩ := Runtime.registerRows_returns _ _ _ _ _ _ _ _ _ _ _ loop
  dsimp only; rw [← Classified.exact ⟨after, fold⟩]; exact (positive rounds).parentRounds

/-- After a failed checkpoint append, a retry from the same frontier can
extend the page. Its returned parent intents and keys start with all the
original receipts in order, including repeats. Both prior reads must answer
against the same prefix. The caller establishes that the registry retained
its bindings through the append error and the next prior read. -/
public theorem Registered.retry {sqlite ledger : System.FilePath}
    {old journal : SQLite.Journal} {other : Writer} {a b x y : World}
    {pos : SQLite.Position} {page retry : Batch} {prefixRows : List Row}
    {view nextView : World → Model → Prop} {initial : Model}
    (history : Replay sqlite ledger other limits rules grant work prefixRows pos)
    (opened : Opened sqlite ledger old) (lookup : Lookup sqlite ledger old.scope grant prefixRows pos.next page.reports a)
    (read : old.prior grant page.reports a = .ok prior s) (bounds : ∀ row ∈ prior, row.ordinal < pos.next)
    (done : Registered registry limits rules grant work prior page.reports s t)
    (failed : AppendResult old grant pos page.reports page.terminal t (.error cause b))
    (reopened : Opened sqlite ledger journal) (again : Lookup sqlite ledger journal.scope grant prefixRows pos.next retry.reports x)
    (appended : Appended journal other limits rules grant work pos retry x y)
    (through : page.reports.toList <+: retry.reports.toList)
    (start : view s initial) (sound : Runtime.Reflects view registry (fun _ _ => pure ())) (resumed : Runtime.Reflects nextView other (fun _ _ => pure ()))
    (keep : ∀ final seen v, view t final → AppendResult old grant pos page.reports page.terminal t (.error cause b) →
      journal.prior grant retry.reports x = .ok seen v → ∃ next, nextView v next ∧ Runtime.Keeps final next) :
    Replay sqlite ledger other limits rules grant work (prefixRows ++ retry.reports.toList) ⟨pos.next + retry.reports.size, retry.terminal⟩ ∧
    ∃ pairs seen v w more, Runtime.Rounds registry (fun _ _ => pure ()) s pairs t ∧
      pairs.length = (due limits rules grant work (prefixRows.map (·.report.1.name)) page.reports.toList).length ∧
      pairs.map Prod.fst = (due limits rules grant work (prefixRows.map (·.report.1.name)) page.reports.toList).filterMap (fun i => i.evidence.toOption.map (rekey grant i)) ∧
      journal.prior grant retry.reports x = .ok seen v ∧ Runtime.Rounds other (fun _ _ => pure ()) v (pairs ++ more) w ∧
      AppendResult journal grant pos retry.reports retry.terminal w (.ok () y) := by
  obtain ⟨pairs, oldCalls, count, exactOld⟩ := done.receipts
  rw [due_congr (fun row asked _ => lookup.agrees opened read bounds row asked)] at count exactOld
  obtain ⟨seen, v, w, newRead, confirmed, write⟩ := appended.replayed reopened again
  obtain ⟨_, newCalls, _, exactNew⟩ := confirmed.parentRounds
  obtain ⟨_, longer⟩ := through
  rw [← longer, due_append, List.filterMap_append, ← exactOld] at exactNew
  obtain ⟨first, more, split, eq, _⟩ := List.map_eq_append_iff.mp exactNew
  obtain ⟨before, atEnd, _, known⟩ := oldCalls.retained start sound
  obtain ⟨next, nextStart, kept⟩ := keep before seen v atEnd failed newRead
  obtain ⟨last, _, retained, recorded⟩ := newCalls.retained nextStart resumed
  rw [split, Runtime.same_pairs last first pairs eq (fun p h => recorded p (split ▸ List.mem_append_left more h))
    (fun p h => retained _ _ (kept _ _ (known p h)))] at newCalls
  exact ⟨.append history reopened again appended, pairs, seen, v, w, more, oldCalls, count, exactOld, newRead, newCalls, write⟩

/-- Failure of the actual private action launched by the report sweep. -/
public def Failed {ε : Type} (sqlite : System.FilePath) (registrations : RegistrationSource)
    (store : Hydra.Completion.ResourceReservation.Store) (resolve : String → Option (Endpoint ε))
    (journal : SQLite.Journal) (registry : Writer) (limits : Array Limit) (config : Config)
    (grant : RecordedGrant) (s t : World) (cause : IO.Error) : Prop :=
  advance sqlite registrations store resolve journal registry limits config grant s = .error cause t

/-- A returned page error other than a registration IO failure. -/
public def Rejected (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior rows : SQLite.Rows) (s t : World) (reason : Error) : Prop :=
  Core.registerRows (fun row : Iets.Report × String => (row.1.name, row.1.result)) observeJob
    (attributedRegistry registry (parent grant) work.attempt) work.attempt (prior.toList.foldl restore (initial grant work)) rows
    (fun c => selectedOutputs rules c.name c.job) (build limits rules grant) (fun _ _ => pure ()) s = .ok (.error reason) t ∧
  ∀ n cause, reason ≠ .registrationIO n cause

/-- A row rejected by the classifier starts no new registration. A refusal
instead identifies a parent request with successfully constructed evidence.
The tail counts only the selections left in the current row. -/
public def Rejection (registry : Writer) (grant : RecordedGrant) (rows : SQLite.Rows)
    (first : List Row) (rest : List Pending) (u t : World) (reason : Error) : Prop :=
  (∃ row later, rows.toList = first ++ row :: later ∧ rest = [] ∧ u = t ∧
    (reason = .conflictingReport row.ordinal row.report.1.name ∨ reason = .closed row.ordinal)) ∨
  ∃ item tail bytes, rest = item :: tail ∧ item.evidence = .ok bytes ∧
    ((reason = .registrationConflict item.ordinal ∧ registry.ensure (rekey grant item bytes) u = .ok .conflict t) ∨
     (reason = .registrationExhausted item.ordinal ∧ registry.ensure (rekey grant item bytes) u = .ok .exhausted t))

variable {reason : Error}

/-- The first rejected row or request follows exactly these confirmed
parent calls. No assumption on classification of any later row is needed. -/
public theorem Rejected.requests (failed : Rejected registry limits rules grant work prior rows s t reason) :
    ∃ first earlier rest u, first <+: rows.toList ∧ Classified limits rules grant work prior first.toArray (earlier ++ rest) ∧
      Confirmed registry grant work.attempt s earlier u ∧ Rejection registry grant rows first rest u t reason := by
  obtain ⟨failed, other⟩ := failed
  obtain ⟨_, first, row, later, z, split, previous, stop⟩ :=
    Runtime.registerRows_stopped _ _ _ _ _ _ _ _ _ (.ok reason) failed
  rcases stop with ⟨_, eq, bad, order, rounds⟩ | ⟨item, rest, next, u, _, producer, _, last, rounds, reply⟩
  · cases eq
    refine ⟨first, _, [], t, ⟨_, split.symm⟩, ⟨z.1, ?_⟩, positive rounds, .inl ⟨row, later, split, rfl, rfl, ?_⟩⟩
    · rw [List.toList_toArray, List.append_nil, ← order]; exact previous
    · unfold Core.selectRow at bad; dsimp only at bad; repeat' split at bad
      all_goals cases bad
      all_goals first | exact .inl rfl | exact .inr rfl
  · refine ⟨first ++ [row], _, item :: rest, u, ⟨later, by simp [split]⟩, ⟨next, ?_⟩, positive rounds, .inr ?_⟩
    · simp only [List.foldlM_append, previous, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, last]; rfl
    cases reply with
    | unanswered => exact False.elim (other _ _ rfl)
    | conflict answer => obtain ⟨bytes, built, ensured⟩ := attributed_ok producer answer; exact ⟨item, rest, bytes, rfl, built, .inl ⟨rfl, ensured⟩⟩
    | exhausted answer => obtain ⟨bytes, built, ensured⟩ := attributed_ok producer answer; exact ⟨item, rest, bytes, rfl, built, .inr ⟨rfl, ensured⟩⟩

/-- The named visit loses the distinction between exhaustion and conflict
when it converts a registration refusal to a caller-visible diagnostic. -/
@[expose] public def diagnostic : Error → IO.Error
  | .registrationIO _ cause => cause
  | .conflictingReport ordinal name =>
    IO.userError s!"conflicting evaluator binding at ordinal {ordinal} for {Lean.toJson name}"
  | _ => IO.userError "could not materialize the next exact evaluator report page"

private theorem failedAtRegistration {ε : Type} {sqlite : System.FilePath} {registrations : RegistrationSource}
    {store : Hydra.Completion.ResourceReservation.Store} {resolve : String → Option (Endpoint ε)} {endpoint : Endpoint ε}
    {journal : SQLite.Journal} {config : Config} {pos : SQLite.Position} {page : Batch} {a b c d e : World}
    (proceed : (page.reports.isEmpty && page.terminal.isNone) = false)
    (stop : (∃ reason, Rejected registry limits rules grant work prior page.reports s t reason ∧ cause = diagnostic reason) ∨
      (∃ n, Interrupted registry limits rules grant work prior page.reports s t n cause) ∨
      ∃ v, Submitted sqlite registrations journal registry limits rules grant work prior pos page s v (.error cause t))
    (parsed : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (matched : rules = config.selections.filter (fun rule => rule.authority == work.authority && rule.profile == work.profile))
    (checked : Checked sqlite registrations grant rules a b) (active : rules.isEmpty = false) (route : resolve work.authority = some endpoint)
    (confirmed : NamedCapacity.confirm store endpoint grant.call b = .ok (.ok (work, grant.assignment)) c)
    (mode : IetsInventoryProfile.ofBinding work.profileBinding = .ok none) (frontier : journal.position grant c = .ok pos d)
    (polled : Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source pos.next pos.terminal (config.reportPage.getD 32) d = .ok (.ok page) e)
    (read : journal.prior grant page.reports e = .ok prior s) (bounds : ∀ row ∈ prior, row.ordinal < pos.next) :
    Failed sqlite registrations store resolve journal registry limits config grant a t cause := by
  unfold Failed advance advanceUsing
  rw [EIO.bind_of_ok _ (by rw [parsed, IO.ofExcept_ok_eq, EIO.pure_eq])]; simp only [rulesFor, ← matched]
  rw [EIO.bind_of_ok _ checked]; simp only [active, Bool.false_eq_true, ↓reduceIte, route]
  rw [EIO.bind_of_ok _ confirmed]; simp only [beq_self_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ (by rw [mode, IO.ofExcept_ok_eq, EIO.pure_eq])]; simp only [Option.isNone_none, ↓reduceIte]
  rw [EIO.bind_of_ok _ frontier, EIO.bind_of_ok _ polled]; dsimp only
  rw [EIO.bind_of_ok _ (EIO.pure_eq page e)]; simp only [proceed, Bool.false_eq_true, ↓reduceIte]; rw [EIO.bind_of_ok _ read]
  erw [EIO.bind_of_ok _ (restored_at (grant := grant) (work := work) (s := s) (fun _ _ lt => by simp only [lt, ↓reduceIte]; exact EIO.pure_eq _ _) bounds)]
  rcases stop with ⟨reason, ⟨failed, _⟩, rfl⟩ | ⟨_, failed⟩ | ⟨_, _, _, _, completed, rfl, lost⟩
  · erw [EIO.bind_of_ok _ failed]; cases reason <;> exact EIO.throw_eq _ _
  · erw [EIO.bind_of_ok _ failed]; exact EIO.throw_eq _ _
  · erw [EIO.bind_of_ok _ completed]; exact EIO.bind_of_error _ lost

/-- After the selected visit's guards pass, an interruption exits the visit
with the registration error and its final IO state. It does not authorize
an append. Another consumer may independently have advanced the frontier. -/
public theorem Interrupted.aborts {ε : Type} {sqlite : System.FilePath} {registrations : RegistrationSource}
    {store : Hydra.Completion.ResourceReservation.Store} {resolve : String → Option (Endpoint ε)} {endpoint : Endpoint ε}
    {journal : SQLite.Journal} {config : Config} {pos : SQLite.Position} {page : Batch} {a b c d e : World}
    (failed : Interrupted registry limits rules grant work prior page.reports s t n cause)
    (parsed : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (matched : rules = config.selections.filter (fun rule => rule.authority == work.authority && rule.profile == work.profile))
    (checked : Checked sqlite registrations grant rules a b) (active : rules.isEmpty = false) (route : resolve work.authority = some endpoint)
    (confirmed : NamedCapacity.confirm store endpoint grant.call b = .ok (.ok (work, grant.assignment)) c)
    (mode : IetsInventoryProfile.ofBinding work.profileBinding = .ok none) (frontier : journal.position grant c = .ok pos d)
    (polled : Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source pos.next pos.terminal (config.reportPage.getD 32) d = .ok (.ok page) e)
    (read : journal.prior grant page.reports e = .ok prior s) (bounds : ∀ row ∈ prior, row.ordinal < pos.next) :
    Failed sqlite registrations store resolve journal registry limits config grant a t cause := by
  obtain ⟨_, _, _, _, _, _, _, split, _⟩ := failed.requests
  exact failedAtRegistration (by simp [show page.reports.isEmpty = false by rw [← Array.isEmpty_toList, split]; simp]) (.inr (.inl ⟨n, failed⟩)) parsed matched checked active route confirmed mode frontier polled read bounds

/-- The rejected visit exits before submitting any checkpoint write. -/
public theorem Rejected.aborts {ε : Type} {sqlite : System.FilePath} {registrations : RegistrationSource}
    {store : Hydra.Completion.ResourceReservation.Store} {resolve : String → Option (Endpoint ε)} {endpoint : Endpoint ε}
    {journal : SQLite.Journal} {config : Config} {pos : SQLite.Position} {page : Batch} {a b c d e : World}
    (failed : Rejected registry limits rules grant work prior page.reports s t reason)
    (parsed : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (matched : rules = config.selections.filter (fun rule => rule.authority == work.authority && rule.profile == work.profile))
    (checked : Checked sqlite registrations grant rules a b) (active : rules.isEmpty = false) (route : resolve work.authority = some endpoint)
    (confirmed : NamedCapacity.confirm store endpoint grant.call b = .ok (.ok (work, grant.assignment)) c)
    (mode : IetsInventoryProfile.ofBinding work.profileBinding = .ok none) (frontier : journal.position grant c = .ok pos d)
    (polled : Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source pos.next pos.terminal (config.reportPage.getD 32) d = .ok (.ok page) e)
    (read : journal.prior grant page.reports e = .ok prior s) (bounds : ∀ row ∈ prior, row.ordinal < pos.next) :
    Failed sqlite registrations store resolve journal registry limits config grant a t (diagnostic reason) := by
  have fresh : page.reports.isEmpty = false := by
    by_contra! empty; have eq : page.reports = #[] := by simpa using empty
    obtain ⟨stop, _⟩ := failed; rw [eq] at stop; unfold Core.registerRows at stop
    simp only [← Array.forIn_toList, List.forIn_nil] at stop; erw [EIO.bind_of_ok _ (EIO.pure_eq _ _)] at stop; simp [EIO.pure_eq] at stop
  exact failedAtRegistration (by simp [fresh]) (.inl ⟨reason, failed, rfl⟩) parsed matched checked active route confirmed mode frontier polled read bounds

/-- After the registration loop has returned, an append exception escapes
the same selected grant visit at the append's final state. The checkpoint
transaction may nevertheless have committed. -/
public theorem Registered.aborts {ε : Type} {sqlite : System.FilePath} {registrations : RegistrationSource}
    {store : Hydra.Completion.ResourceReservation.Store} {resolve : String → Option (Endpoint ε)} {endpoint : Endpoint ε}
    {journal : SQLite.Journal} {config : Config} {pos : SQLite.Position} {page : Batch} {a b c d e v : World}
    (lost : Submitted sqlite registrations journal registry limits rules grant work prior pos page s v (.error cause t)) (proceed : (page.reports.isEmpty && page.terminal.isNone) = false)
    (parsed : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (matched : rules = config.selections.filter (fun rule => rule.authority == work.authority && rule.profile == work.profile))
    (checked : Checked sqlite registrations grant rules a b) (active : rules.isEmpty = false) (route : resolve work.authority = some endpoint)
    (confirmed : NamedCapacity.confirm store endpoint grant.call b = .ok (.ok (work, grant.assignment)) c)
    (mode : IetsInventoryProfile.ofBinding work.profileBinding = .ok none) (frontier : journal.position grant c = .ok pos d)
    (polled : Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source pos.next pos.terminal (config.reportPage.getD 32) d = .ok (.ok page) e)
    (read : journal.prior grant page.reports e = .ok prior s) (bounds : ∀ row ∈ prior, row.ordinal < pos.next) :
    Failed sqlite registrations store resolve journal registry limits config grant a t cause :=
  failedAtRegistration proceed (.inr (.inr ⟨v, lost⟩)) parsed matched checked active route confirmed mode frontier polled read bounds

end Interrupted

end Hydra.Controller.NamedEvaluationMaterialization.Visit