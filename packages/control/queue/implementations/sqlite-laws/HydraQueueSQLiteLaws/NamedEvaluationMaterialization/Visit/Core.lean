module

public import HydraQueueSQLite.NamedEvaluationMaterialization
public import HydraQueueSQLite.NamedEvaluationMaterialization.Journal
public import HydraQueueLaws.NamedEvaluationMaterialization.OpenPrefix
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
public import HydraAdmission.RemoteEvaluationWork.NamedCapacity
public import HydraEvaluation.IetsInventoryProfile.Binding
public import HydraSqlSQLite.Client
public import HydraSqlApi.Batch
public import HydraEvaluationLaws.Remote.Poll
public import HydraFoundationProof.WP
public import Mathlib.Order.Filter.AtTopBot.Basic
import HydraFoundationProof.Distinct
import all HydraEvaluationApi.Journal
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueueLaws.NamedEvaluationMaterialization.OpenPrefix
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

/-- Select an authority and profile *before* projecting away those fields.
Then distinct configured rules still have distinct request identities. -/
public theorem rulesFor_distinct {render : Render} {config : Config} (work : RemoteEvaluationWork.Descriptor)
    (valid : validation render config = .ok ()) :
    ((config.selections.filter (fun r => r.authority == work.authority && r.profile == work.profile)).toList.map
      fun r => Selection.mk r.name r.output).Nodup := by
  unfold validation at valid
  dsimp only at valid
  split at valid
  · rename_i h
    have pair := List.allDistinct_eq_true_iff_nodup _ |>.mp (Bool.and_eq_true_iff.mp h).2
    simp only [Array.toList_filter, List.nodup_iff_pairwise_ne, List.pairwise_map,
      List.pairwise_filter] at pair ⊢
    exact pair.imp (by simp only [Bool.and_eq_true, beq_iff_eq]; grind)
  · cases valid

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
local notation "ParentPair" => Item ByteArray × Key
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

/-- Restore the producer on a parent receipt. The ordinal and evidence
come from the exact request to which the registry replied. -/
@[expose] public def produced (producer : Attempt) (p : ParentPair) : Pending :=
  ⟨{p.1.origin with attempt := producer}, p.1.ordinal, .ok p.1.evidence⟩

private theorem produced_request {p : ParentPair} {producer : Attempt} {item : Pending}
    (source : p.1.origin.attempt = parent grant) (same : produced producer p = item) :
    item.origin.attempt = producer ∧ item.evidence = .ok p.1.evidence ∧ rekey grant item p.1.evidence = p.1 := by
  subst item; unfold rekey; rw [← source]; exact ⟨rfl, rfl, rfl⟩

/-- The ordered positive parent replies of one sequential pass. Keep the
keys: both the checkpoint and the classifier refer to these same pairs. -/
@[expose] public def Confirmed (registry : Writer) (grant : RecordedGrant)
    (s : World) (pairs : List ParentPair) (t : World) : Prop :=
  Rounds registry (fun _ _ => pure ()) s pairs t ∧ ∀ p ∈ pairs, p.1.origin.attempt = parent grant

private theorem attributed_ok {item : Pending} {producer : Attempt} {r}
    (h : (attributedRegistry registry (parent grant) producer).ensure item s = .ok r t) :
    item.origin.attempt = producer ∧ ∃ bytes, item.evidence = .ok bytes ∧
      registry.ensure (rekey grant item bytes) s = .ok r t := by
  apply Triple.of_ok h; unfold attributedRegistry; vcgen
  · exact eq_of_beq (by assumption)
  · exact ⟨_, by assumption, by subst_vars; assumption⟩

private theorem attributed_rounds {pairs : List (Pending × Key)} {producer : Attempt}
    (rounds : Rounds (attributedRegistry registry (parent grant) producer) (fun _ _ => pure ()) s pairs t) :
    ∃ parents, Confirmed registry grant s parents t ∧ pairs = parents.map fun p => (produced producer p, p.2) := by
  induction rounds with
  | nil => exact ⟨[], ⟨.nil, by simp⟩, rfl⟩
  | @push _ _ _ _ item _ _ registered returned ih =>
    obtain ⟨_, rfl⟩ := EIO.pure_ok returned
    obtain ⟨source, bytes, built, receipt⟩ := attributed_ok registered
    obtain ⟨parents, ⟨prior, attributed⟩, same⟩ := ih
    refine ⟨_, ⟨.push prior receipt (EIO.pure_eq _ _), fun p h =>
      (List.mem_append.mp h).elim (attributed p) (fun h => by obtain rfl := List.mem_singleton.mp h; rfl)⟩, ?_⟩
    rw [same, List.map_append, List.map_singleton, ← source]
    simp only [produced, rekey, ← built]

/-- An empty table for the confirmed grant and journal source. -/
@[expose] public def initial (grant : RecordedGrant) (work : Descriptor) : Table :=
  Ingestion.ReportTable.initial ⟨grant.call, work.source, work.authority⟩

/-- Restore a prior answer for a name on the fresh page. -/
@[expose] public def restore (prior : Table) (row : ReportAt Event) : Table :=
  (prior.offer row.report.1.name row.report.1.result).2

/-- The queue's own placement and evidence encoder, including its failures. -/
public def build (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant) :
    Citation → String → Except String ByteArray := evidence (NamedPlacement.encodeOffer limits) rules grant

/-- The row classifier runs over the restored table with the selected
producer's rules and the original grant's evidence builder. -/
@[expose] public def Classified (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) (prior rows : SQLite.Rows) (items : List Pending) : Prop :=
  ∃ next, rows.toList.foldlM (appendRow (fun row : Event => (row.1.name, row.1.result))
    observeJob work.attempt (fun c : Citation => selectedOutputs rules c.name c.job)
    (build limits rules grant)) (prior.toList.foldl restore (initial grant work), []) = some (next, items)

/-- Observe the actual loop once, including the returned error or keyed
producer pairs. In particular this is not `registerRowsBatch`. -/
private def Registration (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior rows : SQLite.Rows) (s t : World)
    (result : Except Error (Table × Array (Pending × Key))) : Prop :=
  Core.registerRows (fun row : Event => (row.1.name, row.1.result)) observeJob
    (attributedRegistry registry (parent grant) work.attempt) work.attempt
    (prior.toList.foldl restore (initial grant work)) rows
    (fun c => selectedOutputs rules c.name c.job) (build limits rules grant) (fun _ _ => pure ()) s = .ok result t

private theorem Registration.rounds {limits : Array Limit} {rules : Array Rule} {prior rows : SQLite.Rows} {after pairs}
    (done : Registration registry limits rules grant work prior rows s t (.ok (after, pairs))) :
    ∃ parents, Confirmed registry grant s parents t ∧
      Classified limits rules grant work prior rows (parents.map (produced work.attempt)) ∧
      pairs.toList = parents.map fun p => (produced work.attempt p, p.2) := by
  obtain ⟨fold, rounds⟩ := registerRows_returns _ _ _ _ _ _ _ _ _ _ _ done
  obtain ⟨parents, calls, same⟩ := attributed_rounds rounds
  exact ⟨parents, calls, ⟨after, by rw [same, List.map_map] at fold; exact fold⟩, same⟩

/-- Outcome of submitting a page and its registration evidence. This
projection forgets the concrete receipt array when only IO order matters. -/
@[expose] public def AppendResult (journal : SQLite.Journal) (grant : RecordedGrant) (pos : Checkpoint.Position)
    (rows : SQLite.Rows) (terminal : Option (Journal.Terminal IetsJournal.TerminalOutcome))
    (s : World) (result : EST.Out IO.Error IO.RealWorld Unit) : Prop :=
  ∃ evidence, journal.append grant pos rows terminal evidence s = result

/-- The prior read, positive registrations and append are adjacent in IO
order. The append receives exactly the observed frontier, rows and marker. -/
@[expose] public def Appended (journal : SQLite.Journal) (registry : Writer)
    (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) (pos : Checkpoint.Position) (page : Batch) (s t : World) : Prop :=
  ∃ prior u, ∃ pairs : List ParentPair, ∃ v, journal.prior grant page.reports s = .ok prior u ∧
    (∀ row ∈ prior, row.ordinal < pos.next) ∧
    Classified limits rules grant work prior page.reports (pairs.map (produced work.attempt)) ∧
    Confirmed registry grant u pairs v ∧ AppendResult journal grant pos page.reports page.terminal v (.ok () t)

/-- Submit precisely the pairs returned by the registration loop with
the guarded parent inventory for this grant. -/
public def SubmittedAs (sqlite : System.FilePath) (registrations : RegistrationSource)
    (journal : SQLite.Journal) (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior : SQLite.Rows) (pos : Checkpoint.Position)
    (page : Batch) (s t : World) (result : EST.Out IO.Error IO.RealWorld Unit) (evidence : SQLite.Coverage) : Prop :=
  ∃ after pairs, Registration registry limits rules grant work prior page.reports s t (.ok (after, pairs)) ∧
    evidence = coverage registrations sqlite grant pairs ∧ journal.append grant pos page.reports page.terminal evidence t = result

/-- A normal return of the sequential per-grant action. `openRounds` uses
the same prepared renderer but batched registration, not covered by this law. -/
public def Returned (sqlite : System.FilePath) (registrations : RegistrationSource) (store : Store)
    (resolve : String → Option (Endpoint ε)) (journal : SQLite.Journal) (registry : Writer)
    (limits : Array Limit) (config : Config) (grant : RecordedGrant) (s t : World) : Prop :=
  ∃ more, advance sqlite registrations store resolve journal registry (NamedPlacement.encodeOffer limits)
    config grant .sequential s = .ok more t

/-- The actual enrollment check returned normally for the filtered rules. -/
public def Checked (sqlite : System.FilePath) (registrations : RegistrationSource) (grant : RecordedGrant)
    (rules : Array Rule) (s t : World) : Prop :=
  checkSelections sqlite registrations grant rules s = .ok () t

/-- The actual page poll was unknown, empty and unmarked, or led to
a returned append. Even a page with just a marker follows the last branch. -/
@[expose] public def Observation (endpoint : Endpoint ε) (journal : SQLite.Journal)
    (grant : RecordedGrant) (work : Descriptor) (limit : Nat) (s t : World)
    (accepted : Checkpoint.Position → Batch → World → World → Prop) : Prop :=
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
    (grant : RecordedGrant) (work : Descriptor) (pos : Checkpoint.Position) (page : Batch) (s t : World) : Prop :=
  ∃ prior u v, journal.prior grant page.reports s = .ok prior u ∧ (∀ row ∈ prior, row.ordinal < pos.next) ∧
    ∃ evidence, SubmittedAs sqlite registrations journal registry limits rules grant work prior pos page u v (.ok () t) evidence

variable {sqlite : System.FilePath} {registrations : RegistrationSource} {resolve : String → Option (Endpoint ε)}
  {limits : Array Limit} {config : Config}

/-- Invert the private visit at its input and output IO states. An empty
policy finishes separately. A selected producer needs the matching route,
confirmed descriptor and assignment before the consumer reads the journal.
Keep the submission here: `Accepted.appended` gives its ordered calls and
`SubmittedAs.encoded` identifies the very receipts sent to the checkpoint. -/
public theorem returned (done : Returned sqlite registrations store resolve journal registry limits config grant s t) :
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
             simpa [Registration, parent, initial, rulesFor, build] using hreg,
          rfl, by simpa using ‹journal.append _ _ _ _ _ _ = _›⟩⟩⟩⟩
  · simp_all; grind [restore]

/-- Forget the encoded checkpoint evidence, retaining the ordered calls. -/
public theorem Accepted.appended {rules : Array Rule} {pos : Checkpoint.Position} {page : Batch}
    (done : Accepted sqlite registrations journal registry limits rules grant work pos page s t) :
    Appended journal registry limits rules grant work pos page s t := by
  obtain ⟨prior, u, v, previous, bounds, _, after, pairs, registered, rfl, appended⟩ := done
  obtain ⟨_, calls, classified, _⟩ := registered.rounds
  exact ⟨prior, u, _, v, previous, bounds, classified, calls, _, appended⟩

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
    obtain ⟨⟨next, pending⟩, one, tail⟩ := fold
    obtain ⟨_, sel, itemsAt⟩ := Runtime.appendRow_success one
    dsimp only at sel itemsAt
    obtain ⟨_, phase, source, lookup, citedAt⟩ := Runtime.selectRow_success sel
    have tracked : Tracks grant work next (row.report.1.name :: names) := by
      refine ⟨phase, source.trans start.2.1, fun n => ?_⟩
      rw [lookup, Option.or_eq_none_iff, start.2.2]; simp [ne_comm, and_comm]
    rw [ih tracked tail, itemsAt, due, List.append_assoc]; congr 2
    unfold demand; dsimp only at citedAt
    rw [citedAt, start.2.1]
    by_cases seen : row.report.1.name ∈ names
    · simp [start.2.2, seen, Runtime.requests]
    · rw [ite_eq_left ((start.2.2 _).mpr seen), ite_eq_right seen]; cases row.report.1.result <;> rfl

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
public theorem Appended.confirmed {pos : Checkpoint.Position} {page : Batch}
    (done : Appended journal registry limits rules grant work pos page s t) (known : Names)
    (aligned : ∀ prior u, journal.prior grant page.reports s = .ok prior u → (∀ row ∈ prior, row.ordinal < pos.next) →
      ∀ row ∈ page.reports.toList, demand limits rules grant work [] row ≠ [] →
        (row.report.1.name ∈ prior.toList.map (·.report.1.name) ↔ row.report.1.name ∈ known)) :
    ∃ prior u v pairs, journal.prior grant page.reports s = .ok prior u ∧
      Confirmed registry grant u pairs v ∧
      pairs.map (produced work.attempt) = due limits rules grant work known page.reports.toList ∧
      AppendResult journal grant pos page.reports page.terminal v (.ok () t) := by
  obtain ⟨prior, u, _, v, read, bounds, classified, receipts, append⟩ := done
  exact ⟨prior, u, v, _, read, receipts, classified.exact.trans (due_congr (aligned prior u read bounds)), append⟩

/-- Locate a successful registration for a due request, including the
actual evidence bytes and remapped parent identity. -/
public theorem Confirmed.receipt {pairs : List ParentPair} {item : Pending} {producer : Attempt}
    (done : Confirmed registry grant s pairs t) (selected : item ∈ pairs.map (produced producer)) :
    item.origin.attempt = producer ∧ ∃ bytes key u v, item.evidence = .ok bytes ∧
      registry.ensure (rekey grant item bytes) u = .ok (.registered key) v := by
  obtain ⟨p, mem, same⟩ := List.mem_map.mp selected
  obtain ⟨source, built, eq⟩ := produced_request (done.2 p mem) same
  obtain ⟨u, v, _, called, _⟩ := done.1.returned p mem
  exact ⟨source, _, p.2, u, v, built, by rw [eq]; exact called⟩

end Hydra.Controller.NamedEvaluationMaterialization.Visit
