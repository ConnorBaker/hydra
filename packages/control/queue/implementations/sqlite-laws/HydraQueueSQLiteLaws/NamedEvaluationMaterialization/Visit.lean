module

public import HydraQueueSQLite.NamedEvaluationMaterialization
public import HydraQueueSQLite.NamedEvaluationMaterialization.Journal
public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Runtime
public import HydraAdmission.RemoteEvaluationWork.NamedCapacity
public import HydraEvaluation.IetsInventoryProfile.Binding
import HydraFoundationProof.WP
import HydraFoundationProof.Distinct
import all HydraEvaluationApi.Journal
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.OpenPrefix
import all HydraIngestion.Ingestion
import all HydraIngestion.EvaluationIngestion
import all HydraQueue.ReportMaterialization.Core
import all HydraQueueSQLite.NamedEvaluationMaterialization
import all HydraQueue.NamedEvaluationMaterialization.Codec
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity

/-! What has happened when the named consumer returns normally from one
grant visit? Distinguish a returned append from an idle visit. Reconstruct
the exact registrations before append, using the first answers that the
journal actually returned. Interpreting these calls as durable effects
requires a separate account of storage and authority. -/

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

set_option experimental.vcgen true in
private theorem confirmed_work {w : Descriptor} {assignment}
    (read : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (confirmed : NamedCapacity.confirm store endpoint grant.call s = .ok (.ok (w, assignment)) t) :
    w = work := by
  unfold NamedCapacity.confirm confirmUsing checkedUsing at confirmed
  rw [read] at confirmed
  obtain ⟨val, u, checked, done⟩ := EIO.bind_ok confirmed
  obtain ⟨hval, rfl⟩ := EIO.pure_ok done
  cases val with | error => cases hval | ok val =>
  cases hval
  apply Triple.of_ExceptT_ok checked
  vcgen; simp_all; grind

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
  | push {earlier u t item bytes key}
      (prior : Confirmed registry grant producer s earlier u)
      (source : item.origin.attempt = producer)
      (built : item.evidence = .ok bytes)
      (receipt : registry.ensure (rekey grant item bytes) u = .ok (.registered key) t) :
      Confirmed registry grant producer s (earlier ++ [item]) t

private theorem attempt_eq {a b : Attempt} (h : (a == b) = true) : a = b := by
  cases a; cases b; change ((_ == _) && (_ == _)) = true at h; simp_all

private theorem positive {pairs : List (Pending × Key)} {producer : Attempt}
    (rounds : Rounds (attributedRegistry registry (parent grant) producer) (fun _ _ => pure ())
      s pairs t) :
    Confirmed registry grant producer s (pairs.map Prod.fst) t := by
  induction rounds with
  | nil => exact .nil
  | @push ps u v w item key _ registered returned ih =>
    obtain ⟨_, rfl⟩ := EIO.pure_ok returned
    simp only [attributedRegistry] at registered
    split at registered
    · obtain ⟨bytes, _, output, receipt⟩ := EIO.bind_ok registered
      obtain ⟨built, rfl⟩ := IO.ofExcept_ok output
      exact List.map_append ▸ .push ih (attempt_eq ‹_›) built receipt
    · exact False.elim (EIO.throw_bind_ok_absurd registered)

/-- An empty table for the confirmed grant and journal source. -/
@[expose] public def initial (grant : RecordedGrant) (work : Descriptor) : Table :=
  Ingestion.ReportTable.initial ⟨grant.call, work.source, work.authority⟩

/-- Restore a prior answer for a name on the fresh page. -/
@[expose] public def restore (prior : Table) (row : ReportAt Event) : Table :=
  (prior.offer row.report.1.name row.report.1.result).2

private def fetch (pos : SQLite.Position) (row : ReportAt Event) (table : Table) :
    IO (ForInStep Table) := do
  unless row.ordinal < pos.next do throw (IO.userError "another consumer advanced the report cursor")
  pure (.yield (restore table row))

private theorem restore_exact {pos : SQLite.Position} {prior : SQLite.Rows} {before after : Table}
    (read : forIn prior before (fetch pos) s = .ok after t) :
    (∀ row ∈ prior, row.ordinal < pos.next) ∧ prior.toList.foldl restore before = after ∧ s = t := by
  rw [← Array.forIn_toList] at read; simp only [← Array.mem_toList_iff]
  generalize prior.toList = rows at *
  induction rows generalizing before with
  | nil => rw [List.forIn_nil] at read; obtain ⟨rfl, rfl⟩ := EIO.pure_ok read; simp
  | cons row rows ih =>
    rw [List.forIn_cons] at read
    obtain ⟨_, _, first, rest⟩ := EIO.bind_ok read; unfold fetch at first
    split at first
    · obtain ⟨h, rfl⟩ := EIO.pure_ok first; cases h
      obtain ⟨bounds, rebuilt, eq⟩ := ih rest
      exact ⟨List.forall_mem_cons.mpr ⟨‹_›, bounds⟩, rebuilt, eq⟩
    · exact False.elim (EIO.throw_bind_ok_absurd first)

/-- The queue's own placement and evidence encoder, including its failures. -/
public def build (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant) :
    Citation → String → Except String ByteArray :=
  evidence limits rules grant

/-- The row classifier runs over the restored table with the selected
producer's rules and the original grant's evidence builder. -/
@[expose] public def Classified (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) (prior rows : SQLite.Rows) (items : List Pending) : Prop :=
  ∃ next, rows.toList.foldlM (appendRow (fun row : Event => (row.1.name, row.1.result))
    observeJob work.attempt (fun c : Citation => selectedOutputs rules c.name c.job)
    (build limits rules grant)) (prior.toList.foldl restore (initial grant work), []) =
    some (next, items)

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
  ∃ prior u items v,
    journal.prior grant page.reports s = .ok prior u ∧
    (∀ row ∈ prior, row.ordinal < pos.next) ∧
    Classified limits rules grant work prior page.reports items ∧
    Confirmed registry grant work.attempt u items v ∧
    AppendResult journal grant pos page.reports page.terminal v (.ok () t)

/-- Submit precisely the pairs returned by the registration loop with
the guarded parent inventory for this grant. -/
public def SubmittedAs (sqlite : System.FilePath) (registrations : RegistrationSource)
    (journal : SQLite.Journal) (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior : SQLite.Rows) (pos : SQLite.Position)
    (page : Batch) (s t : World) (result : EST.Out IO.Error IO.RealWorld Unit)
    (evidence : SQLite.Coverage) : Prop :=
  ∃ after pairs,
    Core.registerRows (fun row : Iets.Report × String => (row.1.name, row.1.result)) observeJob
      (attributedRegistry registry (parent grant) work.attempt) work.attempt
      (prior.toList.foldl restore (initial grant work)) page.reports
      (fun c => selectedOutputs rules c.name c.job) (build limits rules grant) (fun _ _ => pure ()) s =
        .ok (.ok (after, pairs)) t ∧
    evidence = coverage registrations sqlite grant pairs ∧
    journal.append grant pos page.reports page.terminal evidence t = result

/-- Keep the registration result bound to the append, hiding its payload. -/
@[expose] public def Submitted (sqlite : System.FilePath) (registrations : RegistrationSource)
    (journal : SQLite.Journal) (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior : SQLite.Rows) (pos : SQLite.Position)
    (page : Batch) (s t : World) (result : EST.Out IO.Error IO.RealWorld Unit) : Prop :=
  ∃ evidence, SubmittedAs sqlite registrations journal registry limits rules grant work prior pos page s t result evidence

/-- A normal return of the actual private action launched per grant by
openRounds. This predicate makes no assertion about scheduling that action. -/
public def Returned (sqlite : System.FilePath) (registrations : RegistrationSource) (store : Store)
    (resolve : String → Option (Endpoint ε)) (journal : SQLite.Journal)
    (registry : Writer) (limits : Array Limit) (config : Config) (grant : RecordedGrant)
    (s t : World) : Prop :=
  ∃ more, advance sqlite registrations store resolve journal registry limits config grant s = .ok more t

/-- The actual enrollment check returned normally for the filtered rules. -/
public def Checked (sqlite : System.FilePath) (registrations : RegistrationSource) (grant : RecordedGrant)
    (rules : Array Rule) (s t : World) : Prop :=
  checkSelections sqlite registrations grant rules s = .ok () t

/-- The actual page poll was unknown, empty and unmarked, or led to
a returned append. Even a page with just a marker follows the last branch. -/
@[expose] public def Observation (endpoint : Endpoint ε) (journal : SQLite.Journal)
    (grant : RecordedGrant) (work : Descriptor)
    (limit : Nat) (s t : World) (accepted : SQLite.Position → Batch → World → World → Prop) : Prop :=
  ∃ pos u result v,
    journal.position grant s = .ok pos u ∧
    Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source
      pos.next pos.terminal limit u = .ok result v ∧
    ((result = .error .unknownAttempt ∧ v = t) ∨
      ∃ page, result = .ok page ∧
        ((page.reports.isEmpty = true ∧ page.terminal = none ∧ v = t) ∨
          ((page.reports.isEmpty && page.terminal.isNone) = false ∧
          accepted pos page v t)))

/-- Observe only the classification and parent calls for the accepted page. -/
@[expose] public def Observed (endpoint : Endpoint ε) (journal : SQLite.Journal) (registry : Writer)
    (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor)
    (limit : Nat) (s t : World) : Prop :=
  Observation endpoint journal grant work limit s t (Appended journal registry limits rules grant work)

/-- Keep the actual registration result passed to the checkpoint. -/
@[expose] public def Accepted (sqlite : System.FilePath) (registrations : RegistrationSource)
    (journal : SQLite.Journal) (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (pos : SQLite.Position) (page : Batch) (s t : World) : Prop :=
  ∃ prior u v, journal.prior grant page.reports s = .ok prior u ∧
    (∀ row ∈ prior, row.ordinal < pos.next) ∧
    Submitted sqlite registrations journal registry limits rules grant work prior pos page u v (.ok () t)

variable {sqlite : System.FilePath} {registrations : RegistrationSource} {resolve : String → Option (Endpoint ε)}
  {limits : Array Limit} {config : Config}

/-- The retained enrollment has an explicit selections array. Record the actual
lookup and preserve every decoded segmented name and output, including repeats. -/
public def SelectionRead (sqlite : System.FilePath) (registrations : RegistrationSource) (grant : RecordedGrant)
    (requested : List (List String × String)) (s t : World) : Prop :=
  ∃ key run text value, ∃ (entries : Array Selection),
    SQLiteJobsetRunRegistry.byInvocationUsing (registrations.read sqlite) grant.call.key.request s =
      .ok (some (key, run)) t ∧
    String.fromUTF8? run.binding = some text ∧
    Lean.Json.parse text = .ok value ∧ Selection.read value = .ok (some entries) ∧
    requested = entries.toList.map fun entry => (entry.name, entry.output)

private def selectionKey (r : Rule) : List String × String := (r.name, r.output)

private theorem distinct_selections (h : validation limits config = .ok ()) :
    ((rulesFor config.selections work).toList.map selectionKey).Nodup := by
  unfold validation at h; dsimp only at h
  split at h
  · rename_i guard
    have d := (List.allDistinct_eq_true_iff_nodup _).mp (Bool.and_eq_true_iff.mp guard).2
    rw [List.Nodup, List.pairwise_map] at d
    rw [rulesFor, Array.toList_filter, List.Nodup, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (d.filter _)
    intro r s hr hs ne same
    have ar := List.mem_filter.mp hr; have as' := List.mem_filter.mp hs
    simp_all [selectionKey]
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
    (opened : openRounds sqlite ledger registrations.path pool store limits maximum batch config resolve a =
      .ok round b)
    (filtered : rules = config.selections.filter (fun r =>
      r.authority == work.authority && r.profile == work.profile))
    (read : SelectionRead sqlite registrations grant requested s u) :
    Checked sqlite registrations grant rules s t ↔
      (rules.toList.map fun r => (r.name, r.output)).Perm requested ∧ u = t := by
  unfold openRounds openRoundsUsing at opened
  obtain ⟨⟨⟩, _, check, _⟩ := EIO.bind_ok opened
  have unique := distinct_selections (work := work) (IO.ofExcept_ok check).1
  change rules = rulesFor config.selections work at filtered; rw [← filtered] at unique
  obtain ⟨_, _, _, _, entries, lookup, utf8, json, parsed, rfl⟩ := read
  change _ ↔ (rules.toList.map selectionKey).Perm _ ∧ _; rw [← selections_match rules entries unique]
  unfold Checked checkSelections
  refine ⟨fun returned => ?_, fun ⟨ok, rfl⟩ => EIO.bind_ok_iff.mpr ⟨_, _, lookup, by
    simp only [verifySelections, utf8, json, bind, Except.bind, parsed]
    rw [ite_eq_left ok]; erw [IO.ofExcept_ok_eq, EIO.pure_eq]⟩⟩
  obtain ⟨_, _, found, done⟩ := EIO.bind_ok returned; rw [lookup] at found; cases found
  obtain ⟨accepted, rfl⟩ := IO.ofExcept_ok done
  simp only [verifySelections, utf8, json, bind, Except.bind, parsed] at accepted
  split at accepted <;> [exact ⟨‹_›, rfl⟩; contradiction]

/-- Invert the private visit at its input and output IO states. An empty
policy finishes separately. A selected producer needs the matching route,
confirmed descriptor and assignment before the consumer reads the journal. -/
public theorem returned_submission
    (done : Returned sqlite registrations store resolve journal registry limits config grant s t) :
    ∃ work rules u,
      NamedCapacity.interpret grant.call.request.descriptor = .ok work ∧
      rules = config.selections.filter (fun rule =>
        rule.authority == work.authority && rule.profile == work.profile) ∧
      Checked sqlite registrations grant rules s u ∧
      ((rules.isEmpty = true ∧ journal.finishUnselected grant u = .ok () t) ∨
        (rules.isEmpty = false ∧ ∃ endpoint v,
          resolve work.authority = some endpoint ∧
          NamedCapacity.confirm store endpoint grant.call u = .ok (.ok (work, grant.assignment)) v ∧
          IetsInventoryProfile.ofBinding work.profileBinding = .ok none ∧
          Observation endpoint journal grant work (config.reportPage.getD 32) v t
            (Accepted sqlite registrations journal registry limits rules grant work))) := by
  obtain ⟨_, done⟩ := done; unfold advance advanceUsing at done
  obtain ⟨work, _, interpreted, next⟩ := EIO.bind_ok done
  obtain ⟨parsed, rfl⟩ := IO.ofExcept_ok interpreted
  obtain ⟨⟨⟩, u, checked, body⟩ := EIO.bind_ok next
  refine ⟨work, rulesFor config.selections work, u, parsed, rfl, checked, ?_⟩
  split at body
  · obtain ⟨⟨⟩, _, finish, ret⟩ := EIO.bind_ok body
    obtain ⟨_, rfl⟩ := EIO.pure_ok ret; exact .inl ⟨‹_›, finish⟩
  · refine .inr ⟨Bool.eq_false_iff.mpr ‹_›, ?_⟩
    cases route : resolve work.authority with
    | none => simp [route, EIO.throw_eq] at body
    | some endpoint =>
      rw [route] at body; obtain ⟨response, v, confirm, reply⟩ := EIO.bind_ok body
      cases response with
      | error => simp [EIO.throw_eq] at reply
      | ok val =>
        obtain ⟨w, assignment⟩ := val
        have eq := confirmed_work parsed confirm; subst w; dsimp only at reply
        split at reply
        · rename_i same; have a : assignment = grant.assignment := eq_of_beq same; subst assignment
          obtain ⟨mode, _, bound, poll⟩ := EIO.bind_ok reply
          obtain ⟨modeEq, rfl⟩ := IO.ofExcept_ok bound
          cases mode with
          | some => exact False.elim (EIO.throw_bind_ok_absurd poll)
          | none =>
            obtain ⟨pos, z, position, reading⟩ := EIO.bind_ok poll
            obtain ⟨seen, p, remote, post⟩ := EIO.bind_ok reading
            refine ⟨endpoint, v, rfl, confirm, modeEq, pos, z, seen, p, position, remote, ?_⟩
            cases seen with
            | error cause =>
              cases cause <;> first
                | (obtain ⟨_, rfl⟩ := EIO.pure_ok post; exact .inl ⟨rfl, rfl⟩)
                | exact False.elim (EIO.throw_bind_ok_absurd post)
            | ok page =>
              obtain ⟨_, _, lifted, proceed⟩ := EIO.bind_ok post
              obtain ⟨rfl, rfl⟩ := EIO.pure_ok lifted
              refine .inr ⟨page, rfl, ?_⟩
              split at proceed
              · rename_i idle; obtain ⟨_, rfl⟩ := EIO.pure_ok proceed
                exact .inl ⟨(Bool.and_eq_true_iff.mp idle).1, by simpa using (Bool.and_eq_true_iff.mp idle).2, rfl⟩
              · refine .inr ⟨Bool.eq_false_iff.mpr ‹_›, ?_⟩
                obtain ⟨prior, a, previous, restoreLoop⟩ := EIO.bind_ok proceed
                obtain ⟨table, _, restored, registering⟩ := EIO.bind_ok restoreLoop
                obtain ⟨bounds, rfl, rfl⟩ := restore_exact (pos := pos) (before := initial grant work) (prior := prior) restored
                obtain ⟨receipt, b, registered, applied⟩ := EIO.bind_ok registering
                cases receipt with
                | error err => cases err <;> simp [EIO.throw_eq] at applied
                | ok val =>
                  obtain ⟨after, pairs⟩ := val; obtain ⟨⟨⟩, _, appended, ret⟩ := EIO.bind_ok applied
                  obtain ⟨_, rfl⟩ := EIO.pure_ok ret
                  exact ⟨prior, a, b, previous, bounds, _, after, pairs, registered, rfl, appended⟩
        · exact False.elim (EIO.throw_bind_ok_absurd reply)

/-- Forget the encoded checkpoint evidence, retaining the ordered calls. -/
public theorem Accepted.appended {rules : Array Rule} {pos : SQLite.Position} {page : Batch}
    (done : Accepted sqlite registrations journal registry limits rules grant work pos page s t) :
    Appended journal registry limits rules grant work pos page s t := by
  obtain ⟨prior, u, v, previous, bounds, _, after, pairs, registered, rfl, appended⟩ := done
  obtain ⟨fold, rounds⟩ := registerRows_returns _ _ _ _ _ _ _ _ _ _ _ registered
  exact ⟨prior, u, _, v, previous, bounds, ⟨after, fold⟩, positive rounds, _, appended⟩

/-- Project the full submission to the registration and checkpoint trace. -/
public theorem returned
    (done : Returned sqlite registrations store resolve journal registry limits config grant s t) :
    ∃ work rules u,
      NamedCapacity.interpret grant.call.request.descriptor = .ok work ∧
      rules = config.selections.filter (fun rule =>
        rule.authority == work.authority && rule.profile == work.profile) ∧
      Checked sqlite registrations grant rules s u ∧
      ((rules.isEmpty = true ∧ journal.finishUnselected grant u = .ok () t) ∨
        (rules.isEmpty = false ∧ ∃ endpoint v,
          resolve work.authority = some endpoint ∧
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
      refine ⟨rfl, source, fun n => ?_⟩
      by_cases same : row.report.1.name = n
      · subst n; simp
      · simp only [Std.HashMap.getElem?_insert, beq_iff_eq, same, ↓reduceIte, domain]; simp [Ne.symm same]
    | some _ =>
      have same : restore table row = table := by
        simp [restore, Ingestion.ReportTable.offer, phase, old, Evaluation.Phase.offerDisposition]; split <;> simp
      rw [same]; refine ⟨phase, source, fun n => ?_⟩
      have present := domain row.report.1.name; rw [old] at present; simp at present; rw [domain]; simp; grind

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
    cases sel : Core.selectRow observeJob work.attempt state
        ⟨row.ordinal, row.report.1.name, row.report.1.result⟩ with
    | error => simp [sel, Except.toOption] at one
    | ok result =>
      obtain ⟨next, cited⟩ := result; simp only [sel, Except.toOption] at one; obtain ⟨rfl, rfl⟩ := one
      have nextTracks : Tracks grant work next (row.report.1.name :: names) := by
        obtain ⟨phase, source, _⟩ := OpenPrefix.advance sel start.1 []
        exact ⟨phase, source.trans start.2.1, fun n => by
          rw [(OpenPrefix.advance sel start.1 n).2.2, start.2.2]; simp [eq_comm, and_comm]⟩
      rw [ih nextTracks tail, due, List.append_assoc]; congr 2
      cases cited with
      | none =>
        by_cases seen : row.report.1.name ∈ names
        · simp [Runtime.requests, demand, seen]
        · have fresh := (start.2.2 _).mpr seen
          simp [Core.selectRow, Ingestion.ReportTable.offer, start.1, fresh, Evaluation.Phase.offerDisposition] at sel
          cases h : row.report.1.result <;> simp_all [Runtime.requests, demand, Except.toOption]
      | some _ =>
        obtain ⟨_, absent, _, good, eq⟩ := (OpenPrefix.cited_iff ..).mp ⟨next, sel⟩
        have fresh := (start.2.2 _).mp absent; simp only at eq fresh good
        simp [Runtime.requests, demand, good, fresh, eq, start.2.1, Core.AcceptedReport.intent]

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
    · by_cases h : demand limits rules grant work [] row = [] <;>
        [simp_all [demand]; simp [demand, aligned row (by simp) h]]
    · exact ih fun x mem ne => by simp only [List.mem_cons, aligned x (List.mem_cons_of_mem _ mem) ne]

/-- Splitting a page leaves the ordered requests unchanged if the second
part remembers the names from the first and keeps the original ordinals. -/
public theorem due_append (known : Names) (first second : List Row) :
    due limits rules grant work known (first ++ second) =
      due limits rules grant work known first ++
        due limits rules grant work (known ++ first.map (·.report.1.name)) second := by
  induction first generalizing known with
  | nil => simp [due]
  | cons row rest ih =>
    rw [List.cons_append, due, due, ih, List.append_assoc]; congr 2
    exact due_congr fun x _ _ => by simp [or_left_comm]

/-- Given agreement with the independent prefix on relevant names, every
request due on this page had a positive underlying registration before
append. The theorem assumes no equality of keys between visits. -/
public theorem Appended.confirmed {pos : SQLite.Position} {page : Batch}
    (done : Appended journal registry limits rules grant work pos page s t)
    (known : Names)
    (aligned : ∀ prior u, journal.prior grant page.reports s = .ok prior u →
      (∀ row ∈ prior, row.ordinal < pos.next) →
      ∀ row ∈ page.reports.toList, demand limits rules grant work [] row ≠ [] →
        (row.report.1.name ∈ prior.toList.map (·.report.1.name) ↔ row.report.1.name ∈ known)) :
    ∃ prior u v, journal.prior grant page.reports s = .ok prior u ∧
      Confirmed registry grant work.attempt u (due limits rules grant work known page.reports.toList) v ∧
      AppendResult journal grant pos page.reports page.terminal v (.ok () t) := by
  obtain ⟨prior, u, items, v, read, bounds, classified, receipts, append⟩ := done
  rw [classified.exact, due_congr (aligned prior u read bounds)] at receipts
  exact ⟨prior, u, v, read, receipts, append⟩

/-- Locate a successful registration for a due request, including the
actual evidence bytes and remapped parent identity. -/
public theorem Confirmed.receipt {items : List Pending} {item : Pending} {producer : Attempt}
    (done : Confirmed registry grant producer s items t) (selected : item ∈ items) :
    item.origin.attempt = producer ∧ ∃ bytes key u v, item.evidence = .ok bytes ∧
      registry.ensure (rekey grant item bytes) u = .ok (.registered key) v := by
  induction done with
  | nil => contradiction
  | push _ source built registered ih =>
    rcases List.mem_append.mp selected with earlier | last
    · exact ih earlier
    · obtain rfl := List.mem_singleton.mp last; exact ⟨source, _, _, _, _, built, registered⟩

/-- At frontier one an invented matching answer at ordinal zero passes
the ordinal bound and suppresses all requests from this selected answer.
An independent prefix without this name would require a registration. -/
public theorem false_prior (event : Event)
    (selected : demand limits rules grant work [] ⟨1, event⟩ ≠ []) :
    (∀ row ∈ (#[⟨0, event⟩] : SQLite.Rows), row.ordinal < 1) ∧
    Classified limits rules grant work #[⟨0, event⟩] #[⟨1, event⟩] [] ∧
    due limits rules grant work [] [⟨1, event⟩] ≠ [] := by
  refine ⟨by simp, ⟨restore (initial grant work) ⟨0, event⟩, ?_⟩, by simpa [due]⟩
  have sel : Core.selectRow observeJob work.attempt (restore (initial grant work) ⟨0, event⟩)
      ⟨1, event.1.name, event.1.result⟩ = .ok (restore (initial grant work) ⟨0, event⟩, none) := by
    simp [restore, initial, Ingestion.ReportTable.initial, Ingestion.ReportTable.offer,
      Core.selectRow, Evaluation.Phase.offerDisposition]
  change appendRow (fun row : Event => (row.1.name, row.1.result)) observeJob work.attempt
    (fun c : Citation => selectedOutputs rules c.name c.job) (build limits rules grant)
    (restore (initial grant work) ⟨0, event⟩, []) ⟨1, event⟩ >>= pure = some _
  simp [appendRow, sel, Except.toOption, Runtime.requests]

/-- Registration opening uses the supplied reservation identity when
validating the queue and constructing the registry transaction guard. -/
public def SourceOpened (sqlite ledger path : System.FilePath) (pool : String) (limits : Array Limit)
    (maximum : UInt64) (lineage : Hydra.Completion.LedgerLineage) (s t : World) : Prop :=
  ∃ source, openSource sqlite ledger path pool limits maximum lineage false s = .ok source t

set_option experimental.vcgen true in
/-- A successful opener took its identity from the reservation authority.
It supplied that same identity to registration verification, the journal
and the scan cursor, with the configured selection bytes at both opens. -/
public theorem round_scope {ledger path pool maximum batch round a b}
    (opened : openRounds sqlite ledger path pool store limits maximum batch config resolve a =
      .ok round b) :
    let policy := (Lean.toJson config.selections).compress.toUTF8
    ∃ lineage s t u journal observe,
      store.authority.lineage = some lineage ∧
      SourceOpened sqlite ledger path pool limits maximum lineage s t ∧
      SQLite.openJournal sqlite ledger ⟨lineage, policy⟩ maximum t = .ok journal u ∧
      DurableQueue.SQLiteCursor.openReportSweep sqlite ledger lineage policy u = .ok observe b := by
  unfold openRounds openRoundsUsing at opened
  apply Triple.of_ok opened
  vcgen; simp_all
  exact ⟨_, _, ⟨_, ‹_›⟩, _, ⟨_, ‹_›⟩, _, ‹_›⟩

end Hydra.Controller.NamedEvaluationMaterialization.Visit
