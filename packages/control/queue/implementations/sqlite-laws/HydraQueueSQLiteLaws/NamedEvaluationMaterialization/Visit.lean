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

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Writer" => RealizationHandoff.Registry Attempt (List String) String ByteArray
local notation "Event" => Iets.Report × String
local notation "Table" => Ingestion.ReportTable GrantCall ByteArray String Iets.Job Iets.Diagnostic IetsJournal.TerminalOutcome
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Pending" => Item (Except String ByteArray)
local notation "Citation" => Core.AcceptedReport GrantCall ByteArray String Iets.Job

private abbrev Ok {α} (act : IO α) (x : α) (u v : Token) := act u = .ok x v

variable {ε : Type} {s t : Token} {store : Store} {endpoint : Endpoint ε} {grant : RecordedGrant}
    {work : Descriptor} {registry : Writer} {journal : SQLite.Journal}

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] (a : α) (s : Token) :
    IO.ofExcept (Except.ok (ε := ε) a) s = .ok a s := by
  apply Triple.ok_of
  vcgen <;> grind

private theorem io_ofExcept_error {ε α : Type} [ToString ε] {e : ε} {b : α} {s t : Token} :
    IO.ofExcept (Except.error e : Except ε α) s = .ok b t → False := by
  intro h
  apply Triple.of_ok h
  vcgen
  grind

private theorem throw_apply {ε α : Type} (e : ε) (s : Token) :
    (throw e : EIO ε α) s = .error e s := by
  apply Triple.error_of
  vcgen

private theorem throw_bind_ne_ok {ε α β : Type} {e : ε} {f : α → EIO ε β} {b : β} {s t : Token} :
    (throw e >>= f) s = .ok b t → False := by
  intro h
  apply Triple.of_ok h
  vcgen

end

private theorem ofExcept_ok {α} {x : Except String α} {a : α}
    (ok : IO.ofExcept x s = .ok a t) : x = .ok a ∧ s = t := by
  cases x with
  | ok v =>
    rw [io_ofExcept_ok] at ok
    cases ok
    exact ⟨rfl, rfl⟩
  | error e =>
    exact False.elim (io_ofExcept_error ok)

private theorem confirmed_work {w : Descriptor} {assignment}
    (read : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (confirmed : NamedCapacity.confirm store endpoint grant.call s = .ok (.ok (w, assignment)) t) :
    w = work := by
  unfold NamedCapacity.confirm confirmUsing at confirmed
  obtain ⟨x, u, checked, done⟩ := bind_ok.mp confirmed
  cases x with
  | error => cases (EIO.pure_ok done).1
  | ok val =>
    obtain ⟨hdone, rfl⟩ := EIO.pure_ok done
    cases hdone
    unfold checkedUsing at checked
    rw [read] at checked
    dsimp only at checked
    obtain ⟨desc, u1, hdesc, body⟩ := Hydra.WP.ExceptT.bind_ok checked
    obtain ⟨hd, rfl⟩ := EIO.pure_ok hdesc
    cases hd
    cases route : endpoint.check work with
    | none =>
      rw [route] at body
      dsimp only at body
      change (pure (Except.error _) : IO _) s = _ at body
      cases (EIO.pure_ok body).1
    | some ep =>
      rw [route] at body
      dsimp only at body
      split at body
      · obtain ⟨r, _, _, reply⟩ := Hydra.WP.ExceptT.bind_ok body
        split at reply
        · obtain ⟨h, _⟩ := EIO.pure_ok reply
          cases h
          rfl
        · change (pure (Except.error _) : IO _) _ = _ at reply
          cases (EIO.pure_ok reply).1
      · obtain ⟨_, _, hthrow, _⟩ := Hydra.WP.ExceptT.bind_ok body
        change (pure (Except.error _) : IO _) s = _ at hthrow
        cases (EIO.pure_ok hthrow).1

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
    (s : Token) : List Pending → Token → Prop where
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
  obtain ⟨x, y⟩ := a
  obtain ⟨z, w⟩ := b
  change ((x == z) && (y == w)) = true at h
  simp_all

private theorem positive {pairs : List (Pending × Key)} {producer : Attempt}
    (rounds : Rounds (attributedRegistry registry (parent grant) producer) (fun _ _ => pure ())
      s pairs t) :
    Confirmed registry grant producer s (pairs.map Prod.fst) t := by
  induction rounds with
  | nil => exact .nil
  | @push ps u v w item key _ registered returned ih =>
    rw [pure_apply] at returned
    cases returned
    simp only [attributedRegistry] at registered
    split at registered
    · rename_i belongs
      obtain ⟨bytes, start, output, receipt⟩ := bind_ok.mp registered
      obtain ⟨built, rfl⟩ := ofExcept_ok output
      rw [List.map_append]
      exact .push ih (attempt_eq belongs) built receipt
    · exact False.elim (throw_bind_ne_ok registered)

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
  rw [← Array.forIn_toList] at read
  simp only [← Array.mem_toList_iff]
  generalize prior.toList = rows at *
  induction rows generalizing before with
  | nil => rw [List.forIn_nil, pure_apply] at read; cases read; simp
  | cons row rows ih =>
    rw [List.forIn_cons] at read
    obtain ⟨v, u, first, rest⟩ := bind_ok.mp read
    unfold fetch at first
    split at first
    · rename_i bound
      simp only [pure_apply] at first
      cases first
      obtain ⟨bounds, rebuilt, eq⟩ := ih rest
      exact ⟨List.forall_mem_cons.mpr ⟨bound, bounds⟩, rebuilt, eq⟩
    · exact False.elim (throw_bind_ne_ok first)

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
    (s : Token) (result : EST.Out IO.Error IO.RealWorld Unit) : Prop :=
  ∃ evidence, journal.append grant pos rows terminal evidence s = result

/-- The prior read, positive registrations and append are adjacent in IO
order. The append receives exactly the observed frontier, rows and marker. -/
@[expose] public def Appended (journal : SQLite.Journal) (registry : Writer)
    (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) (pos : SQLite.Position) (page : Batch) (s t : Token) : Prop :=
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
    (page : Batch) (s t : Token) (result : EST.Out IO.Error IO.RealWorld Unit)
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
    (page : Batch) (s t : Token) (result : EST.Out IO.Error IO.RealWorld Unit) : Prop :=
  ∃ evidence, SubmittedAs sqlite registrations journal registry limits rules grant work prior pos page s t result evidence

/-- A normal return of the actual private action launched per grant by
openRounds. This predicate makes no assertion about scheduling that action. -/
public def Returned (sqlite : System.FilePath) (registrations : RegistrationSource) (store : Store)
    (resolve : String → Option (Endpoint ε)) (journal : SQLite.Journal)
    (registry : Writer) (limits : Array Limit) (config : Config) (grant : RecordedGrant)
    (s t : Token) : Prop :=
  ∃ more, advance sqlite registrations store resolve journal registry limits config grant s = .ok more t

/-- The actual enrollment check returned normally for the filtered rules. -/
public def Checked (sqlite : System.FilePath) (registrations : RegistrationSource) (grant : RecordedGrant)
    (rules : Array Rule) (s t : Token) : Prop :=
  checkSelections sqlite registrations grant rules s = .ok () t

/-- The actual page poll was unknown, empty and unmarked, or led to
a returned append. Even a page with just a marker follows the last branch. -/
@[expose] public def Observation (endpoint : Endpoint ε) (journal : SQLite.Journal)
    (grant : RecordedGrant) (work : Descriptor)
    (limit : Nat) (s t : Token) (accepted : SQLite.Position → Batch → Token → Token → Prop) : Prop :=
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
    (limit : Nat) (s t : Token) : Prop :=
  Observation endpoint journal grant work limit s t (Appended journal registry limits rules grant work)

/-- Keep the actual registration result passed to the checkpoint. -/
@[expose] public def Accepted (sqlite : System.FilePath) (registrations : RegistrationSource)
    (journal : SQLite.Journal) (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (pos : SQLite.Position) (page : Batch) (s t : Token) : Prop :=
  ∃ prior u v, journal.prior grant page.reports s = .ok prior u ∧
    (∀ row ∈ prior, row.ordinal < pos.next) ∧
    Submitted sqlite registrations journal registry limits rules grant work prior pos page u v (.ok () t)

variable {sqlite : System.FilePath} {registrations : RegistrationSource} {resolve : String → Option (Endpoint ε)}
  {limits : Array Limit} {config : Config}

/-- The retained enrollment has an explicit selections array. Record the actual
lookup and preserve every decoded segmented name and output, including repeats. -/
public def SelectionRead (sqlite : System.FilePath) (registrations : RegistrationSource) (grant : RecordedGrant)
    (requested : List (List String × String)) (s t : Token) : Prop :=
  ∃ key run text value, ∃ (entries : Array Selection),
    SQLiteJobsetRunRegistry.byInvocationUsing (registrations.read sqlite) grant.call.key.request s =
      .ok (some (key, run)) t ∧
    String.fromUTF8? run.binding = some text ∧
    Lean.Json.parse text = .ok value ∧ Selection.read value = .ok (some entries) ∧
    requested = entries.toList.map fun entry => (entry.name, entry.output)

private def selectionKey (r : Rule) : List String × String := (r.name, r.output)

private theorem distinct_selections (h : validation limits config = .ok ()) :
    ((rulesFor config.selections work).toList.map selectionKey).Nodup := by
  unfold validation at h
  simp only at h
  split at h
  · rename_i guard
    have d := (List.allDistinct_eq_true_iff_nodup _).mp (Bool.and_eq_true_iff.mp guard).2
    unfold rulesFor
    rw [Array.toList_filter]
    unfold List.Nodup at *
    rw [List.pairwise_map] at d ⊢
    apply List.Pairwise.imp_of_mem _ (d.filter _)
    intro r s hr hs ne same
    have ar := List.mem_filter.mp hr
    have as' := List.mem_filter.mp hs
    simp [selectionKey] at ar as' same
    exact ne (by simp [ar, as', same])
  · cases h

private theorem selections_match (rules : Array Rule) (entries : Array Selection)
    (unique : (rules.toList.map selectionKey).Nodup) :
    (entries.size == rules.size &&
      rules.all fun r => entries.contains ⟨r.name, r.output⟩) = true ↔
      (rules.toList.map selectionKey).Perm (entries.toList.map fun e => (e.name, e.output)) := by
  have contains (r : Rule) : entries.contains ⟨r.name, r.output⟩ = true ↔
      selectionKey r ∈ entries.toList.map fun e => (e.name, e.output) := by
    rw [Array.contains_iff_exists_mem_beq, List.mem_map]
    apply exists_congr
    rintro ⟨n, o⟩
    change _ ∧ (r.name == n && r.output == o) = true ↔ _
    simp only [selectionKey, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq, Array.mem_toList_iff]
    simp [eq_comm]
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', contains]
  constructor
  · rintro ⟨len, all⟩
    apply List.Subperm.perm_of_length_le
    · apply List.subperm_of_subset unique
      intro x m
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp m
      exact all r (Array.mem_toList_iff.mp hr)
    · simp [len]
  · intro p
    refine ⟨by simpa using p.length_eq.symm, fun r hr => ?_⟩
    exact p.subset (List.mem_map.mpr ⟨r, Array.mem_toList_iff.mpr hr, rfl⟩)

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
  obtain ⟨⟨⟩, _, check, _⟩ := bind_ok.mp opened
  have unique := distinct_selections (work := work) (ofExcept_ok check).1
  change rules = rulesFor config.selections work at filtered
  rw [← filtered] at unique
  obtain ⟨_, _, _, _, entries, lookup, utf8, json, parsed, rfl⟩ := read
  change _ ↔ (rules.toList.map selectionKey).Perm _ ∧ _
  rw [← selections_match rules entries unique]
  unfold Checked checkSelections
  constructor
  · intro returned
    obtain ⟨_, _, found, done⟩ := bind_ok.mp returned
    rw [lookup] at found
    cases found
    obtain ⟨accepted, rfl⟩ := ofExcept_ok done
    simp only [verifySelections, utf8, json] at accepted
    simp only [bind, Except.bind, parsed] at accepted
    split at accepted
    · exact ⟨by assumption, rfl⟩
    · contradiction
  · rintro ⟨ok, rfl⟩
    refine bind_ok.mpr ⟨_, _, lookup, ?_⟩
    simp only [verifySelections, utf8, json]
    simp only [bind, Except.bind, parsed]
    rw [ite_eq_left ok]
    erw [io_ofExcept_ok]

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
  obtain ⟨_, done⟩ := done
  unfold advance advanceUsing at done
  obtain ⟨work, _, interpreted, next⟩ := bind_ok.mp done
  obtain ⟨parsed, rfl⟩ := ofExcept_ok interpreted
  obtain ⟨⟨⟩, u, checked, body⟩ := bind_ok.mp next
  let rules := rulesFor config.selections work
  refine ⟨work, rules, u, parsed, rfl, checked, ?_⟩
  split at body
  · rename_i empty
    obtain ⟨⟨⟩, _, finish, ret⟩ := bind_ok.mp body
    rw [pure_apply] at ret
    cases ret
    exact .inl ⟨empty, finish⟩
  · rename_i active
    refine .inr ⟨Bool.eq_false_iff.mpr active, ?_⟩
    cases route : resolve work.authority with
    | none => rw [route] at body; dsimp only at body; rw [throw_apply] at body; cases body
    | some endpoint =>
      rw [route] at body
      obtain ⟨response, v, confirm, reply⟩ := bind_ok.mp body
      cases response with
      | error => dsimp only at reply; rw [throw_apply] at reply; cases reply
      | ok val =>
        obtain ⟨w, assignment⟩ := val
        have eq := confirmed_work parsed confirm
        subst w
        simp only at reply
        split at reply
        case isFalse => exact False.elim (throw_bind_ne_ok reply)
        rename_i same
        have a : assignment = grant.assignment := eq_of_beq same
        subst assignment
        obtain ⟨mode, _, bound, poll⟩ := bind_ok.mp reply
        obtain ⟨modeEq, rfl⟩ := ofExcept_ok bound
        cases mode with
        | some => exact False.elim (throw_bind_ne_ok poll)
        | none =>
          refine ⟨endpoint, v, rfl, confirm, modeEq, ?_⟩
          obtain ⟨pos, z, position, reading⟩ := bind_ok.mp poll
          obtain ⟨seen, p, remote, post⟩ := bind_ok.mp reading
          refine ⟨pos, z, seen, p, position, remote, ?_⟩
          cases seen with
          | error cause =>
            cases cause <;> (dsimp only at post; first
              | (rw [pure_apply] at post; cases post; exact .inl ⟨rfl, rfl⟩)
              | exact False.elim (throw_bind_ne_ok post))
          | ok page =>
            obtain ⟨_, _, lifted, proceed⟩ := bind_ok.mp post
            rw [pure_apply] at lifted
            cases lifted
            refine .inr ⟨page, rfl, ?_⟩
            split at proceed
            · rename_i idle
              rw [pure_apply] at proceed
              cases proceed
              exact .inl ⟨(Bool.and_eq_true_iff.mp idle).1, by simpa using (Bool.and_eq_true_iff.mp idle).2, rfl⟩
            · rename_i changed
              refine .inr ⟨Bool.eq_false_iff.mpr changed, ?_⟩
              obtain ⟨prior, a, previous, restoreLoop⟩ := bind_ok.mp proceed
              obtain ⟨table, _, restored, registering⟩ := bind_ok.mp restoreLoop
              obtain ⟨bounds, rfl, rfl⟩ := restore_exact
                (pos := pos) (before := initial grant work) (prior := prior) restored
              obtain ⟨receipt, b, registered, applied⟩ := bind_ok.mp registering
              cases receipt with
              | error err => cases err <;> (dsimp only at applied; rw [throw_apply] at applied; cases applied)
              | ok val =>
                obtain ⟨after, pairs⟩ := val
                obtain ⟨⟨⟩, _, appended, ret⟩ := bind_ok.mp applied
                rw [pure_apply] at ret
                cases ret
                exact ⟨prior, a, b, previous, bounds, _, after, pairs, registered, rfl, appended⟩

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
  obtain ⟨work, rules, u, parsed, filtered, checked, path⟩ := returned_submission done
  refine ⟨_, _, _, parsed, filtered, checked, ?_⟩
  rcases path with idle | ⟨active, route, v, resolved, confirmed, ordinary, pos, a, result, b,
      frontier, poll, seen⟩
  · exact .inl idle
  refine .inr ⟨active, route, v, resolved, confirmed, ordinary, pos, a, result, b, frontier, poll, ?_⟩
  rcases seen with unknown | ⟨page, polled, pageResult⟩
  · exact .inl unknown
  exact .inr ⟨page, polled, pageResult.imp_right (fun h => ⟨h.1, h.2.appended⟩)⟩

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
      refine ⟨rfl, source, ?_⟩
      intro n
      by_cases same : row.report.1.name = n
      · subst n; simp
      · simp only [Std.HashMap.getElem?_insert, beq_iff_eq, same, ↓reduceIte, domain]
        simp [Ne.symm same]
    | some prev =>
      have same : restore table row = table := by
        simp [restore, Ingestion.ReportTable.offer, phase, old, Evaluation.Phase.offerDisposition]
        split <;> simp
      rw [same]
      refine ⟨phase, source, ?_⟩
      intro n
      rw [domain]
      have present := domain row.report.1.name
      rw [old] at present
      simp at present
      simp
      grind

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
    obtain ⟨⟨table, pending⟩, one, tail⟩ := fold
    unfold appendRow at one
    cases sel : Core.selectRow observeJob work.attempt state
        ⟨row.ordinal, row.report.1.name, row.report.1.result⟩ with
    | error => simp [sel, Except.toOption] at one
    | ok result =>
      obtain ⟨next, cited⟩ := result
      simp [sel, Except.toOption] at one
      obtain ⟨rfl, rfl⟩ := one
      have nextTracks : Tracks grant work next (row.report.1.name :: names) := by
        obtain ⟨phase, source, _⟩ := OpenPrefix.advance sel start.1 []
        refine ⟨phase, source.trans start.2.1, fun n => ?_⟩
        rw [(OpenPrefix.advance sel start.1 n).2.2, start.2.2]
        simp [eq_comm, and_comm]
      rw [ih nextTracks tail, due, List.append_assoc]
      congr 2
      cases cited with
      | none =>
        by_cases seen : row.report.1.name ∈ names
        · simp [Runtime.requests, demand, seen]
        · have fresh := (start.2.2 _).mpr seen
          simp [Core.selectRow, Ingestion.ReportTable.offer, start.1, fresh,
            Evaluation.Phase.offerDisposition] at sel
          cases h : row.report.1.result <;> simp_all [Runtime.requests, demand, Except.toOption]
      | some citation =>
        obtain ⟨_, absent, job, good, eq⟩ := (OpenPrefix.cited_iff ..).mp ⟨next, sel⟩
        have fresh := (start.2.2 _).mp absent
        simp only at eq fresh good
        simp [Runtime.requests, demand, good, fresh, eq, start.2.1, Core.AcceptedReport.intent]

/-- On successful classification only prior name membership determines
which fresh rows contribute requests. Conflicting answers can still prevent
classification from succeeding. -/
public theorem Classified.exact {prior rows : SQLite.Rows} {items : List Pending}
    (read : Classified limits rules grant work prior rows items) :
    items = due limits rules grant work (prior.toList.map (·.report.1.name)) rows.toList := by
  obtain ⟨_, fold⟩ := read
  simpa using folded_due (restored _) fold

private theorem demand_when {names : Names} {row : Row} :
    demand limits rules grant work names row =
    if row.report.1.name ∈ names then [] else demand limits rules grant work [] row := by
  simp [demand]

/-- Agreement on names capable of contributing requests on this page
suffices. Neither the order of prior rows nor unrelated names matter. -/
public theorem due_congr {seen known : Names} {rows : List Row}
    (aligned : ∀ row ∈ rows, demand limits rules grant work [] row ≠ [] →
      (row.report.1.name ∈ seen ↔ row.report.1.name ∈ known)) :
    due limits rules grant work seen rows = due limits rules grant work known rows := by
  induction rows generalizing seen known with
  | nil => rfl
  | cons row rows ih =>
    rw [due, due, demand_when, demand_when (names := known)]
    congr 1
    · by_cases h : demand limits rules grant work [] row = []
      · simp [h]
      · simp only [aligned row (by simp) h]
    · apply ih
      intro x mem nonempty
      simp only [List.mem_cons, aligned x (List.mem_cons_of_mem _ mem) nonempty]

/-- Splitting a page leaves the ordered requests unchanged if the second
part remembers the names from the first and keeps the original ordinals. -/
public theorem due_append (known : Names) (first second : List Row) :
    due limits rules grant work known (first ++ second) =
      due limits rules grant work known first ++
        due limits rules grant work (known ++ first.map (·.report.1.name)) second := by
  induction first generalizing known with
  | nil => simp [due]
  | cons row rest ih =>
    rw [List.cons_append, due, due, ih, List.append_assoc]
    congr 2
    apply due_congr
    intro x _ _
    simp [or_left_comm]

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
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨source, _, _, _, _, built, registered⟩

/-- At frontier one an invented matching answer at ordinal zero passes
the ordinal bound and suppresses all requests from this selected answer.
An independent prefix without this name would require a registration. -/
public theorem false_prior (event : Event)
    (selected : demand limits rules grant work [] ⟨1, event⟩ ≠ []) :
    (∀ row ∈ (#[⟨0, event⟩] : SQLite.Rows), row.ordinal < 1) ∧
    Classified limits rules grant work #[⟨0, event⟩] #[⟨1, event⟩] [] ∧
    due limits rules grant work [] [⟨1, event⟩] ≠ [] := by
  refine ⟨by simp, ?_, by simpa [due]⟩
  let prior := restore (initial grant work) ⟨0, event⟩
  refine ⟨prior, ?_⟩
  have sel : Core.selectRow observeJob work.attempt prior
      ⟨1, event.1.name, event.1.result⟩ = .ok (prior, none) := by
    simp [prior, restore, initial, Ingestion.ReportTable.initial, Ingestion.ReportTable.offer,
      Core.selectRow, Evaluation.Phase.offerDisposition]
  change appendRow (fun row : Event => (row.1.name, row.1.result))
    observeJob work.attempt (fun c : Citation => selectedOutputs rules c.name c.job)
      (build limits rules grant) (prior, []) ⟨1, event⟩ >>= pure = some (prior, [])
  simp [appendRow, sel, Except.toOption, Runtime.requests]

/-- Registration opening uses the supplied reservation identity when
validating the queue and constructing the registry transaction guard. -/
public def SourceOpened (sqlite ledger path : System.FilePath) (pool : String) (limits : Array Limit)
    (maximum : UInt64) (lineage : Hydra.Completion.LedgerLineage) (s t : Token) : Prop :=
  ∃ source, openSource sqlite ledger path pool limits maximum lineage false s = .ok source t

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
  obtain ⟨_, _, _, rest⟩ := bind_ok.mp opened
  split at rest
  case isFalse => exact False.elim (throw_bind_ne_ok rest)
  split at rest
  case h_2 =>
    split at rest <;>
      (dsimp only at rest; first | exact False.elim (throw_bind_ne_ok rest) | (rw [throw_apply] at rest; cases rest))
  rename_i lineage pinned
  split at rest
  case isFalse => exact False.elim (throw_bind_ne_ok rest)
  obtain ⟨source, t, check, rest⟩ := bind_ok.mp rest
  obtain ⟨journal, u, loaded, rest⟩ := bind_ok.mp rest
  obtain ⟨observe, v, cursor, done⟩ := bind_ok.mp rest
  rw [pure_apply] at done
  cases done
  exact ⟨lineage, _, t, u, journal, observe, pinned, ⟨source, check⟩, loaded, cursor⟩

end Hydra.Controller.NamedEvaluationMaterialization.Visit
