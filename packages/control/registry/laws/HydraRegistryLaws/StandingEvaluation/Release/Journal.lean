module

public import HydraRegistryLaws.StandingEvaluation
public import HydraRegistryLaws.StandingEvaluation.Release
public import HydraIngestion.Remote
public import HydraEvaluationLaws.Remote.Poll
public import HydraEvaluationLaws.Remote.PageHistory
public import HydraEvaluationApi.JournalAuthority
import all HydraAuthority.AuthorityPromotion
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraIngestion.Remote
import all HydraRegistryLaws.StandingEvaluation
public import HydraFoundationProof.WP
import all HydraRegistryLaws.StandingEvaluation.Release
import all HydraRegistryLaws.Execution.ReleaseValidator
import all HydraRegistryLaws.Execution.ReleaseValidator.Joint

/-! Recover direct release citations from a completed evaluator cursor.
The retained order and the independent inventory have different roles. -/

namespace Hydra.Controller.StandingEvaluation.Release

open Hydra.Release.Validator Hydra.Evaluator
open Hydra.WP Std.WP

/-- Expected inputs fixed independently of the journal. The provider binds
the producer to its journal cut and the source to its encoded binding. -/
public structure Preview (S J : Type) where
  /-- Authority and epoch of the retained journal. -/
  cut : String × Nat
  /-- Producer, invocation and retry expected at this journal. -/
  attempt : Attempt
  /-- Expected occurrence, effective inputs and provenance. -/
  source : Source
  /-- Exact source value expected from the cursor. -/
  binding : S
  /-- One complete successful job per selected segmented name, in any order. -/
  jobs : List (Path × J)

variable {S J R O : Type} (m : Manifest) (p : Preview S J)
    (inspect : R → Path × Option J) (direct : J → String → Option (String × String))

/-- Keep an empty position for a diagnostic, an unselected name or an
output lacking a direct derivation and artifact. -/
public def citation (row : R) : Option (Path × String × String × String) :=
  citeOutput m.selection inspect direct row

/-- Check all selected occurrences, including diagnostics. Filtering is only
for the independent inventory comparison. It never assigns ordinals. -/
public def inventory (rows : List R) : List (Path × Option J) :=
  (rows.map inspect).filter fun pair => (names m).contains pair.1

variable [DecidableEq S] [DecidableEq J] [DecidableEq O]
    (success : O) (cursor : Remote.Cursor S R O)

/-- Extract one completed attempt. A failed check supplies no projection.
The caller supplies the interpretation of success and direct outputs. -/
public def project : Option Seal :=
  if cursor.outcome = some success ∧
      (cursor.attempt.invocation.toNat, cursor.attempt.number.toNat) = p.attempt.2 ∧
      ((m.candidates.lookup p.attempt).map Prod.fst) = some p.source ∧
      matchesInventory p.binding cursor.source (names m)
        (p.jobs.map fun (n, j) => (n, some j)) (inventory m inspect cursor.received.toList) then
    some ⟨p.cut, p.attempt, p.source, cursor.received.size,
      orderedOutputs m.selection inspect direct cursor.received.toList⟩
  else none

private structure CheckedWitness {S J R O : Type} [DecidableEq S] [DecidableEq J] [DecidableEq O]
    (m : Manifest) (p : Preview S J) (inspect : R → Path × Option J)
    (direct : J → String → Option (String × String)) (success : O)
    (cursor : Remote.Cursor S R O) (s : Seal) : Prop where
  done : cursor.outcome = some success
  attempt : (cursor.attempt.invocation.toNat, cursor.attempt.number.toNat) = p.attempt.2
  source : (m.candidates.lookup p.attempt).map Prod.fst = some p.source
  binding : cursor.source = p.binding
  distinct : (names m).Nodup
  preview : (p.jobs.map Prod.fst).Nodup
  covers : ∀ n, n ∈ names m ↔ n ∈ p.jobs.map Prod.fst
  unique : ((inventory m inspect cursor.received.toList).map Prod.fst).Nodup
  jobs : ∀ n j, (n, j) ∈ inventory m inspect cursor.received.toList ↔
    (n, j) ∈ p.jobs.map fun (name, job) => (name, some job)
  cut : s.cut = p.cut
  sAttempt : s.attempt = p.attempt
  sSource : s.source = p.source
  count : s.count = cursor.received.size
  reports : s.reports = cursor.received.toList.map (citation m inspect direct)

private theorem projectCheckedWitness {s : Seal}
    (ok : project m p inspect direct success cursor = some s) :
    CheckedWitness m p inspect direct success cursor s := by
  unfold project at ok
  split at ok
  · rename_i checks
    obtain ⟨done, attempt, source, compared⟩ := checks
    obtain ⟨binding, distinct, preview, unique, covers, jobs⟩ := (matchesInventory_iff ..).mp compared
    cases ok
    exact ⟨done, attempt, source, binding, distinct, by simpa [Function.comp_def] using preview,
      by simpa [Function.comp_def] using covers, unique, jobs, rfl, rfl, rfl, rfl, rfl⟩
  · cases ok

/-- A projected seal matches the manifest and independent preview, retaining
every position of the successful cursor, including unselected reports. -/
public theorem project_checked {s : Seal}
    (ok : project m p inspect direct success cursor = some s) :
    cursor.outcome = some success ∧
    (cursor.attempt.invocation.toNat, cursor.attempt.number.toNat) = p.attempt.2 ∧
    (m.candidates.lookup p.attempt).map Prod.fst = some p.source ∧
    cursor.source = p.binding ∧ (names m).Nodup ∧
    (p.jobs.map Prod.fst).Nodup ∧ (∀ n, n ∈ names m ↔ n ∈ p.jobs.map Prod.fst) ∧
    ((inventory m inspect cursor.received.toList).map Prod.fst).Nodup ∧
    (∀ n j, (n, j) ∈ inventory m inspect cursor.received.toList ↔
      (n, j) ∈ p.jobs.map fun (name, job) => (name, some job)) ∧
    s.cut = p.cut ∧ s.attempt = p.attempt ∧ s.source = p.source ∧
    s.count = cursor.received.size ∧ s.reports = cursor.received.toList.map (citation m inspect direct) := by
  have w := projectCheckedWitness m p inspect direct success cursor ok
  exact ⟨w.done, w.attempt, w.source, w.binding, w.distinct, w.preview, w.covers,
    w.unique, w.jobs, w.cut, w.sAttempt, w.sSource, w.count, w.reports⟩

/-- Each report returned by polling occupies its original ordinal in the
projection. The successful terminal declares the entire retained length,
even when reads resume from an earlier prefix. -/
public theorem project_positions [DecidableEq R] {s : Seal} {start u rows v}
    (calls : Remote.Poll.Calls start u rows cursor v)
    (ok : project m p inspect direct success cursor = some s) :
    cursor.terminal = some ⟨s.count, success⟩ ∧ s.count = s.reports.length ∧
    ∀ row ∈ rows, s.reports[row.ordinal]? = some (citation m inspect direct row.report) := by
  have w := projectCheckedWitness m p inspect direct success cursor ok
  obtain ⟨marker, _, indexed⟩ := (calls.complete_iff w.done cursor.received.toList).mp rfl
  rw [w.count, w.reports]
  exact ⟨by simpa using marker, by simp, fun row mem => by simp [indexed row mem, citation]⟩

/-- The existing family check now asks about each original cursor position.
It neither searches for a matching job elsewhere nor follows scan order. -/
public theorem project_citations_iff {s : Seal}
    (ok : project m p inspect direct success cursor = some s)
    (o : Observations) (read : Read) (fixed : read p.attempt = some s)
    (receipts : List (Path × Receipt)) :
    citations o p.cut read p.attempt receipts = some true ↔
      p.source = (o.scan p.attempt).source ∧
      ∀ row ∈ receipts, ∃ report,
        cursor.received.toList[row.2.job.ordinal]? = some report ∧
        citation m inspect direct report =
          some (row.1, row.2.job.derivation, row.2.job.output, row.2.artifact) := by
  have w := projectCheckedWitness m p inspect direct success cursor ok
  rw [citations_iff]
  simp [Cited, fixed, w.cut, w.sAttempt, w.sSource, w.count, w.reports,
    List.getElem?_map, Option.map_eq_some_iff]

namespace Replay

open Remote.PageHistory

local notation "Raw" => Remote.Cursor ByteArray ByteArray ByteArray
local notation "State" => AuthorityPromotion.State Entry

private def pull {id : JournalAuthority.Id} (handle : JournalAuthority.Reader id)
    (limit : Nat) (cursor : Raw) : Nat → IO (Option Raw)
  | 0 => pure (some cursor)
  | fuel + 1 => do
    if cursor.outcome.isSome then return some cursor
    let .ok page ← Remote.poll handle.reader cursor limit | return none
    pull handle limit page.cursor fuel

variable {Submission : Type} {id : JournalAuthority.Id}

private def readWith (check : List ByteArray → Bool) (m : Manifest) (p : Preview ByteArray J)
    (decode : ByteArray → Option (Path × Option J)) (direct : J → String → Option (String × String))
    (success : ByteArray) (encode : Source → ByteArray) (run : JobsetRunRegistry.Run Submission ByteArray)
    (producer : String) (epoch : Nat) (handle : JournalAuthority.Reader id)
    (limit fuel : Nat) : IO (Option Seal) := do
  unless p.cut = (id.val, epoch) ∧ p.attempt.1 = producer ∧
      encode p.source = run.binding do return none
  let some raw ← pull handle limit (.initial run.attempt run.binding) fuel | return none
  unless raw.received.all (fun bytes => (decode bytes).isSome) do return none
  unless check raw.received.toList do return none
  return project m p (fun bytes => (decode bytes).getD ([], none)) direct success raw

/-- Reopen the registered attempt at zero on the expected journal.
Page exhaustion cannot qualify a partial cursor. The producer name and
epoch must come from the route independently of the supplied preview. -/
public def readSeal (m : Manifest) (p : Preview ByteArray J)
    (decode : ByteArray → Option (Path × Option J)) (direct : J → String → Option (String × String))
    (success : ByteArray) (encode : Source → ByteArray) (run : JobsetRunRegistry.Run Submission ByteArray)
    (producer : String) (epoch : Nat) (handle : JournalAuthority.Reader id)
    (limit fuel : Nat) : IO (Option Seal) :=
  readWith (fun _ => true) m p decode direct success encode run producer epoch handle limit fuel

/-- The caller fixes the required discovery names independently of direct
publication, freezes the entire positive preview before capture, then records
the physical order separately. Preview order is immaterial. -/
public structure Inventory (J : Type) where
  /-- Every name requested for discovery, including unselected jobs. -/
  required : List Path
  /-- One positive declaration per requested name, in any order. -/
  jobs : List (Path × J)
  /-- Segmented names retained in physical report order. -/
  order : List Path

private def Inventory.agrees (full : Inventory J) (decode : ByteArray → Option (Path × Option J))
    (rows : List ByteArray) : Bool :=
  let observed := rows.map fun b => (decode b).getD ([], none)
  matchesInventory full.order (observed.map Prod.fst) full.required
    (full.jobs.map fun (n, j) => (n, some j)) observed

/-- Check the full discovery against the very cursor used to extract
selected citations. Unselected positions remain empty in the seal. -/
public def readFull (full : Inventory J) (m : Manifest) (p : Preview ByteArray J)
    (decode : ByteArray → Option (Path × Option J)) (direct : J → String → Option (String × String))
    (success : ByteArray) (encode : Source → ByteArray) (run : JobsetRunRegistry.Run Submission ByteArray)
    (producer : String) (epoch : Nat) (handle : JournalAuthority.Reader id)
    (limit fuel : Nat) : IO (Option Seal) :=
  readWith (full.agrees decode) m p decode direct success encode run producer epoch handle limit fuel

variable {run : JobsetRunRegistry.Run Submission ByteArray} {handle : JournalAuthority.Reader id}
    {state : State} {limit fuel : Nat} {s t : World}

private theorem pull_step {id : JournalAuthority.Id} {handle : JournalAuthority.Reader id}
    {limit : Nat} {cursor last : Raw} {n : Nat} {s t : World}
    (openC : cursor.outcome = none)
    (read : pull handle limit cursor (n + 1) s = .ok (some last) t) :
    ∃ page u, Remote.poll handle.reader cursor limit s = .ok (.ok page) u ∧
      pull handle limit page.cursor n u = .ok (some last) t := by
  simp only [pull, openC, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at read
  apply Triple.of_ok read
  set_option experimental.vcgen true in
  vcgen <;> simp_all

private theorem pulled {cursor last : Raw} {rows : List (Journal.ReportAt ByteArray)} {initial : World}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u =
      .ok (.page page) v → CoveredPage state page)
    (prior : Reads state (.initial run.attempt run.binding) initial rows cursor s)
    (same : cursor.attempt = run.attempt)
    (read : pull handle limit cursor fuel s = .ok (some last) t) :
    ∃ allRows, Reads state (.initial run.attempt run.binding) initial allRows last t := by
  induction fuel generalizing cursor rows s with
  | zero =>
    rw [pull] at read
    apply Triple.of_ok read
    set_option experimental.vcgen true in
    vcgen
    simp_all
    exact ⟨_, prior⟩
  | succ fuel ih =>
    by_cases openC : cursor.outcome.isSome
    · rw [pull, ite_eq_left openC] at read
      apply Triple.of_ok read
      set_option experimental.vcgen true in
      vcgen
      simp_all
      exact ⟨_, prior⟩
    · have openNone : cursor.outcome = none := by simpa using openC
      obtain ⟨page, u, poll, next⟩ := pull_step openNone read
      obtain ⟨_, raw, _, _, _, _, step⟩ := Remote.Poll.observed openNone poll
      exact ih (.step prior openNone poll (same ▸ fun p => storage _ _ _ p))
        ((congrArg Hydra.Protocol.EvaluationPages.Cursor.attempt step).trans same) next

/-- The first successful poll supplies the protected binding for replay.
An empty fuel allowance cannot produce a completed initial cursor. -/
private theorem firstBinding {raw : Raw} {success : ByteArray}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u =
      .ok (.page page) v → CoveredPage state page)
    (read : pull handle limit (.initial run.attempt run.binding) fuel s = .ok (some raw) t)
    (done : raw.outcome = some success) :
    ProtectedReplay state (.initial run.attempt run.binding) [] := by
  cases fuel with
  | zero =>
    rw [pull] at read
    apply Triple.of_ok read
    set_option experimental.vcgen true in
    vcgen
    cases ‹some _ = some _›
    cases done
  | succ n =>
    obtain ⟨page, u, poll, _⟩ := pull_step rfl read
    obtain ⟨_, first, got, good, _⟩ := Remote.Poll.observed rfl poll
    obtain ⟨snap, covered, binding, _⟩ := storage _ _ _ _ got
    rw [good.sameAttempt] at covered
    exact ⟨⟨snap, covered, binding.trans good.sameSource, List.nil_prefix⟩, by simp⟩

private theorem readWith_ok {check : List ByteArray → Bool} {m : Manifest} {p : Preview ByteArray J}
    {decode : ByteArray → Option (Path × Option J)} {direct : J → String → Option (String × String)}
    {success : ByteArray} {encode : Source → ByteArray} {run : JobsetRunRegistry.Run Submission ByteArray}
    {producer : String} {epoch : Nat} {handle : JournalAuthority.Reader id} {limit fuel : Nat}
    {answer : Seal} {s t : World}
    (read : readWith check m p decode direct success encode run producer epoch handle limit fuel s =
      .ok (some answer) t) :
    ∃ raw u, p.cut = (id.val, epoch) ∧ p.attempt.1 = producer ∧ encode p.source = run.binding ∧
      pull handle limit (.initial run.attempt run.binding) fuel s = .ok (some raw) u ∧
      raw.received.all (fun bytes => (decode bytes).isSome) = true ∧
      check raw.received.toList = true ∧
      project m p (fun bytes => (decode bytes).getD ([], none)) direct success raw = some answer ∧
      u = t := by
  unfold readWith at read
  apply Triple.of_ok read
  set_option experimental.vcgen true in
  vcgen <;> simp_all

private theorem readWith_mono {c₁ c₂ : List ByteArray → Bool} {m : Manifest} {p : Preview ByteArray J}
    {decode : ByteArray → Option (Path × Option J)} {direct : J → String → Option (String × String)}
    {success : ByteArray} {encode : Source → ByteArray} {run : JobsetRunRegistry.Run Submission ByteArray}
    {producer : String} {epoch : Nat} {handle : JournalAuthority.Reader id} {limit fuel : Nat}
    {answer : Seal} {s t : World}
    (imp : ∀ xs, c₁ xs = true → c₂ xs = true)
    (read : readWith c₁ m p decode direct success encode run producer epoch handle limit fuel s =
      .ok (some answer) t) :
    readWith c₂ m p decode direct success encode run producer epoch handle limit fuel s =
      .ok (some answer) t := by
  obtain ⟨raw, u, cut, owner, pin, poll, valid, exactRows, projected, rfl⟩ := readWith_ok read
  simp only [readWith, cut, owner, pin, and_self, ↓reduceIte]
  erw [EIO.bind_of_ok _ poll]
  simp [valid, imp _ exactRows, projected, EIO.pure_eq]

private theorem checked (check : List ByteArray → Bool) {p : Preview ByteArray J}
    {decode : ByteArray → Option (Path × Option J)}
    {success : ByteArray} {encode : Source → ByteArray} {producer : String} {epoch : Nat}
    {snap : Remote.PageHistory.Snapshot} {answer : Seal}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u =
      .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readWith check m p decode direct success encode run producer epoch handle limit fuel s =
      .ok (some answer) t) :
    check snap.rows ∧ answer.source = p.source ∧
    answer.cut = (id.val, epoch) ∧ epoch = state.writer.epoch ∧
    answer.attempt = (producer, run.attempt.invocation.toNat, run.attempt.number.toNat) ∧
    (m.candidates.lookup answer.attempt).map Prod.fst = some answer.source ∧
    encode answer.source = run.binding ∧ p.binding = run.binding ∧ snap.source = run.binding ∧
    snap.outcome = some success ∧ answer.count = snap.rows.length ∧
    (∀ row ∈ snap.rows, (decode row).isSome) ∧
    matchesInventory p.binding snap.source (names m) (p.jobs.map fun (n, j) => (n, some j))
      (inventory m (fun bytes => (decode bytes).getD ([], none)) snap.rows) ∧
    answer.reports = snap.rows.map (citation m (fun bytes => (decode bytes).getD ([], none)) direct) := by
  obtain ⟨raw, _, cut, owner, pin, poll, valid, exactRows, projected, rfl⟩ := readWith_ok read
  have cw := projectCheckedWitness m p _ direct success raw projected
  obtain ⟨rows, calls⟩ := pulled storage .start rfl poll
  obtain ⟨trace, identity, original, protectedRows, marker⟩ :=
    calls.replay (firstBinding storage poll cw.done) (by simp [CoveredMarker, Remote.Cursor.initial])
  have applied : Served state run.attempt snap := ⟨state, epoch, .refl, served⟩
  have done := cw.done
  have seen : raw.terminal.isSome := by
    cases eq : raw.terminal <;> simp [Remote.Cursor.outcome, Remote.Cursor.completedMarker, eq] at done ⊢
  obtain ⟨allRows, terminal⟩ := replay_complete trace protectedRows done (marker seen) applied
  have key := cw.attempt
  change raw.attempt = run.attempt at identity
  rw [identity] at key
  rw [cw.sAttempt, cw.sSource, cw.count, cw.reports, allRows]
  refine ⟨allRows ▸ exactRows, rfl, cw.cut.trans cut, served.1, Prod.ext owner key.symm, cw.source, pin,
    cw.binding.symm.trans original, (replay_prefix trace protectedRows applied).1, terminal,
    by rw [← allRows]; simp, fun row mem => ?_, ?_, rfl⟩
  · rw [← allRows] at mem; obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
    exact Array.all_eq_true.mp valid i inside
  · rw [← allRows, matchesInventory_iff]
    exact ⟨(replay_prefix trace protectedRows applied).1.trans (cw.binding.symm.trans original).symm,
      cw.distinct, by simpa [Function.comp_def] using cw.preview, cw.unique,
      by simpa [Function.comp_def] using cw.covers, cw.jobs⟩

public theorem complete {p : Preview ByteArray J} {decode : ByteArray → Option (Path × Option J)}
    {success : ByteArray} {encode : Source → ByteArray} {producer : String} {epoch : Nat}
    {snap : Remote.PageHistory.Snapshot} {answer : Seal}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u = .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readSeal m p decode direct success encode run producer epoch handle limit fuel s = .ok (some answer) t) :
    answer.cut = (id.val, epoch) ∧ epoch = state.writer.epoch ∧
    answer.attempt = (producer, run.attempt.invocation.toNat, run.attempt.number.toNat) ∧
    (m.candidates.lookup answer.attempt).map Prod.fst = some answer.source ∧
    encode answer.source = run.binding ∧ p.binding = run.binding ∧ snap.source = run.binding ∧
    snap.outcome = some success ∧ answer.count = snap.rows.length ∧
    (∀ row ∈ snap.rows, (decode row).isSome) ∧
    matchesInventory p.binding snap.source (names m) (p.jobs.map fun (n, j) => (n, some j))
      (inventory m (fun bytes => (decode bytes).getD ([], none)) snap.rows) ∧
    answer.reports = snap.rows.map (citation m (fun bytes => (decode bytes).getD ([], none)) direct) :=
  (checked m direct (fun _ => true) storage served read).2.2

public theorem full_inventory {full : Inventory J} {p : Preview ByteArray J}
    {decode : ByteArray → Option (Path × Option J)} {success : ByteArray}
    {encode : Source → ByteArray} {producer : String} {epoch : Nat}
    {snap : Remote.PageHistory.Snapshot} {answer : Seal}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u = .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readFull full m p decode direct success encode run producer epoch handle limit fuel s = .ok (some answer) t) :
    readSeal m p decode direct success encode run producer epoch handle limit fuel s = .ok (some answer) t ∧
    full.order.Nodup ∧ full.order.Perm full.required ∧ full.order.Perm (full.jobs.map Prod.fst) ∧
    (∀ (i : Nat) bytes n j, snap.rows[i]? = some bytes → decode bytes = some (n, some j) → full.order[i]? = some n) ∧
    ∀ n j, (n, j) ∈ full.jobs ↔ ∃ (i : Nat) (bytes : ByteArray), full.order[i]? = some n ∧
      snap.rows[i]? = some bytes ∧ decode bytes = some (n, some j) := by
  have agree := (checked m direct (full.agrees decode) storage served read).1
  refine ⟨readWith_mono (fun _ _ => rfl) read, ?_⟩
  unfold Inventory.agrees matchesInventory at agree
  obtain ⟨order, unique, names, jobs⟩ := of_decide_eq_true agree; rw [← order]
  refine ⟨names.symm.nodup unique, names, by simpa [Function.comp_def] using jobs.map Prod.fst,
    fun i bytes n j pos parsed => by simp [List.getElem?_map, pos, parsed], fun n j => ?_⟩
  have mem := jobs.mem_iff (a := (n, some j))
  simp only [List.mem_map, Prod.mk.injEq, Option.some.injEq] at mem
  constructor
  · intro member; obtain ⟨bytes, inside, eq⟩ := mem.mpr ⟨(n, j), member, rfl, rfl⟩
    obtain ⟨i, pos⟩ := List.mem_iff_getElem?.mp inside
    refine ⟨i, bytes, by simp [List.getElem?_map, pos, eq], pos, ?_⟩
    cases h : decode bytes <;> simp_all
  · rintro ⟨i, bytes, _, pos, parsed⟩
    obtain ⟨⟨a, b⟩, inside, rfl, rfl⟩ := mem.mp ⟨bytes, List.mem_of_getElem? pos, by simp [parsed]⟩; exact inside

/-- Compare a complete preview against the original submitted declarations.
Keep the ordered publication selection. Preview jobs may be reordered.
Refuse a submission whose inventory cannot be recovered. -/
public def readAccepted (restore : Submission → Option (Source × List (Path × String) × List (Path × J)))
    (full : Inventory J) (m : Manifest) (p : Preview ByteArray J)
    (decode : ByteArray → Option (Path × Option J)) (direct : J → String → Option (String × String))
    (success : ByteArray) (encode : Source → ByteArray) (run : JobsetRunRegistry.Run Submission ByteArray)
    (producer : String) (epoch : Nat) (handle : JournalAuthority.Reader id)
    (limit fuel : Nat) : IO (Option Seal) := do
  let some (source, selected, jobs) := restore run.request | return none
  unless source = p.source ∧ selected = m.selection ∧ jobs.Perm full.jobs do return none
  readFull full m p decode direct success encode run producer epoch handle limit fuel

open Hydra.Protocol.JobsetRegistration
open Hydra.Protocol.JobsetRegistration.AllocationHistory

/-- A successful read at a served registration cut uses the run originally
accepted at this scope and trigger. Every declaration recovered from that
submission, selected or not, has bytes at the index used by the verifier.
The two authorities must independently justify their reads. -/
public theorem accepted_positions [DecidableEq Submission]
    {restore : Submission → Option (Source × List (Path × String) × List (Path × J))}
    {full : Inventory J} {p : Preview ByteArray J}
    {decode : ByteArray → Option (Path × Option J)} {success : ByteArray}
    {encode : Source → ByteArray} {producer : String} {epoch : Nat}
    {snap : Remote.PageHistory.Snapshot} {answer : Seal}
    {allocation : JobsetRunRegistry.Allocation}
    {log view : List (Service.Command (ByteArray × ByteArray) Submission ByteArray)}
    {before after : AuthorityPromotion.State (Service.Command (ByteArray × ByteArray) Submission ByteArray)}
    {original : JobsetRunRegistry.Run Submission ByteArray} {generation : Nat}
    (stored : (recover allocation log).history (id.val.toUTF8, p.source.1.toUTF8) = some original)
    (covered : log <+: before.protectedLog)
    (steps : Relation.ReflTransGen AuthorityPromotion.State.Step before after)
    (current : after.CanServe generation view)
    (delivered : (recover allocation view).history (id.val.toUTF8, p.source.1.toUTF8) = some run)
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u =
      .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readAccepted restore full m p decode direct success encode run producer epoch handle limit fuel s =
      .ok (some answer) t) :
    run = original ∧
    readFull full m p decode direct success encode original producer epoch handle limit fuel s =
      .ok (some answer) t ∧
    answer.attempt = (producer, original.attempt.invocation.toNat, original.attempt.number.toNat) ∧
    answer.source = p.source ∧ encode p.source = original.binding ∧
    snap.source = original.binding ∧ snap.outcome = some success ∧
    ∃ jobs, restore original.request = some (p.source, m.selection, jobs) ∧ jobs.Perm full.jobs ∧
      full.order.Nodup ∧ full.order.Perm full.required ∧ full.order.Perm (jobs.map Prod.fst) ∧
      ∀ n j, (n, j) ∈ jobs ↔ ∃ bytes, snap.rows[full.order.idxOf n]? = some bytes ∧
        decode bytes = some (n, some j) ∧
        answer.reports[full.order.idxOf n]? =
          some (citation m (fun b => (decode b).getD ([], none)) direct bytes) := by
  have same := Option.some.inj (delivered.symm.trans
    (protected_retry stored covered steps current run.binding).1)
  subst run
  unfold readAccepted at read
  rcases accepted : restore original.request with _ | ⟨source, selected, jobs⟩ <;> rw [accepted] at read
  · apply Triple.of_ok read
    set_option experimental.vcgen true in
    vcgen; all_goals simp_all
  · simp only at read
    split at read
    · rename_i compare
      obtain ⟨rfl, rfl, perm⟩ := compare
      have read' := read
      obtain ⟨_, unique, required, order, indexed, allJobs⟩ := full_inventory m direct storage served read
      obtain ⟨_, fromPreview, _, _, attempt, _, encoded, _, binding, outcome, _, _, _, reports⟩ :=
        checked m direct (full.agrees decode) storage served read
      rw [fromPreview] at encoded
      refine ⟨rfl, read', attempt, fromPreview, encoded, binding, outcome, jobs, rfl, perm, unique, required,
        order.trans (perm.map Prod.fst).symm, fun n j => ?_⟩
      rw [perm.mem_iff, allJobs]
      constructor
      · rintro ⟨i, bytes, found, pos, parsed⟩
        obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp found
        have index : full.order.idxOf n = i := by rw [← eq, unique.idxOf_getElem i bound]
        rw [index]
        exact ⟨bytes, pos, parsed, by rw [reports, List.getElem?_map, pos]; rfl⟩
      · rintro ⟨bytes, pos, parsed, _⟩
        exact ⟨_, bytes, indexed _ _ _ _ pos parsed, pos, parsed⟩
    · apply Triple.of_ok read
      set_option experimental.vcgen true in
      vcgen; all_goals simp_all

/-- Link the winning receipt list to the actual bounded read that supplied
its lookup. Recover the registered source and the original raw report at
every cited ordinal, including across changes of page boundaries. -/
public theorem winner {p : Preview ByteArray J} {decode : ByteArray → Option (Path × Option J)}
    {success : ByteArray} {encode : Source → ByteArray} {producer : String} {epoch : Nat}
    {snap : Remote.PageHistory.Snapshot} {o : Observations} {check : Joint.Check}
    {cut revision : String × Nat} {input : Assembly} {lookup : Read}
    {entries : List (Attempt × List (Path × Receipt))} {a : Attempt} {rows : List (Path × Receipt)}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u =
      .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readSeal m p decode direct success encode run producer epoch handle limit fuel s =
      .ok (lookup a) t)
    (built : Assembly.validate m o check cut lookup revision input = some entries)
    (selected : (a, rows) ∈ entries) :
    cut = (id.val, state.writer.epoch) ∧
    a = (producer, run.attempt.invocation.toNat, run.attempt.number.toNat) ∧
    (m.candidates.lookup a).map Prod.fst = some (o.scan a).source ∧
    encode (o.scan a).source = run.binding ∧ snap.source = run.binding ∧
    snap.outcome = some success ∧
    ∀ row ∈ rows, ∃ bytes job,
      snap.rows[row.2.job.ordinal]? = some bytes ∧ decode bytes = some (row.1, some job) ∧
      m.selection.lookup row.1 = some row.2.job.output ∧
      direct job row.2.job.output = some (row.2.job.derivation, row.2.artifact) := by
  obtain ⟨_, _, _, _, ⟨answer, got, acut, attempt, source, _, receipts⟩, _⟩ := (Assembly.winners built a rows).mp selected
  rw [got] at read
  obtain ⟨owner, now, key, binding, encoded, _, pin, done, _, _, _, reports⟩ := complete m direct storage served read
  rw [attempt, source] at binding; rw [source] at encoded
  refine ⟨acut.symm.trans (by rw [owner, now]), attempt.symm.trans key, binding, encoded, pin, done, fun row member => ?_⟩
  have pos := receipts row member; rw [reports, List.getElem?_map] at pos
  obtain ⟨bytes, atRow, result⟩ := Option.map_eq_some_iff.mp pos
  simp only [citation, citeOutput] at result
  cases parsed : decode bytes with
  | none => simp [parsed] at result
  | some pair =>
    rcases pair with ⟨name, _ | j⟩
    · simp [parsed] at result
    · cases found : m.selection.lookup name with
      | none => simp [parsed, found] at result
      | some output => cases supplied : direct j output with
        | none => simp [parsed, found, supplied] at result
        | some pair => obtain ⟨drv, art⟩ := pair; simp [parsed, found, supplied] at result
                       obtain ⟨rfl, rfl, rfl, rfl⟩ := result; exact ⟨bytes, j, atRow, parsed, found, supplied⟩

public theorem full_winner {full : Inventory J} {p : Preview ByteArray J} {decode : ByteArray → Option (Path × Option J)}
    {success : ByteArray} {encode : Source → ByteArray} {producer : String} {epoch : Nat}
    {snap : Remote.PageHistory.Snapshot} {o : Observations} {check : Joint.Check}
    {cut revision : String × Nat} {input : Assembly} {lookup : Read}
    {entries : List (Attempt × List (Path × Receipt))} {a : Attempt} {rows : List (Path × Receipt)}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u = .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readFull full m p decode direct success encode run producer epoch handle limit fuel s = .ok (lookup a) t)
    (built : Assembly.validate m o check cut lookup revision input = some entries) (selected : (a, rows) ∈ entries) :
    ∀ row ∈ rows, ∃ bytes job, snap.rows[row.2.job.ordinal]? = some bytes ∧ decode bytes = some (row.1, some job) ∧
      full.order[row.2.job.ordinal]? = some row.1 ∧ (row.1, job) ∈ full.jobs ∧
      m.selection.lookup row.1 = some row.2.job.output ∧ direct job row.2.job.output = some (row.2.job.derivation, row.2.artifact) := by
  obtain ⟨_, _, _, _, ⟨answer, got, _⟩, _⟩ := (Assembly.winners built a rows).mp selected
  rw [got] at read; obtain ⟨base, _, _, _, position, allJobs⟩ := full_inventory m direct storage served read
  rw [← got] at base; obtain ⟨_, _, _, _, _, _, cited⟩ := winner m direct storage served base built selected
  intro row member; obtain ⟨bytes, job, pos, parsed, picked⟩ := cited row member
  have name := position _ _ _ _ pos parsed
  exact ⟨bytes, job, pos, parsed, name, (allJobs _ _).mpr ⟨_, bytes, name, pos, parsed⟩, picked⟩

private theorem preview_job {J : Type} [DecidableEq J] {m : Manifest} {p : Preview ByteArray J}
    {decode : ByteArray → Option (Path × Option J)} {snap : Remote.PageHistory.Snapshot}
    {name : Path} {job : J} {bytes : ByteArray} {index : Nat} {output : String}
    (agree : matchesInventory p.binding snap.source (names m) (p.jobs.map fun (n, j) => (n, some j))
      (inventory m (fun bs => (decode bs).getD ([], none)) snap.rows))
    (atRow : snap.rows[index]? = some bytes) (decoded : decode bytes = some (name, some job))
    (selected : m.selection.lookup name = some output) : p.jobs.lookup name = some job := by
  obtain ⟨_, _, distinct, _, _, same⟩ := (matchesInventory_iff ..).mp agree
  have kept : name ∈ names m := by obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp selected; simp [names, eq]
  have hit := (same name (some job)).mp (List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨bytes, List.mem_of_getElem? atRow, by simp [decoded]⟩, by simpa using kept⟩)
  exact Assembly.lookup_member (by simpa [Function.comp_def] using distinct) (by simpa using hit)

public theorem delivered {J M Submission : Type} [DecidableEq J] [DecidableEq M]
    {m : Manifest} {p : Preview ByteArray J} {decode : ByteArray → Option (Path × Option J)}
    {direct : J → String → Option (String × String)} {success : ByteArray} {encode : Source → ByteArray}
    {producer : String} {epoch : Nat} {id : JournalAuthority.Id} {handle : JournalAuthority.Reader id}
    {run : JobsetRunRegistry.Run Submission ByteArray} {state : AuthorityPromotion.State Entry}
    {limit fuel : Nat} {s t : Hydra.WP.World} {snap : Remote.PageHistory.Snapshot} {o : Observations}
    {check : Joint.Check} {cut revision : String × Nat} {input : Assembly} {lookup : Read}
    {entries : List (Attempt × List (Path × Receipt))} {a : Attempt} {rows : List (Path × Receipt)}
    {origin received : List (String × M × List String)} {root : String}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u = .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readSeal m p decode direct success encode run producer epoch handle limit fuel s = .ok (lookup a) t)
    (built : Assembly.validate m o check cut lookup revision input = some entries) (selected : (a, rows) ∈ entries)
    (table : input.receiver.objects = Assembly.objects received)
    (copy : matchesCopy m.destination input.receiver.cut root origin received) :
    cut = (id.val, state.writer.epoch) ∧ a = (producer, run.attempt.invocation.toNat, run.attempt.number.toNat) ∧
    (m.candidates.lookup a).map Prod.fst = some (o.scan a).source ∧ p.binding = run.binding ∧
    encode (o.scan a).source = run.binding ∧ snap.source = run.binding ∧ snap.outcome = some success ∧
    rows.map Prod.fst = names m ∧
    (∀ other ∈ Joint.candidates m o (confirmed o check cut lookup), ((policy m o).expected other.1).2 ≤ ((policy m o).expected a).2) ∧
    input.receiver.cut = m.destination ∧ Assembly.Usable input.receiver rows ∧
    ∀ row ∈ rows, row.2 ∈ input.receipts ∧ ∃ bytes job value deps,
      snap.rows[row.2.job.ordinal]? = some bytes ∧ decode bytes = some (row.1, some job) ∧
      p.jobs.lookup row.1 = some job ∧ m.selection.lookup row.1 = some row.2.job.output ∧
      direct job row.2.job.output = some (row.2.job.derivation, row.2.artifact) ∧
      origin.lookup row.2.artifact = some (value, deps) ∧ received.lookup row.2.artifact = some (value, deps) ∧
      input.receiver.objects.lookup row.2.artifact = some deps := by
  obtain ⟨bound, key, candidate, encoded, source, done, cited⟩ := winner m direct storage served read built selected
  obtain ⟨_, _, _, order, ⟨answer, found, _⟩, _⟩ := (Assembly.winners built a rows).mp selected
  rw [found] at read; obtain ⟨_, _, _, _, _, binding, _, _, _, _, agree, _⟩ := complete m direct storage served read
  obtain ⟨dest, issued, usable⟩ := Assembly.at_receiver built selected
  refine ⟨bound, key, candidate, binding, encoded, source, done, by rw [← order]; simp [Joint.rows, Function.comp_def],
    fun other mem => by rw [(Assembly.observed built).2] at selected
                        exact of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp selected).2 other mem),
    dest, usable, fun row member => ?_⟩
  obtain ⟨bytes, job, pos, parsed, output, decl⟩ := cited row member
  obtain ⟨_, roots, available, _⟩ := (AddressedClosure.usable_iff_exists_closed_subset ..).mp usable
  obtain ⟨value, deps, first, second, refs⟩ := Assembly.metadata table copy (available (roots ⟨row, member, rfl⟩))
  exact ⟨issued row member, bytes, job, value, deps, pos, parsed, preview_job agree pos parsed output,
    output, decl, first, second, refs⟩

end Replay

end Hydra.Controller.StandingEvaluation.Release
