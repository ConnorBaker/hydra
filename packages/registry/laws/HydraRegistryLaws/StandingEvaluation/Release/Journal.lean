module

public import HydraRegistry.StandingEvaluation
public import HydraRegistryLaws.StandingEvaluation.Release
public import HydraIngestion.Remote
public import HydraEvaluationLaws.Remote.Replay
public import HydraEvaluationLaws.Remote.JournalPrefix
public import HydraEvaluationApi.JournalAuthority
import all HydraAuthority.AuthorityPromotion
import all HydraEvaluationLaws.Protocol.EvaluationPages
import all HydraIngestion.Remote
import all HydraRegistry.StandingEvaluation
import all Init.System.IO
import all Init.System.ST
import HydraFoundation.EST
import all HydraRegistryLaws.StandingEvaluation.Release

/-! Recover direct release citations from a completed evaluator cursor.
The retained order and the independent inventory have different roles. -/

namespace Hydra.Controller.StandingEvaluation.Release

open Hydra.Release.Validator Hydra.Evaluator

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
  unfold project at ok
  split at ok
  · rename_i checks
    obtain ⟨done, attempt, source, compared⟩ := checks
    obtain ⟨binding, distinct, preview, unique, covers, jobs⟩ := (matchesInventory_iff ..).mp compared
    cases ok
    refine ⟨done, attempt, source, binding, distinct, ?_, ?_, unique, jobs, rfl, rfl, rfl, rfl, rfl⟩
    · simpa [Function.comp_def] using preview
    · simpa [Function.comp_def] using covers
  · cases ok

/-- Each report returned by polling occupies its original ordinal in the
projection. The successful terminal declares the entire retained length,
even when reads resume from an earlier prefix. -/
public theorem project_positions [DecidableEq R] {s : Seal} {start u rows v}
    (calls : Remote.Poll.Calls start u rows cursor v)
    (ok : project m p inspect direct success cursor = some s) :
    cursor.terminal = some ⟨s.count, success⟩ ∧ s.count = s.reports.length ∧
    ∀ row ∈ rows, s.reports[row.ordinal]? = some (citation m inspect direct row.report) := by
  obtain ⟨done, _, _, _, _, _, _, _, _, _, _, _, count, reports⟩ :=
    project_checked m p inspect direct success cursor ok
  obtain ⟨marker, _, indexed⟩ := (calls.complete_iff done cursor.received.toList).mp rfl
  rw [count, reports]
  refine ⟨?_, ?_, ?_⟩
  · simpa using marker
  · simp
  · intro row mem
    rw [List.getElem?_map, indexed row mem]
    rfl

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
  obtain ⟨_, _, _, _, _, _, _, _, _, cut, attempt, source, count, reports⟩ :=
    project_checked m p inspect direct success cursor ok
  rw [citations_iff]
  simp [Cited, fixed, cut, attempt, source, count, reports, List.getElem?_map, Option.map_eq_some_iff]

namespace Replay

open Remote.PageHistory

local notation "Raw" => Remote.Cursor ByteArray ByteArray ByteArray
local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "State" => AuthorityPromotion.State Entry

private def pull {id : JournalAuthority.Id} (handle : JournalAuthority.Reader id)
    (limit : Nat) (cursor : Raw) : Nat → IO (Option Raw)
  | 0 => pure (some cursor)
  | fuel + 1 => do
    if cursor.outcome.isSome then return some cursor
    let .ok page ← Remote.poll handle.reader cursor limit | return none
    pull handle limit page.cursor fuel

variable {Submission : Type} {id : JournalAuthority.Id}

/-- Reopen the registered attempt at zero on the expected journal.
Page exhaustion cannot qualify a partial cursor. The producer name and
epoch must come from the route independently of the supplied preview. -/
public def readSeal (m : Manifest) (p : Preview ByteArray J)
    (decode : ByteArray → Option (Path × Option J)) (direct : J → String → Option (String × String))
    (success : ByteArray) (encode : Source → ByteArray) (run : JobsetRunRegistry.Run Submission ByteArray)
    (producer : String) (epoch : Nat) (handle : JournalAuthority.Reader id)
    (limit fuel : Nat) : IO (Option Seal) := do
  unless p.cut = (id.val, epoch) ∧ p.attempt.1 = producer ∧
      encode p.source = run.binding do return none
  let some raw ← pull handle limit (.initial run.attempt run.binding) fuel | return none
  unless raw.received.all (fun bytes => (decode bytes).isSome) do return none
  return project m p (fun bytes => (decode bytes).getD ([], none)) direct success raw

variable {run : JobsetRunRegistry.Run Submission ByteArray} {handle : JournalAuthority.Reader id}
    {state : State} {limit fuel : Nat} {s t : Token}

private theorem pulled {cursor last : Raw} {rows : List (Journal.ReportAt ByteArray)} {initial : Token}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u =
      .ok (.page page) v → CoveredPage state page)
    (prior : Reads state (.initial run.attempt run.binding) initial rows cursor s)
    (same : cursor.attempt = run.attempt)
    (read : pull handle limit cursor fuel s = .ok (some last) t) :
    ∃ allRows, Reads state (.initial run.attempt run.binding) initial allRows last t := by
  induction fuel generalizing cursor rows s with
  | zero =>
    rw [pull] at read
    cases read
    exact ⟨_, prior⟩
  | succ fuel ih =>
    rw [pull] at read
    split at read
    · cases read
      exact ⟨_, prior⟩
    rename_i active
    have openCursor : cursor.outcome = none := by simpa using active
    obtain ⟨reply, u, poll, next⟩ := EST.bind_ok.mp read
    cases reply with
    | error => cases next
    | ok page =>
      obtain ⟨_, raw, _, _, _, _, step⟩ := Remote.Poll.observed openCursor poll
      refine ih (.step prior openCursor poll ?_) ?_ next
      · rw [same]
        exact fun p => storage _ _ _ p
      · exact (congrArg Hydra.Protocol.EvaluationPages.Cursor.attempt step).trans same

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
    cases read
    cases done
  | succ n =>
    rw [pull, ite_eq_right (by intro h; cases h)] at read
    obtain ⟨result, u, poll, rest⟩ := EST.bind_ok.mp read
    cases result with
    | error => cases rest
    | ok page =>
      obtain ⟨_, first, got, good, _⟩ := Remote.Poll.observed rfl poll
      obtain ⟨snap, covered, binding, _⟩ := storage _ _ _ _ got
      rw [good.sameAttempt] at covered
      exact ⟨⟨snap, covered, binding.trans good.sameSource, List.nil_prefix⟩, by simp⟩

/-- Successful bounded replay preserves the registered attempt and the
whole order of a served journal at the independently assigned epoch.
The protected prefix contains at least the original begin. The actual
pages and marker must have a storage explanation at the same cut. -/
public theorem complete {p : Preview ByteArray J} {decode : ByteArray → Option (Path × Option J)}
    {success : ByteArray} {encode : Source → ByteArray} {producer : String} {epoch : Nat}
    {snap : Remote.PageHistory.Snapshot} {answer : Seal}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u =
      .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readSeal m p decode direct success encode run producer epoch handle limit fuel s =
      .ok (some answer) t) :
    answer.cut = (id.val, epoch) ∧ epoch = state.writer.epoch ∧
    answer.attempt = (producer, run.attempt.invocation.toNat, run.attempt.number.toNat) ∧
    (m.candidates.lookup answer.attempt).map Prod.fst = some answer.source ∧
    encode answer.source = run.binding ∧ p.binding = run.binding ∧ snap.source = run.binding ∧
    snap.outcome = some success ∧ answer.count = snap.rows.length ∧
    (∀ row ∈ snap.rows, (decode row).isSome) ∧
    matchesInventory p.binding snap.source (names m) (p.jobs.map fun (n, j) => (n, some j))
      (inventory m (fun bytes => (decode bytes).getD ([], none)) snap.rows) ∧
    answer.reports = snap.rows.map (citation m (fun bytes => (decode bytes).getD ([], none)) direct) := by
  unfold readSeal at read
  split at read
  case isFalse => cases read
  rename_i route
  obtain ⟨cut, owner, pin⟩ := route
  obtain ⟨result, u, poll, accept⟩ := EST.bind_ok.mp read
  cases result
  · cases accept
  rename_i raw
  dsimp only at accept
  split at accept
  case isFalse => cases accept
  rename_i valid
  change EST.Out.ok _ _ = _ at accept
  obtain ⟨projected, rfl⟩ := EST.Out.ok.inj accept
  obtain ⟨done, key, candidate, binding, distinct, preview, members, unique, jobs, acut, attempt, source, count, reports⟩ :=
    project_checked m p _ direct success raw projected
  obtain ⟨rows, calls⟩ := pulled storage .start rfl poll
  obtain ⟨trace, identity, original, protectedRows, marker⟩ :=
    calls.replay (firstBinding storage poll done)
      (by simp [CoveredMarker, Remote.Cursor.initial])
  have applied : Served state run.attempt snap := ⟨state, epoch, .refl, served⟩
  have seen : raw.terminal.isSome := by
    cases eq : raw.terminal <;>
      simp [Remote.Cursor.outcome, Remote.Cursor.completedMarker, eq] at done ⊢
  obtain ⟨allRows, terminal⟩ := replay_complete trace protectedRows done (marker seen) applied
  change raw.attempt = run.attempt at identity
  rw [identity] at key
  rw [attempt, source, count, reports, allRows]
  refine ⟨acut.trans cut, served.1, Prod.ext owner key.symm, candidate, pin,
    binding.symm.trans original, (replay_prefix trace protectedRows applied).1, terminal, ?_, ?_, ?_, rfl⟩
  · rw [← allRows]; simp
  · rw [← allRows]
    intro row mem
    obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
    exact Array.all_eq_true.mp valid i inside
  · rw [← allRows, matchesInventory_iff]
    refine ⟨(replay_prefix trace protectedRows applied).1.trans (binding.symm.trans original).symm,
      distinct, ?_, unique, ?_, jobs⟩
    · simpa [Function.comp_def] using preview
    · simpa [Function.comp_def] using members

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
  obtain ⟨_, _, _, _, ⟨answer, got, acut, attempt, source, _, receipts⟩, _⟩ :=
    (Assembly.winners built a rows).mp selected
  rw [got] at read
  obtain ⟨owner, now, key, binding, encoded, _, pin, done, _, _, _, reports⟩ :=
    complete m direct storage served read
  rw [attempt, source] at binding
  rw [source] at encoded
  refine ⟨acut.symm.trans (by rw [owner, now]), attempt.symm.trans key, binding,
    encoded, pin, done, ?_⟩
  intro row member
  have pos := receipts row member
  rw [reports, List.getElem?_map] at pos
  obtain ⟨bytes, atRow, result⟩ := Option.map_eq_some_iff.mp pos
  unfold citation citeOutput at result
  cases parsed : decode bytes with
  | none => simp [parsed] at result
  | some pair =>
    obtain ⟨name, job⟩ := pair
    cases job with
    | none => simp [parsed] at result
    | some j =>
      cases found : m.selection.lookup name with
      | none => simp [parsed, found] at result
      | some output =>
        cases supplied : direct j output with
        | none => simp [parsed, found, supplied] at result
        | some pair =>
          obtain ⟨drv, artifact⟩ := pair
          simp [parsed, found, supplied] at result
          obtain ⟨rfl, rfl, rfl, rfl⟩ := result
          exact ⟨bytes, j, atRow, parsed, found, supplied⟩

end Replay

end Hydra.Controller.StandingEvaluation.Release
