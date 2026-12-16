module

public import HydraQueueLaws.NamedEvaluationMaterialization.History
public import HydraQueueLaws.NamedEvaluationMaterialization.Refinement
public import HydraEvaluationLaws.Remote.Poll
import all HydraEvaluationLaws.Protocol.EvaluationPages

/-! Attribute a confirmed registration to its exact source report before
the checkpoint append. Retain the preceding names, original ordinal and
bytes from the selected worker offer. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork (Descriptor Endpoint)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.ReportMaterialization
open Hydra.Evaluator
open Hydra.Evaluator.Journal (ReportAt)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Row" => ReportAt (Iets.Report × String)

variable {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant} {work : Descriptor}

/-- A registration comes from the first answer at this name. The result
preserves its position even if a later report names the same derivation. -/
public def ReceiptOrigin (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) (seen : List (List String)) (rows : List Row) (intent : SelectedIntent) : Prop :=
  ∃ (before after : List Row) (row : Row) (job : Iets.Job) (path : Option String),
    rows = before ++ row :: after ∧
    row.report.1.result = .ok job ∧ row.report.1.name = intent.origin.name ∧
    intent.origin.name ∉ seen ++ before.map (·.report.1.name) ∧
    intent.origin.selection ∈ selectedOutputs rules intent.origin.name job ∧
    (intent.origin.selection, path) ∈ job.outputs ∧
    intent.origin.attempt = parent grant ∧ intent.ordinal = row.ordinal ∧
    build limits rules grant
      ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩, row.ordinal, intent.origin.name, job⟩
      intent.origin.selection = .ok intent.evidence

private theorem mem_due {rows : List Row} {seen : List (List String)} {item : Item (Except String ByteArray)}
    (mem : item ∈ due limits rules grant work seen rows) :
    ∃ (before after : List Row) (row : Row),
      rows = before ++ row :: after ∧
      item ∈ demand limits rules grant work (seen ++ before.map (·.report.1.name)) row := by
  induction rows generalizing seen with
  | nil => simp [due] at mem
  | cons row rest ih =>
    rcases List.mem_append.mp mem with now | later
    · exact ⟨[], rest, row, rfl, by simpa using now⟩
    · obtain ⟨before, after, x, rfl, active⟩ := ih later
      refine ⟨row :: before, after, x, rfl, ?_⟩
      simpa [demand, or_left_comm] using active

private theorem of_projected {rows : List Row} {seen : List (List String)} {intent : SelectedIntent}
    (mem : intent ∈ (due limits rules grant work seen rows).filterMap (submit grant)) :
    ReceiptOrigin limits rules grant work seen rows intent := by
  obtain ⟨item, dueItem, submitted⟩ := List.mem_filterMap.mp mem
  obtain ⟨before, after, row, split, demandItem⟩ := mem_due dueItem
  by_cases fresh : row.report.1.name ∈ seen ++ before.map (·.report.1.name)
  · simp [demand, fresh] at demandItem
  ·
    cases result : row.report.1.result with
    | error => simp [demand, fresh, result] at demandItem
    | ok job =>
      simp only [demand, fresh, ite_false, result, List.mem_map] at demandItem
      obtain ⟨output, selected, rfl⟩ := demandItem
      have belongs : output ∈ selectedOutputs rules row.report.1.name job := Array.mem_toList_iff.mp selected
      obtain ⟨_, path, declared⟩ := (mem_selectedOutputs_iff ..).mp belongs
      unfold submit at submitted
      simp only [Except.toOption] at submitted
      split at submitted
      · rename_i bytes built
        cases submitted
        exact ⟨before, after, row, job, path, split, result, rfl, fresh, belongs, declared, rfl, rfl, built⟩
      · contradiction

/-- Every confirmed registry answer keeps its position in the original
registration order and names the first eligible report at that position.
This conclusion needs no successful checkpoint append. -/
public theorem Registered.origins {registry : Writer} {prior rows : SQLite.Rows} {s t : Token}
    (phase : Registered registry limits rules grant work prior rows s t) :
    let seen := prior.toList.map (·.report.1.name)
    let expected := (due limits rules grant work seen rows.toList).filterMap (submit grant)
    ∃ pairs, Runtime.Rounds registry (fun _ _ => pure ()) s pairs t ∧
      pairs.map Prod.fst = expected ∧
      ∀ (index : Nat) (intent : SelectedIntent) (key : Key), pairs[index]? = some (intent, key) →
        expected[index]? = some intent ∧ ReceiptOrigin limits rules grant work seen rows.toList intent := by
  intro seen expected
  obtain ⟨pairs, calls, _, order⟩ := phase.receipts
  have exactOrder : pairs.map Prod.fst = expected := order
  refine ⟨pairs, calls, exactOrder, ?_⟩
  intro index intent key found
  have atIndex : expected[index]? = some intent := by
    rw [← exactOrder, List.getElem?_map, found]
    rfl
  exact ⟨atIndex, of_projected (List.mem_of_getElem? atIndex)⟩

/-- The actual page read supplies the row at the cited absolute ordinal.
An authenticated prefix must cover this raw response under the original
grant and producer. Prior answers must account for relevant names in that
prefix. No checkpoint has to acknowledge this page. -/
public theorem ReceiptOrigin.at_poll {ε : Type} {endpoint : Endpoint ε} {pos : SQLite.Position}
    {page : Batch} {limit : Nat} {s t : Token} {seen : List (List String)} {intent : SelectedIntent}
    {prefixRows stream : List Row}
    (origin : ReceiptOrigin limits rules grant work seen page.reports.toList intent)
    (polled : Remote.pollFresh (IetsJournal.reader endpoint.reader) work.attempt work.source
      pos.next pos.terminal limit s = .ok (.ok page) t)
    (frontier : prefixRows.length = pos.next)
    (priorNames : ∀ row ∈ page.reports.toList,
      row.report.1.name ∈ seen ↔ row.report.1.name ∈ prefixRows.map (·.report.1.name))
    (authentic : ∀ raw,
      (IetsJournal.reader endpoint.reader).readPage work.attempt pos.next limit s = .ok (.page raw) t →
        prefixRows ++ raw.reports.toList <+: stream) :
    ∃ (raw : Batch) (row : Row) (index : Nat),
      (IetsJournal.reader endpoint.reader).readPage work.attempt pos.next limit s = .ok (.page raw) t ∧
      raw.reports.toList[index]? = some row ∧
      stream[intent.ordinal]? = some row ∧ intent.ordinal = pos.next + index ∧
      row.report.1.name = intent.origin.name ∧
      ∃ earlier later, stream = earlier ++ row :: later ∧ earlier.length = intent.ordinal ∧
        intent.origin.name ∉ earlier.map (·.report.1.name) := by
  obtain ⟨before, after, row, _, _, sameRows, _, name, fresh, _, _, _, ordinal, _⟩ := origin
  have atRow : page.reports.toList[before.length]? = some row := by
    rw [sameRows, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have bound : before.length < page.reports.size := by
    simpa using (List.getElem?_eq_some_iff.mp atRow).choose
  have ranges := (poll_continuity polled).1
  have ord := congrArg (fun rows : List Nat => rows[before.length]?) ranges
  rw [List.getElem?_map, atRow, List.getElem?_range' bound] at ord
  have atOrdinal : intent.ordinal = pos.next + before.length := by
    exact ordinal.trans (by simpa using ord)
  let cursor : Hydra.Protocol.EvaluationPages.Cursor ByteArray IetsJournal.TerminalOutcome :=
    ⟨work.attempt, work.source, pos.next, pos.terminal⟩
  obtain ⟨_, raw, read, _, corrected⟩ := Remote.Poll.fresh (before := cursor) polled
  have rawRows : raw.reports.toList = before ++ row :: after := by
    simpa [corrected] using sameRows
  have atRaw : raw.reports.toList[before.length]? = some row := by simpa [corrected] using atRow
  obtain ⟨tail, covers⟩ := authentic raw read
  have split : stream = (prefixRows ++ before) ++ row :: (after ++ tail) := by
    rw [← covers, rawRows]
    simp [List.append_assoc]
  have length : (prefixRows ++ before).length = intent.ordinal := by
    simp [atOrdinal, frontier]
  have first : intent.origin.name ∉ (prefixRows ++ before).map (·.report.1.name) := by
    intro earlier
    rw [List.map_append, List.mem_append] at earlier
    apply fresh
    apply List.mem_append.mpr
    refine earlier.imp (fun previous => ?_) id
    have inPage : row ∈ page.reports.toList := List.mem_of_getElem? atRow
    exact name ▸ (priorNames row inPage).mpr (name.symm ▸ previous)
  refine ⟨raw, row, before.length, read, atRaw, ?_, atOrdinal, name, _, _, split, length, first⟩
  rw [split, ← length, List.getElem?_append_right (Nat.le_refl _)]
  simp

end Hydra.Controller.NamedEvaluationMaterialization.Visit
