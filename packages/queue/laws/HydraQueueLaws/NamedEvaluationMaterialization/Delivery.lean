module

public import HydraQueueLaws.NamedEvaluationMaterialization.Visit
public import HydraEvaluationLaws.Remote.Poll
import all HydraEvaluationLaws.Protocol.EvaluationPages

/-! First-page deliveries in the selected branch of a named grant visit. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Evaluator
open Hydra.Protocol.EvaluationPages (Accepts Cursor Message)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome

variable {ε : Type} {s u v t : Token} {endpoint : Endpoint ε} {grant : RecordedGrant}
    {work : Descriptor} {registry : Writer} {journal : SQLite.Journal}
    {limits : Array Limit} {rules : Array Rule} {limit : Nat} {page : Batch}

/-- On the first nonempty unmarked page, the selected consumer can return
normally only after receiving all required registrations and appending the same rows.
The prior-row bound forces an empty lookup even for an abstract journal. -/
public theorem Observed.first_page
    (done : Observed endpoint journal registry limits rules grant work limit s t)
    (start : journal.position grant s = .ok ⟨0, none⟩ u)
    (poll : Remote.pollFresh (IetsJournal.reader endpoint.reader) work.attempt work.source
      0 none limit u = .ok (.ok page) v)
    (fresh : page.reports.isEmpty = false) (unmarked : page.terminal = none) :
    let cursor : Cursor ByteArray IetsJournal.TerminalOutcome := .initial work.attempt work.source
    (IetsJournal.reader endpoint.reader).readPage work.attempt 0 limit u = .ok (.page page) v ∧
      0 < limit ∧ Accepts cursor limit page ∧
      (∃ msg : Message (Iets.Report × String) (.awaiting cursor limit) (.ready (cursor.advance page)),
        msg.response = some (.page page)) ∧
      ∃ a b, journal.prior grant page.reports v = .ok #[] a ∧
        Confirmed registry grant work.attempt a
          (due limits rules grant work [] page.reports.toList) b ∧
        journal.append grant ⟨0, none⟩ page.reports none b = .ok () t := by
  intro cursor
  obtain ⟨pos, _, result, _, position, seen, cases⟩ := done
  rw [start] at position
  cases position
  rw [poll] at seen
  cases seen
  rcases cases with ⟨h, _⟩ | ⟨_, h, idle | ⟨_, applied⟩⟩
  · contradiction
  · cases h
    simp [fresh] at idle
  cases h
  obtain ⟨positive, raw, read, accepted, same⟩ := Remote.Poll.fresh (before := cursor) poll
  have eq : page = raw := same
  subst raw
  have pending : ¬ (cursor.advance page).Drained := by
    simp [Cursor.Drained, Cursor.advance, cursor, Cursor.initial, unmarked]
  refine ⟨read, positive, accepted, ⟨.more _ _ _ accepted pending, rfl⟩, ?_⟩
  obtain ⟨prior, a, items, b, restored, bounds, classified, receipts, append⟩ := applied
  have empty : prior = #[] := by
    obtain ⟨_ | ⟨row, _⟩⟩ := prior
    · rfl
    · exact absurd (bounds row (by simp)) (Nat.not_lt_zero _)
  subst prior
  rw [classified.exact] at receipts
  rw [unmarked] at append
  exact ⟨a, b, restored, receipts, append⟩


/-- A configured output of the first reported job has an actual receipt
under the parent identity, even if the report gave no resolved path. -/
public theorem Observed.first_receipt
    (done : Observed endpoint journal registry limits rules grant work limit s t)
    (start : journal.position grant s = .ok ⟨0, none⟩ u)
    (poll : Remote.pollFresh (IetsJournal.reader endpoint.reader) work.attempt work.source
      0 none limit u = .ok (.ok page) v)
    (unmarked : page.terminal = none)
    {job : Iets.Job} {rule : Rule} {path : Option String} {line rest}
    (first : page.reports.toList = ⟨0, ⟨rule.name, .ok job⟩, line⟩ :: rest)
    (chosen : rule ∈ rules) (output : (rule.output, path) ∈ job.outputs) :
    ∃ bytes key a b,
      build limits rules grant ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩,
        0, rule.name, job⟩ rule.output = .ok bytes ∧
      registry.ensure ⟨⟨parent grant, rule.name, rule.output⟩, 0, bytes⟩ a = .ok (.registered key) b := by
  have fresh : page.reports.isEmpty = false := by
    have h : page.reports.size = rest.length + 1 := by
      simpa using congrArg List.length first
    simp [Array.isEmpty, h]
  obtain ⟨_, _, _, _, _, _, _, confirmed, _⟩ := done.first_page start poll fresh unmarked
  rw [first, due] at confirmed
  have selected := (mem_selectedOutputs_iff rules rule.name job rule.output).mpr
    ⟨⟨rule, chosen, rfl, rfl⟩, path, output⟩
  let item : Item (Except String ByteArray) :=
    ⟨⟨work.attempt, rule.name, rule.output⟩, 0, build limits rules grant
      ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩, 0, rule.name, job⟩ rule.output⟩
  have dueNow : item ∈ demand limits rules grant work [] ⟨0, ⟨rule.name, .ok job⟩, line⟩ := by
    simp only [demand, List.not_mem_nil, ↓reduceIte]
    exact List.mem_map.mpr ⟨rule.output, Array.mem_toList_iff.mpr selected, rfl⟩
  exact (confirmed.receipt (List.mem_append_left _ dueNow)).2

end Hydra.Controller.NamedEvaluationMaterialization.Visit
