module

public import HydraQueue.NamedEvaluationMaterialization.Checkpoint
public import HydraQueue.NamedEvaluationMaterialization.Codec
public import HydraCompletionApi.ResourceReservation.Json
import all HydraQueue.NamedEvaluationMaterialization.Checkpoint
import HydraFoundation.Hex

/-! Propose one selected child immediately after a verified replacement
prefix. The registration identity follows the parent request. Evidence
identifies the actual producer. This comparison grants no authority. -/

public section

namespace Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)
open Lean (toJson)

/-- Parse the complete original report line, returning the line unchanged. -/
abbrev Decode := ByteArray → Except String (Iets.Report × String)

/-- A producer observation and its submission under the parent identity. -/
structure Proposal where
  /-- Attribution before changing the registration origin. -/
  producer : SelectedIntent
  /-- Exact request to submit if the authority accepts this selection. -/
  registered : SelectedIntent

/-- A single invocation and generation name the registration across attempts. -/
def parent (original : Grant) : Journal.Attempt :=
  ⟨original.call.key.request, original.call.key.generation⟩

/-- Change only the registration attempt. Never rewrite the report citation. -/
def rekey (original : Grant) (item : SelectedIntent) : SelectedIntent :=
  {item with origin.attempt := parent original}

/-- Reconstruct the conditional comparison from the old charge vector. The
adapter must independently check the retained grant pair and transfer. -/
def paired (rule : Rule) (original : Grant) (successor : GrantCall)
    (old work : Descriptor) : Bool :=
  decide (old.attempt = parent original ∧ old.requiresAuthority = true ∧
    old.authority = rule.authority ∧ old.profile = rule.profile ∧
    old.authority ≠ work.authority ∧ work.reportKind = .ordinary ∧
    successor.key = original.call.key ∧ successor.request.expected = some 0 ∧
    successor.request.claimant = original.call.request.claimant) &&
  NamedEvaluationConsumer.validReplacement old work original.call.operation successor.operation work.authority &&
  ((ResourceReservation.Binding.decode original.call.request.descriptor >>= fun binding =>
    ResourceReservation.Binding.encode {binding with work := work.encode}).toOption ==
    some successor.request.descriptor)

private def decoded (decode : Decode) (page : Page) : Bool :=
  page.reports.all fun row => decide ((decode row.report.2.toUTF8).toOption = some row.report)

/-- Validate a retained or compared prefix starting at ordinal zero, allowing
an empty open prefix (`frontier = 0`). -/
def prefixValid (p : Page) (work : Descriptor) : Bool :=
  decide (p.attempt = work.attempt ∧ p.source = work.source ∧ p.start = 0 ∧
    p.reports.toList.map (·.ordinal) = List.range' 0 p.reports.size) &&
  (⟨p.reports.size, p.terminal⟩ : Position).valid

/-- Both prefixes begin at zero and the retained prefix agrees byte for byte
with the start of the compared prefix. The new page continues only the
successor's marker and carries exactly one answer. -/
def extendsPrefix (decode : Decode) (rule : Rule) (old work : Descriptor)
    (retained compared suffix : Page) : Bool :=
  let before : Range := ⟨⟨0, none⟩, retained⟩
  let seen : Range := ⟨⟨0, none⟩, compared⟩
  let after : Range := ⟨seen.after, suffix⟩
  prefixValid retained old && prefixValid compared work && after.valid work &&
    decoded decode retained && decoded decode compared && decoded decode suffix &&
    decide (retained.terminal = none ∧ retained.reports.size ≤ compared.reports.size ∧
      before.rows = seen.rows.take retained.reports.size ∧
      (∀ row ∈ compared.reports, row.report.1.name ≠ rule.name) ∧
      suffix.reports.size = 1) &&
    suffix.terminal.all (fun marker => decide (marker.outcome = .completed))

local notation "Row" => Journal.ReportAt (Iets.Report × String)

/-- Cite the successor's actual operation, assignment, source and raw
line. Keep the original binding and grant as separate bridge evidence. -/
def citation (render : Render) (policy : ByteArray) (rule : Rule)
    (original : Grant) (successor : GrantCall) (work : Descriptor) (row : Row)
    (job : Iets.Job) : Except String ByteArray := do
  let report : ReportMaterialization.AcceptedReport GrantCall ByteArray String :=
    ⟨work.attempt, ⟨successor, work.source, work.authority⟩, row.ordinal, rule.name, job⟩
  let bytes ← renderEvidence render #[rule] successor.operation 1 report rule.output
  let some text := String.fromUTF8? bytes | throw "invalid successor citation"
  let value ← Lean.Json.parse text
  let old := original.call
  let raw := toJson (successor.request.claimant, successor.request.descriptor, row.report.2)
  let managed := toJson (Hydra.Hex.encode policy, old.key.request, old.key.generation)
  let prior := toJson (old.operation, old.request.claimant, old.request.descriptor)
  return (((value.setObjVal! "firstEvaluation" raw).setObjVal! "managedEvaluation" managed).setObjVal!
    "predecessorEvaluation" prior).compress.toUTF8

/-- Check one answer for the installed rule immediately after the matched
prefix. Callers authenticate both journals, the effective policy, the
decoder and renderer, establish a consistent original history, and compare the assignment again at acceptance. -/
def propose (decode : Decode) (render : Render) (policy : ByteArray) (rule : Rule)
    (original : Grant) (successor : GrantCall) (retained compared suffix : Page) :
    Except String Proposal := do
  let old ← original.work
  let work ← NamedCapacity.interpret successor.request.descriptor
  unless paired rule original successor old work do throw "changed evaluator replacement"
  unless extendsPrefix decode rule old work retained compared suffix do throw "changed evaluator prefix"
  let [row] := suffix.reports.toList | throw "expected one successor report"
  let .ok job := row.report.1.result | throw "expected a positive successor report"
  unless row.report.1.name = rule.name ∧
      (job.outputs.filter (·.1 == rule.output)).size = 1 do throw "missing selected output"
  let bytes ← citation render policy rule original successor work row job
  let producer : SelectedIntent := ⟨⟨work.attempt, rule.name, rule.output⟩, row.ordinal, bytes⟩
  return ⟨producer, rekey original producer⟩

variable {decode : Decode} {render : Render} {policy : ByteArray} {rule : Rule}
  {original : Grant} {successor : GrantCall} {retained compared suffix : Page} {result : Proposal}

/-- A proposal attributes its positive report to the successor while
preserving the ordinal, selected output and complete evidence on rekey. -/
theorem proposed
    (ok : propose decode render policy rule original successor retained compared suffix = .ok result) :
    ∃ old work row job bytes,
      original.work = .ok old ∧ NamedCapacity.interpret successor.request.descriptor = .ok work ∧
      paired rule original successor old work ∧ extendsPrefix decode rule old work retained compared suffix ∧
      suffix.reports.toList = [row] ∧ row.report.1.name = rule.name ∧ row.report.1.result = .ok job ∧
      (job.outputs.filter (·.1 == rule.output)).size = 1 ∧
      citation render policy rule original successor work row job = .ok bytes ∧
      result.producer = ⟨⟨work.attempt, rule.name, rule.output⟩, row.ordinal, bytes⟩ ∧
      result.registered = rekey original result.producer := by
  unfold propose at ok
  dsimp only [Bind.bind, Except.bind] at ok
  split at ok
  case h_1 => contradiction
  rename_i old first
  split at ok
  case h_1 => contradiction
  rename_i work next
  split at ok
  case isFalse => contradiction
  rename_i pair
  split at ok
  case isFalse => contradiction
  rename_i rows
  split at ok
  case h_2 => contradiction
  rename_i row singleton
  split at ok
  case h_2 => contradiction
  rename_i job selected
  split at ok
  case isFalse => contradiction
  rename_i output
  split at ok
  case h_1 => contradiction
  rename_i bytes issued
  cases ok
  exact ⟨old, work, row, job, bytes, first, next, pair, rows, singleton, output.1,
    selected, output.2, issued, rfl, rfl⟩

/-- The registry compares exactly the parent, name, output, ordinal and
bytes. A different attempt in the evidence cannot change this origin. -/
theorem registered_iff {item : SelectedIntent}
    (ok : propose decode render policy rule original successor retained compared suffix = .ok result) :
    result.registered = item ↔
      item.origin.attempt = parent original ∧ item.origin.name = rule.name ∧
      item.origin.selection = rule.output ∧ item.ordinal = result.producer.ordinal ∧
      item.evidence = result.producer.evidence := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, actual, submitted⟩ := proposed ok
  rw [submitted, actual]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨attempt, name, output, ordinal, bytes⟩
    rcases item with ⟨⟨_, _, _⟩, _, _⟩
    simp only at attempt name output ordinal bytes
    subst_vars
    rfl

/-- The first comparison retains the parent generation. The conditional
comparison preserves its claimant, invocation, inputs and encoded demand. -/
theorem attributed {old work}
    (ok : paired rule original successor old work) :
    old.attempt = parent original ∧ old.authority = rule.authority ∧ old.profile = rule.profile ∧
    successor.key = original.call.key ∧ successor.request.expected = some 0 ∧
    successor.request.claimant = original.call.request.claimant ∧
    work.attempt.invocation = old.attempt.invocation ∧ old.attempt.number < work.attempt.number ∧
    work.authority ≠ old.authority ∧ work.profileBinding = old.profileBinding ∧
    work.profile = old.profile ∧ work.operation ≠ old.operation ∧
    successor.operation ≠ original.call.operation ∧
    (ResourceReservation.Binding.decode original.call.request.descriptor >>= fun binding =>
      ResourceReservation.Binding.encode {binding with work := work.encode}).toOption =
      some successor.request.descriptor := by
  simp only [paired, NamedEvaluationConsumer.validReplacement, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨⟨⟨attempt, _, authority, profile, changed, _, key, expected, claimant⟩,
    ⟨⟨⟨⟨⟨⟨⟨invocation, higher⟩, token⟩, op⟩, same⟩, binding⟩, _⟩, _⟩⟩, demand⟩ := ok
  exact ⟨attempt, authority, profile, key, expected, claimant, invocation.symm, higher,
    changed.symm, binding.symm, same.symm, token.symm, op.symm, demand⟩

/-- The selected ordinal follows the complete matched range. A prior
successor marker must persist, and a failed finish cannot be selected. -/
theorem continued {old work}
    (ok : extendsPrefix decode rule old work retained compared suffix) :
    retained.terminal = none ∧ retained.reports.size ≤ compared.reports.size ∧
    (⟨⟨0, none⟩, retained⟩ : Range).rows =
      (⟨⟨0, none⟩, compared⟩ : Range).rows.take retained.reports.size ∧
    (∀ row ∈ compared.reports, row.report.1.name ≠ rule.name) ∧
    suffix.attempt = work.attempt ∧ suffix.source = work.source ∧
    suffix.start = compared.reports.size ∧
    suffix.reports.toList.map (·.ordinal) = [compared.reports.size] ∧
    (compared.terminal = none ∨ compared.terminal = suffix.terminal) ∧
    suffix.terminal.all (fun marker => decide (marker.outcome = .completed)) := by
  simp only [extendsPrefix, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_, valid⟩, _⟩, _⟩, _⟩, openPage, leSize, raw, absent, size⟩, marker⟩ := ok
  simp only [Range.valid, Range.after, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add] at valid
  obtain ⟨⟨attempt, source, start, ordinals, inherited, _⟩, _⟩ := valid
  exact ⟨openPage, leSize, raw, absent, attempt, source, start,
    by simpa [size, List.range'] using ordinals, inherited, marker⟩

end Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection
