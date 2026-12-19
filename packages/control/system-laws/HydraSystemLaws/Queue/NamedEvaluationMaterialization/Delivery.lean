module

public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
public import HydraEvaluationLaws.Remote.Poll
public import HydraSystemLaws.Registry.RemoteEvaluationWork.NamedCapacity.Restart
import all HydraSystemLaws.Registry.RemoteEvaluationWork.NamedCapacity.Restart
import all HydraAdmission.RemoteEvaluationWork.Descriptor
import all HydraEvaluationSession.Protocol.EvaluationPages

/-! Named grant visits, first discoveries and protected Start replay. -/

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
    (poll : Remote.pollFresh (admittedReader journal grant work ⟨0, none⟩ endpoint.reader) work.attempt work.source
      0 none limit u = .ok (.ok page) v)
    (fresh : page.reports.isEmpty = false) (unmarked : page.terminal = none) :
    let cursor : Cursor ByteArray IetsJournal.TerminalOutcome := .initial work.attempt work.source
    (admittedReader journal grant work ⟨0, none⟩ endpoint.reader).readPage work.attempt 0 limit u = .ok (.page page) v ∧
      0 < limit ∧ Accepts cursor limit page ∧
      (∃ msg : Message (Iets.Report × String) (.awaiting cursor limit) (.ready (cursor.advance page)),
        msg.response = some (.page page)) ∧
      ∃ a b, journal.prior grant page.reports v = .ok #[] a ∧
        Confirmed registry grant work.attempt a
          (due limits rules grant work [] page.reports.toList) b ∧
        AppendResult journal grant ⟨0, none⟩ page.reports none b (.ok () t) := by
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


/-- Any selected job first seen on this page yields a registry receipt, even
after earlier pages or unrelated rows in this page. The prior names here
are the ones actually restored by this visit. -/
public theorem Confirmed.discovered {names : List (List String)} {rows}
    {job : Iets.Job} {rule : Rule} {path : Option String} {line earlier rest ordinal}
    (confirmed : Confirmed registry grant work.attempt s (due limits rules grant work names rows) t)
    (found : rows = earlier ++ ⟨ordinal, ⟨rule.name, .ok job⟩, line⟩ :: rest)
    (fresh : rule.name ∉ names ++ earlier.map (·.report.1.name))
    (chosen : rule ∈ rules) (output : (rule.output, path) ∈ job.outputs) :
    ∃ bytes key a b,
      build limits rules grant ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩,
        ordinal, rule.name, job⟩ rule.output = .ok bytes ∧
      registry.ensure ⟨⟨parent grant, rule.name, rule.output⟩, ordinal, bytes⟩ a = .ok (.registered key) b := by
  rw [found, due_append, due] at confirmed
  have selected := (mem_selectedOutputs_iff rules rule.name job rule.output).mpr
    ⟨⟨rule, chosen, rfl, rfl⟩, path, output⟩
  let item : Item (Except String ByteArray) :=
    ⟨⟨work.attempt, rule.name, rule.output⟩, ordinal, build limits rules grant
      ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩, ordinal, rule.name, job⟩ rule.output⟩
  have dueNow : item ∈ demand limits rules grant work (names ++ earlier.map (·.report.1.name))
      ⟨ordinal, ⟨rule.name, .ok job⟩, line⟩ := by
    simp only [demand, fresh, ↓reduceIte]
    exact List.mem_map.mpr ⟨rule.output, Array.mem_toList_iff.mpr selected, rfl⟩
  exact (confirmed.receipt (List.mem_append_right _ (List.mem_append_left _ dueNow))).2

/-- A configured output of the first reported job has an actual receipt
under the parent identity, even if the report gave no resolved path. -/
public theorem Observed.first_receipt
    (done : Observed endpoint journal registry limits rules grant work limit s t)
    (start : journal.position grant s = .ok ⟨0, none⟩ u)
    (poll : Remote.pollFresh (admittedReader journal grant work ⟨0, none⟩ endpoint.reader) work.attempt work.source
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
  exact confirmed.discovered (earlier := []) first (by simp) chosen output

open NamedCapacity.Restart

/-- A selected visit polls the operation passed to the checked Start. Even
after replay, the observation may be unknown or idle. On append, every
selection due from the restored names has a positive registry response.
The two controller calls have independent IO states. -/
public theorem replayed_visit
    {sqlite : System.FilePath} {registrations : RegistrationSource} {store : Hydra.Completion.ResourceReservation.Store}
    {resolve : String → Option (Endpoint ε)} {config : Config}
    {id : JournalAuthority.Id} {route : Protected ε id} {a b : Token}
    {first current : Invocation} {hidden answer : Profiles.Admission} {rule : Rule}
    (decoded : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (earlier : first.Handled work hidden)
    (retained : Hydra.Evaluation.Prelaunch.Extends (first.after work) current.prior)
    (began : NamedCapacity.begin store (.bound route) grant.call a = .ok (.ok answer) b)
    (paired : ∀ n receipt, NamedCapacity.Sent store route grant.call work n (.ok receipt) a b →
      current.Handled work receipt.value)
    (stable : ∀ n x, store.authority.lookupGrantReceipt grant.call.key grant.call.operation
      grant.call.request a = .ok (some (.recorded (.granted n))) x → n = grant.assignment)
    (resolved : resolve id.val = some (.bound route))
    (chosen : rule ∈ config.selections ∧ rule.authority = work.authority ∧ rule.profile = work.profile)
    (done : Returned sqlite registrations store resolve journal registry limits config grant s t) :
    let rules := config.selections.filter fun r => r.authority == work.authority && r.profile == work.profile
    let limit := config.reportPage.getD 32
    answer = .existing ∧ Exchange id current work .existing ∧ Profiles.validOperation work.operation ∧
    rule ∈ rules ∧
    ∃ receipt x y pos u result v,
      NamedCapacity.Sent store route grant.call work grant.assignment (.ok receipt) a b ∧
      receipt.value = .existing ∧ Checked sqlite registrations grant rules s x ∧
      NamedCapacity.confirm store (.bound route) grant.call x = .ok (.ok (work, grant.assignment)) y ∧
      journal.position grant y = .ok pos u ∧
      Remote.pollFresh (admittedReader journal grant work pos (Endpoint.bound route).reader) work.attempt work.source
        pos.next pos.terminal limit u = .ok result v ∧
      ((result = .error .unknownAttempt ∧ v = t) ∨ ∃ page, result = .ok page ∧
        page.attempt = work.attempt ∧ page.start = pos.next ∧
        source (first.after work) = some page.source ∧ source current.prior = some page.source ∧
        page.source = Profiles.journalBinding work.profileBinding.toUTF8 (some work.operation) ∧
        ((page.reports.isEmpty = true ∧ page.terminal = none ∧ v = t) ∨
          ((page.reports.isEmpty && page.terminal.isNone) = false ∧
          Appended journal registry limits rules grant work pos page v t ∧
          ∃ prior c d, journal.prior grant page.reports v = .ok prior c ∧
            (∀ row ∈ prior, row.ordinal < pos.next) ∧
            Confirmed registry grant work.attempt c
              (due limits rules grant work (prior.toList.map (·.report.1.name)) page.reports.toList) d ∧
            AppendResult journal grant pos page.reports page.terminal d (.ok () t)))) := by
  intro rules limit
  let client : Call ε id := ⟨store, route, a, b⟩
  obtain ⟨n, receipt, sent, same, handled, _, exchange⟩ :=
    accepted (client := client) decoded began paired
  have replay := earlier.existing handled retained
  rw [replay] at same handled exchange
  obtain ⟨x, _, lookup, _⟩ := sent.2.2
  have number := stable n x lookup
  subst n
  obtain ⟨actual, selected, z, parsed, filter, enrolled, cases⟩ := returned done
  rw [decoded] at parsed
  cases parsed
  subst selected
  have member : rule ∈ rules := Array.mem_filter.mpr ⟨chosen.1, by simp [chosen.2.1, chosen.2.2]⟩
  rcases cases with ⟨empty, _⟩ | ⟨_, endpoint, y, target, confirmed, _, observed⟩
  · change rules.isEmpty = true at empty
    simp [Array.isEmpty_iff.mp empty] at member
  rw [sent.1, resolved] at target
  cases target
  obtain ⟨pos, u, result, v, start, poll, cases⟩ := observed
  refine ⟨replay, exchange, handled.decision.1, member, receipt, z, y, pos, u, result, v, sent, same,
    enrolled, confirmed, start, poll, ?_⟩
  rcases cases with unknown | ⟨page, ok, delivered⟩
  · exact .inl unknown
  subst result
  let cursor : Cursor ByteArray IetsJournal.TerminalOutcome :=
    ⟨work.attempt, work.source, pos.next, pos.terminal⟩
  obtain ⟨_, raw, _, valid, samePage⟩ := Remote.Poll.fresh (before := cursor) poll
  have binding : page.source = work.source := by
    rw [samePage]
    exact valid.sameSource
  have kept := (recorded handled).2
  refine .inr ⟨page, rfl, ?_, ?_, ?_, ?_, binding, ?_⟩
  · rw [samePage]; exact valid.sameAttempt
  · rw [samePage]; exact valid.sameStart
  · rw [binding]; exact (recorded earlier).1
  · rw [binding]; exact kept
  rcases delivered with idle | ⟨changed, appended⟩
  · exact .inl idle
  refine .inr ⟨changed, appended, ?_⟩
  obtain ⟨prior, c, items, d, previous, bounds, classified, receipts, append⟩ := appended
  rw [classified.exact] at receipts
  exact ⟨prior, c, d, previous, bounds, receipts, append⟩

end Hydra.Controller.NamedEvaluationMaterialization.Visit
