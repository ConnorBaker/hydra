module

public import HydraEvaluationLaws.Remote.Poll
public import HydraFoundationProof.WP
public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Interrupted
public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Refinement
public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
public import HydraSystemLaws.Registry.RemoteEvaluationWork.NamedCapacity.Restart
import all HydraAdmission.RemoteEvaluationWork.Descriptor
import all HydraCompletionApi.Completion
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraQueueLaws.Registry.ReportMaterialization.History
import all HydraQueueLaws.Registry.ReportMaterialization.Interrupted
import all HydraQueueSQLite.NamedEvaluationMaterialization.Journal
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Interrupted
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Prior
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraSystemLaws.Registry.RemoteEvaluationWork.NamedCapacity.Restart

/-! Named grant visits, finite history, readback, and receipt origin attribution
at the named report consumer. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion (Key)
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Controller.ReportMaterialization
open Hydra.Evaluator
open Hydra.Evaluator.Journal (ReportAt)
open Hydra.Protocol.EvaluationPages (Accepts Cursor Message)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.WP Std.WP

local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Pending" => Item (Except String ByteArray)
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Model" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Row" => ReportAt (Iets.Report × String)
local notation "Pairs" => List (Item ByteArray × Key)
local notation "Seal" => Option (Journal.Terminal IetsJournal.TerminalOutcome)
local notation "ParentPairs" => List (Item ByteArray × Key)
local notation "Registry" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Rows" => List (ReportAt (Iets.Report × String))

variable {ε : Type} {s t : World} {endpoint : Endpoint ε} {grant : RecordedGrant}
    {work : Descriptor} {registry : Writer} {journal : SQLite.Journal}
    {limits : Array Limit} {rules : Array Rule} {limit : Nat} {page : Batch}

private theorem poll_fresh_raw {reader : Journal.Reader ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome}
    {pos : SQLite.Position}
    (polled : Remote.pollFresh reader work.attempt work.source pos.next pos.terminal limit s =
      .ok (.ok page) t) :
    0 < limit ∧ ∃ raw, reader.readPage work.attempt pos.next limit s = .ok (.page raw) t ∧
      Accepts ⟨work.attempt, work.source, pos.next, pos.terminal⟩ limit raw ∧
      page = {raw with terminal := (Cursor.advance ⟨work.attempt, work.source, pos.next, pos.terminal⟩ raw).terminal} :=
  Remote.Poll.fresh (before := ⟨work.attempt, work.source, pos.next, pos.terminal⟩) polled

section Delivery

variable {u v : World}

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
  rw [start] at position; cases position; rw [poll] at seen; cases seen
  rcases cases with ⟨h, _⟩ | ⟨_, h, idle | ⟨_, applied⟩⟩
  · contradiction
  · cases h; simp [fresh] at idle
  cases h
  obtain ⟨positive, raw, read, accepted, same⟩ := poll_fresh_raw (pos := ⟨0, none⟩) poll
  have eq : page = raw := same; subst raw
  have pending : ¬ (cursor.advance page).Drained := by
    simp [Cursor.Drained, Cursor.advance, cursor, Cursor.initial, unmarked]
  refine ⟨read, positive, accepted, ⟨.more _ _ _ accepted pending, rfl⟩, ?_⟩
  obtain ⟨prior, a, items, b, restored, bounds, classified, receipts, append⟩ := applied
  have empty : prior = #[] := by
    obtain ⟨_ | ⟨row, _⟩⟩ := prior <;> [rfl; exact absurd (bounds row (by simp)) (Nat.not_lt_zero _)]
  subst prior; rw [classified.exact] at receipts; rw [unmarked] at append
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
  have selected := (mem_selectedOutputs_iff rules rule.name job rule.output).mpr ⟨⟨rule, chosen, rfl, rfl⟩, path, output⟩
  let item : Pending := ⟨⟨work.attempt, rule.name, rule.output⟩, ordinal, build limits rules grant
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
    have h : page.reports.size = rest.length + 1 := by simpa using congrArg List.length first
    simp [Array.isEmpty, h]
  obtain ⟨_, _, _, _, _, _, _, confirmed, _⟩ := done.first_page start poll fresh unmarked
  exact confirmed.discovered (earlier := []) first (by simp) chosen output

open NamedCapacity.Restart in
/-- A selected visit polls the operation passed to the checked Start. Even
after replay, the observation may be unknown or idle. On append, every
selection due from the restored names has a positive registry response.
The two controller calls have independent IO states. -/
public theorem replayed_visit
    {sqlite : System.FilePath} {registrations : RegistrationSource} {store : Hydra.Completion.ResourceReservation.Store}
    {resolve : String → Option (Endpoint ε)} {config : Config}
    {id : JournalAuthority.Id} {route : Protected ε id} {a b : World}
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
  obtain ⟨n, receipt, sent, same, handled, _, exchange⟩ :=
    accepted (client := (⟨store, route, a, b⟩ : Call ε id)) decoded began paired
  have replay := earlier.existing handled retained
  rw [replay] at same handled exchange
  obtain ⟨x, _, lookup, _⟩ := sent.2.2
  cases stable n x lookup
  obtain ⟨actual, selected, z, parsed, filter, enrolled, cases⟩ := returned done
  rw [decoded] at parsed; cases parsed; subst selected
  have member : rule ∈ rules := Array.mem_filter.mpr ⟨chosen.1, by simp [chosen.2.1, chosen.2.2]⟩
  rcases cases with ⟨empty, _⟩ | ⟨_, endpoint, y, target, confirmed, _, observed⟩
  · change rules.isEmpty = true at empty; simp [Array.isEmpty_iff.mp empty] at member
  rw [sent.1, resolved] at target; cases target
  obtain ⟨pos, u, result, v, start, poll, cases⟩ := observed
  refine ⟨replay, exchange, handled.decision.1, member, receipt, z, y, pos, u, result, v, sent, same,
    enrolled, confirmed, start, poll, ?_⟩
  rcases cases with unknown | ⟨page, rfl, delivered⟩
  · exact .inl unknown
  obtain ⟨_, raw, _, valid, samePage⟩ := poll_fresh_raw poll
  have binding : page.source = work.source := samePage ▸ valid.sameSource
  refine .inr ⟨page, rfl, samePage ▸ valid.sameAttempt, samePage ▸ valid.sameStart,
    binding ▸ (recorded earlier).1, binding ▸ (recorded handled).2, binding, ?_⟩
  rcases delivered with idle | ⟨changed, appended⟩
  · exact .inl idle
  have ⟨prior, c, items, d, previous, bounds, classified, receipts, append⟩ := appended
  rw [classified.exact] at receipts
  exact .inr ⟨changed, appended, prior, c, d, previous, bounds, receipts, append⟩

end Delivery

variable {prior rows : SQLite.Rows} {n : Nat} {cause : IO.Error}
    {pairs : Pairs} {items : List Pending} {lost : Option (Item ByteArray)}

/-- Translate evidence to the actual parent registry's request type. -/
@[expose] public def submit (grant : RecordedGrant) (item : Pending) : Option (Item ByteArray) :=
  item.evidence.toOption.map (rekey grant item)

/-- Operational projection of a registration loop. The optional last call
has no reply. Local evidence rejection issues no such call. -/
public inductive Pass (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior rows : SQLite.Rows) (s t : World) :
    Bool → Pairs → Option (Item ByteArray) → Prop where
  /-- Every classified occurrence received a positive parent response. -/
  | returned {items : List Pending} {pairs : Pairs}
      (done : Registered registry limits rules grant work prior rows s t)
      (classified : Classified limits rules grant work prior rows items)
      (calls : Runtime.Rounds registry (fun _ _ => pure ()) s pairs t)
      (count : pairs.length = items.length)
      (requests : pairs.map Prod.fst = items.filterMap (submit grant)) :
      Pass registry limits rules grant work prior rows s t true pairs none
  /-- Classification reached the failing item after a confirmed prefix. -/
  | interrupted {first : List Row} {earlier : List Pending} {pairs : Pairs}
      {item : Pending} {rest : List Pending} {u : World} {cause : IO.Error}
      (failed : ∃ ordinal, Interrupted registry limits rules grant work prior rows s t ordinal cause)
      (through : first <+: rows.toList)
      (classified : Classified limits rules grant work prior first.toArray (earlier ++ item :: rest))
      (calls : Runtime.Rounds registry (fun _ _ => pure ()) s pairs u)
      (count : pairs.length = earlier.length)
      (requests : pairs.map Prod.fst = earlier.filterMap (submit grant))
      (stop : (∃ reason, item.evidence = .error reason ∧ cause = IO.userError reason ∧ u = t) ∨
        ∃ bytes, item.evidence = .ok bytes ∧ registry.ensure (rekey grant item bytes) u = .error cause t) :
      Pass registry limits rules grant work prior rows s t false pairs (submit grant item)
  /-- Refused calls and classification failures leave no unanswered parent request. -/
  | rejected {first : List Row} {earlier rest : List Pending} {pairs : Pairs} {u : World} {reason : Error}
      (failed : Rejected registry limits rules grant work prior rows s t reason)
      (through : first <+: rows.toList)
      (classified : Classified limits rules grant work prior first.toArray (earlier ++ rest))
      (calls : Runtime.Rounds registry (fun _ _ => pure ()) s pairs u)
      (count : pairs.length = earlier.length)
      (requests : pairs.map Prod.fst = earlier.filterMap (submit grant))
      (stop : Rejection registry grant rows first rest u t reason) :
      Pass registry limits rules grant work prior rows s t false pairs none

/-- Preserve the exact confirmed prefix, even if a later report fails
classification. Only the separate IO case admits a hidden registration. -/
public theorem Rejected.pass {reason : Error}
    (failed : Rejected registry limits rules grant work prior rows s t reason) :
    ∃ pairs, Pass registry limits rules grant work prior rows s t false pairs none := by
  obtain ⟨first, earlier, rest, u, through, classified, confirmed, stop⟩ := failed.requests
  obtain ⟨ps, rounds, count, same⟩ := confirmed.parentRounds
  exact ⟨ps, .rejected failed through classified rounds count same stop⟩

/-- Every attributed lost call occurs immediately after the confirmed
calls. A local evidence failure leaves no parent operation to attribute. -/
public theorem Pass.calls {complete : Bool}
    (pass : Pass registry limits rules grant work prior rows s t complete pairs lost) :
    ∃ v, Runtime.Rounds registry (fun _ _ => pure ()) s pairs v ∧
      ∀ item, lost = some item → ∃ cause, registry.ensure item v = .error cause t := by
  cases pass with
  | returned _ _ calls _ _ | rejected _ _ _ calls _ _ _ =>
    exact ⟨_, calls, by intros; contradiction⟩
  | interrupted _ _ _ calls _ _ stop =>
    refine ⟨_, calls, fun item eq => ?_⟩
    rcases stop with ⟨_, rejected, _⟩ | ⟨_, built, failed⟩ <;> simp [submit, Except.toOption, *] at eq
    subst item; exact ⟨_, failed⟩

/-- Extract the actual parent calls before the registration error. -/
public theorem Interrupted.pass (failed : Interrupted registry limits rules grant work prior rows s t n cause) :
    ∃ pairs lost, Pass registry limits rules grant work prior rows s t false pairs lost := by
  obtain ⟨first, row, later, earlier, item, rest, u, split, _, _, classified, confirmed, failure⟩ := failed.classified
  obtain ⟨ps, rounds, count, same⟩ := confirmed.parentRounds
  exact ⟨ps, _, .interrupted (first := first ++ [row]) ⟨n, failed⟩ ⟨later, by simp [split]⟩
    classified rounds count same failure⟩

/-- Extract the actual parent calls before any checkpoint reply. -/
public theorem Registered.pass (done : Registered registry limits rules grant work prior rows s t) :
    ∃ pairs, Pass registry limits rules grant work prior rows s t true pairs none := by
  obtain ⟨after, pairs, loop⟩ := done
  obtain ⟨fold, rounds⟩ := Runtime.registerRows_returns _ _ _ _ _ _ _ _ _ _ _ loop
  obtain ⟨ps, calls, count, same⟩ := (positive rounds).parentRounds
  exact ⟨ps, .returned ⟨after, pairs, loop⟩ ⟨after, fold⟩ calls count same⟩

/-- Linearization evidence for a list of actual parent calls. Other clients
may act before, between and after these operations. -/
public inductive Linear : Model → Pairs → Model → Prop where
  /-- Remaining reference operations by other clients. -/
  | gap (state : Model) (calls : List (Nat × Item ByteArray)) :
      Linear state [] (Runtime.history state calls)
  /-- One receipt with its actual allocation or replay point. -/
  | call {state next final upper item key rest} (before : List (Nat × Item ByteArray))
      (positive : (Runtime.history state before).ensure upper item = (.registered key, next))
      (later : Linear next rest final) : Linear state ((item, key) :: rest) final

variable {state final : Model}

public theorem Linear.retained (steps : Linear state pairs final) :
    Runtime.Keeps state final ∧ ∀ pair ∈ pairs, recorded final pair.1 pair.2 := by
  induction steps with
  | gap state calls => exact ⟨Runtime.history_keeps state calls, by simp⟩
  | call before positive _ ih =>
    obtain ⟨keep, known⟩ := Runtime.hidden_receipt before positive []
    refine ⟨fun i k h => ih.1 _ _ (keep i k h), fun pair mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact ih.1 _ _ known
    · exact ih.2 pair later

/-- An error does not decide whether the request linearized positively.
Only an actual unanswered parent request may supply a hidden receipt. -/
public inductive Hidden : Option (Item ByteArray) → Pairs → Prop where
  /-- No hidden binding is attributed to this attempt. -/
  | unknown (lost : Option (Item ByteArray)) : Hidden lost []
  /-- A positive transition occurred before the error escaped. -/
  | committed (item key) : Hidden (some item) [(item, key)]

variable {hidden : Pairs} {complete commit : Bool} {xs stream : List Row}

public theorem Pass.requests (pass : Pass registry limits rules grant work prior rows s t complete pairs lost)
    (effect : Hidden lost hidden)
    (agree : ∀ r ∈ rows.toList, r.report.1.name ∈ prior.toList.map (·.report.1.name) ↔
      r.report.1.name ∈ xs.map (·.report.1.name)) :
    let items := due limits rules grant work (xs.map (·.report.1.name)) rows.toList
    (pairs ++ hidden).map Prod.fst <+: items.filterMap (submit grant) ∧
      (complete = true → hidden = [] ∧ pairs.length = items.length ∧
        pairs.map Prod.fst = items.filterMap (submit grant)) := by
  dsimp only
  rw [← due_congr (fun r mem _ => agree r mem)]
  cases pass with
  | returned _ classified _ count requests =>
    cases effect; rw [← classified.exact, List.append_nil, requests]
    exact ⟨List.prefix_rfl, fun _ => ⟨rfl, count, rfl⟩⟩
  | @rejected first earlier rest ps u reason _ through classified _ _ requests _ =>
    cases effect; obtain ⟨tail, eq⟩ := through
    have order := classified.exact; rw [List.toList_toArray] at order
    refine ⟨?_, by simp⟩
    rw [← eq, due_append, ← order, List.filterMap_append, List.filterMap_append, List.append_nil, requests]
    simp
  | @interrupted first earlier ps item rest u cause _ through classified _ _ requests _ =>
    obtain ⟨tail, eq⟩ := through
    have order := classified.exact; rw [List.toList_toArray] at order
    refine ⟨?_, by simp⟩
    rw [← eq, due_append, ← order, List.filterMap_append, List.filterMap_append,
      List.map_append, requests, List.filterMap_cons]
    generalize submit grant item = last at *
    cases effect <;> simp

/-- The checkpoint linearization is separate from its acknowledgement.
An interrupted registration authorizes no append. A crash before submission
can abandon even a completed loop. -/
public inductive CheckpointWrite (journal : SQLite.Journal) (grant : RecordedGrant)
    (pos : SQLite.Position) (page : Batch) (t : World) : Bool → Bool → Prop where
  /-- No checkpoint transaction was submitted. -/
  | abandoned (finished : Bool) : CheckpointWrite journal grant pos page t finished false
  /-- The transaction returned successfully. -/
  | acknowledged {u}
      (ok : AppendResult journal grant pos page.reports page.terminal t (.ok () u)) :
      CheckpointWrite journal grant pos page t true true
  /-- The storage history supplies the transaction outcome independently of the exception. -/
  | uncertain {u reason} (published : Bool)
      (err : AppendResult journal grant pos page.reports page.terminal t (.error reason u)) :
      CheckpointWrite journal grant pos page t true published

/-- The real poll validates absolute ordinals and retains an early
marker even if a later raw page omits it. -/
public theorem poll_continuity {pos : SQLite.Position}
    (polled : Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source
        pos.next pos.terminal limit s = .ok (.ok page) t) :
    page.reports.toList.map (·.ordinal) = List.range' pos.next page.reports.size ∧
    ∀ m, pos.terminal = some m → page.terminal = some m := by
  obtain ⟨_, raw, _, valid, rfl⟩ := poll_fresh_raw polled
  constructor
  · apply List.ext_getElem (by simp)
    intro i bound _
    simpa using valid.contiguous ⟨i, by simpa using bound⟩
  · intro m previous
    simp [Cursor.advance, previous]

/-- Finite selected visits in checkpoint order. The producer authenticates
each page against the same sequence, even if the consumer never appends it.
Each prior query has the SQLite cell contract at its own frontier. The two
storage authorities supply their individual linearization points. -/
public inductive History (sqlite ledger : System.FilePath) (scope : SQLite.Scope)
    (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (stream : List Row)
    (outcome : IetsJournal.TerminalOutcome) :
    List Row → SQLite.Position → Model → Pairs → Pairs → Prop where
  /-- The checkpoint begins at zero and the registry may contain earlier bindings. -/
  | start (initial : Model) : History sqlite ledger scope limits rules grant work stream outcome [] ⟨0, none⟩ initial [] []
  /-- One ordered poll and registration phase followed by its checkpoint outcome. -/
  | visit {xs : List Row} {pos : SQLite.Position} {state final : Model} {all saved pairs hidden : Pairs}
      {journal : SQLite.Journal} {registry : Writer} {prior : SQLite.Rows} {page : Batch}
      {complete commit : Bool} {lost : Option (Item ByteArray)} {ε : Type} {endpoint : Endpoint ε}
      {a b c s t : World} {limit : Nat}
      (earlier : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
      (opened : Opened sqlite ledger journal)
      (pinned : journal.scope = scope)
      (position : journal.position grant a = .ok pos b)
      (polled : Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source
        pos.next pos.terminal limit b = .ok (.ok page) c)
      (source : xs ++ page.reports.toList <+: stream)
      (active : (page.reports.isEmpty && page.terminal.isNone) = false)
      (authentic : pos.terminal = none → ∀ m, page.terminal = some m → m = ⟨stream.length, outcome⟩)
      (lookup : Lookup sqlite ledger journal.scope grant xs pos.next page.reports c)
      (read : journal.prior grant page.reports c = .ok prior s)
      (bounds : ∀ row ∈ prior, row.ordinal < pos.next)
      (pass : Pass registry limits rules grant work prior page.reports s t complete pairs lost)
      (effect : Hidden lost hidden)
      (linear : Linear state (pairs ++ hidden) final)
      (write : CheckpointWrite journal grant pos page t complete commit) :
      History sqlite ledger scope limits rules grant work stream outcome
        (if commit then xs ++ page.reports.toList else xs)
        (if commit then ⟨pos.next + page.reports.size, page.terminal⟩ else pos)
        final (all ++ (pairs ++ hidden)) (if commit then saved ++ pairs else saved)

variable {scope : SQLite.Scope} {outcome : IetsJournal.TerminalOutcome} {sqlite ledger : System.FilePath}
    {pos : SQLite.Position} {all saved : Pairs}

/-- The ordered requests of an uninterrupted scan, before any key allocation. -/
@[expose] public def requests (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (xs : List Row) : List (Item ByteArray) :=
  (due limits rules grant work [] xs).filterMap (submit grant)

private theorem requests_append (xs ys : List Row) :
    requests limits rules grant work (xs ++ ys) = requests limits rules grant work xs ++
      (due limits rules grant work (xs.map (·.report.1.name)) ys).filterMap (submit grant) := by
  simp [requests, due_append]

/-- No checkpoint skips a selected occurrence. Even a registration which
outlives a lost reply belongs to the original producer's ordered scan. -/
public structure Recovered (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) (stream : List Row) (outcome : IetsJournal.TerminalOutcome) (xs : List Row) (pos : SQLite.Position)
    (state : Model) (all saved : Pairs) : Prop where
  /-- Committed rows are an initial segment of the authenticated stream. -/
  prefixRows : xs <+: stream
  /-- The next ordinal counts the committed rows. -/
  frontier : xs.length = pos.next
  /-- The committed ordinal sequence has neither gaps nor repeats. -/
  ordinals : xs.map (·.ordinal) = List.range pos.next
  /-- Any retained seal describes this producer's count and outcome. -/
  marker : ∀ m, pos.terminal = some m → m = ⟨stream.length, outcome⟩
  /-- Committed pages have exactly the ordered parent requests of one scan. -/
  exactRequests : saved.map Prod.fst = requests limits rules grant work xs
  /-- No occurrence disappeared through failed evidence construction. -/
  count : saved.length = (due limits rules grant work [] xs).length
  /-- Each receipt on a committed page also appears in the list across attempts. -/
  returned : ∀ p ∈ saved, p ∈ all
  /-- Each represented positive call remains bound and cites a producer request. -/
  retained : ∀ p ∈ all, recorded state p.1 p.2 ∧ p.1 ∈ requests limits rules grant work stream

public theorem History.recovered
    (history : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved) :
    Recovered limits rules grant work stream outcome xs pos state all saved := by
  induction history with
  | start => constructor <;> simp [requests, due]
  | @visit xs pos state final all saved pairs hidden journal registry prior page complete commit
      lost ε endpoint a b c s t limit _ opened _ position polled source active authentic lookup read bounds
      pass effect linear write ih =>
    obtain ⟨included, full⟩ := pass.requests effect (lookup.agrees opened read bounds)
    obtain ⟨kept, new⟩ := linear.retained
    have retained : ∀ p ∈ all ++ (pairs ++ hidden),
        recorded final p.1 p.2 ∧ p.1 ∈ requests limits rules grant work stream := by
      intro p mem
      rcases List.mem_append.mp mem with old | fresh
      · exact ⟨kept _ _ (ih.retained p old).1, (ih.retained p old).2⟩
      · obtain ⟨tail, eq⟩ := source
        refine ⟨new p fresh, ?_⟩
        rw [← eq, requests_append, requests_append]
        exact List.mem_append_left _ (List.mem_append_right _ (included.subset (List.mem_map.mpr ⟨p, fresh, rfl⟩)))
    cases commit with
    | false =>
      exact ⟨ih.prefixRows, ih.frontier, ih.ordinals, ih.marker, ih.exactRequests, ih.count,
        fun p h => List.mem_append_left _ (ih.returned p h), retained⟩
    | true =>
      obtain ⟨_, count, exactCalls⟩ := full (by cases write <;> rfl)
      simp only [↓reduceIte]
      refine ⟨source, by simp [ih.frontier], ?_, ?_, ?_, ?_, ?_, retained⟩
      · rw [List.map_append, ih.ordinals, (poll_continuity polled).1]
        simpa [List.range_eq_range'] using (List.range'_append (s := 0) (m := pos.next) (n := page.reports.size) (step := 1))
      · intro m seen
        cases prev : pos.terminal with
        | none => exact authentic prev m seen
        | some old => cases ((poll_continuity polled).2 old prev).symm.trans seen; exact ih.marker _ prev
      · rw [List.map_append, ih.exactRequests, exactCalls, requests_append]
      · simp [due_append, ih.count, count]
      · intro p h; rcases List.mem_append.mp h with old | fresh
        · exact List.mem_append_left _ (ih.returned p old)
        · exact List.mem_append_right _ (List.mem_append_left _ fresh)

/-- No two receipts for the same parent origin in this history can
disagree on the absolute citation ordinal, evidence or key. -/
public theorem Recovered.unique (ok : Recovered limits rules grant work stream outcome xs pos state all saved)
    {i j : Item ByteArray} {k l : Key} (a : (i, k) ∈ all) (b : (j, l) ∈ all)
    (same : i.origin = j.origin) : i = j ∧ k = l := by
  have left := (ok.retained _ a).1; have right := (ok.retained _ b).1
  cases i; cases j; cases same; unfold recorded at left right; cases left.symm.trans right; exact ⟨rfl, rfl⟩

/-- At a drained seal, every receipt, including a hidden one, has a
matching returned registration on the committed pages. The registry
replays each of them even at an exhausted allocation limit. -/
public theorem History.drained (history : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
    {m} (seen : pos.terminal = some m) (done : pos.next = m.reportCount) :
    xs = stream ∧ saved.map Prod.fst = requests limits rules grant work stream ∧
      ∀ p ∈ all, p ∈ saved ∧ ∀ upper, state.ensure upper p.1 = (.registered p.2, state) := by
  have ok := history.recovered
  have eq := ok.prefixRows.eq_of_length (ok.frontier.trans (done.trans (congrArg (·.reportCount) (ok.marker m seen))))
  refine ⟨eq, eq ▸ ok.exactRequests, ?_⟩
  rintro ⟨item, key⟩ h
  obtain ⟨known, cited⟩ := ok.retained _ h
  rw [← eq, ← ok.exactRequests] at cited
  obtain ⟨⟨i, k⟩, mem, same⟩ := List.mem_map.mp cited
  obtain ⟨rfl, rfl⟩ := ok.unique (ok.returned _ mem) h (congrArg (·.origin) same)
  exact ⟨mem, fun upper => state.ensure_replay upper _ _ known⟩

private theorem supplied (count : (items.filterMap (submit grant)).length = items.length)
    {item : Pending} (mem : item ∈ items) : ∃ bytes, item.evidence = .ok bytes := by
  obtain ⟨left, right, rfl⟩ := List.mem_iff_append.mp mem
  cases built : item.evidence with
  | ok bytes => exact ⟨bytes, rfl⟩
  | error =>
    have a := List.length_filterMap_le (f := submit grant) (l := left)
    have b := List.length_filterMap_le (f := submit grant) (l := right)
    rw [List.filterMap_append, List.filterMap_cons,
      show submit grant item = none by simp [submit, built, Except.toOption]] at count
    simp only [List.length_append, List.length_cons] at count; omega

/-- A first positive answer supplying a selected output already has
its exact parent binding at any committed frontier covering the answer.
Earlier diagnostics also occupy names. A seal is unnecessary. -/
public theorem History.first (history : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
    {job : Iets.Job} {rule : Rule} {path : Option String} {line earlier rest ordinal}
    (found : xs = earlier ++ ⟨ordinal, ⟨rule.name, .ok job⟩, line⟩ :: rest)
    (fresh : rule.name ∉ earlier.map (·.report.1.name))
    (chosen : rule ∈ rules) (output : (rule.output, path) ∈ job.outputs) :
    ∃ bytes key, build limits rules grant ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩,
        ordinal, rule.name, job⟩ rule.output = .ok bytes ∧
      (⟨⟨parent grant, rule.name, rule.output⟩, ordinal, bytes⟩, key) ∈ saved ∧
      recorded state ⟨⟨parent grant, rule.name, rule.output⟩, ordinal, bytes⟩ key := by
  have ok := history.recovered
  have selected := (mem_selectedOutputs_iff rules rule.name job rule.output).mpr ⟨⟨rule, chosen, rfl, rfl⟩, path, output⟩
  let item : Pending := ⟨⟨work.attempt, rule.name, rule.output⟩, ordinal, build limits rules grant
      ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩, ordinal, rule.name, job⟩ rule.output⟩
  have dueNow : item ∈ due limits rules grant work [] xs := by
    rw [found, due_append, due, List.nil_append]; refine List.mem_append_right _ (List.mem_append_left _ ?_)
    simp only [demand, fresh, ↓reduceIte]; exact List.mem_map.mpr ⟨rule.output, Array.mem_toList_iff.mpr selected, rfl⟩
  obtain ⟨bytes, built⟩ := supplied (show (requests limits rules grant work xs).length = (due limits rules grant work [] xs).length by
    rw [← ok.exactRequests, List.length_map, ok.count]) dueNow
  have present : rekey grant item bytes ∈ requests limits rules grant work xs :=
    List.mem_filterMap.mpr ⟨item, dueNow, by simp [submit, built, Except.toOption]⟩
  rw [← ok.exactRequests] at present; obtain ⟨⟨i, k⟩, mem, same⟩ := List.mem_map.mp present
  change i = rekey grant item bytes at same; subst i
  exact ⟨bytes, k, built, mem, (ok.retained _ (ok.returned _ mem)).1⟩

private theorem returned_call
    (calls : Runtime.Rounds registry (fun _ _ => pure ()) s pairs t)
    {i : Item ByteArray} {k : Key} (mem : (i, k) ∈ pairs) :
    ∃ a b, registry.ensure i a = .ok (.registered k) b := by
  induction calls with
  | nil => simp at mem
  | push _ receipt _ ih =>
    rcases List.mem_append.mp mem with earlier | last
    · exact ih earlier
    · cases List.mem_singleton.mp last; exact ⟨_, _, receipt⟩

/-- Every receipt on a committed page came from a positive IO return
before the append, even if the checkpoint acknowledgement was lost. -/
public theorem History.receipt
    (history : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
    {i : Item ByteArray} {k : Key} (mem : (i, k) ∈ saved) :
    ∃ journal registry prior before page s t u v calls,
      Opened sqlite ledger journal ∧ journal.scope = scope ∧
      Registered registry limits rules grant work prior page.reports s t ∧
      Runtime.Rounds registry (fun _ _ => pure ()) s calls t ∧ (i, k) ∈ calls ∧
      registry.ensure i u = .ok (.registered k) v ∧
      CheckpointWrite journal grant before page t true true := by
  induction history with
  | start => simp at mem
  | @visit xs pos state final all saved pairs hidden journal registry prior page complete commit
      lost ε endpoint a b c s t limit _ opened pinned _ _ _ _ _ _ _ _ pass _ _ write ih =>
    cases commit with
    | false => exact ih mem
    | true =>
      rcases List.mem_append.mp mem with old | new
      · exact ih old
      have done : complete = true := by cases write <;> rfl
      subst complete
      cases pass with
      | returned registered _ calls _ _ =>
        obtain ⟨u, v, reply⟩ := returned_call calls new
        exact ⟨journal, registry, prior, pos, page, s, t, u, v, pairs, opened, pinned, registered, calls, new, reply, write⟩

/-- Recover the caller's observation even when a competing writer may
have supplied the checkpoint. Two contributing histories for one producer
at the same ordinal and marker presence have the same rows and marker.
If the registries have a common continuation, the ordered receipts agree
as well. No writer identity, page split or callback delivery is inferred. -/
public theorem History.same_checkpoint
    {ys : List Row} {other : SQLite.Position} {more receipts : Pairs}
    {left right : List (Nat × Item ByteArray)}
    (first : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
    (second : History sqlite ledger scope limits rules grant work stream outcome ys other final more receipts)
    (ordinal : pos.next = other.next) (marked : pos.terminal.isSome = other.terminal.isSome)
    (common : Runtime.history state left = Runtime.history final right) :
    xs = ys ∧ pos.terminal = other.terminal ∧ saved = receipts := by
  have a := first.recovered; have b := second.recovered
  have rows : xs = ys :=
    (List.prefix_iff_eq_take.mp a.prefixRows).trans
      ((congrArg (fun n => stream.take n) (a.frontier.trans (ordinal.trans b.frontier.symm))).trans
        (List.prefix_iff_eq_take.mp b.prefixRows).symm)
  refine ⟨rows, ?_, ?_⟩
  · cases p : pos.terminal <;> cases q : other.terminal <;> simp_all only [Option.isSome_some,
      Option.isSome_none, Bool.false_eq_true, Bool.true_eq_false, Option.some.injEq]
    exact (a.marker _ p).trans (b.marker _ q).symm
  · apply Runtime.same_pairs (Runtime.history final right) saved receipts (by rw [a.exactRequests, b.exactRequests, rows])
    · intro pair mem; rw [← common]; exact Runtime.history_keeps state left _ _ (a.retained _ (a.returned _ mem)).1
    · intro pair mem; exact Runtime.history_keeps final right _ _ (b.retained _ (b.returned _ mem)).1

/-- Fork after registering A. In one branch B committed without a reply.
In another, C took its key. The same allocator cursor and confirmed A
cannot establish B's hidden key. Renumbering B also defeats exact replay. -/
public theorem fork_after_confirmation :
    let intent := fun name ordinal => (⟨⟨⟨1, 0⟩, [name], "out"⟩, ordinal, ByteArray.empty⟩ : Item ByteArray)
    let a := intent "a" 0; let b := intent "b" 1; let c := intent "c" 1
    let common := ((Hydra.Realization.Registration.State.empty 8 : Model).ensure 20 a).2
    let left := (common.ensure 20 b).2; let right := (common.ensure 20 c).2
    left.next = right.next ∧
      (left.ensure 0 a).1 = .registered ⟨8, 0⟩ ∧ (right.ensure 0 a).1 = .registered ⟨8, 0⟩ ∧
      (left.ensure 0 b).1 = .registered ⟨9, 0⟩ ∧ (right.ensure 20 b).1 = .registered ⟨10, 0⟩ ∧
      (left.ensure 20 (intent "b" 0)).1 = .conflict := by
  decide +kernel

section Readback

variable {before after : SQLite.Position}

/-- The SQLite query of the checkpoint for this request, generation and operation. -/
public def positionQuery (grant : RecordedGrant) : String :=
  s!"
    SELECT next_ordinal || ':' || coalesce(report_count, '') || ':' || lower(hex(outcome))
    FROM hydra_queue_report_cursor WHERE {SQLite.key grant};"

/-- The SQL and codec boundary. A missing cursor means the initial position.
A seal includes both its exclusive count and the retained terminal outcome. -/
public inductive PositionCell (row : String) : SQLite.Position → Prop where
  /-- No row has been committed for the grant. -/
  | missing (empty : row.isEmpty = true) : PositionCell row ⟨0, none⟩
  /-- Both terminal fields are empty. -/
  | unmarked {ordinal : String} {next : Nat}
      (present : row.isEmpty = false)
      (split : row.splitOn ":" = [ordinal, "", ""]) (number : ordinal.toNat? = some next) :
      PositionCell row ⟨next, none⟩
  /-- The seal decodes with a valid count covering the observed frontier. -/
  | marked {ordinal count blob : String} {next bound : Nat} {bytes : ByteArray}
      {outcome : IetsJournal.TerminalOutcome}
      (present : row.isEmpty = false)
      (split : row.splitOn ":" = [ordinal, count, blob])
      (number : ordinal.toNat? = some next)
      (nonempty : count.isEmpty = false)
      (total : count.toNat? = some bound)
      (decoded : Hydra.Sql.decodeBlob blob = some bytes)
      (terminal : IetsJournal.decodeTerminal bytes = .ok outcome)
      (inRange : next ≤ bound)
      (valid : outcome.validReportCount bound = true) :
      PositionCell row ⟨next, some ⟨bound, outcome⟩⟩

/-- The handle returned by the real opener evaluates the frontier decoder
on the response of exactly this query. -/
public theorem Opened.position {row : String}
    (opened : Opened sqlite ledger journal)
    (read : GrantRead sqlite ledger journal.scope grant (positionQuery grant) s row t)
    (cell : PositionCell row after) :
    journal.position grant s = .ok after t := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle
  change SQLite.position sqlite ledger scope grant s = .ok after t
  unfold GrantRead positionQuery at read; simp only [SQLite.handle] at read
  cases cell <;>
    (apply Triple.ok_of; unfold SQLite.position; set_option experimental.vcgen true in vcgen <;> simp_all)
  all_goals grind

/-- Candidate durable frontier after one atomic append, before any
competing successor. The Bool describes the physical transaction. -/
@[expose] public def frontier (before : SQLite.Position) (page : Batch) (published : Bool) :
    SQLite.Position :=
  if published then ⟨before.next + page.reports.size, page.terminal⟩ else before

/-- A terminal-only append changes marker presence even at a fixed ordinal. -/
@[expose] public def advanced (before after : SQLite.Position) : Bool :=
  before.next != after.next || before.terminal.isSome != after.terminal.isSome

/-- From an unfinished frontier an active real poll cannot produce an
indistinguishable successor. With an early marker and unread positions,
the reader must supply at least one report. -/
public theorem advanced_frontier {limit : Nat}
    (polled : Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal limit s = .ok (.ok page) t)
    (unfinished : ∀ m, before.terminal = some m → before.next < m.reportCount)
    (active : (page.reports.isEmpty && page.terminal.isNone) = false)
    (published : Bool) :
    advanced before (frontier before page published) = published := by
  cases published with
  | false => simp [advanced, frontier]
  | true =>
    by_cases empty : page.reports.size = 0
    · have marked := (show page.terminal.isNone = false by simpa [Array.isEmpty, empty] using active)
      cases prev : before.terminal with
      | none => simp [advanced, frontier, prev, ← Option.not_isNone, marked]
      | some m =>
        obtain ⟨_, raw, _, valid, rfl⟩ := poll_fresh_raw polled
        exact absurd empty (Nat.ne_of_gt (valid.includesUnread m (by simp [Cursor.advance, prev]) (unfinished m prev)))
    · simp [advanced, frontier, empty]

/-- The append error flows into a read on the same SQLite journal and
grant. Under atomicity, exclusive succession and faithful cells, the new
observation identifies which checkpoint branch to use. This evidence
does not attribute any registration or callback to a particular client. -/
public theorem Opened.readback {limit : Nat}
    {prior : SQLite.Rows} {v x y z : World} {cause : IO.Error} {row : String} {published : Bool}
    (opened : Opened sqlite ledger journal)
    (polled : Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal limit s = .ok (.ok page) t)
    (unfinished : ∀ m, before.terminal = some m → before.next < m.reportCount)
    (active : (page.reports.isEmpty && page.terminal.isNone) = false)
    (restored : journal.prior grant page.reports t = .ok prior v)
    (bounds : ∀ r ∈ prior, r.ordinal < before.next)
    (registered : Registered registry limits rules grant work prior page.reports v x)
    (lost : AppendResult journal grant before page.reports page.terminal x (.error cause y))
    (read : GrantRead sqlite ledger journal.scope grant (positionQuery grant) y row z)
    (atomic : PositionCell row (frontier before page published)) :
    ∃ observed, journal.position grant y = .ok observed z ∧
      advanced before observed = published ∧
      CheckpointWrite journal grant before page x true (advanced before observed) ∧
      ∃ pairs, Pass registry limits rules grant work prior page.reports v x true pairs none ∧
        journal.prior grant page.reports t = .ok prior v ∧ (∀ r ∈ prior, r.ordinal < before.next) := by
  refine ⟨_, opened.position read atomic, advanced_frontier polled unfinished active published, ?_⟩
  obtain ⟨pairs, pass⟩ := registered.pass
  exact ⟨.uncertain _ lost, pairs, pass, restored, bounds⟩

/-- A competing writer can install the very same checkpoint. Reading it
cannot distinguish which attempt performed the transition. -/
public theorem competing_writer (before : SQLite.Position) (page : Batch) :
    ¬ ∃ identify : SQLite.Position → Bool, ∀ first second,
      identify (frontier (frontier before page first) page second) = first := by
  rintro ⟨identify, correct⟩
  have first := correct true false
  have second := correct false true
  cases first.symm.trans second

variable {terminal : Seal}

/-- The physical boundary for positive evidence. The statement checks the
original grant, policy, completion state, and each (ordinal, name, report)
triple in a single read-only snapshot. Faithful execution of the statement
and append-only storage outside this call remain provider obligations. -/
public def Snapshot (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant) (rows : SQLite.Rows)
    (s t : World) (after : SQLite.Position) : Prop :=
  ∃ condition u line,
    SQLite.exact grant s = .ok condition u ∧
    Hydra.Completion.SQLiteHistory.queryPinned scope.lineage sqlite ledger
      (SQLite.readbackQuery scope condition grant rows) u = .ok line t ∧
    SQLite.decodeFrontier line = some after

/-- The range is present at this frontier, possibly after another writer
advanced it. No callback, client, or winning append is identified. -/
public structure Recorded (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant)
    (before : SQLite.Position) (rows : SQLite.Rows) (terminal : Seal)
    (s t : World) (after : SQLite.Position) : Prop where
  /-- The one guarded read which returned this frontier. -/
  snapshot : Snapshot sqlite ledger scope grant rows s t after
  /-- At most one configured maximum page of ordinal probes. -/
  bounded : rows.size ≤ 256
  /-- The supplied events agree with the original report text. -/
  decoded : ∀ row ∈ rows,
    (IetsJournal.decodeReport (IetsJournal.encodeReport row.report)).toOption = some row.report
  /-- Every requested position appears exactly once and in order. -/
  ordinals : rows.toList.map (·.ordinal) = List.range' before.next rows.size
  /-- The entire requested range lies below the observed frontier. -/
  covers : before.next + rows.size ≤ after.next
  /-- The attempted page preserves a previously observed marker. -/
  previous : ∀ m, before.terminal = some m → terminal = some m
  /-- A marker on the page must still agree in count and outcome. -/
  retains : ∀ m, terminal = some m → after.terminal = some m
  /-- An empty range can witness only a first marker. -/
  active : rows.size > 0 ∨ (before.terminal = none ∧ terminal ≠ none)

/-- Extract the statement and the checked range from the actual SQLite
handle. The read can cross any number of intervening appends. -/
public theorem Opened.recorded (opened : Opened sqlite ledger journal)
    (read : journal.readback grant before rows terminal s = .ok (some after) t) :
    Recorded sqlite ledger journal.scope grant before rows terminal s t after := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle
  change SQLite.readback sqlite ledger scope grant before rows terminal s = .ok (some after) t at read
  apply Triple.of_ok read; unfold SQLite.readback
  set_option experimental.vcgen true in vcgen
  · cases ‹none = some after›
  · have h := ‹SQLite.checkRange _ _ _ _ = some after›
    simp [SQLite.checkRange, Option.bind_eq_some_iff, guard, Array.all_eq_true] at h
    rcases h with ⟨parsed, decoded, ordinals, covers, previous, retains, active⟩
    cases ‹_ = t›; simp only [SQLite.handle]
    refine ⟨⟨_, _, _, ‹_›, ‹_›, parsed⟩, by omega,
      fun row mem => let ⟨i, hi, eq⟩ := Array.mem_iff_getElem.mp mem; eq ▸ decoded i hi,
      ordinals, covers, fun m h => (previous (by simp [h])).symm.trans h,
      fun m h => (retains (by simp [h])).trans h, ?_⟩
    by_cases pos : rows.size > 0 <;> [exact .inl pos; exact .inr (active (by simpa using pos))]

/-- The exact receipt frontier returned by the queue reader. This does not
authenticate the SQL history or identify commitments on a copied ledger. -/
public def Saved (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant)
    (before : SQLite.Position) (items : Array SQLite.Receipt) (s t : World) : Prop :=
  SQLite.saved sqlite ledger scope grant before s = .ok items t

private theorem contains_receipts {required observed : Array SQLite.Receipt} {u : Unit}
    (ok : SQLite.checked (SQLite.covered required observed) s = .ok u t) :
    ∀ receipt ∈ required, receipt ∈ observed := by
  unfold SQLite.covered at ok; split at ok
  · rename_i all
    intro receipt member
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
    exact of_decide_eq_true (Array.all_eq_true.mp all i hi)
  · exact (EIO.throw_ok_absurd ok).elim

/-- Before a guarded allocation can proceed, the journal must read the
position and the corresponding receipt frontier. A nonempty frontier
requires one observation containing every retained key and citation. -/
public theorem Opened.verified {observe : IO (Array SQLite.Receipt)}
    (opened : Opened sqlite ledger journal)
    (done : journal.verify grant observe s = .ok () t) :
    ∃ pos retained u v,
      journal.position grant s = .ok pos u ∧
      Saved sqlite ledger journal.scope grant pos retained u v ∧
      (retained = #[] ∨ ∃ observed w,
        observe v = .ok observed w ∧ ∀ receipt ∈ retained, receipt ∈ observed) := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle
  change (SQLite.verify grant observe).run ⟨sqlite, ledger, scope⟩ s = .ok () t at done
  apply Triple.of_ReaderT_ok done; unfold SQLite.verify
  set_option experimental.vcgen true in vcgen
  · exact ⟨_, _, _, _, ‹_›, ‹_›, .inr ⟨_, _, ‹_›, contains_receipts ‹_›⟩⟩
  · exact ⟨_, _, _, _, ‹_›, ‹_›, .inl (by simp_all)⟩

/-- A successful concrete append requires one snapshot covering all saved
and newly submitted receipts, unless both arrays are empty. Durability
through commit requires continuation of that registry snapshot. -/
public theorem Opened.coverage {evidence : SQLite.Coverage}
    (opened : Opened sqlite ledger journal)
    (done : journal.append grant before page.reports page.terminal evidence s = .ok () t) :
    ∃ retained fresh v,
      Saved sqlite ledger journal.scope grant before retained s v ∧
      evidence.fresh = .ok fresh ∧
      (retained ++ fresh = #[] ∨ ∃ observed w,
        evidence.observe v = .ok observed w ∧
        ∀ receipt ∈ retained ++ fresh, receipt ∈ observed) := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle
  change SQLite.append sqlite ledger scope grant before page.reports page.terminal evidence s = .ok () t at done
  unfold SQLite.append at done
  cases action : SQLite.writePage sqlite ledger scope grant before page.reports page.terminal evidence s with
  | error cause u =>
    erw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ s), EIO.toBaseIO_eq_error.mpr action] at done
    exact absurd done interruption
  | ok val w =>
    cases val; unfold SQLite.writePage at action
    obtain ⟨last, u, indices, action⟩ := EIO.bind_ok action
    change forIn page.reports [:page.reports.size] (index before.next) s = .ok last u at indices
    rw [← Array.forIn_toList] at indices; cases (ordinals (by simp) indices).2
    obtain ⟨_, x, marker, action⟩ := EIO.bind_ok action
    have same : s = x := by
      clear * - marker; apply Triple.of_ok marker; unfold SQLite.validateMarker
      set_option experimental.vcgen true in vcgen <;> simp_all
    subst x
    obtain ⟨retained, v, saved, action⟩ := EIO.bind_ok action
    obtain ⟨fresh, _, built, action⟩ := EIO.bind_ok action
    obtain ⟨hEq, rfl⟩ := IO.ofExcept_ok built
    refine ⟨retained, fresh, v, saved, hEq, ?_⟩
    by_cases empty : (retained ++ fresh).isEmpty
    · exact .inl (by simpa using empty)
    · refine .inr ?_; apply Triple.of_ok action; set_option experimental.vcgen true in vcgen
      all_goals
        first
        | exact absurd (by simpa using empty) (by assumption : ¬(!(retained ++ fresh).isEmpty) = true)
        | exact ⟨_, _, by assumption, contains_receipts (by assumption)⟩

variable {registrations : RegistrationSource}

/-- A submitted page which returns successfully carries exactly the
parent replies for its new demands. All saved and fresh receipts are
covered by one parent inventory, unless both lists are empty. -/
public theorem SubmittedAs.snapshot {evidence : SQLite.Coverage}
    (submitted : SubmittedAs sqlite registrations journal registry limits rules grant work prior before page
      s t (.ok () u) evidence)
    (opened : Opened sqlite ledger journal) :
    ∃ parents retained v,
      ReportMaterialization.Runtime.Rounds registry (fun _ _ => pure ()) s parents t ∧
      (∀ p ∈ parents, p.1.origin.attempt = parent grant) ∧
      (parents.map (producerPair work.attempt)).map Prod.fst =
        due limits rules grant work (prior.toList.map (·.report.1.name)) page.reports.toList ∧
      evidence.fresh = .ok (parents.map encodeReceipt).toArray ∧
      Saved sqlite ledger journal.scope grant before retained t v ∧
      (retained ++ (parents.map encodeReceipt).toArray = #[] ∨ ∃ observed w,
        Inventory sqlite registrations grant observed v w ∧
        ∀ r ∈ retained ++ (parents.map encodeReceipt).toArray, r ∈ observed) := by
  obtain ⟨parents, calls, source, selected, wrote, encoded, inventory⟩ := submitted.encoded
  obtain ⟨retained, fresh, v, saved, built, seen⟩ := opened.coverage (page := page) wrote
  cases (Except.ok.inj (built.symm.trans encoded))
  exact ⟨_, _, _, calls, source, selected, encoded, saved,
    seen.imp_right fun ⟨observed, w, read, covered⟩ => ⟨observed, w, inventory _ _ _ read, covered⟩⟩

/-- A sequence of acknowledged submissions at one pinned scope. Each
saved array must read back the preceding accumulated payload at the
actual append state. No hypothesis specifies which rows were selected. -/
public inductive ReceiptReplay (sqlite ledger : System.FilePath) (scope : SQLite.Scope)
    (registrations : RegistrationSource) (registry : Registry) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) : Rows → SQLite.Position → Array SQLite.Receipt → Prop where
  /-- No demands or receipts precede the initial frontier. -/
  | empty : ReceiptReplay sqlite ledger scope registrations registry limits rules grant work [] ⟨0, none⟩ #[]
  /-- Read first answers, register the page, append its actual payload and
  continue the previous receipt array through this write. -/
  | append {xs : Rows} {before : SQLite.Position} {retained fresh : Array SQLite.Receipt}
      {journal : SQLite.Journal} {prior : SQLite.Rows}
      {page : Batch} {a s t u v : World} {evidence : SQLite.Coverage}
      (history : ReceiptReplay sqlite ledger scope registrations registry limits rules grant work xs before retained)
      (opened : Opened sqlite ledger journal) (pinned : journal.scope = scope)
      (lookup : Lookup sqlite ledger journal.scope grant xs before.next page.reports a)
      (read : journal.prior grant page.reports a = .ok prior s)
      (bounds : ∀ row ∈ prior, row.ordinal < before.next)
      (submitted : SubmittedAs sqlite registrations journal registry limits rules grant work prior before page
        s t (.ok () u) evidence)
      (saved : Saved sqlite ledger scope grant before retained t v)
      (built : evidence.fresh = .ok fresh) :
      ReceiptReplay sqlite ledger scope registrations registry limits rules grant work
        (xs ++ page.reports.toList) ⟨before.next + page.reports.size, page.terminal⟩ (retained ++ fresh)

/-- Extend the replay at a returned active visit. The continuity premise
only concerns the read reached by this submission. The new payload is
derived from the loop, including when the page selects nothing. -/
public theorem ReceiptReplay.extend {xs : Rows} {items : Array SQLite.Receipt}
    (history : ReceiptReplay sqlite ledger journal.scope registrations registry limits rules grant work xs before items)
    (opened : Opened sqlite ledger journal)
    (lookup : Lookup sqlite ledger journal.scope grant xs before.next page.reports s)
    (done : Accepted sqlite registrations journal registry limits rules grant work before page s t)
    (continuous : ∀ prior a b payload saved v,
      journal.prior grant page.reports s = .ok prior a →
      SubmittedAs sqlite registrations journal registry limits rules grant work prior before page a b (.ok () t) payload →
      Saved sqlite ledger journal.scope grant before saved b v → saved = items) :
    ∃ fresh, ReceiptReplay sqlite ledger journal.scope registrations registry limits rules grant work
      (xs ++ page.reports.toList) ⟨before.next + page.reports.size, page.terminal⟩ (items ++ fresh) := by
  obtain ⟨prior, a, b, read, bounds, payload, submitted⟩ := done
  obtain ⟨parents, previous, v, _, _, _, built, saved, _⟩ := submitted.snapshot opened
  rw [continuous _ _ _ _ _ _ read submitted saved] at saved
  exact ⟨_, .append history opened rfl lookup read bounds submitted saved built⟩

/-- Forget the checkpoint receipts to recover the ordinary page replay. -/
public theorem ReceiptReplay.replay {xs : Rows} {items : Array SQLite.Receipt}
    (history : ReceiptReplay sqlite ledger scope registrations registry limits rules grant work xs before items) :
    Replay sqlite ledger registry limits rules grant work xs before := by
  induction history with
  | empty => exact .empty
  | append _ opened _ lookup read bounds submitted _ _ ih =>
    exact .append ih opened lookup (Accepted.appended ⟨_, _, _, read, bounds, _, submitted⟩)

/-- The ordered receipt frontier agrees with an uninterrupted classification.
Each contributing pair came from an actual registration, and one snapshot
covers the entire nonempty frontier, including on a marker-only visit. -/
public theorem ReceiptReplay.covered {xs : Rows} {items : Array SQLite.Receipt}
    (history : ReceiptReplay sqlite ledger scope registrations registry limits rules grant work xs before items) :
    ∃ parents : ParentPairs,
      (∀ p ∈ parents, p.1.origin.attempt = parent grant ∧
        ∃ a b, registry.ensure p.1 a = .ok (.registered p.2) b) ∧
      (parents.map (producerPair work.attempt)).map Prod.fst = due limits rules grant work [] xs ∧
      items = (parents.map encodeReceipt).toArray ∧
      (items = #[] ∨ ∃ observed v w, Inventory sqlite registrations grant observed v w ∧
        ∀ r ∈ items, r ∈ observed) := by
  induction history with
  | empty => exact ⟨[], by simp, rfl, rfl, .inl rfl⟩
  | @append xs before retained fresh journal prior page a s t u v evidence
      _ opened pinned lookup read bounds submitted saved built ih =>
    obtain ⟨old, attributed, earlier, oldBytes, _⟩ := ih
    obtain ⟨parents, previous, x, calls, source, selected, encoded, observed, seen⟩ := submitted.snapshot opened
    rw [pinned] at observed; unfold Saved at observed saved; rw [saved] at observed
    cases observed; cases (Except.ok.inj (built.symm.trans encoded))
    refine ⟨old ++ parents, List.forall_mem_append.mpr ⟨attributed, fun p mem => ⟨source p mem, returned_call calls mem⟩⟩,
      ?_, by simp [oldBytes], seen.imp_right fun ⟨observed, w, read, covered⟩ => ⟨_, _, _, read, covered⟩⟩
    rw [List.map_append, List.map_append, earlier, selected, due_append, List.nil_append,
      due_congr (fun row asked _ => lookup.agrees opened read bounds row asked)]

/-- An error from the guarded write or its validation is ambiguous about
the durable page. It may occur before SQLite executes any statement. -/
public def WriteError (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant)
    (before : SQLite.Position) (rows : SQLite.Rows) (terminal : Seal)
    (s t : World) (cause : IO.Error) : Prop :=
  ∃ evidence, SQLite.writePage sqlite ledger scope grant before rows terminal evidence s = .error cause t

/-- Recover the actual check made by the append error path, including an
unavailable snapshot. The positive case is justified by the observed
range. Error text alone cannot establish it. -/
public theorem Opened.append_error {error : IO.Error} (opened : Opened sqlite ledger journal)
    (failed : AppendResult journal grant before rows terminal s (.error error t)) :
    ∃ cause u, WriteError sqlite ledger journal.scope grant before rows terminal s u cause ∧
      ((journal.readback grant before rows terminal u = .ok none t ∧ error = cause) ∨
        (∃ e, journal.readback grant before rows terminal u = .error e t ∧ error = cause) ∨
        ∃ pos, journal.readback grant before rows terminal u = .ok (some pos) t ∧
          Recorded sqlite ledger journal.scope grant before rows terminal u t pos) := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle
  obtain ⟨evidence, failed⟩ := failed
  change SQLite.append sqlite ledger scope grant before rows terminal evidence s = _ at failed
  unfold SQLite.append at failed
  cases write : SQLite.writePage sqlite ledger scope grant before rows terminal evidence s with
  | ok value w =>
    erw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ s), EIO.toBaseIO_eq_ok.mpr write] at failed
    cases value; exact (EIO.pure_error_absurd failed).elim
  | error cause u =>
    refine ⟨cause, u, ⟨_, write⟩, ?_⟩
    erw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ s), EIO.toBaseIO_eq_error.mpr write] at failed
    change SQLite.interrupted (SQLite.readback sqlite ledger scope grant before rows terminal) cause u =
      .error error t at failed
    unfold SQLite.interrupted at failed
    cases read : SQLite.readback sqlite ledger scope grant before rows terminal u with
    | error e v =>
      erw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ u), EIO.toBaseIO_eq_error.mpr read] at failed
      obtain ⟨rfl, rfl⟩ := EIO.throw_error_iff.mp failed; exact .inr (.inl ⟨e, read, rfl⟩)
    | ok pos v =>
      erw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ u), EIO.toBaseIO_eq_ok.mpr read] at failed
      rcases pos with _ | pos <;> obtain ⟨rfl, rfl⟩ := EIO.throw_error_iff.mp failed
      · exact .inl ⟨read, rfl⟩
      · exact .inr (.inr ⟨pos, read, opened.recorded read⟩)

end Readback

section ReceiptOrigin

/-- Evidence supplied by a particular selected positive row. -/
public def SuppliesIntent (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) (row : Row) (intent : SelectedIntent) : Prop :=
  ∃ (job : Iets.Job) (path : Option String),
    row.report.1.name = intent.origin.name ∧ row.report.1.result = .ok job ∧
    intent.origin.selection ∈ selectedOutputs rules intent.origin.name job ∧
    (intent.origin.selection, path) ∈ job.outputs ∧
    intent.origin.attempt = parent grant ∧ intent.ordinal = row.ordinal ∧
    build limits rules grant
      ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩, row.ordinal, intent.origin.name, job⟩
      intent.origin.selection = .ok intent.evidence

/-- A registration comes from the first answer at this name. The result
preserves its position even if a later report names the same derivation. -/
public def ReceiptOrigin (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) (seen : List (List String)) (rows : List Row) (intent : SelectedIntent) : Prop :=
  ∃ (before after : List Row) (row : Row),
    rows = before ++ row :: after ∧
    intent.origin.name ∉ seen ++ before.map (·.report.1.name) ∧
    SuppliesIntent limits rules grant work row intent

private theorem mem_due {rows : List Row} {seen : List (List String)} {item : Pending}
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
      exact ⟨row :: before, after, x, rfl, by simpa [demand, or_left_comm] using active⟩

private theorem of_projected {rows : List Row} {seen : List (List String)} {intent : SelectedIntent}
    (mem : intent ∈ (due limits rules grant work seen rows).filterMap (submit grant)) :
    ReceiptOrigin limits rules grant work seen rows intent := by
  obtain ⟨item, dueItem, submitted⟩ := List.mem_filterMap.mp mem
  obtain ⟨before, after, row, split, demandItem⟩ := mem_due dueItem
  by_cases fresh : row.report.1.name ∈ seen ++ before.map (·.report.1.name)
  · simp [demand, fresh] at demandItem
  · cases result : row.report.1.result with
    | error => simp [demand, fresh, result] at demandItem
    | ok job =>
      simp only [demand, fresh, ite_false, result, List.mem_map] at demandItem
      obtain ⟨output, selected, rfl⟩ := demandItem
      have belongs : output ∈ selectedOutputs rules row.report.1.name job := Array.mem_toList_iff.mp selected
      obtain ⟨_, path, declared⟩ := (mem_selectedOutputs_iff ..).mp belongs
      unfold submit at submitted; simp only [Except.toOption] at submitted
      split at submitted
      · rename_i bytes built; cases submitted
        exact ⟨before, after, row, split, fresh, job, path, rfl, result, belongs, declared, rfl, rfl, built⟩
      · contradiction

/-- Every confirmed registry answer keeps its position in the original
registration order and names the first eligible report at that position.
This conclusion needs no successful checkpoint append. -/
public theorem Registered.origins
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
  refine ⟨pairs, calls, exactOrder, fun index intent key found => ?_⟩
  have atIndex : expected[index]? = some intent := by rw [← exactOrder, List.getElem?_map, found]; rfl
  exact ⟨atIndex, of_projected (List.mem_of_getElem? atIndex)⟩

/-- The actual page read supplies the row at the cited absolute ordinal.
An authenticated prefix must cover this raw response under the original
grant and producer. Prior answers must account for relevant names in that
prefix. No checkpoint has to acknowledge this page. -/
public theorem ReceiptOrigin.at_poll {intent : SelectedIntent} {prefixRows : List Row}
    (origin : ReceiptOrigin limits rules grant work (names : List (List String)) page.reports.toList intent)
    (polled : Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source
      pos.next pos.terminal limit s = .ok (.ok page) t)
    (frontier : prefixRows.length = pos.next)
    (priorNames : ∀ row ∈ page.reports.toList,
      row.report.1.name ∈ names ↔ row.report.1.name ∈ prefixRows.map (·.report.1.name))
    (authentic : ∀ raw,
      (admittedReader journal grant work pos endpoint.reader).readPage work.attempt pos.next limit s = .ok (.page raw) t →
        prefixRows ++ raw.reports.toList <+: stream) :
    ∃ (raw : Batch) (row : Row) (index : Nat),
      (admittedReader journal grant work pos endpoint.reader).readPage work.attempt pos.next limit s = .ok (.page raw) t ∧
      raw.reports.toList[index]? = some row ∧
      stream[intent.ordinal]? = some row ∧ intent.ordinal = pos.next + index ∧
      row.report.1.name = intent.origin.name ∧
      (∃ earlier later, stream = earlier ++ row :: later ∧ earlier.length = intent.ordinal ∧
        intent.origin.name ∉ earlier.map (·.report.1.name)) ∧
      SuppliesIntent limits rules grant work row intent := by
  obtain ⟨before, after, row, sameRows, fresh, hsup⟩ := origin
  have ⟨_, _, name, _, _, _, _, ordinal, _⟩ := hsup
  have atRow : page.reports.toList[before.length]? = some row := by
    rw [sameRows, List.getElem?_append_right (Nat.le_refl _)]; simp
  have ord := congrArg (·[before.length]?) (poll_continuity polled).1
  rw [List.getElem?_map, atRow, List.getElem?_range' (by simpa using (List.getElem?_eq_some_iff.mp atRow).choose)] at ord
  have atOrdinal : intent.ordinal = pos.next + before.length := ordinal.trans (by simpa using ord)
  obtain ⟨_, raw, read, _, corrected⟩ := poll_fresh_raw polled
  obtain ⟨tail, covers⟩ := authentic raw read
  have split : stream = (prefixRows ++ before) ++ row :: (after ++ tail) := by
    rw [← covers, show raw.reports.toList = before ++ row :: after by simpa [corrected] using sameRows]
    simp [List.append_assoc]
  have length : (prefixRows ++ before).length = intent.ordinal := by simp [atOrdinal, frontier]
  have first : intent.origin.name ∉ (prefixRows ++ before).map (·.report.1.name) := by
    intro earlier; rw [List.map_append, List.mem_append] at earlier
    exact fresh (List.mem_append.mpr (earlier.imp (fun prev =>
      name ▸ (priorNames row (List.mem_of_getElem? atRow)).mpr (name.symm ▸ prev)) id))
  refine ⟨raw, row, before.length, read, by simpa [corrected] using atRow, ?_, atOrdinal, name,
    ⟨_, _, split, length, first⟩, hsup⟩
  rw [split, ← length, List.getElem?_append_right (Nat.le_refl _)]; simp

variable {intent : SelectedIntent} {key : Key}

/-- Tie a registration to the prior read immediately following its poll.
A lost reply needs a separately supplied registry effect. -/
public def CitedPass (journal : SQLite.Journal) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (rows : SQLite.Rows) (t : World)
    (intent : SelectedIntent) (key : Key) : Prop :=
  ∃ (registry : Writer), ∃ prior s u complete pairs lost hidden,
    journal.prior grant rows t = .ok prior s ∧
    Pass registry limits rules grant work prior rows s u complete pairs lost ∧
    Hidden lost hidden ∧ (intent, key) ∈ pairs ++ hidden

/-- Trace an actual positive transition, including an unanswered call whose
registry effect is known, to a poll in the history. The poll may precede an
interrupted registration loop or a failed checkpoint. -/
public theorem History.polled_origin
    (history : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
    (positive : (intent, key) ∈ all) :
    ∃ (ε : Type) (endpoint : Endpoint ε) (journal : SQLite.Journal) (before : SQLite.Position) (limit : Nat)
      (s t : World) (page raw : Batch) (row : Row) (index : Nat),
      Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
        before.next before.terminal limit s = .ok (.ok page) t ∧
      (admittedReader journal grant work before endpoint.reader).readPage work.attempt before.next limit s = .ok (.page raw) t ∧
      raw.reports.toList[index]? = some row ∧
      stream[intent.ordinal]? = some row ∧ intent.ordinal = before.next + index ∧
      row.report.1.name = intent.origin.name ∧
      (∃ earlier later, stream = earlier ++ row :: later ∧ earlier.length = intent.ordinal ∧
        intent.origin.name ∉ earlier.map (·.report.1.name)) ∧
      Opened sqlite ledger journal ∧ journal.scope = scope ∧
      CitedPass journal limits rules grant work page.reports t intent key ∧
      SuppliesIntent limits rules grant work row intent := by
  induction history with
  | start => contradiction
  | @visit xs pos state final all saved pairs hidden journal registry prior page complete commit
      lost ε endpoint a b c s t limit previous opened pinned _ polled source _ _ lookup read bounds
      pass effect _ _ ih =>
    rcases List.mem_append.mp positive with old | current
    · exact ih old
    have origin := of_projected ((pass.requests effect (lookup.agrees opened read bounds)).1.subset
      (List.mem_map.mpr ⟨(intent, key), current, rfl⟩))
    have authenticated : ∀ raw,
        (admittedReader journal grant work pos endpoint.reader).readPage work.attempt pos.next limit b = .ok (.page raw) c →
          xs ++ raw.reports.toList <+: stream := by
      intro raw result
      obtain ⟨_, raw', got, _, corrected⟩ := poll_fresh_raw polled
      rw [result] at got; cases got; simpa [corrected] using source
    obtain ⟨raw, row, index, readPage, atRaw, atStream, ordinal, name, first, supplies⟩ :=
      origin.at_poll polled previous.recovered.frontier (fun _ _ => Iff.rfl) authenticated
    exact ⟨ε, endpoint, journal, pos, limit, b, c, page, raw, row, index, polled,
      readPage, atRaw, atStream, ordinal, name, first, opened, pinned,
      ⟨registry, prior, s, t, complete, pairs, lost, hidden, read, pass, effect, current⟩, supplies⟩

/-- The current checkpoint accounts for this exact registration iff it
has passed the original row. The registry already replays the same key
on either side of that boundary, even without a seal. -/
public theorem History.saved_iff
    (history : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
    (positive : (intent, key) ∈ all) :
    ((intent, key) ∈ saved ↔ intent.ordinal < pos.next) ∧
    ∀ upper, state.ensure upper intent = (.registered key, state) := by
  have ok := history.recovered
  obtain ⟨known, requested⟩ := ok.retained _ positive
  refine ⟨⟨?_, ?_⟩, fun upper => state.ensure_replay upper _ _ known⟩
  · intro mem
    have selected : intent ∈ requests limits rules grant work xs := by
      rw [← ok.exactRequests]; exact List.mem_map.mpr ⟨_, mem, rfl⟩
    obtain ⟨before, after, row, split, _, _, _, _, _, _, _, _, ordinal, _⟩ := of_projected selected
    rw [ordinal, ← List.mem_range, ← ok.ordinals, split]
    exact List.mem_map.mpr ⟨row, by simp, rfl⟩
  · intro covered
    obtain ⟨_, _, _, _, _, _, _, _, _, row, _, _, _, _, atRow, _, name, _⟩ := history.polled_origin positive
    obtain ⟨tail, split⟩ := ok.prefixRows
    rw [← split, List.getElem?_append_left (by rwa [ok.frontier])] at atRow
    rw [← split, requests, due_append, List.filterMap_append] at requested
    rcases List.mem_append.mp requested with savedItem | later
    · change intent ∈ requests limits rules grant work xs at savedItem
      rw [← ok.exactRequests] at savedItem
      obtain ⟨⟨i, k⟩, mem, same⟩ := List.mem_map.mp savedItem
      obtain ⟨rfl, rfl⟩ := ok.unique (ok.returned _ mem) positive (congrArg (·.origin) same)
      exact mem
    · exact absurd (List.mem_append_left _ (List.mem_map.mpr ⟨row, List.mem_of_getElem? atRow, name⟩))
        (of_projected later).choose_spec.choose_spec.choose_spec.2.1

end ReceiptOrigin

end Hydra.Controller.NamedEvaluationMaterialization.Visit
