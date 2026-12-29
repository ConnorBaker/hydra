module

public import HydraFoundationProof.WP
public import HydraQueue.ReportMaterialization.Core
public import HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraQueue.ReportMaterialization.Core
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraRegistryLaws.Protocol.ReportMaterialization

/-! Receipt-only ordered registration passes, history-based continuity,
successful/interrupted/resumed registration loops, and full realization
inventory checks. -/

namespace Hydra.Controller.ReportMaterialization.Recovery

open Hydra.Completion (Key)
open Hydra.Evaluation (InputObservation Prefix)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Protocol.ReportMaterialization (Batch Obligation Path recorded)
open Hydra.Realization.Registration (Origin State Result)

section
variable {Name Selection Evidence : Type}
local notation "Item" => Obligation Name Selection Evidence
local notation "Registry" => State Attempt Name Selection Evidence
local notation "Receipt" => (Item × Key)

variable [DecidableEq (Origin Attempt Name Selection)] [DecidableEq Evidence]

/-- Successful registry calls in order, including calls whose replies
the consumer never received. Exact repeats occupy separate positions. -/
public inductive Calls (upper : Nat) (start : Registry) : Registry → List Receipt → Prop where
  /-- Before the first registration the registry is unchanged. -/
  | nil : Calls upper start start []
  /-- Append one successful registration or exact replay, recording its key. -/
  | snoc {state next receipts item key} (earlier : Calls upper start state receipts)
      (commit : state.ensure upper item = (Result.registered key, next)) : Calls upper start next (receipts ++ [(item, key)])

variable {upper : Nat} {start state final : State Attempt Name Selection Evidence} {receipts : List (Obligation Name Selection Evidence × Key)}

private theorem committed {item : Item} {key : Key} (commit : state.ensure upper item = (Result.registered key, final)) :
    recorded final item key := by
  cases h : state.bindings item.origin with
  | some bound =>
    by_cases same : bound.ordinal = item.ordinal ∧ bound.evidence = item.evidence
    · obtain ⟨_, _, k⟩ := bound; obtain ⟨rfl, rfl⟩ := same; rw [state.ensure_replay upper item k h] at commit; cases commit; exact h
    · rw [state.ensure_conflict upper item bound h same] at commit; cases commit
  | none =>
    by_cases room : state.next < upper ∧ state.next < UInt64.size
    · rw [state.ensure_fresh upper item h room] at commit; cases commit; simp [recorded]
    · rw [state.ensure_exhausted upper item h room] at commit; cases commit

/-- Every successful call still has its exact binding after the entire prefix. -/
private theorem Calls.recorded_all (calls : Calls upper start final receipts) : ∀ pair ∈ receipts, recorded final pair.1 pair.2 := by
  induction calls with
  | nil => simp
  | @snoc state _ _ item _ _ commit ih =>
    intro pair member; rcases List.mem_append.mp member with prior | last
    · have kept := state.binding_preserved upper item _ _ (ih pair prior); rwa [commit] at kept
    · obtain rfl := List.mem_singleton.mp last; exact committed commit

/-- Replay every committed occurrence from any registry still containing
those bindings. This includes lost replies and failed callbacks. -/
private theorem retry_of_recorded (state : Registry) (limit : Nat)
    (kept : ∀ pair ∈ receipts, recorded state pair.1 pair.2) : Calls limit state state receipts := by
  induction receipts using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton _ last ih =>
    exact .snoc (ih fun p h => kept p (List.mem_append_left _ h)) (state.ensure_replay limit last.1 last.2 (kept last (by simp)))

/-- How this pass ended. Failure of a callback says nothing about effects
it may have performed before the exception. -/
public inductive Exit (α : Type) where
  /-- A stop without a further commit, including an unanswered request. -/
  | interrupted
  /-- The registry reported a conflict or exhaustion. -/
  | refused (item : α)
  /-- The key is model information. The current reply was lost. -/
  | lost (pair : α × Key)
  /-- A confirmed receipt, followed by a per-receipt callback failure. -/
  | callbackFailed (pair : α × Key)
  /-- A failed final notification after all individual callbacks returned. -/
  | pageFailed
  /-- All applicable callbacks returned. The report guard remains separate. -/
  | complete

/-- Successfully returned per-receipt callbacks, in order, and the last
observation. `pageFailed` concerns the separate final batch notification. -/
public structure Pass (α : Type) where
  /-- The receipt callbacks that returned normally. -/
  returned : List (α × Key)
  /-- Reason the exchange ended, including unobserved registry effects. -/
  exit : Exit α

variable {α : Type}

/-- Received registrations include the reply whose callback failed. -/
public def Pass.confirmed (pass : Pass α) : List (α × Key) :=
  match pass.exit with | .callbackFailed pair => pass.returned ++ [pair] | _ => pass.returned

/-- The registry can have committed one more call than was confirmed. -/
public def Pass.committed (pass : Pass α) : List (α × Key) :=
  match pass.exit with | .lost pair => pass.returned ++ [pair] | _ => pass.confirmed

/-- The observed lists are nested by occurrence, even for repeated intents. -/
public theorem Pass.prefixes (pass : Pass α) : pass.returned <+: pass.confirmed ∧ pass.confirmed <+: pass.committed := by
  obtain ⟨_, exit⟩ := pass; cases exit <;> simp [confirmed, committed]

/-- One pass of the ordered receipt-only policy. An interruption can occur
at any prefix, including before the next registry call or on a bad report.
The reported refusal has no effect on the registry. -/
public structure Run (upper : Nat) (start final : Registry) (items : List Item)
    (pass : Pass Item) : Prop where
  /-- The successful registry operations form an exact sequential history. -/
  calls : Calls upper start final pass.committed
  /-- Their requests follow the fixed selection order. -/
  order : pass.committed.map Prod.fst <+: items
  /-- A refusal concerns the next request. Completion accounts for all requests. -/
  ending : match pass.exit with
    | .refused item => ∃ tail, items = pass.returned.map Prod.fst ++ item :: tail ∧
        (final.ensure upper item = (.conflict, final) ∨ final.ensure upper item = (.exhausted, final))
    | .pageFailed => items = pass.returned.map Prod.fst ∧ items ≠ []
    | .complete => items = pass.returned.map Prod.fst
    | _ => True

variable {pass : Pass (Obligation Name Selection Evidence)}
  {items : List (Obligation Name Selection Evidence)}

/-- Replay the committed prefix without allocation, even after exhaustion. -/
public theorem Run.retry (run : Run upper start final items pass) (limit : Nat) :
    Calls limit final final pass.committed :=
  retry_of_recorded final limit run.calls.recorded_all

/-- Confirmations stay exact despite a later call or callback failure. -/
public theorem Run.confirmed (run : Run upper start final items pass) :
    ∀ pair ∈ pass.confirmed, recorded final pair.1 pair.2 :=
  fun pair member => run.calls.recorded_all pair (pass.prefixes.2.subset member)

/-- Intents with a receipt, ignoring multiplicity for session projection only. -/
public def seen (pairs : List (α × Key)) : Set α := {item | item ∈ pairs.map Prod.fst}

omit [DecidableEq (Origin Attempt Name Selection)] [DecidableEq Evidence] in
private theorem working (selected : Set Item) (chosen : seen receipts ⊆ selected)
    (kept : ∀ pair ∈ receipts, recorded final pair.1 pair.2) :
    Path selected (recorded final) (fun _ => False) .ready (.working (seen receipts) (seen receipts)) := by
  induction receipts using List.reverseRecOn with
  | nil => rw [show seen ([] : List Receipt) = ∅ by ext; simp [seen]]; exact .single ⟨.receivePage⟩
  | append_singleton earlier last ih =>
    obtain ⟨item, key⟩ := last
    have split : seen (earlier ++ [(item, key)]) = insert item (seen earlier) := by ext; simp [seen, or_comm]
    rw [split] at chosen ⊢; obtain ⟨member, prior⟩ := Set.insert_subset_iff.mp chosen
    exact .tail (.tail (ih prior fun p h => kept p (List.mem_append_left _ h)) ⟨.request item member⟩)
      ⟨.registered item key (Set.mem_insert _ _) (kept (item, key) (by simp))⟩

variable {Source Id Input Provenance Job Diagnostic Outcome : Type}
variable [DecidableEq Name] [DecidableEq (Except Diagnostic Job)]
local notation "Page" => Batch Source (Name × Except Diagnostic Job) Outcome Name Selection Evidence
local notation "Table" => Prefix Id Input Provenance Name Job Diagnostic Outcome

/-- Proposal for the next checkpoint, before separate terminal projection.
A failed guard leaves the old position and table together for retry. -/
public noncomputable def advance (batch : Page)
    (encode : InputObservation Id Input Provenance → Source) (before : Table) {pass : Pass Item}
    (_run : Run upper start final batch.intents pass) :
    Option (Hydra.Protocol.EvaluationPages.Cursor Source Outcome × Table) := by
  classical
  exact if pass.exit = .complete ∧ encode before.source = batch.cursor.source then
    (acceptReports before batch.page.reports.toList).toOption.map (batch.next, ·) else none

variable (batch : Batch Source (Name × Except Diagnostic Job) Outcome Name Selection Evidence)
    (encode : InputObservation Id Input Provenance → Source)
    (before : Prefix Id Input Provenance Name Job Diagnostic Outcome)

/-- Successful advancement requires every occurrence, including repeats.
The accepted prefix and confirmed registrations project to the existing
checkpoint and receipt-only consumer session. -/
public theorem projected (run : Run upper start final batch.intents pass)
    {cursor : Hydra.Protocol.EvaluationPages.Cursor Source Outcome} {after : Table}
    (step : advance batch encode before run = some (cursor, after)) :
    cursor = batch.next ∧ pass.exit = .complete ∧ pass.confirmed = pass.returned ∧
      pass.returned.map Prod.fst = batch.intents ∧ Checkpoint batch encode before after (seen pass.confirmed) ∧
      Path batch.selected (recorded final) (fun _ => False) .ready (.checkpointed (seen pass.confirmed)) := by
  unfold advance at step; split at step <;> [skip; contradiction]
  rename_i good; cases accepted : acceptReports before batch.page.reports.toList with
  | error => simp [accepted, Except.toOption] at step
  | ok table =>
    simp [accepted, Except.toOption] at step; obtain ⟨rfl, rfl⟩ := step
    have all := run.ending; rw [good.1] at all
    have returned : pass.confirmed = pass.returned := by simp [Pass.confirmed, good.1]
    have equal : batch.selected = seen pass.confirmed := by
      change batch.intents = pass.returned.map Prod.fst at all; simp [seen, Batch.selected, returned, all]
    have guard : Checkpoint batch encode before table (seen pass.confirmed) := ⟨good.2, accepted, equal.subset⟩
    exact ⟨rfl, good.1, returned, all.symm, guard, guard.project (working batch.selected equal.symm.subset run.confirmed)⟩

section Ordered

open _root_.Hydra.Protocol.ReportMaterialization
open _root_.Hydra.Protocol.ReportMaterialization.Ordered (Event Prefix session round success prefix_trace checkpoint_iff)

omit [DecidableEq (Origin Attempt Name Selection)] [DecidableEq Evidence]
  [DecidableEq Name] [DecidableEq (Except Diagnostic Job)] in
private theorem mtr_of_prefix {α : Type} {items : List α} {recorded : α → Key → Prop} {guard : Prop}
    {rest : List α} (p : Ordered.Prefix items rest) {s : Ordered.State items} {evs : List (Ordered.Event α)}
    (kept : ∀ pair ∈ p.returned, recorded pair.1 pair.2)
    (tail : (Ordered.session items recorded guard).MTr (.working p) evs s) :
    (Ordered.session items recorded guard).MTr .ready ((.page :: p.returned.flatMap Ordered.round) ++ evs) s :=
  (Cslib.LTS.MTr.append_iff _).mpr ⟨_, Ordered.prefix_trace p kept, tail⟩

omit [DecidableEq (Origin Attempt Name Selection)] [DecidableEq Evidence]
  [DecidableEq Name] [DecidableEq (Except Diagnostic Job)] in
/-- Candidate events before validating the report guard. Only a complete
exchange proposes a checkpoint. A lost reply reveals no key. An interruption
specifies the returned prefix alone, leaving any in-flight call unspecified. -/
public def Pass.proposal (pass : Pass α) : List (Ordered.Event α) :=
  let earlier := Ordered.Event.page :: pass.returned.flatMap Ordered.round
  match pass.exit with
  | .interrupted => earlier
  | .lost (item, _) => earlier ++ [.request item, .lost item]
  | .refused item => earlier ++ [.request item, .refused item]
  | .callbackFailed (item, key) => earlier ++ [.request item, .receipt item key, .callbackFailed]
  | .pageFailed => earlier ++ [.pageFailed]
  | .complete => Ordered.success pass.returned

omit [DecidableEq (Origin Attempt Name Selection)] [DecidableEq Evidence]
  [DecidableEq Name] [DecidableEq (Except Diagnostic Job)] in
/-- Only a normal exit proposes a checkpoint. -/
public theorem Pass.checkpoint_mem (pass : Pass α) :
    Ordered.Event.checkpoint ∈ pass.proposal ↔ pass.exit = .complete := by
  obtain ⟨_, exit⟩ := pass; cases exit <;> simp [proposal, Ordered.success, List.mem_flatMap, Ordered.round]

private def returnedPair : Ordered.Event α → Option (α × Key)
  | .returned item key => some (item, key)
  | _ => none

private theorem success_returns (pairs : List (α × Key)) :
    (Ordered.success pairs).filterMap returnedPair = pairs := by
  unfold Ordered.success; split <;> simp [returnedPair, List.filterMap_flatMap, Ordered.round]

omit [DecidableEq (Origin Attempt Name Selection)] [DecidableEq Evidence]
  [DecidableEq Name] [DecidableEq (Except Diagnostic Job)] in
/-- A checkpointed word itself determines the complete list of returned
receipts. The observer needs no information about unobserved calls. -/
public theorem Pass.ordered_returns (pass : Pass α) {items : List α}
    {recorded : α → Key → Prop} {guard : Prop} {p : Ordered.Prefix items []}
    (trace : (Ordered.session items recorded guard).MTr .ready pass.proposal (.checkpointed p)) :
    pass.exit = .complete ∧ p.returned = pass.returned := by
  have word := ((Ordered.checkpoint_iff p _).mp trace).1
  have complete := pass.checkpoint_mem.mp (by rw [word]; simp [Ordered.success])
  rw [proposal, complete] at word
  exact ⟨complete, by simpa only [success_returns] using congrArg (List.filterMap returnedPair) word.symm⟩

/-- Check the source and the full ordered report fold independently of
registration, including for a page with no selected intents. -/
public def ReportGuard (after : Table) : Prop :=
  encode before.source = batch.cursor.source ∧ acceptReports before batch.page.reports.toList = .ok after

/-- For this pass, advancement is equivalent to an ordered checkpoint
on its proposed events with the same returned receipts and final registry.
An interrupted prefix may still admit an extension in the session. -/
public theorem advance_iff_ordered (after : Table) (run : Run upper start final batch.intents pass) :
    advance batch encode before run = some (batch.next, after) ↔
    ∃ p : Ordered.Prefix batch.intents [],
      (Ordered.session batch.intents (recorded final) (ReportGuard batch encode before after)).MTr
        .ready pass.proposal (.checkpointed p) := by
  constructor
  · intro step
    obtain ⟨_, complete, confirmed, all, guard, _⟩ := projected batch encode before run step
    let p : Ordered.Prefix batch.intents [] := ⟨pass.returned, by simpa using all⟩
    exact ⟨p, (Ordered.checkpoint_iff p _).mpr ⟨by simp [Pass.proposal, complete, p], ⟨guard.sourceMatches, guard.reportsAccepted⟩, by simpa only [confirmed, p] using run.confirmed⟩⟩
  · rintro ⟨p, trace⟩
    obtain ⟨_, ⟨source, accepted⟩, _⟩ := (Ordered.checkpoint_iff p _).mp trace
    simp [advance, (pass.ordered_returns trace).1, source, accepted, Except.toOption]

end Ordered
end

end Hydra.Controller.ReportMaterialization.Recovery

namespace Hydra.Controller.ReportMaterialization.Runtime

section History

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Realization.Registration (Intent Origin)
open Hydra.WP

variable {Selection Evidence : Type}
local notation "Item" => Intent Attempt (List String) Selection Evidence
local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) Selection Evidence
local notation "Provider" => Registry Attempt (List String) Selection Evidence

/-- Earlier bindings remain exact. Other origins and the allocation cursor
may change. -/
@[expose] public def Keeps (before after : Model) : Prop :=
  ∀ item key, recorded before item key → recorded after item key

/-- Local provider obligation. From a represented registry, a positive reply
followed by a normally returning receipt callback leaves a represented
extension containing that exact binding. No requirement on other replies. -/
@[expose] public def Reflects (rep : World → Model → Prop) (registry : Provider)
    (callback : Item → Key → IO Unit) : Prop :=
  ∀ u v w state item key, rep u state →
    registry.ensure item u = .ok (.registered key) v →
    callback item key v = .ok () w →
    ∃ next, rep w next ∧ Keeps state next ∧ recorded next item key

variable [DecidableEq (Origin Attempt (List String) Selection)] [DecidableEq Evidence]

public theorem same_pairs (state : Model) (xs ys : List (Item × Key))
    (same : xs.map Prod.fst = ys.map Prod.fst)
    (first : ∀ p ∈ xs, recorded state p.1 p.2)
    (second : ∀ p ∈ ys, recorded state p.1 p.2) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using same.symm
  | cons x xs ih =>
    cases ys with | nil => simp at same | cons y ys =>
      obtain ⟨i, k⟩ := x; obtain ⟨_, l⟩ := y; simp only [List.map_cons, List.cons.injEq] at same
      obtain ⟨rfl, same⟩ := same
      cases (state.ensure_replay 0 i k (first (i, k) (by simp))).symm.trans (state.ensure_replay 0 i l (second (i, l) (by simp)))
      rw [ih ys same (fun p h => first p (List.mem_cons_of_mem _ h)) (fun p h => second p (List.mem_cons_of_mem _ h))]

/-- The reference transitions linearized between observations, including
other clients, negative replies and changed allocation limits. -/
@[expose] public def history (initial : Model) (calls : List (Nat × Item)) : Model :=
  calls.foldl (fun state call => (state.ensure call.1 call.2).2) initial

/-- Every earlier binding survives a finite reference history. -/
public theorem history_keeps (initial : Model) (calls : List (Nat × Item)) : Keeps initial (history initial calls) := by
  induction calls generalizing initial with
  | nil => exact fun _ _ h => h
  | cons call _ ih => exact fun item key binding => ih _ item key (initial.binding_preserved call.1 call.2 _ _ binding)

/-- A positive transition between two histories preserves the starting
bindings and establishes its own receipt, even if the reply goes unseen. -/
public theorem hidden_receipt {initial next : Model} {item : Item} {key : Key} {limit : Nat}
    (prior : List (Nat × Item)) (positive : (history initial prior).ensure limit item = (.registered key, next))
    (later : List (Nat × Item)) : Keeps initial (history next later) ∧ recorded (history next later) item key := by
  have one : Recovery.Calls limit (history initial prior) next [(item, key)] := .snoc .nil positive
  refine ⟨fun old k h => ?_, history_keeps next later _ _ (one.recorded_all (item, key) (by simp))⟩
  have kept := (history initial prior).binding_preserved limit item _ _ (history_keeps initial prior old k h)
  rw [positive] at kept; exact history_keeps next later _ _ kept

end History

section Loops

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Protocol.ReportMaterialization.Ordered (Prefix session round success prefix_trace checkpoint_iff)
open Hydra.Realization.Registration (Intent Origin Result)
open Hydra.WP Std.WP

variable {Id Input Provenance Event Job Diagnostic Terminal Observation Selection Evidence : Type}
local notation "Table" => Ingestion.ReportTable Id Input Provenance Job Diagnostic Terminal
local notation "Citation" => Core.AcceptedReport Id Input Provenance Job
local notation "Item" => Intent Attempt (List String) Selection Evidence
local notation "Pairs" => Array (Item × Key)

variable [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (interpret : Event → List String × Except Diagnostic Job)
    (observe : Job → Observation)
    (registry : Registry Attempt (List String) Selection Evidence)
    (attempt : Attempt)
    (select : Core.AcceptedReport Id Input Provenance Job → Array Selection)
    (evidence : Core.AcceptedReport Id Input Provenance Job → Selection → Evidence)
    (onReceipt : Intent Attempt (List String) Selection Evidence → Key → IO Unit)

/-- The selections of one row in their original order. -/
public def requests (report : Option Citation) : List Item :=
  match report with
  | none => []
  | some c => (select c).toList.map (c.intent evidence)

/-- Reproduce the successful classifier and selector, ignoring keys and IO. -/
public def appendRow (prior : Table × List Item) (row : ReportAt Event) :
    Option (Table × List Item) := do
  let (next, result) := Core.selectRow observe attempt prior.1 ⟨row.ordinal, interpret row.report⟩
  return (next, prior.2 ++ requests select evidence (← result.toOption))

section
variable {observe attempt interpret select evidence}
    {prior next : Ingestion.ReportTable Id Input Provenance Job Diagnostic Terminal}
    {row : ReportAt (List String × Except Diagnostic Job)}

/-- On success the table remains open, with its source and the first answer
at each name. Only a fresh positive answer supplies a citation. -/
public theorem selectRow_success {selected : Option Citation}
    (ok : Core.selectRow observe attempt prior row = (next, .ok selected)) :
    prior.phase = .open ∧ next.phase = .open ∧ next.source = prior.source ∧
    (∀ name, next.reports[name]? = prior.reports[name]?.or
      (if row.report.1 = name then some row.report.2 else none)) ∧
    selected = (if prior.reports[row.report.1]? = none then
      row.report.2.toOption.map fun job => ⟨attempt, prior.source, row.ordinal, row.report.1, job⟩
      else none) := by
  obtain ⟨_, name, answer⟩ := row
  cases phase : prior.phase <;> cases old : prior.reports[name]? <;>
    simp [Core.selectRow, Ingestion.ReportTable.offer, phase, old, Hydra.Evaluation.Phase.offerDisposition] at ok
  · obtain ⟨rfl, rfl⟩ := ok
    refine ⟨rfl, rfl, rfl, fun n => ?_, rfl⟩
    by_cases same : name = n <;> simp_all [Std.HashMap.getElem?_insert]
  · have same : next = prior ∧ selected = none := by
      repeat' split at ok
      all_goals simp_all
    obtain ⟨rfl, rfl⟩ := same
    refine ⟨rfl, phase, rfl, fun n => ?_, rfl⟩
    by_cases equal : name = n <;> simp_all

/-- A refusal retains the exact checkpoint and can concern only the current row. -/
public theorem selectRow_rejected {e : Error}
    (bad : (Core.selectRow observe attempt prior row).2 = .error e) :
    (Core.selectRow observe attempt prior row).1 = prior ∧
      (e = .conflictingReport row.ordinal row.report.1 ∨ e = .closed row.ordinal) := by
  unfold Core.selectRow Ingestion.ReportTable.offer at *
  dsimp only at *
  generalize prior.phase.offerDisposition prior.reports[row.report.1]? row.report.2 = d at *
  cases d <;> simp at bad ⊢
  · repeat' split at bad
    all_goals cases bad
    all_goals exact .inl rfl
  · exact .inr bad.symm

/-- A citation is possible exactly at a first, open, positive report. -/
public theorem selectRow_cited_iff {report : Citation} :
    (∃ next, Core.selectRow observe attempt prior row = (next, .ok (some report))) ↔
    prior.phase = .open ∧ prior.reports[row.report.1]? = none ∧
      ∃ job, row.report.2 = .ok job ∧ report = ⟨attempt, prior.source, row.ordinal, row.report.1, job⟩ := by
  constructor
  · rintro ⟨next, ok⟩
    obtain ⟨phase, _, _, _, cited⟩ := selectRow_success ok
    split at cited <;> [rename_i fresh; contradiction]
    obtain ⟨job, positive, rfl⟩ := Option.map_eq_some_iff.mp cited.symm
    refine ⟨phase, fresh, job, ?_, rfl⟩
    cases h : row.report.2 <;> rw [h] at positive <;> cases positive; rfl
  · rintro ⟨phase, fresh, job, positive, rfl⟩
    simp [Core.selectRow, Ingestion.ReportTable.offer, phase, fresh, positive,
      Hydra.Evaluation.Phase.offerDisposition, Except.toOption]

/-- A successful request fold step appends exactly the selections of one
successful classification, in order. -/
public theorem appendRow_success {before after : Table × List Item} {row : ReportAt Event}
    (ok : appendRow interpret observe attempt select evidence before row = some after) :
    ∃ citation, Core.selectRow observe attempt before.1 ⟨row.ordinal, interpret row.report⟩ = (after.1, .ok citation) ∧
      after.2 = before.2 ++ requests select evidence citation := by
  unfold appendRow at ok
  generalize Core.selectRow observe attempt before.1 ⟨row.ordinal, interpret row.report⟩ = result at *
  obtain ⟨_, _ | _⟩ := result <;> cases ok
  exact ⟨_, rfl, rfl⟩

end

/-- The sequence of positive replies and normally returning callbacks in
the Lean IO semantics. This does not establish durable registry effects. -/
public inductive Rounds (s : World) : List (Item × Key) → World → Prop where
  /-- No calls before the first selected intent. -/
  | nil : Rounds s [] s
  /-- A positive reply followed by the corresponding receipt callback. -/
  | push {ps u v w item key}
      (earlier : Rounds s ps u)
      (registered : registry.ensure item u = .ok (.registered key) v)
      (returned : onReceipt item key v = .ok () w) :
      Rounds s (ps ++ [(item, key)]) w

/-- The classifier through the interrupted row, the exact earlier exchanges
and the unanswered call. No information is needed about later rows or
about whether the last call committed. -/
public def Unanswered (prior : Table) (rows : Array (ReportAt Event)) (s t : World)
    (ordinal : Nat) (cause : IO.Error) (pairs : List (Item × Key)) (item : Item) (remaining : List Item) : Prop :=
  ∃ earlier row later z next u, rows.toList = earlier ++ row :: later ∧
    row.ordinal = ordinal ∧ item.ordinal = ordinal ∧ item.origin.attempt = attempt ∧
    earlier.foldlM (appendRow interpret observe attempt select evidence) (prior, []) = some z ∧
    z.2 <+: pairs.map Prod.fst ∧
    appendRow interpret observe attempt select evidence z row = some (next, pairs.map Prod.fst ++ item :: remaining) ∧
    Rounds registry onReceipt s pairs u ∧ registry.ensure item u = .error cause t

/-- A returned rejection or IO error ends registration at this request.
Only a throwing callback has a positive key for this last occurrence. -/
public inductive FinalCall (item : Item) (u t : World) : Except IO.Error Error → Prop where
  /-- The registry reported a conflicting binding for this origin. -/
  | conflict (reply : registry.ensure item u = .ok .conflict t) : FinalCall item u t (.ok (.registrationConflict item.ordinal))
  /-- The registry reported that no fresh request identifier was available. -/
  | exhausted (reply : registry.ensure item u = .ok .exhausted t) : FinalCall item u t (.ok (.registrationExhausted item.ordinal))
  /-- The registration action raised an IO error. Its durable effect remains unknown. -/
  | unanswered (cause : IO.Error) (reply : registry.ensure item u = .error cause t) :
      FinalCall item u t (.ok (.registrationIO item.ordinal cause))
  /-- The registry returned this key before the receipt callback raised an IO error. -/
  | callback (key : Key) (v : World) (cause : IO.Error)
      (reply : registry.ensure item u = .ok (.registered key) v) (failed : onReceipt item key v = .error cause t) :
      FinalCall item u t (.error cause)

/-- The row either fails classification before any request or supplies the
next request after the normally returned callbacks. Remaining selections
belong to this row only. Later rows need not even classify. -/
public def Stopped (prior : Table) (rows : Array (ReportAt Event)) (s t : World)
    (reason : Except IO.Error Error) (pairs : List (Item × Key)) : Prop :=
  ∃ first row later z, rows.toList = first ++ row :: later ∧
    first.foldlM (appendRow interpret observe attempt select evidence) (prior, []) = some z ∧
    ((∃ e, reason = .ok e ∧ (Core.selectRow observe attempt z.1 ⟨row.ordinal, interpret row.report⟩).2 = .error e ∧
        z.2 = pairs.map Prod.fst ∧ Rounds registry onReceipt s pairs t) ∨
      ∃ item rest next u, item.ordinal = row.ordinal ∧ item.origin.attempt = attempt ∧ z.2 <+: pairs.map Prod.fst ∧
        appendRow interpret observe attempt select evidence z row = some (next, pairs.map Prod.fst ++ item :: rest) ∧
        Rounds registry onReceipt s pairs u ∧ FinalCall registry onReceipt item u t reason)

private theorem stopped_of_call {prior : Table} {rows : Array (ReportAt Event)}
    {first : List (ReportAt Event)} {row : ReportAt Event} {later : List (ReportAt Event)}
    {table : Table} {obs : Citation} {pairs innerPairs : List (Item × Key)}
    {selPref selSuff : List Selection} {sel : Selection} {s u t : World} {reason : Except IO.Error Error}
    (hsplit : rows.toList = first ++ row :: later)
    (hfold : first.foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
      some (table, pairs.map Prod.fst))
    (hsel : (Core.selectRow observe attempt table ⟨row.ordinal, interpret row.report⟩).2 = .ok (some obs))
    (hselSplit : (select obs).toList = selPref ++ sel :: selSuff)
    (hitems : pairs.map Prod.fst ++ selPref.map (obs.intent evidence) = innerPairs.map Prod.fst)
    (hrounds : Rounds registry onReceipt s innerPairs u)
    (hcall : obs.ordinal = row.ordinal → FinalCall registry onReceipt (obs.intent evidence sel) u t reason) :
    Stopped interpret observe registry attempt select evidence onReceipt prior rows s t reason innerPairs := by
  obtain ⟨_, _, _, _, cited⟩ := selectRow_cited_iff.mp ⟨_, Prod.ext rfl hsel⟩
  have atRow := congrArg Core.AcceptedReport.ordinal cited
  let next := (Core.selectRow observe attempt table ⟨row.ordinal, interpret row.report⟩).1
  refine ⟨first, row, later, (table, pairs.map Prod.fst), hsplit, hfold,
    .inr ⟨obs.intent evidence sel, selSuff.map (obs.intent evidence), next, u,
      atRow, congrArg Core.AcceptedReport.attempt cited, ⟨_, hitems⟩, ?_, hrounds, hcall atRow⟩⟩
  simp [appendRow, next, hsel, Except.toOption, requests, hselSplit, ← hitems, List.append_assoc]

private theorem registerRows_triple (prior : Table) (rows : Array (ReportAt Event)) (s : World) :
    Triple (Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt)
      (fun u => u = s)
      (fun res t => match res with
        | .ok (next, pairs) =>
          rows.toList.foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
            some (next, pairs.toList.map Prod.fst) ∧ Rounds registry onReceipt s pairs.toList t
        | .error e =>
          ∃ pairs, Stopped interpret observe registry attempt select evidence onReceipt prior rows s t (.ok e) pairs)
      (fun cause t =>
        ∃ pairs, Stopped interpret observe registry attempt select evidence onReceipt prior rows s t (.error cause) pairs) := by
  unfold Core.registerRows
  set_option experimental.vcgen true in vcgen
  case inv1 =>
    exact fun pref suff ⟨ret, table, pairs⟩ w =>
      (ret = none ∧ pref.foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
          some (table, pairs.toList.map Prod.fst) ∧ Rounds registry onReceipt s pairs.toList w) ∨
      (∃ e, ret = some (.error e) ∧ suff = [] ∧
        ∃ ps, Stopped interpret observe registry attempt select evidence onReceipt prior rows s w (.ok e) ps)
  case inv2 =>
    rename_i pref cur suff hsplit ret table pairs w0 hinv hsel obs hobs
    exact fun selPref selSuff ⟨ret2, innerPairs⟩ w =>
      (ret2 = none ∧ pairs.toList.map Prod.fst ++ selPref.map (obs.intent evidence) =
          innerPairs.toList.map Prod.fst ∧ Rounds registry onReceipt s innerPairs.toList w) ∨
      (∃ e, ret2 = some (.error e) ∧ selSuff = [] ∧
        ∃ ps, Stopped interpret observe registry attempt select evidence onReceipt prior rows s w (.ok e) ps)
  case vc1 => exact .inl ⟨rfl, rfl, .nil⟩
  case vc12 => cases ‹Except.ok _ = Except.error _›
  case vc8 =>
    dsimp only at *
    rcases ‹_ ∧ List.foldlM _ _ _ = some _ ∧ _ ∨ _› with ⟨_, _, _⟩ | _ <;> [skip; simp_all]
    rcases ‹_ ∧ _ ++ _ = _ ∧ _ ∨ _› with ⟨_, hitems, hrounds⟩ | _ <;> [skip; simp_all]
    refine .inl ⟨rfl, ?_, ?_⟩
    · dsimp only [registrations]; rw [Array.toList_push, List.map_append, List.map_append, List.map_singleton, ← List.append_assoc, hitems]; rfl
    · dsimp only [registrations]; rw [Array.toList_push]; cases ‹Except.ok _ = Except.ok _›; exact .push hrounds ‹_› ‹_›
  case vc7 =>
    dsimp only at *
    rcases ‹_ ∧ List.foldlM _ _ _ = some _ ∧ _ ∨ _› with ⟨_, _, _⟩ | _ <;> [skip; simp_all]
    rcases ‹_ ∧ _ ++ _ = _ ∧ _ ∨ _› with ⟨_, _, hrounds⟩ | _ <;> [skip; simp_all]
    exact .inl ⟨rfl, by simp_all [appendRow, Except.toOption, requests, table], hrounds⟩
  case vc14 =>
    dsimp only at *; rcases ‹_ ∨ _› with ⟨_, _, hrounds⟩ | _ <;> [skip; simp_all]
    have hnone : ‹Option Citation› = none := by cases h' : ‹Option Citation› <;> simp_all
    exact .inl ⟨rfl, by simp_all [appendRow, Except.toOption, requests, table], hrounds⟩
  case vc15 =>
    dsimp only at *; rcases ‹_ ∨ _› with ⟨_, hfold, hrounds⟩ | _ <;> [skip; simp_all]
    exact .inr ⟨_, rfl, rfl, _, _, _, _, _, by simpa using ‹ForIn.toList rows = _›, hfold, .inl ⟨_, rfl, ‹_›, rfl, hrounds⟩⟩
  all_goals
    dsimp only at *
    first
    | (rcases ‹_ ∧ List.foldlM _ _ _ = some _ ∧ _ ∨ _› with ⟨_, hfold, _⟩ | _ <;> [skip; simp_all]
       rcases ‹_ ∧ _ ++ _ = _ ∧ _ ∨ _› with ⟨_, hitems, hrounds⟩ | _ <;> [skip; simp_all]
       subst selected; try cases ‹Except.ok _ = Except.ok _›
       first
       | exact ⟨_, stopped_of_call interpret observe registry attempt select evidence onReceipt
           (by simpa using ‹ForIn.toList rows = _›) hfold ‹_› (by simpa using ‹ForIn.toList (select _) = _›) hitems hrounds (fun _ => .callback _ _ _ ‹_› ‹_›)⟩
       | exact .inr ⟨_, rfl, rfl, _, stopped_of_call interpret observe registry attempt select evidence onReceipt
           (by simpa using ‹ForIn.toList rows = _›) hfold ‹_› (by simpa using ‹ForIn.toList (select _) = _›) hitems hrounds
           (fun atRow => by first | exact atRow ▸ .conflict ‹_› | exact atRow ▸ .exhausted ‹_› | exact atRow ▸ .unanswered _ ‹_›)⟩)
    | (try cases ‹Except Error (Table × Pairs)›) <;> rcases ‹_ ∨ _› with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ <;> simp_all

variable {s t : World}

/-- The successful IO loop returns exactly the classifier's table and the
ordered requests, including every repeated selection. -/
public theorem registerRows_returns (prior : Table) (rows : Array (ReportAt Event)) (next : Table) (pairs : Pairs)
    (ok : Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt s = .ok (.ok (next, pairs)) t) :
    rows.toList.foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
      some (next, pairs.toList.map Prod.fst) ∧ Rounds registry onReceipt s pairs.toList t := by
  have hwp := (registerRows_triple interpret observe registry attempt select evidence onReceipt prior rows s).le_wp s rfl
  rwa [EIO.wp_apply_eq, ok] at hwp

/-- This loop has no uncaught IO failure except a receipt callback after
a positive reply. Returned page errors and exceptions stay distinct. -/
public theorem registerRows_stopped (prior : Table) (rows : Array (ReportAt Event)) (reason : Except IO.Error Error)
    (failed : Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt s =
      match reason with | .ok e => .ok (.error e) t | .error cause => .error cause t) :
    ∃ pairs, Stopped interpret observe registry attempt select evidence onReceipt prior rows s t reason pairs := by
  have hwp := (registerRows_triple interpret observe registry attempt select evidence onReceipt prior rows s).le_wp s rfl
  cases reason <;> rwa [EIO.wp_apply_eq, failed] at hwp

/-- A registration IO error locates the invocation in the exact ordered
selection prefix, regardless of whether later rows would be accepted. -/
public theorem registerRows_lost (prior : Table) (rows : Array (ReportAt Event)) (n : Nat) (cause : IO.Error)
    (failed : Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt s =
      .ok (.error (.registrationIO n cause)) t) :
    ∃ pairs item rest, Unanswered interpret observe registry attempt select evidence onReceipt
      prior rows s t n cause pairs item rest := by
  obtain ⟨pairs, first, row, later, z, split, fold, stop⟩ := registerRows_stopped
    interpret observe registry attempt select evidence onReceipt prior rows (.ok (.registrationIO n cause)) failed
  rcases stop with ⟨_, eq, classified, _⟩ | ⟨item, rest, next, u, ord, producer, starts, step, history, last⟩
  · cases eq
    rcases (selectRow_rejected classified).2 with _ | _ <;> contradiction
  · cases last with | unanswered _ lost =>
      exact ⟨pairs, item, rest, first, row, later, z, next, u, split, ord.symm, rfl, producer, fold, starts, step, history, lost⟩

/-- The batch has no work, or it obtains one reply array, matches the
registered prefix positionally and runs each callback in order. Surplus
replies are ignored. Neither case asserts durable registry effects. -/
@[expose] public def BatchRounds (s : World) (pairs : List (Item × Key)) (t : World) : Prop :=
  (pairs = [] ∧ s = t) ∨
  (pairs ≠ [] ∧ ∃ results u,
    registry.ensureBatch (pairs.map Prod.fst).toArray s = .ok results u ∧
    pairs.map (fun p => Result.registered p.2) <+: results.toList ∧
    forM pairs (fun p => onReceipt p.1 p.2) u = .ok () t)

/-- Locate a returned pair in that very batch, with the callback worlds
connected to the reply and to both adjacent runs of callbacks. -/
public theorem BatchRounds.notified {registry : Registry Attempt (List String) Selection Evidence}
    {onReceipt : Item → Key → IO Unit} {pairs : List (Item × Key)} {item : Item} {key : Key}
    (rounds : BatchRounds registry onReceipt s pairs t) (mem : (item, key) ∈ pairs) :
    ∃ before after results u v w, pairs = before ++ (item, key) :: after ∧
      registry.ensureBatch (pairs.map Prod.fst).toArray s = .ok results u ∧
      pairs.map (fun p => Result.registered p.2) <+: results.toList ∧
      forM before (fun p => onReceipt p.1 p.2) u = .ok () v ∧
      onReceipt item key v = .ok () w ∧
      forM after (fun p => onReceipt p.1 p.2) w = .ok () t := by
  rcases rounds with ⟨rfl, _⟩ | ⟨_, results, u, batch, replies, callbacks⟩
  · contradiction
  obtain ⟨before, after, pos⟩ := List.append_of_mem mem
  rw [pos, List.forM_append, List.forM_cons] at callbacks
  obtain ⟨⟨⟩, v, earlier, rest⟩ := EIO.bind_ok callbacks
  obtain ⟨⟨⟩, w, callback, later⟩ := EIO.bind_ok rest
  exact ⟨before, after, results, u, v, w, pos, batch, replies, earlier, callback, later⟩

private theorem scanRows_returns (prior : Table) (rows : Array (ReportAt Event)) (next : Table) (pending : Array Item)
    (ok : Core.scanRows interpret observe attempt prior rows select evidence = (next, pending, none)) :
    rows.toList.foldlM (appendRow interpret observe attempt select evidence) (prior, []) = some (next, pending.toList) := by
  unfold Core.scanRows at ok
  refine Std.WP.Id.of_run_eq_wp ok (fun result => result.2.2 = none →
    rows.toList.foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
      some (result.1, result.2.1.toList)) ?_ rfl
  clear ok
  set_option experimental.vcgen true in vcgen
  case inv1 =>
    exact fun pref suff ⟨ret, table, items⟩ => match ret with
      | none => pref.foldlM (appendRow interpret observe attempt select evidence) (prior, []) = some (table, items.toList)
      | some (_, _, failure) => suff = [] ∧ failure ≠ none
  case inv2 =>
    rename_i items _ report _
    exact fun sels _ out => out.toList = items.toList ++ sels.map (report.intent evidence)
  case vc1 => rfl
  case vc2 => subst_vars; exact (‹_ ∧ _ ≠ _›.2 rfl).elim
  case vc3 => rename_i h _; subst_vars; simpa only [Std.Internal.ForIn.toList_array] using h
  case vc4 => exact ⟨rfl, Option.some_ne_none _⟩
  case vc6 => exact (List.append_nil _).symm
  case vc8 => simp only [pending, Array.toList_push, List.map_append, List.map_singleton, List.append_assoc, *]
  all_goals
    rw [Std.Internal.ForIn.toList_array] at *
    cases ‹Option (Table × Array Item × Option Error)›
    · simp only [List.foldlM_append, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, appendRow, Except.toOption, requests, table, List.append_nil, *]
    · cases ‹_ ∧ _›.1

private theorem registerRowsBatch_returns (prior : Table) (rows : Array (ReportAt Event)) (next : Table) (pairs : Pairs)
    (ok : Core.registerRowsBatch interpret observe registry attempt prior rows select evidence onReceipt s =
      .ok (.ok (next, pairs)) t) :
    ∃ pending, Core.scanRows interpret observe attempt prior rows select evidence = (next, pending, none) ∧
      pairs.toList.map Prod.fst = pending.toList ∧ BatchRounds registry onReceipt s pairs.toList t := by
  apply Triple.of_ok ok; clear ok; unfold Core.registerRowsBatch
  generalize Core.scanRows interpret observe attempt prior rows select evidence = info
  obtain ⟨table, pending, err⟩ := info
  have complete (noErr : ∀ e, err ≠ some e) :=
    congrArg (fun end? => (table, pending, end?)) (Option.eq_none_iff_forall_ne_some.mpr noErr)
  set_option experimental.vcgen true in vcgen
  -- Each callback advances both the response prefix and the returned pairs by one.
  case inv1 =>
    rename_i u _
    exact fun pref suff ⟨ret, pairs⟩ v => match ret with
      | some (.ok _) => False
      | some (.error _) => suff = []
      | none => pairs.toList.map Prod.fst = pref ∧
          pairs.toList.map (fun p => Result.registered p.2) = results.toList.take pairs.size ∧
          forM pairs.toList (fun p => onReceipt p.1 p.2) u = .ok () v
  case vc1 => exact ⟨rfl, rfl, by dsimp only [registrations]; rw [List.forM_nil, EIO.pure_eq]⟩
  case vc5 =>
    rename_i ret _ _ inv _ reply _ _ called
    rcases ret with _ | (_ | _) <;> dsimp only at inv <;> try contradiction
    obtain ⟨ordered, received, earlier⟩ := inv
    dsimp only [registrations]
    rw [Array.toList_push, Array.size_push, List.map_append, List.map_append, ordered, received,
      List.take_add_one, Array.getElem?_toList, reply]
    refine ⟨rfl, rfl, ?_⟩
    rw [List.forM_append, List.forM_cons, List.forM_nil, EIO.bind_of_ok _ earlier,
      EIO.bind_of_ok _ called, EIO.pure_eq]
  case vc6 | vc7 => rfl
  all_goals
    subst_vars
    first | contradiction | obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ‹Except.ok _ = Except.ok _›)
  all_goals refine ⟨pending, complete ‹_›, ?_⟩
  case vc4 =>
    rw [Std.Internal.ForIn.toList_array] at *
    dsimp only at *
    obtain ⟨ordered, received, called⟩ := ‹_ = pending.toList ∧ _›
    refine ⟨ordered, .inr ⟨?_, results, _, ?_, ?_, called⟩⟩
    · intro nil; rw [nil, List.map_nil] at ordered
      have head := ‹pending[0]? = some _›
      rw [← Array.getElem?_toList, ← ordered] at head; contradiction
    · rwa [ordered, Array.toArray_toList]
    · rw [received]; exact List.take_prefix _ _
  case vc10 =>
    refine ⟨?_, .inl ⟨rfl, rfl⟩⟩
    change [] = pending.toList; symm
    rw [← List.head?_eq_none_iff, List.head?_eq_getElem?, Array.getElem?_toList]
    exact Option.eq_none_iff_forall_ne_some.mpr ‹_›

variable {Source : Type}
local notation "Checkpoint" => Core.State Source Id Input Provenance Event Job Diagnostic Terminal
local notation "Page" => Core.Progress Source Id Input Provenance Event Job Diagnostic Terminal Selection Evidence

private theorem step_spec [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    (reader : Journal.Reader Source Event Terminal) (prior : Checkpoint) (limit : Nat)
    {mode : Core.RegistrationMode} {res : Except Error Page}
    (ok : Core.step mode reader interpret observe registry prior limit select evidence onReceipt s = .ok res t)
    (notRemote : ∀ e, res ≠ .error (.remote e)) :
    ∃ progress u, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u ∧
      let register := match mode with
        | .sequential => Core.registerRows (onReceipt := onReceipt)
        | .batch => Core.registerRowsBatch (onReceipt := onReceipt)
      let run := register interpret observe registry prior.cursor.attempt prior.table progress.reports select evidence u
      match res with
      | .ok page => ∃ accepted,
          run = .ok (.ok (accepted, page.registrations)) t ∧
          page.state.cursor = progress.cursor ∧
          page.state.table = (match progress.cursor.outcome with | none => accepted | some o => accepted.finish o)
      | .error e => run = .ok (.error e) t := by
  simp only [Core.step, pure_bind, EIO.bind_ok_iff] at ok
  obtain ⟨report, u, poll, rest⟩ := ok
  cases report with
  | error _ => exact (notRemote _ (EIO.pure_ok rest).1.symm).elim
  | ok progress =>
    obtain ⟨result, _, registered, rest⟩ := EIO.bind_ok rest
    refine ⟨progress, u, poll, ?_⟩
    rcases result with e | ⟨table, receipts⟩ <;> obtain ⟨rfl, rfl⟩ := EIO.pure_ok rest
    · exact registered
    · exact ⟨table, registered, rfl, by dsimp only; cases progress.cursor.outcome <;> rfl⟩

/-- The actual step polls once, selects from just those fresh rows, and
returns the corresponding receipts. Finishing the table is a separate
consequence of observing the terminal marker. -/
public theorem step_returns [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    (reader : Journal.Reader Source Event Terminal) (prior : Checkpoint) (limit : Nat) (page : Page)
    (ok : Core.step .sequential reader interpret observe registry prior limit select evidence onReceipt s = .ok (.ok page) t) :
    ∃ progress u table, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u ∧
      progress.reports.toList.foldlM (appendRow interpret observe prior.cursor.attempt select evidence) (prior.table, []) =
        some (table, page.registrations.toList.map Prod.fst) ∧
      Rounds registry onReceipt u page.registrations.toList t ∧ page.state.cursor = progress.cursor ∧
      page.state.table = (match progress.cursor.outcome with | none => table | some outcome => table.finish outcome) := by
  obtain ⟨progress, u, poll, accepted, hreg, cursor, table⟩ :=
    step_spec interpret observe registry select evidence onReceipt reader prior limit ok (by simp)
  obtain ⟨order, rounds⟩ := registerRows_returns interpret observe registry _ select evidence onReceipt prior.table _ _ _ hreg
  exact ⟨progress, u, accepted, poll, order, rounds, cursor, table⟩

/-- Batch mode classifies the same fresh rows. Its replies and callbacks
belong to one ordered exchange starting in the exact post-poll world. -/
public theorem step_batch_returns [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    (reader : Journal.Reader Source Event Terminal) (prior : Checkpoint) (limit : Nat) (page : Page)
    (ok : Core.step .batch reader interpret observe registry prior limit select evidence onReceipt s = .ok (.ok page) t) :
    ∃ progress u table, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u ∧
      progress.reports.toList.foldlM (appendRow interpret observe prior.cursor.attempt select evidence) (prior.table, []) =
        some (table, page.registrations.toList.map Prod.fst) ∧
      BatchRounds registry onReceipt u page.registrations.toList t ∧ page.state.cursor = progress.cursor ∧
      page.state.table = (match progress.cursor.outcome with | none => table | some outcome => table.finish outcome) := by
  obtain ⟨progress, u, poll, accepted, hreg, cursor, table⟩ :=
    step_spec interpret observe registry select evidence onReceipt reader prior limit ok (by simp)
  obtain ⟨pending, scan, paired, rounds⟩ :=
    registerRowsBatch_returns interpret observe registry _ select evidence onReceipt prior.table _ _ _ hreg
  refine ⟨progress, u, accepted, poll, ?_, rounds, cursor, table⟩
  rw [paired]; exact scanRows_returns interpret observe _ select evidence _ _ _ pending scan

omit [DecidableEq Job] [DecidableEq Diagnostic] in
/-- The page gate used by `consume` skips only empty batches. If notification
throws, the observed exception and old checkpoint survive together. -/
public theorem notify_result (prior : Checkpoint) (page : Page) (notify : Page → IO Unit) (u : World) :
    let result := Core.notify prior page notify u
    (result.val = (page.state, .ok ()) ∧
      ((page.registrations.toList = [] ∧ result.state = u) ∨
        (page.registrations.toList ≠ [] ∧ notify page u = .ok () result.state))) ∨
    (∃ e, page.registrations.toList ≠ [] ∧ notify page u = .error e result.state ∧ result.val = (prior, .error (.io e))) := by
  unfold Core.notify; dsimp only; split
  · rename_i h; rw [BaseIO.pure_eq]; exact .inl ⟨rfl, .inl ⟨by simpa using h, rfl⟩⟩
  · rename_i h; have nonempty : page.registrations.toList ≠ [] := by simpa using h
    rw [BaseIO.bind_eq]; cases call : notify page u with
    | ok a _ => cases a; rw [EIO.toBaseIO_eq_ok.mpr call]; dsimp only; rw [BaseIO.pure_eq]; exact .inl ⟨rfl, .inr ⟨nonempty, rfl⟩⟩
    | error e _ => rw [EIO.toBaseIO_eq_error.mpr call]; dsimp only; rw [BaseIO.pure_eq]; exact .inr ⟨e, nonempty, rfl, rfl⟩

end Loops

end Hydra.Controller.ReportMaterialization.Runtime
