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
public theorem Calls.recorded_all (calls : Calls upper start final receipts) : ∀ pair ∈ receipts, recorded final pair.1 pair.2 := by
  induction calls with
  | nil => simp
  | @snoc state _ _ item _ _ commit ih =>
    intro pair member; rcases List.mem_append.mp member with prior | last
    · have kept := state.binding_preserved upper item _ _ (ih pair prior); rwa [commit] at kept
    · obtain rfl := List.mem_singleton.mp last; exact committed commit

/-- Replay every committed occurrence from any registry still containing
those bindings. This includes lost replies and failed callbacks. -/
public theorem retry_of_recorded (state : Registry) (limit : Nat)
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

/-- Interruption, a source mismatch, or rejection anywhere on the page
preserves the old checkpoint. Exact retry recovers the committed prefix. -/
public theorem blocked_retry (run : Run upper start final batch.intents pass)
    (stop : pass.exit ≠ .complete ∨ encode before.source ≠ batch.cursor.source ∨
      ∃ cause, acceptReports before batch.page.reports.toList = .error cause) (limit : Nat) :
    advance batch encode before run = none ∧
    (advance batch encode before run).getD (batch.cursor, before) = (batch.cursor, before) ∧
    Calls limit final final pass.committed := by
  have blocked : advance batch encode before run = none := by
    unfold advance; split <;> [skip; rfl]
    rename_i good; rcases stop with failed | mismatch | ⟨_, conflict⟩
    · exact absurd good.1 failed
    · exact absurd good.2 mismatch
    · simp [conflict, Except.toOption]
  exact ⟨blocked, by rw [blocked]; rfl, run.retry limit⟩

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

/-- If every occurrence committed, even losing the very last reply or
failing the batch callback admits a successful exact retry. This assumes
the same page, choices and evidence, and successful callback returns on
retry. It makes no delivery or callback idempotence promise. -/
public theorem retry_complete_iff (run : Run upper start final batch.intents pass) (after : Table) (limit : Nat) :
    (∃ replay : Run limit final final batch.intents ⟨pass.committed, .complete⟩,
      advance batch encode before replay = some (batch.next, after)) ↔
    pass.committed.map Prod.fst = batch.intents ∧ encode before.source = batch.cursor.source ∧
      acceptReports before batch.page.reports.toList = .ok after := by
  refine ⟨fun ⟨replay, step⟩ => let ⟨_, _, _, all, guard, _⟩ := projected batch encode before replay step; ⟨all, guard.sourceMatches, guard.reportsAccepted⟩,
    fun ⟨all, source, accepted⟩ => ⟨⟨run.retry limit, run.order, all.symm⟩, by simp [advance, source, accepted, Except.toOption]⟩⟩

/-- Set coverage alone misses the second occurrence. The protocol can
checkpoint after one receipt and one lost reply for the same intent.
The ordered policy blocks, and a retry can return both original keys. -/
public theorem duplicate_loss {item : Item} {key : Key}
    (twice : batch.intents = [item, item]) (first : start.ensure upper item = (Result.registered key, final))
    (source : encode before.source = batch.cursor.source) {after : Table}
    (accepted : acceptReports before batch.page.reports.toList = .ok after) :
    let pair := (item, key); let pass : Pass Item := ⟨[pair], .lost pair⟩
    ∃ run : Run upper start final batch.intents pass, advance batch encode before run = none ∧
      Path batch.selected (recorded final) (fun _ => False) .ready (.checkpointed (seen pass.confirmed)) ∧
      ∃ replay : Run upper final final batch.intents ⟨[pair, pair], .complete⟩,
        advance batch encode before replay = some (batch.next, after) := by
  let pair := (item, key); let loss : Pass Item := ⟨[pair], .lost pair⟩
  have run : Run upper start final batch.intents loss :=
    ⟨Calls.snoc (Calls.snoc .nil first) (final.ensure_replay upper item key (committed first)), by rw [twice]; exact List.prefix_refl _, trivial⟩
  refine ⟨run, (blocked_retry batch encode before run (Or.inl (by simp [loss])) upper).1, ?_,
    (retry_complete_iff batch encode before run after upper).mpr ⟨twice.symm, source, accepted⟩⟩
  have equal : batch.selected = seen loss.confirmed := by ext; simp [Batch.selected, twice, seen, loss, Pass.confirmed, pair]
  exact (((working batch.selected equal.symm.subset run.confirmed).tail
    (show Hydra.Protocol.ReportMaterialization.Step batch.selected (recorded final) (fun _ => False) _
      (.working (insert item (seen loss.confirmed)) (seen loss.confirmed)) from ⟨.request item (by simp [Batch.selected, twice])⟩)).tail
    ⟨.replyLost item (Set.mem_insert _ _)⟩).tail ⟨.checkpoint equal.subset⟩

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

omit [DecidableEq Name] [DecidableEq (Except Diagnostic Job)] in
/-- Every incomplete exchange has an ordered trace, independently of the
report guard. Interruption records a prefix which might still admit an
extension. The other failures are observed explicitly in the word. -/
public theorem Run.failure_trace {items : List Item}
    (run : Run upper start final items pass) (incomplete : pass.exit ≠ .complete) (guard : Prop) :
    ∃ t, (Ordered.session items (recorded final) guard).MTr .ready pass.proposal t := by
  obtain ⟨returned, exit⟩ := pass
  have kept : ∀ pair ∈ returned, recorded final pair.1 pair.2 := fun p h => run.confirmed p ((Pass.prefixes _).1.subset h)
  have ordering := run.order; have ending := run.ending
  cases exit with
  | complete => contradiction
  | interrupted => obtain ⟨tail, split⟩ := ordering; exact ⟨_, Ordered.prefix_trace (rest := tail) ⟨returned, split⟩ kept⟩
  | refused item =>
    obtain ⟨tail, split, _⟩ := ending; let p : Ordered.Prefix items (item :: tail) := ⟨returned, split.symm⟩
    exact ⟨_, mtr_of_prefix p kept (.stepL (.request p) (.stepL (.refused p) .refl))⟩
  | lost pair =>
    obtain ⟨item, key⟩ := pair; obtain ⟨tail, split⟩ := ordering
    let p : Ordered.Prefix items (item :: tail) := ⟨returned, by simpa [Pass.committed] using split⟩
    exact ⟨_, mtr_of_prefix p kept (.stepL (.request p) (.stepL (.lost p) .refl))⟩
  | callbackFailed pair =>
    obtain ⟨item, key⟩ := pair; obtain ⟨tail, split⟩ := ordering
    let p : Ordered.Prefix items (item :: tail) := ⟨returned, by simpa [Pass.committed, Pass.confirmed] using split⟩
    exact ⟨_, mtr_of_prefix p kept (.stepL (.request p) (.stepL (.receipt p (run.confirmed (item, key) (by simp [Pass.confirmed]))) (.stepL (.callbackFailed p key) .refl)))⟩
  | pageFailed =>
    obtain ⟨split, nonempty⟩ := ending; let p : Ordered.Prefix items [] := ⟨returned, by simpa using split.symm⟩
    have present : p.returned ≠ [] := fun empty => nonempty (split.trans (by rw [show returned = [] from empty]; rfl))
    exact ⟨_, mtr_of_prefix p kept (.stepL (.pageFailed p present) .refl)⟩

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

/-- Any successful ordered word justified by a fixed registry admits
a new pass with exactly these events and keys, starting and ending in
that registry. This infers no previous allocation or callback history. -/
public theorem ordered_replay (after : Table) {p : Ordered.Prefix batch.intents []}
    {events : List (Ordered.Event (Obligation Name Selection Evidence))}
    (trace : (Ordered.session batch.intents (recorded final) (ReportGuard batch encode before after)).MTr
      .ready events (.checkpointed p)) (limit : Nat) :
    let pass : Pass (Obligation Name Selection Evidence) := ⟨p.returned, .complete⟩
    ∃ replay : Run limit final final batch.intents pass,
      pass.proposal = events ∧ advance batch encode before replay = some (batch.next, after) := by
  intro pass; obtain ⟨word, _, kept⟩ := (Ordered.checkpoint_iff p _).mp trace
  have all : p.returned.map Prod.fst = batch.intents := by simpa using p.split
  have run : Run limit final final batch.intents pass := ⟨retry_of_recorded final limit kept, by rw [← all]; exact List.prefix_refl _, all.symm⟩
  have same : pass.proposal = events := word.symm
  refine ⟨run, same, (advance_iff_ordered batch encode before after run).mpr ⟨p, ?_⟩⟩; rwa [same]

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

/-- A successful exchange satisfies `Reflects` when its positive reply has
a reference linearization point and all intervening operations through
callback return are reference transitions. -/
public theorem reflects_of_history (rep : World → Model → Prop)
    (provider : Provider) (callback : Item → Key → IO Unit)
    (linear : ∀ u v w state item key, rep u state →
      provider.ensure item u = .ok (.registered key) v → callback item key v = .ok () w →
      ∃ prior limit next later, (history state prior).ensure limit item = (.registered key, next) ∧
        rep w (history next later)) :
    Reflects rep provider callback := by
  intro u v w state item key represented success returned
  obtain ⟨prior, limit, next, later, positive, finish⟩ := linear u v w state item key represented success returned
  exact ⟨_, finish, hidden_receipt prior positive later⟩

end History

section Loops

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Protocol.ReportMaterialization.Ordered (Prefix session round success prefix_trace checkpoint_iff)
open Hydra.Realization.Registration (Intent Origin)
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
  let (next, report) ← (Core.selectRow observe attempt prior.1
    ⟨row.ordinal, interpret row.report⟩).toOption
  return (next, prior.2 ++ requests select evidence report)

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

private theorem selected_citation (prior next : Table) (row : ReportAt Event) (c : Citation)
    (ok : Core.selectRow observe attempt prior ⟨row.ordinal, interpret row.report⟩ = .ok (next, some c)) :
    c.ordinal = row.ordinal ∧ c.attempt = attempt := by
  unfold Core.selectRow at ok; repeat' split at ok
  all_goals simp at ok
  obtain ⟨_, _, _, rfl⟩ := ok; exact ⟨rfl, rfl⟩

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
    ((∃ e, reason = .ok e ∧ Core.selectRow observe attempt z.1 ⟨row.ordinal, interpret row.report⟩ = .error e ∧
        z.2 = pairs.map Prod.fst ∧ Rounds registry onReceipt s pairs t) ∨
      ∃ item rest next u, item.ordinal = row.ordinal ∧ item.origin.attempt = attempt ∧ z.2 <+: pairs.map Prod.fst ∧
        appendRow interpret observe attempt select evidence z row = some (next, pairs.map Prod.fst ++ item :: rest) ∧
        Rounds registry onReceipt s pairs u ∧ FinalCall registry onReceipt item u t reason)

private theorem stopped_of_call {prior : Table} {rows : Array (ReportAt Event)}
    {first : List (ReportAt Event)} {row : ReportAt Event} {later : List (ReportAt Event)}
    {table accepted : Table} {obs : Citation} {pairs innerPairs : List (Item × Key)}
    {selPref selSuff : List Selection} {sel : Selection} {s u t : World} {reason : Except IO.Error Error}
    (hsplit : rows.toList = first ++ row :: later)
    (hfold : first.foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
      some (table, pairs.map Prod.fst))
    (hsel : Core.selectRow observe attempt table ⟨row.ordinal, interpret row.report⟩ = .ok (accepted, some obs))
    (hselSplit : (select obs).toList = selPref ++ sel :: selSuff)
    (hitems : pairs.map Prod.fst ++ selPref.map (obs.intent evidence) = innerPairs.map Prod.fst)
    (hrounds : Rounds registry onReceipt s innerPairs u)
    (hcall : obs.ordinal = row.ordinal → FinalCall registry onReceipt (obs.intent evidence sel) u t reason) :
    Stopped interpret observe registry attempt select evidence onReceipt prior rows s t reason innerPairs := by
  obtain ⟨atRow, atAttempt⟩ := selected_citation interpret observe attempt table accepted row obs hsel
  refine ⟨first, row, later, (table, pairs.map Prod.fst), hsplit, hfold,
    .inr ⟨obs.intent evidence sel, selSuff.map (obs.intent evidence), accepted, u,
      atRow, atAttempt, ⟨_, hitems⟩, ?_, hrounds, hcall atRow⟩⟩
  simp [appendRow, hsel, Except.toOption, requests, hselSplit, ← hitems, List.append_assoc]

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
    exact .inl ⟨rfl, by simp_all [appendRow, Except.toOption, requests], hrounds⟩
  case vc14 =>
    dsimp only at *; rcases ‹_ ∨ _› with ⟨_, _, hrounds⟩ | _ <;> [skip; simp_all]
    have hnone : ‹Option Citation› = none := by cases h' : ‹Option Citation› <;> simp_all
    exact .inl ⟨rfl, by simp_all [appendRow, Except.toOption, requests], hrounds⟩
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
    unfold Core.selectRow at classified
    repeat' split at classified
    all_goals cases classified
  · cases last with | unanswered _ lost =>
      exact ⟨pairs, item, rest, first, row, later, z, next, u, split, ord.symm, rfl, producer, fold, starts, step, history, lost⟩

variable {Source : Type}
local notation "Checkpoint" => Core.State Source Id Input Provenance Event Job Diagnostic Terminal
local notation "Page" => Core.Progress Source Id Input Provenance Event Job Diagnostic Terminal Selection Evidence

private theorem step_spec [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    (reader : Journal.Reader Source Event Terminal) (prior : Checkpoint) (limit : Nat) {res : Except Error Page}
    (ok : Core.step reader interpret observe registry prior limit select evidence onReceipt s = .ok res t)
    (notRemote : ∀ e, res ≠ .error (.remote e)) :
    ∃ progress u, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u ∧
      match res with
      | .ok page => ∃ accepted,
          Core.registerRows interpret observe registry prior.cursor.attempt prior.table
            progress.reports select evidence onReceipt u = .ok (.ok (accepted, page.registrations)) t ∧
          page.state.cursor = progress.cursor ∧
          page.state.table = (match progress.cursor.outcome with | none => accepted | some o => accepted.finish o)
      | .error e =>
          Core.registerRows interpret observe registry prior.cursor.attempt prior.table
            progress.reports select evidence onReceipt u = .ok (.error e) t := by
  apply Triple.of_ok ok; unfold Core.step
  set_option experimental.vcgen true in vcgen <;> subst_vars <;>
    first
    | exact (notRemote _ rfl).elim
    | (refine ⟨_, _, ‹_›, _, ‹_›, rfl, ?_⟩; dsimp only; split
       · first | rfl | (rename_i hOut _ _ _ heq; cases hOut.symm.trans heq)
       · first | exact (‹∀ o : Terminal, _ = some o → False› _ ‹_›).elim | (rename_i hOut _ _ _ _ heq; cases hOut.symm.trans heq; rfl))
    | exact ⟨_, _, ‹_›, ‹_›⟩

/-- The actual step polls once, selects from just those fresh rows, and
returns the corresponding receipts. Finishing the table is a separate
consequence of observing the terminal marker. -/
public theorem step_returns [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    (reader : Journal.Reader Source Event Terminal) (prior : Checkpoint) (limit : Nat) (page : Page)
    (ok : Core.step reader interpret observe registry prior limit select evidence onReceipt s = .ok (.ok page) t) :
    ∃ progress u table, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u ∧
      progress.reports.toList.foldlM (appendRow interpret observe prior.cursor.attempt select evidence) (prior.table, []) =
        some (table, page.registrations.toList.map Prod.fst) ∧
      Rounds registry onReceipt u page.registrations.toList t ∧ page.state.cursor = progress.cursor ∧
      page.state.table = (match progress.cursor.outcome with | none => table | some outcome => table.finish outcome) := by
  obtain ⟨progress, u, poll, accepted, hreg, cursor, table⟩ :=
    step_spec interpret observe registry select evidence onReceipt reader prior limit ok (by simp)
  obtain ⟨order, rounds⟩ := registerRows_returns interpret observe registry _ select evidence onReceipt prior.table _ _ _ hreg
  exact ⟨progress, u, accepted, poll, order, rounds, cursor, table⟩

/-- A throwing per-receipt callback follows an observed positive reply.
The ordered session stops with this key secured under the supplied receipt
interpretation, even on the last selection. No callback delivery or durable
external effect follows from this IO observation. -/
public theorem registerRows_callback (prior : Table) (rows : Array (ReportAt Event)) (cause : IO.Error)
    (failed : Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt s = .error cause t) :
    ∃ first row later next items item rest key u v,
      rows.toList = first ++ row :: later ∧
      (first ++ [row]).foldlM (appendRow interpret observe attempt select evidence) (prior, []) = some (next, items) ∧
      item.ordinal = row.ordinal ∧ item.origin.attempt = attempt ∧
      ∃ p : Prefix items (item :: rest),
        Rounds registry onReceipt s p.returned u ∧ registry.ensure item u = .ok (.registered key) v ∧
        onReceipt item key v = .error cause t ∧ p.returned.length < items.length ∧
        ∀ (recorded : Item → Key → Prop) (guard : Prop),
          (∀ pair ∈ p.returned ++ [(item, key)], recorded pair.1 pair.2) →
          (session items recorded guard).MTr .ready
            ((.page :: p.returned.flatMap round) ++ [.request item, .receipt item key, .callbackFailed])
            (.stopped (insert item p.seen) (insert item p.seen)) := by
  obtain ⟨pairs, first, row, later, _, split, fold, stop⟩ := registerRows_stopped
    interpret observe registry attempt select evidence onReceipt prior rows (.error cause) failed
  rcases stop with ⟨_, eq, _⟩ | ⟨item, rest, next, u, ord, producer, _, step, history, last⟩
  · contradiction
  cases last with | callback key v _ reply thrown =>
    let p : Prefix (pairs.map Prod.fst ++ item :: rest) (item :: rest) := ⟨pairs, rfl⟩
    exact ⟨first, row, later, next, _, item, rest, key, u, v, split, by simp [List.foldlM_append, fold, step],
      ord, producer, p, history, reply, thrown, by simp [p], fun recorded guard kept =>
      Recovery.mtr_of_prefix p (fun pair h => kept pair (List.mem_append_left _ h))
        (.stepL (.request p) (.stepL (.receipt p (kept (item, key) (by simp))) (.stepL (.callbackFailed p key) .refl)))⟩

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

/-- A successful materialization step followed by the consumer's actual
notification gate has an ordered session trace over the classifier's
selection list. The fold fixes the items and the guard checks the polled cursor.
The external interpretation of the positive replies remains a premise.
The failure alternative retains the exact old checkpoint despite all
receipts and individual callbacks having returned. -/
public theorem ordered_checkpoint [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    (reader : Journal.Reader Source Event Terminal) (prior : Checkpoint) (limit : Nat) (page : Page)
    (notify : Page → IO Unit) (recorded : Item → Key → Prop)
    (ok : Core.step reader interpret observe registry prior limit select evidence onReceipt s = .ok (.ok page) t)
    (kept : ∀ pair ∈ page.registrations.toList, recorded pair.1 pair.2) :
    ∃ progress u table items, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u ∧
      Rounds registry onReceipt u page.registrations.toList t ∧
      progress.reports.toList.foldlM (appendRow interpret observe prior.cursor.attempt select evidence) (prior.table, []) =
        some (table, items) ∧
      ∃ p : Prefix items [], p.returned = page.registrations.toList ∧
        let result := Core.notify prior page notify t
        let consumer := session items recorded (page.state.cursor = progress.cursor)
        (result.val = (page.state, .ok ()) ∧ (page.registrations.toList = [] ∨ notify page t = .ok () result.state) ∧
          consumer.MTr .ready (success p.returned) (.checkpointed p)) ∨
        (∃ e, notify page t = .error e result.state ∧ result.val = (prior, .error (.io e)) ∧
          consumer.MTr .ready ((.page :: p.returned.flatMap round) ++ [.pageFailed]) (.stopped p.seen p.seen)) := by
  obtain ⟨progress, u, table, poll, order, rounds, cursor, _⟩ :=
    step_returns interpret observe registry select evidence onReceipt reader prior limit page ok
  let p : Prefix (page.registrations.toList.map Prod.fst) [] := ⟨page.registrations.toList, by simp⟩
  refine ⟨progress, u, table, _, poll, rounds, order, p, rfl, ?_⟩
  rcases notify_result prior page notify t with ⟨accepted, empty | returned⟩ | ⟨e, present, failed, retained⟩
  · exact .inl ⟨accepted, .inl empty.1, (checkpoint_iff _ _).mpr ⟨rfl, cursor, kept⟩⟩
  · exact .inl ⟨accepted, .inr returned.2, (checkpoint_iff _ _).mpr ⟨rfl, cursor, kept⟩⟩
  · exact .inr ⟨e, failed, retained, Recovery.mtr_of_prefix p kept (.stepL (.pageFailed p present) .refl)⟩

section Interrupted

variable {interpret : Event → List String × Except Diagnostic Job} {observe : Job → Observation}
    {registry : Registry Attempt (List String) Selection Evidence}
    {select : Core.AcceptedReport Id Input Provenance Job → Array Selection}
    {evidence : Core.AcceptedReport Id Input Provenance Job → Selection → Evidence}
    {onReceipt : Intent Attempt (List String) Selection Evidence → Key → IO Unit}

local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) Selection Evidence
local notation "Provider" => Registry Attempt (List String) Selection Evidence
local notation "Reader" => Journal.Reader Source Event Terminal

/-- Accumulate the local obligations in actual invocation order. -/
public theorem Rounds.retained {rep : World → Model → Prop}
    {pairs : List (Item × Key)} {start : Model}
    (rounds : Rounds registry onReceipt s pairs t) (initial : rep s start)
    (sound : Reflects rep registry onReceipt) :
    ∃ final, rep t final ∧ Keeps start final ∧
      ∀ pair ∈ pairs, recorded final pair.1 pair.2 := by
  induction rounds with
  | nil => exact ⟨start, initial, fun _ _ h => h, by simp⟩
  | push _ registered returned ih =>
    obtain ⟨middle, represented, kept, all⟩ := ih
    obtain ⟨final, valid, more, last⟩ := sound _ _ _ _ _ _ represented registered returned
    refine ⟨final, valid, fun i k h => more i k (kept i k h), fun p hp => ?_⟩
    rcases List.mem_append.mp hp with h | h
    · exact more _ _ (all p h)
    · obtain rfl := List.mem_singleton.mp h; exact last

variable [DecidableEq (Origin Attempt (List String) Selection)] [DecidableEq Evidence]

/-- Even without a second successful delivery, the failed gate retains
the old checkpoint. In any extension of the represented pre-notification
registry, the reference model can replay the complete batch at any limit.
A restart must preserve these bindings to apply this result. -/
public theorem model_retry [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal] {rep : World → Model → Prop}
    (interpret : Event → List String × Except Diagnostic Job) (observe : Job → Observation)
    (select : Citation → Array Selection) (evidence : Citation → Selection → Evidence)
    (prior : Checkpoint) (reader : Reader) (limit : Nat) (page : Page) (notify : Page → IO Unit)
    (ok : Core.step reader interpret observe registry prior limit select evidence onReceipt s = .ok (.ok page) t)
    (sound : Reflects rep registry onReceipt)
    (initial : ∀ progress u, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u → ∃ state, rep u state)
    (failure : ∃ cause, (Core.notify prior page notify t).val.2 = .error cause) :
    (Core.notify prior page notify t).val.1 = prior ∧ page.registrations.toList ≠ [] ∧
    ∃ final, rep t final ∧ ∀ saved, Keeps final saved →
      ∀ upper, Recovery.Calls upper saved saved page.registrations.toList := by
  obtain ⟨cause, failure⟩ := failure
  rcases notify_result prior page notify t with ⟨good, _⟩ | ⟨e, present, _, failed⟩
  · rw [good] at failure; contradiction
  obtain ⟨progress, u, _, poll, _, rounds, _, _⟩ :=
    step_returns interpret observe registry select evidence onReceipt reader prior limit page ok
  obtain ⟨final, finalRep, _, kept⟩ := rounds.retained (initial progress u poll).choose_spec sound
  exact ⟨by rw [failed], present, final, finalRep, fun saved preserved upper =>
    Recovery.retry_of_recorded saved upper (fun p h => preserved _ _ (kept p h))⟩

/-- Retry after actual notification failure. Equal fresh rows under the
same choices yield exactly the same ordered registrations. The modeled
registry at retry supports replay with no allocation even at limit zero.
There is no guarantee that either step or any later callback succeeds. -/
public theorem interrupted [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal] {rep : World → Model → Prop}
    (interpret : Event → List String × Except Diagnostic Job) (observe : Job → Observation)
    (select : Citation → Array Selection) (evidence : Citation → Selection → Evidence)
    (prior : Checkpoint) (reader : Reader) (limit : Nat) (page : Page) (notify : Page → IO Unit)
    (ok : Core.step reader interpret observe registry prior limit select evidence onReceipt s = .ok (.ok page) t)
    (sound : Reflects rep registry onReceipt)
    (initial : ∀ progress u, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u → ∃ state, rep u state)
    (failure : ∃ cause, (Core.notify prior page notify t).val.2 = .error cause)
    (other : Provider) (callback : Item → Key → IO Unit) (read : Reader) (bound : Nat) (again : Page)
    (x y : World) (view : World → Model → Prop)
    (next : Core.step read interpret observe other prior bound select evidence callback x = .ok (.ok again) y)
    (correct : Reflects view other callback)
    (sameRows : ∀ p q u v, Remote.poll reader prior.cursor limit s = .ok (.ok p) u →
      Remote.poll read prior.cursor bound x = .ok (.ok q) v → p.reports = q.reports)
    (resume : ∀ final q v, rep t final → Remote.poll read prior.cursor bound x = .ok (.ok q) v →
      ∃ retained, view v retained ∧ Keeps final retained) :
    (Core.notify prior page notify t).val.1 = prior ∧ page.registrations.toList ≠ [] ∧
    again.registrations = page.registrations ∧
    ∃ q v saved, Remote.poll read prior.cursor bound x = .ok (.ok q) v ∧ view v saved ∧
      ∀ upper, Recovery.Calls upper saved saved page.registrations.toList := by
  obtain ⟨old, present, final, finalRep, replay⟩ := model_retry interpret observe select evidence prior reader limit page notify ok sound initial failure
  obtain ⟨_, _, _, poll, order, _, _, _⟩ := step_returns interpret observe registry select evidence onReceipt reader prior limit page ok
  obtain ⟨new, v, _, poll', order', rounds', _, _⟩ := step_returns interpret observe other select evidence callback read prior bound again next
  obtain ⟨saved, savedRep, preserved⟩ := resume final new v finalRep poll'; have calls := replay saved preserved
  obtain ⟨last, _, extended, retained⟩ := rounds'.retained savedRep correct; rw [sameRows _ _ _ _ poll poll', order'] at order
  exact ⟨old, present, Array.toList_inj.mp (same_pairs last _ _ (congrArg Prod.snd (Option.some.inj order))
    retained (fun p h => extended _ _ ((calls 0).recorded_all p h))), new, v, saved, poll', savedRep, calls⟩

end Interrupted

section LostReplyAndResumed

/-- A registration IO error at the actual step boundary follows a successful
poll. Just the rows through the interrupted row are classified. The successful
registration prefix includes every returned callback in execution order. -/
public theorem step_lost [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    (reader : Journal.Reader Source Event Terminal) (interpret : Event → List String × Except Diagnostic Job)
    (observe : Job → Observation) (registry : Registry Attempt (List String) Selection Evidence)
    (prior : Checkpoint) (limit : Nat) (select : Citation → Array Selection) (evidence : Citation → Selection → Evidence)
    (onReceipt : Item → Key → IO Unit) (ordinal : Nat) (cause : IO.Error)
    (failed : Core.step reader interpret observe registry prior limit select evidence onReceipt s =
      .ok (.error (.registrationIO ordinal cause)) t) :
    ∃ progress u pairs item rest, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u ∧
      Unanswered interpret observe registry prior.cursor.attempt select evidence onReceipt
        prior.table progress.reports u t ordinal cause pairs item rest := by
  obtain ⟨progress, u, hpoll, hreg⟩ :=
    step_spec interpret observe registry select evidence onReceipt reader prior limit failed (by simp)
  obtain ⟨pairs, item, rest, lost⟩ := registerRows_lost interpret observe registry _ select evidence onReceipt prior.table _ ordinal cause hreg
  exact ⟨progress, u, pairs, item, rest, hpoll, lost⟩

variable {interpret : Event → List String × Except Diagnostic Job} {observe : Job → Observation}
    {registry : Registry Attempt (List String) Selection Evidence} {attempt : Attempt}
    {select : Core.AcceptedReport Id Input Provenance Job → Array Selection}
    {evidence : Core.AcceptedReport Id Input Provenance Job → Selection → Evidence}
    {onReceipt : Intent Attempt (List String) Selection Evidence → Key → IO Unit}
    {prior : Ingestion.ReportTable Id Input Provenance Job Diagnostic Terminal}
    {rows : Array (ReportAt Event)} {ordinal : Nat} {cause : IO.Error}
    {pairs : List (Intent Attempt (List String) Selection Evidence × Key)}
    {item : Intent Attempt (List String) Selection Evidence}
    {rest : List (Intent Attempt (List String) Selection Evidence)}
    {rep : World → Hydra.Realization.Registration.State Attempt (List String) Selection Evidence → Prop}
    {start : Hydra.Realization.Registration.State Attempt (List String) Selection Evidence}

private theorem unanswered_retained {s t : World}
    (lost : Unanswered interpret observe registry attempt select evidence onReceipt prior rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt) :
    ∃ u final, Rounds registry onReceipt s pairs u ∧ rep u final ∧
      registry.ensure item u = .error cause t ∧ ∀ pair ∈ pairs, recorded final pair.1 pair.2 := by
  obtain ⟨_, _, _, _, _, u, _, _, _, _, _, _, _, rounds, missed⟩ := lost
  obtain ⟨final, represented, _, kept⟩ := rounds.retained initial sound; exact ⟨u, final, rounds, represented, missed, kept⟩

/-- Stop after the last request, with no checkpoint in any extension of
this pass. The trace admits any further selection suffix and any guard.
Only the positive exchanges preceding the interruption need registry
evidence. The failed invocation itself could have committed or not. -/
public theorem Unanswered.ordered
    (lost : Unanswered interpret observe registry attempt select evidence onReceipt prior rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt) (suffix : List Item) (guard : Prop) :
    ∃ u final, Rounds registry onReceipt s pairs u ∧ rep u final ∧ registry.ensure item u = .error cause t ∧
      let items := pairs.map Prod.fst ++ item :: (rest ++ suffix)
      let p : Prefix items (item :: (rest ++ suffix)) := ⟨pairs, rfl⟩
      let consumer := session items (recorded final) guard
      let events := (.page :: pairs.flatMap round) ++ [.request item, .lost item]
      consumer.MTr .ready events (.stopped (insert item p.seen) p.seen) ∧
        ∀ more q, ¬ consumer.MTr .ready (events ++ more) (.checkpointed q) := by
  obtain ⟨u, final, rounds, represented, missed, kept⟩ := unanswered_retained lost initial sound
  refine ⟨u, final, rounds, represented, missed, ?_⟩
  intro items p consumer events
  refine ⟨Recovery.mtr_of_prefix p kept (.stepL (.request p) (.stepL (.lost p) .refl)), fun more q trace => ?_⟩
  have present : Hydra.Protocol.ReportMaterialization.Ordered.Event.lost item ∈ events ++ more :=
    List.mem_append_left _ (by simp [events])
  rw [((checkpoint_iff q _).mp trace).1] at present; simp [success, List.mem_flatMap, round] at present

/-- Any registry extending the pre-call bindings supports exact model
replay of the confirmed prefix. Extending this replay by one specific
key for the unanswered request is equivalent to retaining that binding.
An IO error alone cannot supply the missing key. -/
public theorem Unanswered.retry [DecidableEq (Origin Attempt (List String) Selection)] [DecidableEq Evidence]
    (lost : Unanswered interpret observe registry attempt select evidence onReceipt prior rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt) :
    ∃ u final, Rounds registry onReceipt s pairs u ∧ rep u final ∧ registry.ensure item u = .error cause t ∧
      ∀ saved, Keeps final saved → ∀ upper, Recovery.Calls upper saved saved pairs ∧
        ∀ key, Recovery.Calls upper saved saved (pairs ++ [(item, key)]) ↔ recorded saved item key := by
  obtain ⟨u, final, rounds, represented, missed, kept⟩ := unanswered_retained lost initial sound
  refine ⟨u, final, rounds, represented, missed, fun saved preserves upper =>
    ⟨Recovery.retry_of_recorded saved upper (fun p h => preserves _ _ (kept p h)),
      fun key => ⟨fun calls => calls.recorded_all (item, key) (by simp), fun binding =>
        Recovery.retry_of_recorded saved upper fun p h => by
          rcases List.mem_append.mp h with earlier | last
          · exact preserves _ _ (kept p earlier)
          · obtain rfl := List.mem_singleton.mp last; exact binding⟩⟩⟩

local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) Selection Evidence

private theorem append_prefix {tail : List (ReportAt Event)} {z w : Table × List Item}
    (fold : tail.foldlM (appendRow interpret observe attempt select evidence) z = some w) : z.2 <+: w.2 := by
  induction tail generalizing z with
  | nil => cases fold; exact List.prefix_refl _
  | cons row tail ih =>
    rw [List.foldlM_cons] at fold
    cases h : appendRow interpret observe attempt select evidence z row <;> rw [h] at fold
    · contradiction
    · refine List.IsPrefix.trans ?_ (ih fold)
      unfold appendRow at h
      cases e : Core.selectRow observe attempt z.1 ⟨row.ordinal, interpret row.report⟩ <;> rw [e] at h
      · contradiction
      · cases h; exact List.prefix_append _ _

/-- The retried classifier starts with exactly the earlier requests,
the unanswered occurrence and the remaining selections of its row.
No successful fold on the old page suffix is needed. -/
public theorem Unanswered.request_prefix
    (lost : Unanswered interpret observe registry attempt select evidence onReceipt prior rows s t ordinal cause pairs item rest)
    {fresh : Array (ReportAt Event)} {next : Table} {items : List Item}
    (through : ∀ pre row tail, rows.toList = pre ++ row :: tail → row.ordinal = ordinal → pre ++ [row] <+: fresh.toList)
    (fold : fresh.toList.foldlM (appendRow interpret observe attempt select evidence) (prior, []) = some (next, items)) :
    pairs.map Prod.fst ++ item :: rest <+: items := by
  obtain ⟨pre, row, tail, _, accepted, _, split, atRow, _, _, first, _, last, _⟩ := lost
  obtain ⟨_, same⟩ := through pre row tail split atRow
  rw [← same, List.append_assoc, List.foldlM_append, first] at fold
  simp only [List.singleton_append, List.foldlM_cons, Option.bind_eq_bind, Option.bind_some, last] at fold
  exact append_prefix (z := (accepted, pairs.map Prod.fst ++ item :: rest)) fold

/-- A successful registration under a continuing history either finds
its exact binding or starts with this origin unbound. A conflict at
the start would still be a conflict at the end. -/
public theorem Keeps.binding_at_entry {before after : Model} {key : Key}
    (kept : Keeps before after) (seen : recorded after item key) :
    before.bindings item.origin = none ∨ recorded before item key := by
  cases h : before.bindings item.origin with
  | none => exact .inl rfl
  | some b =>
    have later := kept _ _ (show recorded before ⟨item.origin, b.ordinal, b.evidence⟩ b.key from h)
    change after.bindings item.origin = some b at later; right; unfold recorded at seen ⊢; rw [h, ← later, seen]

variable [DecidableEq (Origin Attempt (List String) Selection)] [DecidableEq Evidence]

private theorem recovered_prefix {state : Model} {all : List (Item × Key)}
    (order : pairs.map Prod.fst ++ item :: rest <+: all.map Prod.fst)
    (earlier : ∀ p ∈ pairs, recorded state p.1 p.2) (later : ∀ p ∈ all, recorded state p.1 p.2) :
    ∃ key tail, all = pairs ++ (item, key) :: tail ∧ rest <+: tail.map Prod.fst ∧ recorded state item key := by
  obtain ⟨suffix, split⟩ := order; rw [List.append_assoc, List.cons_append] at split
  obtain ⟨left, right, parts, head, remaining⟩ := List.map_eq_append_iff.mp split.symm
  have same := same_pairs state left pairs head (fun p h => later p (parts ▸ List.mem_append_left right h)) earlier
  subst left; obtain ⟨⟨i, k⟩, tail, rfl, eq, tailOrder⟩ := List.map_eq_cons_iff.mp remaining
  change i = item at eq; subst i; exact ⟨k, tail, parts, ⟨suffix, tailOrder.symm⟩, later (item, k) (by simp [parts])⟩

/-- Retry a failed registration pass from its prior checkpoint. Use
`step_lost` for the first invocation. After its unanswered call, assume
the earlier bindings survive up to the next successful poll. Both
providers must reflect their own positive exchanges. On an actual
successful retry, all earlier callbacks return for the same occurrences
and keys, followed by the interrupted request and the rest of its row.

The binding of that request is either already exact at the new poll or
absent there and present at the end. Neither case identifies the writer.
The two page suffixes and terminal observations need not be equal. -/
public theorem Unanswered.resumed [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal] {checkpoint : Checkpoint}
    (lost : Unanswered interpret observe registry checkpoint.cursor.attempt select evidence onReceipt
      checkpoint.table rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt) (reader : Journal.Reader Source Event Terminal)
    (other : Registry Attempt (List String) Selection Evidence) (callback : Item → Key → IO Unit) (limit : Nat)
    (x y : World) (page : Core.Progress Source Id Input Provenance Event Job Diagnostic Terminal Selection Evidence)
    (view : World → Model → Prop) (correct : Reflects view other callback)
    (ok : Core.step reader interpret observe other checkpoint limit select evidence callback x = .ok (.ok page) y)
    (through : ∀ progress v, Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∀ pre row tail, rows.toList = pre ++ row :: tail → row.ordinal = ordinal → pre ++ [row] <+: progress.reports.toList)
    (resume : ∀ u before progress v, Rounds registry onReceipt s pairs u → rep u before →
      registry.ensure item u = .error cause t → Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∃ saved, view v saved ∧ Keeps before saved) :
    ∃ u before progress v saved final key tail,
      Rounds registry onReceipt s pairs u ∧ rep u before ∧ registry.ensure item u = .error cause t ∧
      Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v ∧ view v saved ∧ Keeps before saved ∧
      view y final ∧ Keeps saved final ∧ page.registrations.toList = pairs ++ (item, key) :: tail ∧
      rest <+: tail.map Prod.fst ∧ Rounds other callback v (pairs ++ (item, key) :: tail) y ∧ recorded final item key ∧
      (saved.bindings item.origin = none ∨ recorded saved item key) ∧
      ∀ upper, Recovery.Calls upper saved saved pairs ∧
        (Recovery.Calls upper saved saved (pairs ++ [(item, key)]) ↔ saved.bindings item.origin ≠ none) := by
  obtain ⟨u, before, rounds, represented, failed, replay⟩ := lost.retry initial sound
  obtain ⟨progress, v, _, poll, fold, rounds', _, _⟩ := step_returns interpret observe other select evidence callback reader checkpoint limit page ok
  have order := lost.request_prefix (through progress v poll) fold
  obtain ⟨saved, savedRep, preserved⟩ := resume u before progress v rounds represented failed poll
  obtain ⟨final, finalRep, kept, recordedAll⟩ := rounds'.retained savedRep correct
  obtain ⟨key, tail, parts, suffix, seen⟩ := recovered_prefix order (fun p h => kept _ _ ((replay saved preserved 0).1.recorded_all p h)) recordedAll
  have entry := kept.binding_at_entry seen
  refine ⟨u, before, progress, v, saved, final, key, tail, rounds, represented, failed, poll,
    savedRep, preserved, finalRep, kept, parts, suffix, parts ▸ rounds', seen, entry, fun upper => ?_⟩
  obtain ⟨old, extra⟩ := replay saved preserved upper
  exact ⟨old, (extra key).trans ⟨fun present => by unfold recorded at present; simp [present], fun bound => entry.resolve_left bound⟩⟩

/-- Across a lost positive reference transition, preserve the hidden
key through intervening calls and the actual successful retry. -/
public theorem replay_hidden [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal] {checkpoint : Checkpoint}
    (lost : Unanswered interpret observe registry checkpoint.cursor.attempt select evidence onReceipt
      checkpoint.table rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt) (reader : Journal.Reader Source Event Terminal)
    (other : Registry Attempt (List String) Selection Evidence) (callback : Item → Key → IO Unit) (limit : Nat)
    (x y : World) (page : Core.Progress Source Id Input Provenance Event Job Diagnostic Terminal Selection Evidence)
    (view : World → Model → Prop) (correct : Reflects view other callback)
    (ok : Core.step reader interpret observe other checkpoint limit select evidence callback x = .ok (.ok page) y)
    (through : ∀ progress v, Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∀ pre row tail, rows.toList = pre ++ row :: tail → row.ordinal = ordinal → pre ++ [row] <+: progress.reports.toList)
    (known : Key) (linear : ∀ u before progress v, Rounds registry onReceipt s pairs u → rep u before →
      registry.ensure item u = .error cause t → Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∃ prior upper next later, (history before prior).ensure upper item = (.registered known, next) ∧ view v (history next later)) :
    pairs ++ [(item, known)] <+: page.registrations.toList := by
  let linked := fun (token : World) (state : Model) => view token state ∧ recorded state item known
  have valid : Reflects linked other callback := fun u v w state request key start success done => by
    obtain ⟨next, represented, kept, seen⟩ := correct u v w state request key start.1 success done
    exact ⟨next, ⟨represented, kept _ _ start.2⟩, kept, seen⟩
  have resume : ∀ u before progress v, Rounds registry onReceipt s pairs u → rep u before →
      registry.ensure item u = .error cause t → Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∃ saved, linked v saved ∧ Keeps before saved := fun u before progress v calls represented miss poll => by
    obtain ⟨prior, upper, next, later, positive, finish⟩ := linear u before progress v calls represented miss poll
    obtain ⟨kept, hidden⟩ := hidden_receipt prior positive later; exact ⟨_, ⟨finish, hidden⟩, kept⟩
  obtain ⟨_, _, _, _, saved, _, _, _, _, _, _, _, atPoll, _, _, _, receipts, _, _, _, empty | bound, _⟩ :=
    lost.resumed initial sound reader other callback limit x y page linked valid ok through resume
  · have h := atPoll.2; unfold recorded at h; rw [empty] at h; contradiction
  · have h := atPoll.2; unfold recorded at h bound; cases h.symm.trans bound; exact ⟨_, by rw [receipts, List.append_assoc]; rfl⟩

end LostReplyAndResumed

end Loops

end Hydra.Controller.ReportMaterialization.Runtime

namespace Hydra.Controller.ReportMaterialization.Inventory

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Realization.Registration (Intent State)
open Hydra.Controller.ReportMaterialization.Runtime
open Hydra.WP

section
variable {Selection Evidence : Type} [DecidableEq Selection] [DecidableEq Evidence]
local notation "Item" => Intent Attempt (List String) Selection Evidence
local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) Selection Evidence
local notation "Row" => (Item × Key)

private def insertRow (upper : Nat) (state : Model) (row : Row) : Option Model :=
  if (state.bindings row.1.origin).isSome then none
  else let (answer, next) := state.ensure upper row.1; if answer = .registered row.2 then some next else none

/-- Reconstruct a registry from a complete inventory. Both bounds are
inclusive. Widen before incrementing the last request identifier. Reject
even identical repetitions of an origin, since inventory rows represent
bindings rather than individual calls. -/
public def check (first last : UInt64) (rows : Array Row) : Option Model :=
  if first ≤ last then rows.toList.foldlM (insertRow (last.toNat + 1)) (.empty first.toNat) else none

/-- Both snapshots reconstruct under the same bounds and every earlier
row remains exactly at its old position. -/
public def continues (first last : UInt64) (before after : Array Row) : Bool :=
  (check first last before).isSome && (check first last after).isSome && decide (before.toList <+: after.toList)

private theorem insertRow_spec {upper : Nat} {state next : Model} {row : Row} (ok : insertRow upper state row = some next) :
    state.ensure upper row.1 = (.registered row.2, next) ∧ next.next = state.next + 1 ∧ next.next ≤ upper ∧
    state.bindings row.1.origin = none ∧ ∀ item key, recorded next item key ↔ recorded state item key ∨ (item, key) = row := by
  obtain ⟨chosen, assigned⟩ := row; cases h : state.bindings chosen.origin with
  | some => simp [insertRow, h] at ok
  | none =>
    by_cases room : state.next < upper ∧ state.next < UInt64.size
    · have alloc := state.ensure_fresh upper chosen h room; simp [insertRow, h, alloc] at ok; obtain ⟨rfl, rfl⟩ := ok
      refine ⟨alloc, rfl, room.1, rfl, fun item key => ?_⟩
      obtain ⟨origin, _, _⟩ := item; obtain ⟨selected, _, _⟩ := chosen
      by_cases e : origin = selected <;> simp [recorded, h, e, and_assoc, eq_comm]
    · simp [insertRow, h, state.ensure_exhausted upper chosen h room] at ok

private theorem reconstruction (upper first : Nat) (rows : List Row) (final : Model) (range : first ≤ upper)
    (ok : rows.foldlM (insertRow upper) (.empty first) = some final) :
    final.Valid ∧ final.next = first + rows.length ∧ final.next ≤ upper ∧
      rows.Pairwise (fun a b => a.1.origin ≠ b.1.origin) ∧ ∀ item key, recorded final item key ↔ (item, key) ∈ rows := by
  induction rows using List.reverseRecOn generalizing final with
  | nil => cases ok; exact ⟨State.valid_empty _, rfl, range, .nil, by simp [recorded, State.empty]⟩
  | append_singleton prior last ih =>
    rw [List.foldlM_append] at ok; obtain ⟨state, h, step⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨commit, count, bound, fresh, exactRow⟩ := insertRow_spec (by simpa using step)
    obtain ⟨valid, size, _, unique, earlier⟩ := ih state h
    have valid' := state.ensure_preserves_valid upper last.1 valid; rw [commit] at valid'
    refine ⟨valid', by simp [count, size, Nat.add_assoc], bound,
      List.pairwise_append.mpr ⟨unique, by simp, fun ⟨i, k⟩ hi b hb eq => ?_⟩, fun item key => by simp [exactRow, earlier]⟩
    obtain rfl := List.mem_singleton.mp hb; have known := (earlier i k).mpr hi; unfold recorded at known
    rw [show i.origin = b.1.origin from eq, fresh] at known; contradiction

variable {first last : UInt64} {rows before after : Array (Intent Attempt (List String) Selection Evidence × Key)}
    {state final : Hydra.Realization.Registration.State Attempt (List String) Selection Evidence}

private theorem check_spec (ok : check first last rows = some state) :
    first ≤ last ∧ state.Valid ∧ state.next = first.toNat + rows.size ∧ state.next ≤ last.toNat + 1 ∧
      rows.toList.Pairwise (fun a b => a.1.origin ≠ b.1.origin) ∧ ∀ item key, recorded state item key ↔ (item, key) ∈ rows := by
  unfold check at ok; split at ok <;> [skip; contradiction]; rename_i h
  obtain ⟨valid, count, bound, unique, exactRows⟩ := reconstruction _ _ _ _ (Nat.le_succ_of_le (UInt64.le_iff_toNat_le.mp h)) ok
  exact ⟨h, valid, by simpa using count, bound, unique, fun item key => by simpa using exactRows item key⟩

/-- The reconstructed model has unique keys, no repeated origin in the
input and a bounded allocation cursor equal to the first ID plus the row count. -/
public theorem check_valid (ok : check first last rows = some state) :
    first ≤ last ∧ state.Valid ∧ state.next = first.toNat + rows.size ∧
      state.next ≤ last.toNat + 1 ∧ rows.toList.Pairwise (fun a b => a.1.origin ≠ b.1.origin) :=
  let s := check_spec ok; ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1⟩

/-- The keys and immutable citations in the model are exactly the rows
of this inventory, including ordinal and evidence. -/
public theorem check_exact (ok : check first last rows = some state) (item : Item) (key : Key) :
    recorded state item key ↔ (item, key) ∈ rows := (check_spec ok).2.2.2.2.2 item key

private theorem extension {upper : Nat} (tail : List Row) (ok : tail.foldlM (insertRow upper) state = some final) :
    history state (tail.map fun r => (upper, r.1)) = final := by
  induction tail generalizing state with
  | nil => cases ok; rfl
  | cons row tail ih =>
    rw [List.foldlM_cons] at ok; obtain ⟨next, h, rest⟩ := Option.bind_eq_some_iff.mp ok
    change history (state.ensure upper row.1).2 (tail.map fun r => (upper, r.1)) = _; rw [(insertRow_spec h).1]; exact ih rest

/-- A successful comparison explains the later observation by replaying
just its new rows from the earlier model at the configured bound. -/
public theorem continues_history (ok : continues first last before after = true) :
    ∃ initial next tail, check first last before = some initial ∧ check first last after = some next ∧
      before.toList ++ tail = after.toList ∧ history initial (tail.map fun r => (last.toNat + 1, r.1)) = next := by
  simp only [continues, Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨initial, old⟩, ⟨next, new⟩⟩, tail, split⟩ := ok; refine ⟨initial, next, tail, old, new, split, ?_⟩
  have hle := (check_valid old).1; rw [check, ite_eq_left hle] at old new; rw [← split, List.foldlM_append, old] at new; exact extension tail new

/-- A reference explanation of the observed update can include the exact
item and key as a final replay. Its physical writer is unknown. -/
public theorem explains_receipt (ok : continues first last before after = true) (item : Item) (key : Key) (present : (item, key) ∈ after) :
    ∃ initial next prior, check first last before = some initial ∧ check first last after = some next ∧
      (history initial prior).ensure (last.toNat + 1) item = (.registered key, next) := by
  obtain ⟨initial, next, tail, old, new, _, h⟩ := continues_history ok
  exact ⟨initial, next, tail.map (fun r => (last.toNat + 1, r.1)), old, new,
    h ▸ next.ensure_replay _ _ _ ((check_exact new item key).mpr present)⟩

local notation "Provider" => Registry Attempt (List String) Selection Evidence

/-- Read a new inventory and check its prefix and receipt against the
supplied observations. IO exceptions propagate. This diagnostic read does
not reserve a key or guarantee that a later read sees the same rows. -/
public def confirm (registry : Provider) (first last : UInt64) (before : Array Row) (item : Item) (key : Key) : IO (Option (Array Row)) := do
  let after ← registry.observe
  if continues first last before after && after.any (fun row => decide (row = (item, key))) then return some after
  return none

/-- A normal confirmation used this exact provider observation, and the
two inventories admit a history ending with the indicated receipt. -/
public theorem confirm_result {registry : Provider} {item : Item} {key : Key} {s t : World}
    (ok : confirm registry first last before item key s = .ok (some after) t) :
    registry.observe s = .ok after t ∧ continues first last before after = true ∧ (item, key) ∈ after ∧
      ∃ initial next prior, check first last before = some initial ∧ check first last after = some next ∧
        (history initial prior).ensure (last.toNat + 1) item = (.registered key, next) := by
  apply Triple.of_ok ok; unfold confirm
  set_option experimental.vcgen true in vcgen <;> simp_all [Bool.and_eq_true, Array.any_eq_true]
  · obtain ⟨_, _, _, heq⟩ := ‹continues _ _ _ _ = true ∧ _›; exact heq ▸ Array.getElem_mem ‹_›
  · obtain ⟨ext, _, _, heq⟩ := ‹continues _ _ _ _ = true ∧ _›
    obtain ⟨i, n, p, h1, h2, h3⟩ := explains_receipt ext _ _ (heq ▸ Array.getElem_mem ‹_›); exact ⟨i, h1, n, h2, p, h3⟩

/-- A view reconstructed from a supplied observation at an IO boundary.
The relation `samples` associates boundary tokens with inventory rows.
Its justification belongs to the observer, which must supply complete
ordered snapshots at the relevant boundaries. -/
@[expose] public def Observed (first last : UInt64) (samples : World → Array Row → Prop) (u : World) (state : Model) : Prop :=
  ∃ rows, samples u rows ∧ check first last rows = some state

/-- The runtime's positive callback law follows when each observed
exchange passes the prefix and receipt checks. The observer must supply
evidence at each exchange, including repeated registrations. -/
public theorem reflects_of_observations (first last : UInt64) (samples : World → Array Row → Prop)
    (registry : Provider) (callback : Item → Key → IO Unit)
    (observations : ∀ u v w before item key, samples u before →
      registry.ensure item u = .ok (.registered key) v → callback item key v = .ok () w →
      ∃ after, samples w after ∧ continues first last before after = true ∧ (item, key) ∈ after) :
    Reflects (Observed first last samples) registry callback := by
  apply reflects_of_history; rintro u v w state item key ⟨prior, sample, checked⟩ reply returned
  obtain ⟨now, seen, extension, present⟩ := observations u v w prior item key sample reply returned
  obtain ⟨initial, next, calls, old, new, linear⟩ := explains_receipt extension item key present
  rw [old] at checked; cases checked; exact ⟨calls, last.toNat + 1, next, [], linear, now, seen, new⟩

end
end Hydra.Controller.ReportMaterialization.Inventory
