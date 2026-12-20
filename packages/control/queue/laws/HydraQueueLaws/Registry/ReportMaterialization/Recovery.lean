module

public import HydraFoundationProof.WP
public import HydraQueue.ReportMaterialization.Core
public import HydraRegistryLaws.ReportMaterializationRefinement
public import HydraRegistryLaws.Protocol.ReportMaterialization.Ordered
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraRegistryLaws.Protocol.ReportMaterialization

/-! Receipt-only ordered registration passes, history-based continuity, and
full realization inventory checks. -/

namespace Hydra.Controller.ReportMaterialization.Recovery

open Hydra.Completion (Key)
open Hydra.Evaluation (InputObservation Prefix)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Protocol.ReportMaterialization (Batch Obligation Path recorded)
open Hydra.Realization.Registration (Origin State Result)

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
      (commit : state.ensure upper item = (Result.registered key, next)) :
      Calls upper start next (receipts ++ [(item, key)])

variable {upper : Nat} {start state final : State Attempt Name Selection Evidence}
  {receipts : List (Obligation Name Selection Evidence × Key)}

private theorem committed {item : Item} {key : Key}
    (commit : state.ensure upper item = (Result.registered key, final)) :
    recorded final item key := by
  cases h : state.bindings item.origin with
  | some bound =>
    by_cases same : bound.ordinal = item.ordinal ∧ bound.evidence = item.evidence
    · rcases bound with ⟨o, ev, k⟩; simp only at same; obtain ⟨rfl, rfl⟩ := same
      rw [state.ensure_replay upper item k h] at commit
      cases commit; exact h
    · rw [state.ensure_conflict upper item bound h same] at commit; cases commit
  | none =>
    by_cases room : state.next < upper ∧ state.next < UInt64.size
    · rw [state.ensure_fresh upper item h room] at commit
      cases commit; simp [recorded]
    · rw [state.ensure_exhausted upper item h room] at commit; cases commit

/-- Every successful call still has its exact binding after the entire prefix. -/
public theorem Calls.recorded_all (calls : Calls upper start final receipts) :
    ∀ pair ∈ receipts, recorded final pair.1 pair.2 := by
  induction calls with
  | nil => simp
  | @snoc state next receipts item key earlier commit ih =>
    intro pair member
    rcases List.mem_append.mp member with prior | last
    · have kept := state.binding_preserved upper item _ _ (ih pair prior)
      rwa [commit] at kept
    · obtain rfl := List.mem_singleton.mp last
      exact committed commit

/-- Replay every committed occurrence from any registry still containing
those bindings. This includes lost replies and failed callbacks. -/
public theorem retry_of_recorded (state : Registry) (limit : Nat)
    (kept : ∀ pair ∈ receipts, recorded state pair.1 pair.2) :
    Calls limit state state receipts := by
  induction receipts using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton earlier last ih =>
    exact .snoc (ih fun p h => kept p (List.mem_append_left _ h))
      (state.ensure_replay limit last.1 last.2 (kept last (by simp)))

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
  match pass.exit with
  | .callbackFailed pair => pass.returned ++ [pair]
  | _ => pass.returned

/-- The registry can have committed one more call than was confirmed. -/
public def Pass.committed (pass : Pass α) : List (α × Key) :=
  match pass.exit with
  | .lost pair => pass.returned ++ [pair]
  | _ => pass.confirmed

/-- The observed lists are nested by occurrence, even for repeated intents. -/
public theorem Pass.prefixes (pass : Pass α) :
    pass.returned <+: pass.confirmed ∧ pass.confirmed <+: pass.committed := by
  obtain ⟨returned, exit⟩ := pass
  cases exit <;> simp [confirmed, committed]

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
private theorem working (selected : Set Item)
    (chosen : seen receipts ⊆ selected)
    (kept : ∀ pair ∈ receipts, recorded final pair.1 pair.2) :
    Path selected (recorded final) (fun _ => False) .ready (.working (seen receipts) (seen receipts)) := by
  induction receipts using List.reverseRecOn with
  | nil =>
    rw [show seen ([] : List Receipt) = ∅ by ext; simp [seen]]
    exact .single ⟨.receivePage⟩
  | append_singleton earlier last ih =>
    obtain ⟨item, key⟩ := last
    have split : seen (earlier ++ [(item, key)]) = insert item (seen earlier) := by
      ext; simp [seen, or_comm]
    rw [split] at chosen ⊢
    obtain ⟨member, prior⟩ := Set.insert_subset_iff.mp chosen
    exact .tail (.tail (ih prior fun p h => kept p (List.mem_append_left _ h))
      ⟨.request item member⟩) ⟨.registered item key (Set.mem_insert _ _) (kept (item, key) (by simp))⟩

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
    (acceptReports before batch.page.reports.toList).toOption.map (batch.next, ·)
  else none

variable (batch : Batch Source (Name × Except Diagnostic Job) Outcome Name Selection Evidence)
    (encode : InputObservation Id Input Provenance → Source)
    (before : Prefix Id Input Provenance Name Job Diagnostic Outcome)

/-- Interruption, a source mismatch, or rejection anywhere on the page
preserves the old checkpoint. Exact retry recovers the committed prefix. -/
public theorem blocked_retry (run : Run upper start final batch.intents pass)
    (stop : pass.exit ≠ .complete ∨ encode before.source ≠ batch.cursor.source ∨
      ∃ cause, acceptReports before batch.page.reports.toList = .error cause)
    (limit : Nat) :
    advance batch encode before run = none ∧
    (advance batch encode before run).getD (batch.cursor, before) = (batch.cursor, before) ∧
    Calls limit final final pass.committed := by
  have blocked : advance batch encode before run = none := by
    unfold advance; split
    · rename_i good
      rcases stop with failed | mismatch | ⟨cause, conflict⟩
      · exact absurd good.1 failed
      · exact absurd good.2 mismatch
      · simp [conflict, Except.toOption]
    · rfl
  exact ⟨blocked, by rw [blocked]; rfl, run.retry limit⟩

/-- Successful advancement requires every occurrence, including repeats.
The accepted prefix and confirmed registrations project to the existing
checkpoint and receipt-only consumer session. -/
public theorem projected (run : Run upper start final batch.intents pass)
    {cursor : Hydra.Protocol.EvaluationPages.Cursor Source Outcome} {after : Table}
    (step : advance batch encode before run = some (cursor, after)) :
    cursor = batch.next ∧ pass.exit = .complete ∧ pass.confirmed = pass.returned ∧
      pass.returned.map Prod.fst = batch.intents ∧
      Checkpoint batch encode before after (seen pass.confirmed) ∧
      Path batch.selected (recorded final) (fun _ => False) .ready
        (.checkpointed (seen pass.confirmed)) := by
  unfold advance at step
  split at step
  · rename_i good
    cases accepted : acceptReports before batch.page.reports.toList with
    | error => rw [accepted] at step; contradiction
    | ok table =>
      rw [accepted] at step; cases step
      have all := run.ending; rw [good.1] at all
      have returned : pass.confirmed = pass.returned := by simp [Pass.confirmed, good.1]
      have equal : batch.selected = seen pass.confirmed := by
        change batch.intents = pass.returned.map Prod.fst at all
        simp [seen, Batch.selected, returned, all]
      have guard : Checkpoint batch encode before after (seen pass.confirmed) :=
        ⟨good.2, accepted, equal.subset⟩
      exact ⟨rfl, good.1, returned, Eq.symm all, guard, guard.project
        (working batch.selected equal.symm.subset run.confirmed)⟩
  · contradiction

/-- If every occurrence committed, even losing the very last reply or
failing the batch callback admits a successful exact retry. This assumes
the same page, choices and evidence, and successful callback returns on
retry. It makes no delivery or callback idempotence promise. -/
public theorem retry_complete_iff (run : Run upper start final batch.intents pass)
    (after : Table) (limit : Nat) :
    (∃ replay : Run limit final final batch.intents ⟨pass.committed, .complete⟩,
      advance batch encode before replay = some (batch.next, after)) ↔
    pass.committed.map Prod.fst = batch.intents ∧ encode before.source = batch.cursor.source ∧
      acceptReports before batch.page.reports.toList = .ok after := by
  constructor
  · rintro ⟨replay, step⟩
    obtain ⟨_, _, _, all, guard, _⟩ := projected batch encode before replay step
    exact ⟨all, guard.sourceMatches, guard.reportsAccepted⟩
  · rintro ⟨all, source, accepted⟩
    refine ⟨⟨run.retry limit, run.order, all.symm⟩, ?_⟩
    simp [advance, source, accepted, Except.toOption]

/-- Set coverage alone misses the second occurrence. The protocol can
checkpoint after one receipt and one lost reply for the same intent.
The ordered policy blocks, and a retry can return both original keys. -/
public theorem duplicate_loss {item : Item} {key : Key}
    (twice : batch.intents = [item, item])
    (first : start.ensure upper item = (Result.registered key, final))
    (source : encode before.source = batch.cursor.source) {after : Table}
    (accepted : acceptReports before batch.page.reports.toList = .ok after) :
    let pair := (item, key)
    let pass : Pass Item := ⟨[pair], .lost pair⟩
    ∃ run : Run upper start final batch.intents pass,
      advance batch encode before run = none ∧
      Path batch.selected (recorded final) (fun _ => False) .ready
        (.checkpointed (seen pass.confirmed)) ∧
      ∃ replay : Run upper final final batch.intents ⟨[pair, pair], .complete⟩,
        advance batch encode before replay = some (batch.next, after) := by
  let pair := (item, key)
  let loss : Pass Item := ⟨[pair], .lost pair⟩
  have binding := committed first
  have run : Run upper start final batch.intents loss :=
    ⟨Calls.snoc (Calls.snoc .nil first) (final.ensure_replay upper item key binding),
      by rw [twice]; exact List.prefix_refl _, trivial⟩
  refine ⟨run, (blocked_retry batch encode before run (Or.inl (by simp [loss])) upper).1, ?_,
    (retry_complete_iff batch encode before run after upper).mpr ⟨twice.symm, source, accepted⟩⟩
  have chosen : item ∈ batch.selected := by simp [Batch.selected, twice]
  have equal : batch.selected = seen loss.confirmed := by
    ext; simp [Batch.selected, twice, seen, loss, Pass.confirmed, pair]
  have prior := working batch.selected equal.symm.subset run.confirmed
  have sent := prior.tail (show Hydra.Protocol.ReportMaterialization.Step batch.selected
    (recorded final) (fun _ => False) _ (.working (insert item (seen loss.confirmed))
      (seen loss.confirmed)) from ⟨.request item chosen⟩)
  exact (sent.tail ⟨.replyLost item (Set.mem_insert _ _)⟩).tail ⟨.checkpoint equal.subset⟩

section Ordered

open _root_.Hydra.Protocol.ReportMaterialization
open _root_.Hydra.Protocol.ReportMaterialization.Ordered (Event Prefix session round success prefix_trace checkpoint_iff)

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
  | .callbackFailed (item, key) =>
    earlier ++ [.request item, .receipt item key, .callbackFailed]
  | .pageFailed => earlier ++ [.pageFailed]
  | .complete => Ordered.success pass.returned

omit [DecidableEq (Origin Attempt Name Selection)] [DecidableEq Evidence]
  [DecidableEq Name] [DecidableEq (Except Diagnostic Job)] in
/-- Only a normal exit proposes a checkpoint. -/
public theorem Pass.checkpoint_mem (pass : Pass α) :
    Ordered.Event.checkpoint ∈ pass.proposal ↔ pass.exit = .complete := by
  obtain ⟨returned, exit⟩ := pass
  cases exit <;> simp [proposal, Ordered.success, List.mem_flatMap, Ordered.round]

private def returnedPair : Ordered.Event α → Option (α × Key)
  | .returned item key => some (item, key)
  | _ => none

private theorem success_returns (pairs : List (α × Key)) :
    (Ordered.success pairs).filterMap returnedPair = pairs := by
  unfold Ordered.success
  split <;> simp [returnedPair, List.filterMap_flatMap, Ordered.round]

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
  refine ⟨complete, ?_⟩
  simpa only [success_returns] using congrArg (List.filterMap returnedPair) word.symm

omit [DecidableEq Name] [DecidableEq (Except Diagnostic Job)] in
/-- Every incomplete exchange has an ordered trace, independently of the
report guard. Interruption records a prefix which might still admit an
extension. The other failures are observed explicitly in the word. -/
public theorem Run.failure_trace {items : List Item}
    (run : Run upper start final items pass) (incomplete : pass.exit ≠ .complete) (guard : Prop) :
    ∃ t, (Ordered.session items (recorded final) guard).MTr .ready pass.proposal t := by
  obtain ⟨returned, exit⟩ := pass
  have kept : ∀ pair ∈ returned, recorded final pair.1 pair.2 :=
    fun pair member => run.confirmed pair ((Pass.prefixes _).1.subset member)
  have ordering := run.order
  have ending := run.ending
  cases exit with
  | complete => contradiction
  | interrupted =>
    obtain ⟨tail, split⟩ := ordering
    exact ⟨_, Ordered.prefix_trace (rest := tail) ⟨returned, split⟩ kept⟩
  | refused item =>
    obtain ⟨tail, split, _⟩ := ending
    let p : Ordered.Prefix items (item :: tail) := ⟨returned, split.symm⟩
    exact ⟨_, (Cslib.LTS.MTr.append_iff _).mpr ⟨_, Ordered.prefix_trace p kept,
      .stepL (.request p) (.stepL (.refused p) .refl)⟩⟩
  | lost pair =>
    obtain ⟨item, key⟩ := pair
    obtain ⟨tail, split⟩ := ordering
    let p : Ordered.Prefix items (item :: tail) :=
      ⟨returned, by simpa [Pass.committed] using split⟩
    exact ⟨_, (Cslib.LTS.MTr.append_iff _).mpr ⟨_, Ordered.prefix_trace p kept,
      .stepL (.request p) (.stepL (.lost p) .refl)⟩⟩
  | callbackFailed pair =>
    obtain ⟨item, key⟩ := pair
    obtain ⟨tail, split⟩ := ordering
    let p : Ordered.Prefix items (item :: tail) :=
      ⟨returned, by simpa [Pass.committed, Pass.confirmed] using split⟩
    have receipt := run.confirmed (item, key) (by simp [Pass.confirmed])
    exact ⟨_, (Cslib.LTS.MTr.append_iff _).mpr ⟨_, Ordered.prefix_trace p kept,
      .stepL (.request p) (.stepL (.receipt p receipt) (.stepL (.callbackFailed p key) .refl))⟩⟩
  | pageFailed =>
    obtain ⟨split, nonempty⟩ := ending
    let p : Ordered.Prefix items [] := ⟨returned, by simpa using split.symm⟩
    have present : p.returned ≠ [] := fun empty =>
      nonempty (split.trans (by rw [show returned = [] from empty]; rfl))
    exact ⟨_, (Cslib.LTS.MTr.append_iff _).mpr ⟨_, Ordered.prefix_trace p kept,
      .stepL (.pageFailed p present) .refl⟩⟩

/-- Check the source and the full ordered report fold independently of
registration, including for a page with no selected intents. -/
public def ReportGuard (after : Table) : Prop :=
  encode before.source = batch.cursor.source ∧
    acceptReports before batch.page.reports.toList = .ok after

/-- For this pass, advancement is equivalent to an ordered checkpoint
on its proposed events with the same returned receipts and final registry.
An interrupted prefix may still admit an extension in the session. -/
public theorem advance_iff_ordered (after : Table)
    (run : Run upper start final batch.intents pass) :
    advance batch encode before run = some (batch.next, after) ↔
    ∃ p : Ordered.Prefix batch.intents [],
      (Ordered.session batch.intents (recorded final) (ReportGuard batch encode before after)).MTr
        .ready pass.proposal (.checkpointed p) := by
  constructor
  · intro step
    obtain ⟨_, complete, confirmed, all, guard, _⟩ := projected batch encode before run step
    let p : Ordered.Prefix batch.intents [] := ⟨pass.returned, by simpa using all⟩
    refine ⟨p, (Ordered.checkpoint_iff p _).mpr
      ⟨by simp [Pass.proposal, complete, p], ⟨guard.sourceMatches, guard.reportsAccepted⟩, ?_⟩⟩
    simpa only [confirmed, p] using run.confirmed
  · rintro ⟨p, trace⟩
    obtain ⟨_, ⟨source, accepted⟩, _⟩ := (Ordered.checkpoint_iff p _).mp trace
    have complete := (pass.ordered_returns trace).1
    simp [advance, complete, source, accepted, Except.toOption]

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
  intro pass
  obtain ⟨word, _, kept⟩ := (Ordered.checkpoint_iff p _).mp trace
  have all : p.returned.map Prod.fst = batch.intents := by simpa using p.split
  have run : Run limit final final batch.intents pass :=
    ⟨retry_of_recorded final limit kept, by rw [← all]; exact List.prefix_refl _, all.symm⟩
  have same : pass.proposal = events := word.symm
  refine ⟨run, same, (advance_iff_ordered batch encode before after run).mpr ⟨p, ?_⟩⟩
  rwa [same]

end Ordered

end Hydra.Controller.ReportMaterialization.Recovery

namespace Hydra.Controller.ReportMaterialization.Runtime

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
    cases ys with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨i, k⟩ := x; obtain ⟨j, l⟩ := y
      simp only [List.map_cons, List.cons.injEq] at same
      obtain ⟨rfl, same⟩ := same
      cases (state.ensure_replay 0 i k (first (i, k) (by simp))).symm.trans
        (state.ensure_replay 0 i l (second (i, l) (by simp)))
      rw [ih ys same (fun p h => first p (List.mem_cons_of_mem _ h))
        (fun p h => second p (List.mem_cons_of_mem _ h))]

/-- The reference transitions linearized between observations, including
other clients, negative replies and changed allocation limits. -/
@[expose] public def history (initial : Model) (calls : List (Nat × Item)) : Model :=
  calls.foldl (fun state call => (state.ensure call.1 call.2).2) initial

/-- Every earlier binding survives a finite reference history. -/
public theorem history_keeps (initial : Model) (calls : List (Nat × Item)) :
    Keeps initial (history initial calls) := by
  induction calls generalizing initial with
  | nil => exact fun _ _ h => h
  | cons call rest ih =>
    intro item key binding
    exact ih _ item key (initial.binding_preserved call.1 call.2 _ _ binding)

/-- A positive transition between two histories preserves the starting
bindings and establishes its own receipt, even if the reply goes unseen. -/
public theorem hidden_receipt {initial next : Model} {item : Item} {key : Key} {limit : Nat}
    (prior : List (Nat × Item))
    (positive : (history initial prior).ensure limit item = (.registered key, next))
    (later : List (Nat × Item)) :
    Keeps initial (history next later) ∧ recorded (history next later) item key := by
  have one : Recovery.Calls limit (history initial prior) next [(item, key)] := .snoc .nil positive
  refine ⟨?_, history_keeps next later _ _ (one.recorded_all (item, key) (by simp))⟩
  intro old k h
  have kept := (history initial prior).binding_preserved limit item _ _ (history_keeps initial prior old k h)
  rw [positive] at kept
  exact history_keeps next later _ _ kept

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
  obtain ⟨prior, limit, next, later, positive, finish⟩ :=
    linear u v w state item key represented success returned
  exact ⟨_, finish, hidden_receipt prior positive later⟩

end Hydra.Controller.ReportMaterialization.Runtime

namespace Hydra.Controller.ReportMaterialization.Inventory

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Realization.Registration (Intent State)
open Hydra.Controller.ReportMaterialization.Runtime
open Hydra.WP

variable {Selection Evidence : Type} [DecidableEq Selection] [DecidableEq Evidence]
local notation "Item" => Intent Attempt (List String) Selection Evidence
local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) Selection Evidence
local notation "Row" => (Item × Key)

private def insertRow (upper : Nat) (state : Model) (row : Row) : Option Model :=
  if (state.bindings row.1.origin).isSome then none
  else
    let (answer, next) := state.ensure upper row.1
    if answer = .registered row.2 then some next else none

/-- Reconstruct a registry from a complete inventory. Both bounds are
inclusive. Widen before incrementing the last request identifier. Reject
even identical repetitions of an origin, since inventory rows represent
bindings rather than individual calls. -/
public def check (first last : UInt64) (rows : Array Row) : Option Model :=
  if first ≤ last then
    rows.toList.foldlM (insertRow (last.toNat + 1)) (.empty first.toNat)
  else none

/-- Both snapshots reconstruct under the same bounds and every earlier
row remains exactly at its old position. -/
public def continues (first last : UInt64) (before after : Array Row) : Bool :=
  (check first last before).isSome && (check first last after).isSome &&
    decide (before.toList <+: after.toList)

private theorem inserted {upper : Nat} {state next : Model} {row : Row}
    (ok : insertRow upper state row = some next) :
    state.ensure upper row.1 = (.registered row.2, next) ∧
    next.next = state.next + 1 ∧ next.next ≤ upper ∧
    state.bindings row.1.origin = none ∧
    ∀ item key, recorded next item key ↔ recorded state item key ∨ (item, key) = row := by
  obtain ⟨chosen, assigned⟩ := row
  cases h : state.bindings chosen.origin with
  | some => simp [insertRow, h] at ok
  | none =>
    by_cases room : state.next < upper ∧ state.next < UInt64.size
    · have alloc := state.ensure_fresh upper chosen h room
      simp [insertRow, h, alloc] at ok
      obtain ⟨rfl, rfl⟩ := ok
      refine ⟨alloc, rfl, room.1, rfl, fun item key => ?_⟩
      obtain ⟨origin, _, _⟩ := item; obtain ⟨selected, _, _⟩ := chosen
      by_cases e : origin = selected <;> simp [recorded, h, e, and_assoc, eq_comm]
    · simp [insertRow, h, state.ensure_exhausted upper chosen h room] at ok

private theorem reconstruction (upper first : Nat) (rows : List Row) (final : Model) (range : first ≤ upper)
    (ok : rows.foldlM (insertRow upper) (.empty first) = some final) :
    final.Valid ∧ final.next = first + rows.length ∧ final.next ≤ upper ∧
      rows.Pairwise (fun a b => a.1.origin ≠ b.1.origin) ∧
      ∀ item key, recorded final item key ↔ (item, key) ∈ rows := by
  induction rows using List.reverseRecOn generalizing final with
  | nil =>
    cases ok
    exact ⟨State.valid_empty _, rfl, range, .nil, by simp [recorded, State.empty]⟩
  | append_singleton prior last ih =>
    rw [List.foldlM_append] at ok
    obtain ⟨state, h, step⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨commit, count, bound, fresh, exactRow⟩ := inserted (by simpa using step)
    obtain ⟨valid, size, _, unique, earlier⟩ := ih state h
    have valid' := state.ensure_preserves_valid upper last.1 valid
    rw [commit] at valid'
    refine ⟨valid', by simp [count, size, Nat.add_assoc], bound, ?_, fun item key => by simp [exactRow, earlier]⟩
    refine List.pairwise_append.mpr ⟨unique, by simp, ?_⟩
    rintro ⟨i, k⟩ hi b hb eq
    obtain rfl := List.mem_singleton.mp hb
    have known := (earlier i k).mpr hi
    unfold recorded at known
    rw [show i.origin = b.1.origin from eq, fresh] at known
    contradiction

variable {first last : UInt64}
    {rows before after : Array (Intent Attempt (List String) Selection Evidence × Key)}
    {state final : Hydra.Realization.Registration.State Attempt (List String) Selection Evidence}

/-- The reconstructed model has unique keys, no repeated origin in the
input and a bounded allocation cursor equal to the first ID plus the row count. -/
public theorem check_valid (ok : check first last rows = some state) :
    first ≤ last ∧ state.Valid ∧ state.next = first.toNat + rows.size ∧
      state.next ≤ last.toNat + 1 ∧ rows.toList.Pairwise (fun a b => a.1.origin ≠ b.1.origin) := by
  unfold check at ok; split at ok
  · rename_i h
    obtain ⟨valid, count, bound, unique, _⟩ :=
      reconstruction _ _ _ _ (Nat.le_succ_of_le (UInt64.le_iff_toNat_le.mp h)) ok
    exact ⟨h, valid, by simpa using count, bound, unique⟩
  · contradiction

/-- The keys and immutable citations in the model are exactly the rows
of this inventory, including ordinal and evidence. -/
public theorem check_exact (ok : check first last rows = some state) (item : Item) (key : Key) :
    recorded state item key ↔ (item, key) ∈ rows := by
  unfold check at ok; split at ok
  · rename_i h
    obtain ⟨_, _, _, _, exactRows⟩ :=
      reconstruction _ _ _ _ (Nat.le_succ_of_le (UInt64.le_iff_toNat_le.mp h)) ok
    simpa using exactRows item key
  · contradiction

private theorem extension {upper : Nat} (tail : List Row)
    (ok : tail.foldlM (insertRow upper) state = some final) :
    history state (tail.map fun r => (upper, r.1)) = final := by
  induction tail generalizing state with
  | nil => cases ok; rfl
  | cons row tail ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next, h, rest⟩ := Option.bind_eq_some_iff.mp ok
    change history (state.ensure upper row.1).2 (tail.map fun r => (upper, r.1)) = _
    rw [(inserted h).1]
    exact ih rest

/-- A successful comparison explains the later observation by replaying
just its new rows from the earlier model at the configured bound. -/
public theorem continues_history (ok : continues first last before after = true) :
    ∃ initial next tail,
      check first last before = some initial ∧ check first last after = some next ∧
      before.toList ++ tail = after.toList ∧
      history initial (tail.map fun r => (last.toNat + 1, r.1)) = next := by
  simp only [continues, Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨initial, old⟩, ⟨next, new⟩⟩, tail, split⟩ := ok
  refine ⟨initial, next, tail, old, new, split, ?_⟩
  have range := (check_valid old).1
  rw [check, ite_eq_left range] at old new
  rw [← split, List.foldlM_append, old] at new
  exact extension tail new

/-- A reference explanation of the observed update can include the exact
item and key as a final replay. Its physical writer is unknown. -/
public theorem explains_receipt (ok : continues first last before after = true)
    (item : Item) (key : Key) (present : (item, key) ∈ after) :
    ∃ initial next prior,
      check first last before = some initial ∧ check first last after = some next ∧
      (history initial prior).ensure (last.toNat + 1) item = (.registered key, next) := by
  obtain ⟨initial, next, tail, old, new, _, h⟩ := continues_history ok
  refine ⟨initial, next, tail.map (fun r => (last.toNat + 1, r.1)), old, new, ?_⟩
  rw [h]
  exact next.ensure_replay _ _ _ ((check_exact new item key).mpr present)

local notation "Provider" => Registry Attempt (List String) Selection Evidence

/-- Read a new inventory and check its prefix and receipt against the
supplied observations. IO exceptions propagate. This diagnostic read does
not reserve a key or guarantee that a later read sees the same rows. -/
public def confirm (registry : Provider) (first last : UInt64) (before : Array Row)
    (item : Item) (key : Key) : IO (Option (Array Row)) := do
  let after ← registry.observe
  if continues first last before after && after.any (fun row => decide (row = (item, key))) then
    return some after
  return none

/-- A normal confirmation used this exact provider observation, and the
two inventories admit a history ending with the indicated receipt. -/
public theorem confirm_result {registry : Provider} {item : Item} {key : Key} {s t : World}
    (ok : confirm registry first last before item key s = .ok (some after) t) :
    registry.observe s = .ok after t ∧ continues first last before after = true ∧
      (item, key) ∈ after ∧
      ∃ initial next prior, check first last before = some initial ∧
        check first last after = some next ∧
        (history initial prior).ensure (last.toNat + 1) item = (.registered key, next) := by
  apply Triple.of_ok ok
  unfold confirm
  set_option experimental.vcgen true in vcgen <;> simp_all [Bool.and_eq_true, Array.any_eq_true]
  · obtain ⟨_, _, _, heq⟩ := ‹continues _ _ _ _ = true ∧ _›
    exact heq ▸ Array.getElem_mem ‹_›
  · obtain ⟨ext, _, _, heq⟩ := ‹continues _ _ _ _ = true ∧ _›
    obtain ⟨i, n, p, h1, h2, h3⟩ := explains_receipt ext _ _ (heq ▸ Array.getElem_mem ‹_›)
    exact ⟨i, h1, n, h2, p, h3⟩

/-- A view reconstructed from a supplied observation at an IO boundary.
The relation `samples` associates boundary tokens with inventory rows.
Its justification belongs to the observer, which must supply complete
ordered snapshots at the relevant boundaries. -/
@[expose] public def Observed (first last : UInt64) (samples : World → Array Row → Prop)
    (u : World) (state : Model) : Prop :=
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
  apply reflects_of_history
  rintro u v w state item key ⟨prior, sample, checked⟩ reply returned
  obtain ⟨now, seen, extension, present⟩ := observations u v w prior item key sample reply returned
  obtain ⟨initial, next, calls, old, new, linear⟩ := explains_receipt extension item key present
  rw [old] at checked; cases checked
  exact ⟨calls, last.toNat + 1, next, [], linear, now, seen, new⟩

end Hydra.Controller.ReportMaterialization.Inventory
