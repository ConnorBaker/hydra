module

public import HydraRegistryLaws.ReportMaterializationRefinement
import all HydraEvaluationLaws.Protocol.ReportMaterialization

/-! A receipt-only consumer of a framed page of stable observations.
The batch fixes the ordered selections and their exact citations. This
models the registration exchange, independently of when the consumer
detects a bad report. Journal replay, selection and callback side effects
have their own correspondence obligations. -/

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
    · have binding : recorded state item bound.key := by
        simp [recorded, h, ← same.1, ← same.2]
      rw [state.ensure_replay upper item bound.key binding] at commit
      cases commit
      exact binding
    · rw [state.ensure_conflict upper item bound h same] at commit
      cases commit
  | none =>
    by_cases room : state.next < upper ∧ state.next < UInt64.size
    · rw [state.ensure_fresh upper item h room] at commit
      cases commit
      simp [recorded]
    · rw [state.ensure_exhausted upper item h room] at commit
      cases commit

/-- Every successful call still has its exact binding after the entire prefix. -/
public theorem Calls.recorded_all (calls : Calls upper start final receipts) :
    ∀ pair ∈ receipts, recorded final pair.1 pair.2 := by
  induction calls with
  | nil => simp
  | @snoc state next receipts item key earlier commit ih =>
    intro pair member
    rcases List.mem_append.mp member with prior | last
    · have kept := state.binding_preserved upper item _ _ (ih pair prior)
      rw [commit] at kept
      exact kept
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
    obtain ⟨item, key⟩ := last
    exact .snoc (ih fun p h => kept p (List.mem_append_left _ h))
      (state.ensure_replay limit item key (kept (item, key) (by simp)))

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
      ext
      simp [seen, or_comm]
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
    unfold advance
    split
    · rename_i good
      rcases stop with failed | mismatch | ⟨cause, conflict⟩
      · exact absurd good.1 failed
      · exact absurd good.2 mismatch
      · rw [conflict]
        rfl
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
    | error cause => rw [accepted] at step; contradiction
    | ok table =>
      rw [accepted] at step
      cases step
      have all := run.ending
      rw [good.1] at all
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
  have run : Run upper start final batch.intents loss := by
    refine ⟨?_, ?_, trivial⟩
    · exact Calls.snoc (Calls.snoc .nil first) (final.ensure_replay upper item key binding)
    · rw [twice]
      exact List.prefix_refl _
  refine ⟨run, (blocked_retry batch encode before run (Or.inl (by simp [loss])) upper).1, ?_,
    (retry_complete_iff batch encode before run after upper).mpr ⟨twice.symm, source, accepted⟩⟩
  have chosen : item ∈ batch.selected := by simp [Batch.selected, twice]
  have equal : batch.selected = seen loss.confirmed := by
    ext
    simp [Batch.selected, twice, seen, loss, Pass.confirmed, pair]
  have prior := working batch.selected equal.symm.subset run.confirmed
  have sent := prior.tail (show Hydra.Protocol.ReportMaterialization.Step batch.selected
    (recorded final) (fun _ => False) _ (.working (insert item (seen loss.confirmed))
      (seen loss.confirmed)) from ⟨.request item chosen⟩)
  exact (sent.tail ⟨.replyLost item (Set.mem_insert _ _)⟩).tail ⟨.checkpoint equal.subset⟩

end Hydra.Controller.ReportMaterialization.Recovery
