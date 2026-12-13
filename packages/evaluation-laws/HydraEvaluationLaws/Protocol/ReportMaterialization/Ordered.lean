module

public import HydraEvaluationLaws.Protocol.ReportMaterialization
public import Cslib.Foundations.Semantics.LTS.MapHom
public import Cslib.Foundations.Semantics.LTS.Simulation
import all HydraEvaluationLaws.Protocol.ReportMaterialization

/-!
A serial receipt-only pass over a fixed list of selected intents. Each
occurrence needs its own receipt and callback return. The registry can
recover the same key more than once. A retry starts a new pass.

The projection retains the positive communications of the original
materialization session. It forgets callback outcomes and negative replies.
The caller supplies durable receipt evidence and the final report guard.
This consumer model places no consistency condition on negative replies.
Key uniqueness and exact replay depend on the registry. Callback effects,
including effects before an exception, remain outside the protocol.
-/

namespace Hydra.Protocol.ReportMaterialization.Ordered

open Cslib
open Hydra.Completion (Key)

variable {Item : Type} {items rest : List Item} {i : Item}
  {Recorded : Item → Key → Prop} {Guard : Prop}

local notation "Pair" => (Item × Key)

/-- A cut in the fixed selection list, immediately after all returned callbacks. -/
public structure Prefix (items rest : List Item) where
  /-- Pairs already acknowledged by the consumer, including exact repeats. -/
  returned : List (Item × Key)
  /-- Only the supplied suffix remains to be processed. -/
  split : returned.map Prod.fst ++ rest = items

/-- Consume the head only after the individual callback returns. -/
@[expose] public def Prefix.advance (p : Prefix items (i :: rest)) (key : Key) : Prefix items rest :=
  ⟨p.returned ++ [(i, key)], by simpa using p.split⟩

/-- Forget order and multiplicity only at the boundary to the original session. -/
@[expose] public def Prefix.seen (p : Prefix items rest) : Set Item :=
  {x | x ∈ p.returned.map Prod.fst}

private theorem Prefix.seen_advance (p : Prefix items (i :: rest)) (key : Key) :
    (p.advance key).seen = insert i p.seen := by
  ext
  simp [seen, advance, or_comm]

/-- One page, with at most one outstanding request or callback. -/
public inductive State (items : List Item) where
  /-- Await page delivery. -/
  | ready
  /-- The remaining list determines which item can be requested. -/
  | working {todo} (p : Prefix items todo)
  /-- The head request is in flight. -/
  | waiting {item todo} (p : Prefix items (item :: todo))
  /-- A receipt arrived but its callback has not returned. -/
  | callback {item todo} (p : Prefix items (item :: todo)) (key : Key)
  /-- Individual callbacks and any required page notification are complete. -/
  | guarded (p : Prefix items [])
  /-- No further work in this pass. Keep just the original session's evidence. -/
  | stopped (requested secured : Set Item)
  /-- The caller's report guard also passed. -/
  | checkpointed (p : Prefix items [])

/-- Observations in one pass, including local callback results. -/
public inductive Event (Item : Type) where
  /-- Receive this page. -/
  | page
  /-- Submit the next selection. -/
  | request (item : Item)
  /-- Receive a positive reply. -/
  | receipt (item : Item) (key : Key)
  /-- No reply was observed. -/
  | lost (item : Item)
  /-- A negative reply ends the pass. -/
  | refused (item : Item)
  /-- The per-receipt callback returned. -/
  | returned (item : Item) (key : Key)
  /-- The per-receipt callback failed. -/
  | callbackFailed
  /-- A nonempty batch notification returned. -/
  | notified
  /-- A nonempty batch notification failed. -/
  | pageFailed
  /-- Checkpoint the page. -/
  | checkpoint

/-- The ordered policy requires positive receipts in selection order. -/
public inductive Move (Recorded : Item → Key → Prop) (Guard : Prop) :
    State items → Event Item → State items → Prop where
  /-- Start at the first occurrence of this page. -/
  | receive : Move Recorded Guard .ready .page (.working ⟨[], rfl⟩)
  /-- Send the head of the unprocessed list. -/
  | request {i : Item} {rest : List Item} (p : Prefix items (i :: rest)) :
      Move Recorded Guard (.working p) (.request i) (.waiting p)
  /-- Stop after an unobserved reply, preserving earlier receipts. -/
  | lost {i : Item} {rest : List Item} (p : Prefix items (i :: rest)) :
      Move Recorded Guard (.waiting p) (.lost i) (.stopped (insert i p.seen) p.seen)
  /-- Stop on a negative reply without claiming a new receipt. -/
  | refused {i : Item} {rest : List Item} (p : Prefix items (i :: rest)) :
      Move Recorded Guard (.waiting p) (.refused i) (.stopped (insert i p.seen) p.seen)
  /-- Use the exact positive reply to invoke the current callback. -/
  | receipt {i : Item} {rest : List Item} (p : Prefix items (i :: rest)) {k : Key} (exact : Recorded i k) :
      Move Recorded Guard (.waiting p) (.receipt i k) (.callback p k)
  /-- Consume this occurrence once its callback returns. -/
  | returned {i : Item} {rest : List Item} (p : Prefix items (i :: rest)) (key : Key) :
      Move Recorded Guard (.callback p key) (.returned i key) (.working (p.advance key))
  /-- Preserve the observed receipt but abandon this pass. -/
  | callbackFailed {i : Item} {rest : List Item} (p : Prefix items (i :: rest)) (key : Key) :
      Move Recorded Guard (.callback p key) .callbackFailed
        (.stopped (insert i p.seen) (insert i p.seen))
  /-- The final callback returned for all acknowledged registrations. -/
  | notified (p : Prefix items []) (nonempty : p.returned ≠ []) :
      Move Recorded Guard (.working p) .notified (.guarded p)
  /-- Failure of the final callback blocks this checkpoint. -/
  | pageFailed (p : Prefix items []) (nonempty : p.returned ≠ []) :
      Move Recorded Guard (.working p) .pageFailed (.stopped p.seen p.seen)
  /-- With no selections, check the report guard directly. -/
  | empty (p : Prefix items []) (empty : p.returned = []) (accepted : Guard) :
      Move Recorded Guard (.working p) .checkpoint (.checkpointed p)
  /-- Checkpoint a nonempty batch after notification and report acceptance. -/
  | checkpoint (p : Prefix items []) (nonempty : p.returned ≠ []) (accepted : Guard) :
      Move Recorded Guard (.guarded p) .checkpoint (.checkpointed p)

/-- The local consumer session. -/
@[expose] public def session (items : List Item) (Recorded : Item → Key → Prop) (Guard : Prop) :
    LTS (State items) (Event Item) := ⟨Move Recorded Guard⟩

/-- Recover the original requested and secured sets. A receipt is already
secured in that protocol before its callback returns. -/
@[expose] public def State.erase : State items → Phase Item
  | .ready => .ready
  | .working p | .guarded p => .working p.seen p.seen
  | .waiting (item := x) p => .working (insert x p.seen) p.seen
  | .callback (item := x) p _ => .working (insert x p.seen) (insert x p.seen)
  | .stopped requested secured => .working requested secured
  | .checkpointed p => .checkpointed p.seen

variable {Source Report Outcome Name Selection Evidence : Type}
local notation "Intent" => Obligation Name Selection Evidence
local notation "Page" => Batch Source Report Outcome Name Selection Evidence

/-- Only a lost reply emits the silent message of the original session.
A known refusal or a callback outcome contributes no message. -/
@[expose] public def labels (batch : Page) : Language.Hom (Event Intent)
    (Option (Payload (Hydra.Evaluator.Journal.Page Source Report Outcome) Intent
      (Hydra.Protocol.EvaluationPages.Cursor Source Outcome))) :=
  Language.Hom.lift fun
    | .page => [some (.page batch.page)]
    | .request x => [some (.request x)]
    | .receipt x key => [some (.receipt x key)]
    | .lost _ => [none]
    | .checkpoint => [some (.checkpoint batch.next)]
    | _ => []

/-- The ordered policy refines the set protocol by a forward simulation. -/
public theorem simulates (batch : Page) (recorded : Intent → Key → Prop) (guard : Prop) :
    LTS.IsSimulationMap (session batch.intents recorded guard)
      ((batch.session recorded (fun _ => False)).mapHom (labels batch)) State.erase := by
  intro s event t step
  apply LTS.mapHom_tr.mpr
  cases step with
  | receive =>
    have empty : (⟨[], rfl⟩ : Prefix batch.intents batch.intents).seen = ∅ := by ext; simp [Prefix.seen]
    simp only [State.erase, empty]
    exact .stepL ⟨.receivePage, rfl⟩ .refl
  | @request head tail p =>
    have chosen : head ∈ batch.selected := by
      change head ∈ batch.intents
      rw [← p.split]
      exact List.mem_append_right _ List.mem_cons_self
    exact .stepL ⟨.request _ chosen, rfl⟩ .refl
  | lost p => exact .stepL ⟨.replyLost _ (Set.mem_insert _ _), rfl⟩ .refl
  | receipt p exact => exact .stepL ⟨.registered _ _ (Set.mem_insert _ _) exact, rfl⟩ .refl
  | returned p key =>
    simp only [State.erase, Prefix.seen_advance]
    exact .refl
  | refused | callbackFailed | notified | pageFailed => exact .refl
  | empty p _ _ | checkpoint p _ _ =>
    have all : batch.selected ⊆ p.seen := by
      intro x h
      change x ∈ batch.intents at h
      rw [← p.split, List.append_nil] at h
      exact h
    exact .stepL ⟨.checkpoint all, rfl⟩ .refl

/-- All prefixes project, including a lost reply or a failed callback. -/
public theorem project_trace (batch : Page) {recorded : Intent → Key → Prop}
    {s t : State batch.intents} {events : List (Event Intent)}
    (trace : (session batch.intents recorded Guard).MTr s events t) :
    (batch.session recorded (fun _ => False)).MTr s.erase (labels batch events) t.erase :=
  LTS.mapHom_mTr.mp ((simulates batch recorded Guard).sim_trace trace)

/-- The original global choreography and all four role projections execute
the projected communications of this very pass, including exact repeats. -/
public theorem exchange_trace (batch : Page) {recorded : Intent → Key → Prop}
    {p : Prefix batch.intents []} {events : List (Event Intent)}
    (trace : (session batch.intents recorded Guard).MTr .ready events (.checkpointed p)) :
    batch.selected ⊆ recoverable recorded (fun _ => False) ∧
      ∃ programs final, (∀ role, project role (exchange (labels batch events)) = some (programs role)) ∧
        (endpointLts _ _ _).MTr ⟨programs, fun _ _ => .page batch.page⟩
          (((labels batch events).filterMap id).map Payload.label) final ∧ ∀ role, final.net role = .nil :=
  batch.exchange_trace (show (batch.session recorded (fun _ => False)).MTr .ready _
    (.checkpointed p.seen) from project_trace batch trace)

/-- One successful call and return in the ordered session. -/
@[expose] public def round (pair : Pair) : List (Event Item) :=
  [.request pair.1, .receipt pair.1 pair.2, .returned pair.1 pair.2]

/-- A complete pass notifies the page callback exactly for a nonempty list. -/
@[expose] public def success (pairs : List Pair) : List (Event Item) :=
  .page :: (pairs.flatMap round ++ (if pairs.isEmpty then [] else [.notified]) ++ [.checkpoint])

private def State.history : State items → Option (List (Event Item))
  | .ready => some []
  | .working p => some (.page :: p.returned.flatMap round)
  | .waiting (item := x) p => some (.page :: (p.returned.flatMap round ++ [.request x]))
  | .callback (item := x) p key =>
    some (.page :: (p.returned.flatMap round ++ [.request x, .receipt x key]))
  | .guarded p => some (.page :: (p.returned.flatMap round ++ [.notified]))
  | .checkpointed p => some (success p.returned)
  | .stopped .. => none

private theorem history {s t : State items} {events : List (Event Item)}
    (trace : (session items Recorded Guard).MTr s events t) :
    t.history = s.history.map (· ++ events) ∨ t.history = none := by
  induction trace with
  | refl => left; simp
  | stepL first _ later =>
    rcases later with eq | gone
    · rw [eq]
      cases first <;> simp [State.history, success, Prefix.advance, List.append_assoc, round, *]
    · exact .inr gone

private def justified (Recorded : Item → Key → Prop) (Guard : Prop) : Event Item → Prop
  | .checkpoint => Guard
  | .receipt x key => Recorded x key
  | _ => True

private theorem evidence {s t : State items} {events : List (Event Item)}
    (trace : (session items Recorded Guard).MTr s events t) :
    ∀ e ∈ events, justified Recorded Guard e := by
  induction trace with
  | refl => simp
  | stepL first _ later =>
    intro e occurs
    rcases List.mem_cons.mp occurs with rfl | h
    · cases first <;> simp [justified, *]
    · exact later e h

private theorem walk (p : Prefix items rest) (done todo : List Pair) (split : done ++ todo = p.returned)
    (exact : ∀ pair ∈ p.returned, Recorded pair.1 pair.2) :
    (session items Recorded Guard).MTr
      (.working (todo := todo.map Prod.fst ++ rest)
        ⟨done, by rw [← List.append_assoc, ← List.map_append, split]; exact p.split⟩)
      (todo.flatMap round) (.working p) := by
  induction todo generalizing done with
  | nil =>
    simp only [List.append_nil] at split
    subst done
    exact .refl
  | cons pair rest ih =>
    obtain ⟨x, key⟩ := pair
    have registered : Recorded x key := exact (x, key) (by rw [← split]; simp)
    refine .stepL (.request _) (.stepL (.receipt _ registered) (.stepL (.returned _ _) ?_))
    exact ih (done ++ [(x, key)]) (by simpa using split)

/-- Any initial segment with exact receipts admits a trace of returned
callbacks. This includes the portion before an interruption or refusal. -/
public theorem prefix_trace (p : Prefix items rest)
    (exact : ∀ pair ∈ p.returned, Recorded pair.1 pair.2) :
    (session items Recorded Guard).MTr .ready (.page :: p.returned.flatMap round) (.working p) := by
  have earlier := walk (Guard := Guard) p [] p.returned rfl exact
  have start (xs : List Item) (eq : xs = items) :
      State.working (items := items) (todo := xs) ⟨[], eq⟩ =
        State.working (items := items) (todo := items) ⟨[], rfl⟩ := by subst xs; rfl
  rw [start] at earlier
  exact .stepL .receive earlier

/-- Exact successful language. Each selected occurrence contributes a
separate ordered request, receipt and callback, even for identical pairs.
No checkpoint is reachable without the independent report guard. -/
public theorem checkpoint_iff (p : Prefix items []) (events : List (Event Item)) :
    (session items Recorded Guard).MTr .ready events (.checkpointed p) ↔
    events = success p.returned ∧ Guard ∧ ∀ pair ∈ p.returned, Recorded pair.1 pair.2 := by
  constructor
  · intro trace
    have same : events = success p.returned := by
      simpa [State.history, eq_comm] using history trace
    subst events
    refine ⟨rfl, evidence trace .checkpoint (by simp [success]), ?_⟩
    intro pair member
    apply evidence trace (.receipt pair.1 pair.2)
    have found : Event.receipt pair.1 pair.2 ∈ p.returned.flatMap round :=
      List.mem_flatMap.mpr ⟨pair, member, by simp [round]⟩
    simp [success, found]
  · rintro ⟨rfl, accepted, exact⟩
    unfold success
    rw [List.append_assoc, ← List.cons_append]
    refine (LTS.MTr.append_iff _).mpr ⟨_, prefix_trace p exact, ?_⟩
    by_cases empty : p.returned = []
    · simp only [ite_eq_left (show p.returned.isEmpty = true by simp [empty])]
      exact .stepL (.empty p empty accepted) .refl
    · simp only [ite_eq_right (show ¬ p.returned.isEmpty = true by simpa using empty)]
      exact .stepL (.notified p empty) (.stepL (.checkpoint p empty accepted) .refl)

/-- The old choreography sees precisely one request and positive reply
per returned callback, in order, with neither omissions nor deduplication. -/
public theorem checkpoint_labels (batch : Page) {recorded : Intent → Key → Prop}
    {p : Prefix batch.intents []} {events : List (Event Intent)}
    (trace : (session batch.intents recorded Guard).MTr .ready events (.checkpointed p)) :
    labels batch events = some (.page batch.page) ::
      (p.returned.flatMap (fun pair => [some (.request pair.1), some (.receipt pair.1 pair.2)]) ++
        [some (.checkpoint batch.next)]) := by
  rw [((checkpoint_iff p events).mp trace).1]
  unfold success
  split <;> simp [labels, Language.Hom.lift_eq_flatMap, List.flatMap_assoc, round]

/-- Losing a second reply for the same intent yields a projected trace
that can checkpoint in the set protocol. No extension of the ordered
pass can checkpoint. A fresh pass can recover both occurrences. -/
public theorem duplicate_loss (batch : Page) {recorded : Intent → Key → Prop}
    {x : Intent} {key : Key} (twice : batch.intents = [x, x])
    (receipt : recorded x key) (accepted : Guard) :
    let events : List (Event Intent) :=
      [.page, .request x, .receipt x key, .returned x key, .request x, .lost x]
    let ordered := session batch.intents recorded Guard
    let first : Set Intent := insert x ∅
    ordered.MTr .ready events (.stopped (insert x first) first) ∧
      (batch.session recorded (fun _ => False)).MTr .ready
        (labels batch events ++ [some (.checkpoint batch.next)]) (.checkpointed first) ∧
      (∀ more p, ¬ ordered.MTr .ready (events ++ more) (.checkpointed p)) ∧
      ∃ p, ordered.MTr .ready (success [(x, key), (x, key)]) (.checkpointed p) := by
  intro events ordered first
  have stopped : ordered.MTr .ready events (.stopped (insert x first) first) := by
    unfold ordered
    rw [twice]
    let begin : Prefix [x, x] [x, x] := ⟨[], rfl⟩
    have same : (begin.advance key).seen = first := by
      rw [Prefix.seen_advance]
      have empty : begin.seen = ∅ := by ext; simp [Prefix.seen, begin]
      rw [empty]
    rw [← same]
    exact .stepL .receive (.stepL (.request begin) (.stepL (.receipt begin receipt)
      (.stepL (.returned begin key) (.stepL (.request _) (.stepL (.lost _) .refl)))))
  refine ⟨stopped, LTS.MTr.stepR _ (project_trace batch stopped) ?_, ?_, ?_⟩
  · have covered : batch.selected ⊆ first := by
      intro y h
      simpa [Batch.selected, twice, first] using h
    exact ⟨.checkpoint covered, rfl⟩
  · intro more p trace
    have same := ((checkpoint_iff p _).mp trace).1
    have lost : Event.lost x ∈ events ++ more := by simp [events]
    rw [same] at lost
    simp [success, List.mem_flatMap, round] at lost
  · let p : Prefix batch.intents [] := ⟨[(x, key), (x, key)], twice.symm⟩
    refine ⟨p, (checkpoint_iff _ _).mpr ⟨rfl, accepted, ?_⟩⟩
    intro pair member
    have same : pair = (x, key) := by simpa [p] using member
    exact same.symm ▸ receipt

end Hydra.Protocol.ReportMaterialization.Ordered
