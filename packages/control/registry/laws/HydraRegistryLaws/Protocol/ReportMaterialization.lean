module
public import Cslib.Foundations.Semantics.LTS.MapHom
public import Cslib.Foundations.Semantics.LTS.Simulation
public import HydraEvaluationSession.Protocol.EvaluationPages
public import HydraIngestion.EvaluationIngestion
public import HydraRegistryLaws.Execution.RealizationRegistration
public import HydraSessions.Transcript
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraIngestion.EvaluationIngestion
import all HydraRegistryLaws.Execution.RealizationRegistration

/-!
A consumer can checkpoint an accepted page after it has accounted for every
selected intent. An exact registration receipt or a retained reconstruction
witness can account for an intent. A lost reply leaves that observation
uncertain. Selection policy, durable retention, and transport correspondence
are supplied by the surrounding system.
-/

namespace Hydra.Protocol.ReportMaterialization
open Cslib Cslib.StatefulProcesses
open Hydra.Completion (Key)
open Hydra.Evaluator.Journal (Attempt Page)
open Hydra.Realization.Registration (Intent Origin State)
open Hydra.Protocol.EvaluationPages (Cursor Accepts)
variable {Source Report Outcome Name Selection Evidence : Type}

/-- The logical selection and its original evaluator attribution. -/
public abbrev Obligation (Name Selection Evidence : Type) := Intent Attempt Name Selection Evidence

/-- An accepted page with a finite selection of attributed intents. The caller
specifies which reports justify a selection and what evidence it must carry. -/
public structure Batch (Source Report Outcome Name Selection Evidence : Type) where
  /-- The cursor before reading the page. -/
  cursor : Cursor Source Outcome
  /-- The report bound advertised in the request. -/
  limit : Nat
  /-- The positive bound of a page request. -/
  positive : 0 < limit
  /-- The exact received journal page. -/
  page : Page Source Report Outcome
  /-- The page satisfies the pull contract at this cursor. -/
  accepted : Accepts cursor limit page
  /-- The finite list of intents selected by the caller for this page. -/
  intents : List (Obligation Name Selection Evidence)
  /-- What the caller's policy accepts as evidence for an intent. -/
  justifies : Source → Report → Obligation Name Selection Evidence → Prop
  /-- Each intent cites a report at its actual position in the accepted attempt. -/
  attributed : ∀ intent ∈ intents, intent.origin.attempt = cursor.attempt ∧
    ∃ index : Fin page.reports.size, intent.ordinal = (page.reports[index]).ordinal ∧
      justifies cursor.source (page.reports[index]).report intent

/-- The selected obligations of this batch, with exact repeats identified. -/
public def Batch.selected (batch : Batch Source Report Outcome Name Selection Evidence) :
    Set (Obligation Name Selection Evidence) := {intent | intent ∈ batch.intents}

/-- The checkpoint position of this page when its selected obligations are covered. -/
public def Batch.next (batch : Batch Source Report Outcome Name Selection Evidence) : Cursor Source Outcome :=
  batch.cursor.advance batch.page

/-- The states of one page's consumer protocol. -/
public inductive Phase (Item : Type) where
  /-- The consumer awaits the accepted page. -/
  | ready
  /-- Registration attempts and usable recovery evidence for this page. -/
  | working (requested secured : Set Item)
  /-- The consumer checkpointed after obtaining evidence for every selection. -/
  | checkpointed (secured : Set Item)

variable {Item : Type} {selected : Set Item} {Recorded : Item → Key → Prop} {Retained : Item → Prop}

/-- Steps of one page's consumer protocol. A receipt must denote an exact
durable registration. Reconstruction evidence provides a second way to
recover the same obligation after checkpointing. -/
public inductive Message (selected : Set Item) (Recorded : Item → Key → Prop) (Retained : Item → Prop) :
    Phase Item → Phase Item → Type where
  /-- Start work on the selected intents of the received page. -/
  | receivePage : Message selected Recorded Retained .ready (.working ∅ ∅)
  /-- Attempt registration for a selected intent, including an exact retry. -/
  | request {requested secured : Set Item} (intent : Item) (chosen : intent ∈ selected) :
      Message selected Recorded Retained (.working requested secured) (.working (insert intent requested) secured)
  /-- The registration call has no observed reply, leaving its effect uncertain. -/
  | replyLost {requested secured : Set Item} (intent : Item) (sent : intent ∈ requested) :
      Message selected Recorded Retained (.working requested secured) (.working requested secured)
  /-- A reply identifies the exact recorded intent and its completion generation. -/
  | registered {requested secured : Set Item} (intent : Item) (key : Key)
      (sent : intent ∈ requested) (receipt : Recorded intent key) :
      Message selected Recorded Retained (.working requested secured) (.working requested (insert intent secured))
  /-- Retained evidence suffices to reconstruct the exact selected intent. -/
  | retained {requested secured : Set Item} (intent : Item) (chosen : intent ∈ selected)
      (rebuild : Retained intent) :
      Message selected Recorded Retained (.working requested secured) (.working requested (insert intent secured))
  /-- Checkpoint with sufficient evidence for every selected intent. -/
  | checkpoint {requested secured : Set Item} (covered : selected ⊆ secured) :
      Message selected Recorded Retained (.working requested secured) (.checkpointed secured)

/-- A transition with a well-typed message. -/
public abbrev Step (selected : Set Item) (Recorded : Item → Key → Prop) (Retained : Item → Prop)
    (before after : Phase Item) : Prop := Nonempty (Message selected Recorded Retained before after)

/-- Finite reachability within one page's local session. -/
public abbrev Path (selected : Set Item) (Recorded : Item → Key → Prop) (Retained : Item → Prop) :=
  Relation.ReflTransGen (Step selected Recorded Retained)

/-- The intents for which the consumer has obtained evidence. -/
public def Phase.secured : Phase Item → Set Item
  | .ready => ∅ | .working _ secured | .checkpointed secured => secured

/-- An intent can be recovered by its recorded binding or retained reconstruction evidence. -/
public def recoverable (Recorded : Item → Key → Prop) (Retained : Item → Prop) : Set Item :=
  {intent | (∃ key, Recorded intent key) ∨ Retained intent}

private theorem Message.preserves_recoverability {before after : Phase Item}
    (message : Message selected Recorded Retained before after)
    (secured : before.secured ⊆ recoverable Recorded Retained) :
    after.secured ⊆ recoverable Recorded Retained := by
  cases message with
  | receivePage => exact Set.empty_subset _ | request | replyLost | checkpoint => exact secured
  | registered _ key _ receipt => exact Set.insert_subset_iff.mpr ⟨Or.inl ⟨key, receipt⟩, secured⟩
  | retained _ _ rebuild => exact Set.insert_subset_iff.mpr ⟨Or.inr rebuild, secured⟩

/-- A checkpoint reached from page reception covers every selected intent
by an exact registration or retained reconstruction evidence. -/
public theorem Path.checkpoint_recoverable {secured : Set Item}
    (path : Path selected Recorded Retained .ready (.checkpointed secured)) :
    selected ⊆ recoverable Recorded Retained := by
  have support : ∀ {target : Phase Item}, Path selected Recorded Retained .ready target →
      target.secured ⊆ recoverable Recorded Retained := by
    intro target reached; induction reached with
    | refl => exact Set.empty_subset _
    | tail _ step prior => exact step.some.preserves_recoverability prior
  have securedSound := support path
  cases path with | tail _ last => obtain ⟨message⟩ := last; cases message with | checkpoint covered => exact covered.trans securedSound

/-- An uncovered selected intent rules out a reachable consumer checkpoint. -/
public theorem no_checkpoint_of_unrecoverable {intent : Item} {secured : Set Item}
    (chosen : intent ∈ selected) (missing : intent ∉ recoverable Recorded Retained) :
    ¬ Path selected Recorded Retained .ready (.checkpointed secured) :=
  fun path => missing (path.checkpoint_recoverable chosen)

/-- The exact registry observation that warrants an accepted registration reply. -/
public def recorded (state : State Attempt Name Selection Evidence)
    (intent : Obligation Name Selection Evidence) (key : Key) : Prop :=
  state.bindings intent.origin = some ⟨intent.ordinal, intent.evidence, key⟩

/-- For the same selected intent and the same recorded binding, observing a
lost reply leaves the checkpoint disabled. Repeating the registration returns
the original key and enables the checkpoint after that reply is observed. -/
public theorem lost_reply_then_replay [DecidableEq (Origin Attempt Name Selection)] [DecidableEq Evidence]
    (state : State Attempt Name Selection Evidence) (upper : Nat) (intent : Obligation Name Selection Evidence)
    (key : Key) (binding : recorded state intent key) :
    let selected : Set (Obligation Name Selection Evidence) := insert intent ∅
    let working := Phase.working selected (∅ : Set (Obligation Name Selection Evidence))
    let retained := fun _ : Obligation Name Selection Evidence => False
    Path selected (recorded state) retained .ready working ∧
    (¬ Step selected (recorded state) retained working (.checkpointed ∅)) ∧
    state.ensure upper intent = (.registered key, state) ∧
    Path selected (recorded state) retained working (.checkpointed selected) := by
  dsimp only; have chosen : intent ∈ insert intent ∅ := Set.mem_insert _ _
  exact ⟨.tail (.tail (.single ⟨.receivePage⟩) ⟨.request intent chosen⟩) ⟨.replyLost intent chosen⟩,
    fun ⟨m⟩ => match m with | .checkpoint covered => covered chosen, state.ensure_replay upper intent key binding,
    .tail (.tail (.single ⟨.request intent chosen⟩) ⟨.registered intent key (Set.mem_insert _ _) binding⟩) ⟨.checkpoint fun _ h => h⟩⟩

/-- The responsibilities that communicate in one materialization exchange. -/
public inductive Role where
  /-- The authority that serves the observed evaluation page. -/
  | journal
  /-- The consumer that selects and accounts for intents. -/
  | consumer
  /-- The authority that registers exact intents. -/
  | registry
  /-- The recipient of the checkpoint. -/
  | checkpoints
  deriving DecidableEq

/-- The communicated parts of one typed page session. -/
public inductive Payload (PageData Item Position : Type) where
  /-- Deliver the exact page received by the consumer. -/
  | page (value : PageData)
  /-- Submit a selected intent for registration. -/
  | request (intent : Item)
  /-- Receive the completion generation for an exact registered intent. -/
  | receipt (intent : Item) (key : Key)
  /-- Publish the resulting checkpoint after accounting for the selected intents. -/
  | checkpoint (next : Position)

variable {PageData Position : Type}

/-- The routing of a materialization payload. -/
@[expose] public def Payload.roles : Payload PageData Item Position → Role × Role
  | .page _ => (.journal, .consumer) | .request _ => (.consumer, .registry)
  | .receipt .. => (.registry, .consumer) | .checkpoint _ => (.consumer, .checkpoints)

/-- Interpret a typed step as communication. A lost reply or an already retained
reconstruction witness contributes no new communication. -/
public def Message.payload (page : PageData) (next : Position) {before after : Phase Item} :
    Message selected Recorded Retained before after → Option (Payload PageData Item Position)
  | .receivePage => some (.page page) | .request intent _ => some (.request intent)
  | .replyLost .. | .retained .. => none
  | .registered intent key _ _ => some (.receipt intent key) | .checkpoint _ => some (.checkpoint next)

/-- The labeled consumer session associated with this exact page and target checkpoint. -/
public def Batch.session (batch : Batch Source Report Outcome Name Selection Evidence)
    (Recorded : Obligation Name Selection Evidence → Key → Prop)
    (Retained : Obligation Name Selection Evidence → Prop) :
    LTS (Phase (Obligation Name Selection Evidence))
      (Option (Payload (Page Source Report Outcome) (Obligation Name Selection Evidence) (Cursor Source Outcome))) :=
  ⟨fun before event after =>
    ∃ message : Message batch.selected Recorded Retained before after, message.payload batch.page batch.next = event⟩

private theorem Batch.path_of_trace (batch : Batch Source Report Outcome Name Selection Evidence)
    {Recorded : Obligation Name Selection Evidence → Key → Prop}
    {Retained : Obligation Name Selection Evidence → Prop} {before events after}
    (trace : (batch.session Recorded Retained).MTr before events after) :
    Path batch.selected Recorded Retained before after := by
  induction trace with
  | refl => exact .refl | stepL first _ rest => exact (Relation.ReflTransGen.single ⟨first.choose⟩).trans rest

open _root_.Hydra.Sessions

/-- Transcript specification for consumer-mediated report materialization. -/
@[expose] public def spec (PageData Item Position : Type) : Transcript.Spec Role (Payload PageData Item Position) where
  roles := Payload.roles; distinct p := by cases p <;> simp [Payload.roles]
  hub := .consumer; viaHub p := by cases p <;> simp [Payload.roles]

/-- The finite communication language used for one page's exchange. -/
public abbrev Choreography (PageData Item Position : Type) :=
  Languages.Mech.Choreography Role (Transcript.sig Role (Payload PageData Item Position)) Empty Empty

/-- Assemble the global exchange from the communications of a finite typed trace. -/
@[expose] public def exchange (events : List (Option (Payload PageData Item Position))) :
    Choreography PageData Item Position :=
  (spec PageData Item Position).exchange (events.filterMap id)

/-- A role process in the straight-line communication fragment. -/
public abbrev Endpoint (PageData Item Position : Type) :=
  Process Role (Transcript.localSig (Payload PageData Item Position)) Empty Empty

/-- Project straight-line literal communications between distinct roles. -/
public abbrev project (role : Role) : Choreography PageData Item Position → Option (Endpoint PageData Item Position) :=
  StraightLine.project role

/-- Network configurations of the materialization endpoints. -/
public abbrev Configuration (PageData Item Position : Type) :=
  Cfg Role (Transcript.sig Role (Payload PageData Item Position)) Empty Empty

/-- Concrete labels of the synchronous endpoint network. -/
public abbrev Label (_PageData _Item _Position : Type) := Cfg.TrLabel.{0} Role Empty

/-- The native CSLib semantics of the endpoint network. -/
public def endpointLts (PageData Item Position : Type) :
    LTS (Configuration PageData Item Position) (Label PageData Item Position) := Cfg.lts

/-- The synchronous label for a communicated payload. -/
@[expose] public def Payload.label (payload : Payload PageData Item Position) : Label PageData Item Position :=
  .com payload.roles.1 payload.roles.2 payload

/-- A typed checkpointing trace has full recovery evidence and a synchronous
endpoint run of its actual communication labels. The run concerns the given
messages and leaves persistence and transport correspondence to their contracts. -/
public theorem Batch.exchange_trace (batch : Batch Source Report Outcome Name Selection Evidence)
    {Recorded : Obligation Name Selection Evidence → Key → Prop} {Retained : Obligation Name Selection Evidence → Prop}
    {events secured} (trace : (batch.session Recorded Retained).MTr .ready events (.checkpointed secured)) :
    batch.selected ⊆ recoverable Recorded Retained ∧ ∃ programs final,
      (∀ role, project role (exchange events) = some (programs role)) ∧
      (endpointLts _ _ _).MTr ⟨programs, fun _ _ => .page batch.page⟩ ((events.filterMap id).map Payload.label) final ∧
      ∀ role, final.net role = .nil := by
  obtain ⟨final, delivered, _, halted⟩ := (spec _ _ _).trace (events.filterMap id) (fun _ _ => .page batch.page)
  exact ⟨(batch.path_of_trace trace).checkpoint_recoverable, (spec _ _ _).endpoint (events.filterMap id), final,
    (spec _ _ _).endpoint_projection (events.filterMap id), delivered, halted⟩
namespace Ordered
variable {items rest : List Item} {i : Item} {Guard : Prop}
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
@[expose] public def Prefix.seen (p : Prefix items rest) : Set Item := {x | x ∈ p.returned.map Prod.fst}

private theorem Prefix.seen_advance (p : Prefix items (i :: rest)) (key : Key) :
    (p.advance key).seen = insert i p.seen := by ext; simp [seen, advance, or_comm]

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
  | request {i : Item} {rest : List Item} (p : Prefix items (i :: rest)) : Move Recorded Guard (.working p) (.request i) (.waiting p)
  /-- Stop after an unobserved reply, preserving earlier receipts. -/
  | lost {i : Item} {rest : List Item} (p : Prefix items (i :: rest)) : Move Recorded Guard (.waiting p) (.lost i) (.stopped (insert i p.seen) p.seen)
  /-- Stop on a negative reply without claiming a new receipt. -/
  | refused {i : Item} {rest : List Item} (p : Prefix items (i :: rest)) : Move Recorded Guard (.waiting p) (.refused i) (.stopped (insert i p.seen) p.seen)
  /-- Use the exact positive reply to invoke the current callback. -/
  | receipt {i : Item} {rest : List Item} (p : Prefix items (i :: rest)) {k : Key} (exact : Recorded i k) : Move Recorded Guard (.waiting p) (.receipt i k) (.callback p k)
  /-- Consume this occurrence once its callback returns. -/
  | returned {i : Item} {rest : List Item} (p : Prefix items (i :: rest)) (key : Key) : Move Recorded Guard (.callback p key) (.returned i key) (.working (p.advance key))
  /-- Preserve the observed receipt but abandon this pass. -/
  | callbackFailed {i : Item} {rest : List Item} (p : Prefix items (i :: rest)) (key : Key) : Move Recorded Guard (.callback p key) .callbackFailed (.stopped (insert i p.seen) (insert i p.seen))
  /-- The final callback returned for all acknowledged registrations. -/
  | notified (p : Prefix items []) (nonempty : p.returned ≠ []) : Move Recorded Guard (.working p) .notified (.guarded p)
  /-- Failure of the final callback blocks this checkpoint. -/
  | pageFailed (p : Prefix items []) (nonempty : p.returned ≠ []) : Move Recorded Guard (.working p) .pageFailed (.stopped p.seen p.seen)
  /-- With no selections, check the report guard directly. -/
  | empty (p : Prefix items []) (empty : p.returned = []) (accepted : Guard) : Move Recorded Guard (.working p) .checkpoint (.checkpointed p)
  /-- Checkpoint a nonempty batch after notification and report acceptance. -/
  | checkpoint (p : Prefix items []) (nonempty : p.returned ≠ []) (accepted : Guard) : Move Recorded Guard (.guarded p) .checkpoint (.checkpointed p)

/-- The local consumer session. -/
@[expose] public def session (items : List Item) (Recorded : Item → Key → Prop) (Guard : Prop) :
    LTS (State items) (Event Item) := ⟨Move Recorded Guard⟩

/-- Recover the original requested and secured sets. A receipt is already
secured in that protocol before its callback returns. -/
@[expose] public def State.erase : State items → Phase Item
  | .ready => .ready | .working p | .guarded p => .working p.seen p.seen
  | .waiting (item := x) p => .working (insert x p.seen) p.seen
  | .callback (item := x) p _ => .working (insert x p.seen) (insert x p.seen)
  | .stopped requested secured => .working requested secured | .checkpointed p => .checkpointed p.seen

local notation "Intent" => Obligation Name Selection Evidence
local notation "BatchPage" => Batch Source Report Outcome Name Selection Evidence

/-- Only a lost reply emits the silent message of the original session.
A known refusal or a callback outcome contributes no message. -/
@[expose] public def labels (batch : BatchPage) : Language.Hom (Event Intent)
    (Option (Payload (Hydra.Evaluator.Journal.Page Source Report Outcome) Intent
      (Hydra.Protocol.EvaluationPages.Cursor Source Outcome))) :=
  Language.Hom.lift fun
    | .page => [some (.page batch.page)] | .request x => [some (.request x)]
    | .receipt x key => [some (.receipt x key)] | .lost _ => [none]
    | .checkpoint => [some (.checkpoint batch.next)] | _ => []

/-- The ordered policy refines the set protocol by a forward simulation. -/
public theorem simulates (batch : BatchPage) (recorded : Intent → Key → Prop) (guard : Prop) :
    LTS.IsSimulationMap (session batch.intents recorded guard)
      ((batch.session recorded (fun _ => False)).mapHom (labels batch)) State.erase := by
  intro s event t step; apply LTS.mapHom_tr.mpr
  cases step with
  | receive => have empty : (⟨[], rfl⟩ : Prefix batch.intents batch.intents).seen = ∅ := by ext; simp [Prefix.seen]
               simpa [State.erase, empty] using .stepL ⟨.receivePage, rfl⟩ .refl
  | @request head _ p =>
    exact .stepL ⟨.request _ (by change head ∈ batch.intents; rw [← p.split]; exact List.mem_append_right _ List.mem_cons_self), rfl⟩ .refl
  | lost _ => exact .stepL ⟨.replyLost _ (Set.mem_insert _ _), rfl⟩ .refl
  | receipt _ exact => exact .stepL ⟨.registered _ _ (Set.mem_insert _ _) exact, rfl⟩ .refl
  | returned _ _ => simp only [State.erase, Prefix.seen_advance]; exact .refl
  | refused | callbackFailed | notified | pageFailed => exact .refl
  | empty p _ _ | checkpoint p _ _ =>
    exact .stepL ⟨.checkpoint fun x h => by change x ∈ batch.intents at h; rw [← p.split, List.append_nil] at h; exact h, rfl⟩ .refl

/-- All prefixes project, including a lost reply or a failed callback. -/
public theorem project_trace (batch : BatchPage) {recorded : Intent → Key → Prop}
    {s t : State batch.intents} {events : List (Event Intent)}
    (trace : (session batch.intents recorded Guard).MTr s events t) :
    (batch.session recorded (fun _ => False)).MTr s.erase (labels batch events) t.erase :=
  LTS.mapHom_mTr.mp ((simulates batch recorded Guard).sim_trace trace)

/-- The original global choreography and all four role projections execute
the projected communications of this very pass, including exact repeats. -/
public theorem exchange_trace (batch : BatchPage) {recorded : Intent → Key → Prop} {p : Prefix batch.intents []}
    {events : List (Event Intent)} (trace : (session batch.intents recorded Guard).MTr .ready events (.checkpointed p)) :
    batch.selected ⊆ recoverable recorded (fun _ => False) ∧ ∃ programs final,
      (∀ role, project role (exchange (labels batch events)) = some (programs role)) ∧
      (endpointLts _ _ _).MTr ⟨programs, fun _ _ => .page batch.page⟩ (((labels batch events).filterMap id).map Payload.label) final ∧
      ∀ role, final.net role = .nil :=
  batch.exchange_trace (show (batch.session recorded (fun _ => False)).MTr .ready _ (.checkpointed p.seen) from project_trace batch trace)

/-- One successful call and return in the ordered session. -/
@[expose] public def round (pair : Pair) : List (Event Item) := [.request pair.1, .receipt pair.1 pair.2, .returned pair.1 pair.2]

/-- A complete pass notifies the page callback exactly for a nonempty list. -/
@[expose] public def success (pairs : List Pair) : List (Event Item) :=
  .page :: (pairs.flatMap round ++ (if pairs.isEmpty then [] else [.notified]) ++ [.checkpoint])

private def State.history : State items → Option (List (Event Item))
  | .ready => some [] | .working p => some (.page :: p.returned.flatMap round)
  | .waiting (item := x) p => some (.page :: (p.returned.flatMap round ++ [.request x]))
  | .callback (item := x) p key => some (.page :: (p.returned.flatMap round ++ [.request x, .receipt x key]))
  | .guarded p => some (.page :: (p.returned.flatMap round ++ [.notified]))
  | .checkpointed p => some (success p.returned) | .stopped .. => none

private theorem history {s t : State items} {events : List (Event Item)}
    (trace : (session items Recorded Guard).MTr s events t) :
    t.history = s.history.map (· ++ events) ∨ t.history = none := by
  induction trace with
  | refl => simp
  | stepL first _ later =>
    rcases later with eq | gone
    · rw [eq]; cases first <;> simp [State.history, success, Prefix.advance, List.append_assoc, round, *]
    · exact .inr gone

private def justified (Recorded : Item → Key → Prop) (Guard : Prop) : Event Item → Prop
  | .checkpoint => Guard | .receipt x key => Recorded x key | _ => True

private theorem evidence {s t : State items} {events : List (Event Item)}
    (trace : (session items Recorded Guard).MTr s events t) : ∀ e ∈ events, justified Recorded Guard e := by
  induction trace with
  | refl => simp
  | stepL first _ later =>
    intro e occurs; rcases List.mem_cons.mp occurs with rfl | h
    · cases first <;> simp [justified, *]
    · exact later e h

private theorem walk (p : Prefix items rest) (done todo : List Pair) (split : done ++ todo = p.returned)
    (exact : ∀ pair ∈ p.returned, Recorded pair.1 pair.2) :
    (session items Recorded Guard).MTr
      (.working (todo := todo.map Prod.fst ++ rest) ⟨done, by rw [← List.append_assoc, ← List.map_append, split]; exact p.split⟩)
      (todo.flatMap round) (.working p) := by
  induction todo generalizing done with
  | nil => simp only [List.append_nil] at split; subst done; exact .refl
  | cons pair _ ih =>
    obtain ⟨x, key⟩ := pair
    exact .stepL (.request _) (.stepL (.receipt _ (exact (x, key) (by rw [← split]; simp)))
      (.stepL (.returned _ _) (ih (done ++ [(x, key)]) (by simpa using split))))

/-- Any initial segment with exact receipts admits a trace of returned
callbacks. This includes the portion before an interruption or refusal. -/
public theorem prefix_trace (p : Prefix items rest) (exact : ∀ pair ∈ p.returned, Recorded pair.1 pair.2) :
    (session items Recorded Guard).MTr .ready (.page :: p.returned.flatMap round) (.working p) := by
  have earlier := walk (Guard := Guard) p [] p.returned rfl exact
  have start (xs : List Item) (eq : xs = items) :
      State.working (items := items) (todo := xs) ⟨[], eq⟩ = .working (items := items) (todo := items) ⟨[], rfl⟩ := by subst xs; rfl
  rw [start] at earlier; exact .stepL .receive earlier

/-- Exact successful language. Each selected occurrence contributes a
separate ordered request, receipt and callback, even for identical pairs.
No checkpoint is reachable without the independent report guard. -/
public theorem checkpoint_iff (p : Prefix items []) (events : List (Event Item)) :
    (session items Recorded Guard).MTr .ready events (.checkpointed p) ↔
    events = success p.returned ∧ Guard ∧ ∀ pair ∈ p.returned, Recorded pair.1 pair.2 := by
  constructor
  · intro trace
    have same : events = success p.returned := by simpa [State.history, eq_comm] using history trace
    subst events
    refine ⟨rfl, evidence trace .checkpoint (by simp [success]), fun pair member => ?_⟩
    have found : Event.receipt pair.1 pair.2 ∈ p.returned.flatMap round :=
      List.mem_flatMap.mpr ⟨pair, member, by simp [round]⟩
    exact evidence trace (.receipt pair.1 pair.2) (by simp [success, found])
  · rintro ⟨rfl, accepted, exact⟩
    unfold success; rw [List.append_assoc, ← List.cons_append]
    refine (LTS.MTr.append_iff _).mpr ⟨_, prefix_trace p exact, ?_⟩
    by_cases empty : p.returned = []
    · simp only [ite_eq_left (show p.returned.isEmpty = true by simp [empty])]; exact .stepL (.empty p empty accepted) .refl
    · simp only [ite_eq_right (show ¬ p.returned.isEmpty = true by simpa using empty)]
      exact .stepL (.notified p empty) (.stepL (.checkpoint p empty accepted) .refl)

/-- The old choreography sees precisely one request and positive reply
per returned callback, in order, with neither omissions nor deduplication. -/
public theorem checkpoint_labels (batch : BatchPage) {recorded : Intent → Key → Prop}
    {p : Prefix batch.intents []} {events : List (Event Intent)}
    (trace : (session batch.intents recorded Guard).MTr .ready events (.checkpointed p)) :
    labels batch events = some (.page batch.page) ::
      (p.returned.flatMap (fun pair => [some (.request pair.1), some (.receipt pair.1 pair.2)]) ++
        [some (.checkpoint batch.next)]) := by
  rw [((checkpoint_iff p events).mp trace).1]; unfold success
  split <;> simp [labels, Language.Hom.lift_eq_flatMap, List.flatMap_assoc, round]

/-- Losing a second reply for the same intent yields a projected trace
that can checkpoint in the set protocol. No extension of the ordered
pass can checkpoint. A fresh pass can recover both occurrences. -/
public theorem duplicate_loss (batch : BatchPage) {recorded : Intent → Key → Prop}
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
    unfold ordered; rw [twice]; let begin : Prefix [x, x] [x, x] := ⟨[], rfl⟩
    rw [← show (begin.advance key).seen = first by rw [Prefix.seen_advance, show begin.seen = ∅ by ext; simp [Prefix.seen, begin]]]
    exact .stepL .receive (.stepL (.request begin) (.stepL (.receipt begin receipt)
      (.stepL (.returned begin key) (.stepL (.request _) (.stepL (.lost _) .refl)))))
  refine ⟨stopped, LTS.MTr.stepR _ (project_trace batch stopped)
    ⟨.checkpoint fun y h => by simpa [Batch.selected, twice, first] using h, rfl⟩,
    fun more p trace => by have lost : Event.lost x ∈ events ++ more := by simp [events]
                           rw [((checkpoint_iff p _).mp trace).1] at lost; simp [success, List.mem_flatMap, round] at lost,
    ⟨⟨[(x, key), (x, key)], twice.symm⟩, (checkpoint_iff _ _).mpr ⟨rfl, accepted, fun _ h => by cases (by simpa using h : _ = (x, key)); exact receipt⟩⟩⟩
end Ordered
end Hydra.Protocol.ReportMaterialization

namespace Hydra.Controller.ReportMaterialization
open Hydra.Completion (Key)
open Hydra.Evaluation (InputObservation OfferDisposition Prefix)
open Hydra.Evaluator.Journal (Attempt Page ReportAt)
open Hydra.Protocol.EvaluationPages (Accepts Cursor)
open Hydra.Protocol.ReportMaterialization (Batch Path recorded)
open Hydra.Realization.Registration (Intent State)
section Checkpoint
variable {Source Id InputKey Provenance Name Job Diagnostic Outcome Selection Evidence : Type}
variable [DecidableEq Name] [DecidableEq (Except Diagnostic Job)]

private def acceptReport (before : Prefix Id InputKey Provenance Name Job Diagnostic Outcome)
    (row : ReportAt (Name × Except Diagnostic Job)) :
    Except (Nat × Name × OfferDisposition) (Prefix Id InputKey Provenance Name Job Diagnostic Outcome) :=
  let (disposition, next) := before.offer row.report.1 row.report.2
  match disposition with
  | .inserted | .duplicate => .ok next
  | .conflict | .closed => .error (row.ordinal, row.report.1, disposition)

/-- Accept reports in source order. A duplicate preserves the first binding.
The first rejected offer retains its ordinal, name, and reason. -/
public def acceptReports (before : Prefix Id InputKey Provenance Name Job Diagnostic Outcome)
    (reports : List (ReportAt (Name × Except Diagnostic Job))) :
    Except (Nat × Name × OfferDisposition) (Prefix Id InputKey Provenance Name Job Diagnostic Outcome) :=
  reports.foldlM acceptReport before

/-- Page boundaries do not change the accepted prefix or first rejection
when accepting the same ordered report sequence. -/
public theorem acceptReports_append (before : Prefix Id InputKey Provenance Name Job Diagnostic Outcome)
    (earlier later : List (ReportAt (Name × Except Diagnostic Job))) :
    acceptReports before (earlier ++ later) = (do
      let accepted ← acceptReports before earlier; acceptReports accepted later) :=
  List.foldlM_append

/-- A checkpoint at the batch's next cursor joins report acceptance for the
bound source with coverage of the selected registration obligations. -/
public structure Checkpoint (batch : Batch Source (Name × Except Diagnostic Job) Outcome Name Selection Evidence)
    (encodeSource : InputObservation Id InputKey Provenance → Source)
    (before after : Prefix Id InputKey Provenance Name Job Diagnostic Outcome)
    (secured : Set (Intent Attempt Name Selection Evidence)) : Prop where
  /-- The prior accepted prefix belongs to the source bound to this cursor. -/
  sourceMatches : encodeSource before.source = batch.cursor.source
  /-- The next accepted prefix comes from processing the entire framed page. -/
  reportsAccepted : acceptReports before batch.page.reports.toList = .ok after
  /-- Every selected registration has been secured by the consumer. -/
  covered : batch.selected ⊆ secured

/-- Forgetting report acceptance projects the guarded step onto the existing
registration session. The registration working state still requires its own path. -/
public theorem Checkpoint.project {batch : Batch Source (Name × Except Diagnostic Job) Outcome Name Selection Evidence}
    {encodeSource : InputObservation Id InputKey Provenance → Source} {before after : Prefix Id InputKey Provenance Name Job Diagnostic Outcome}
    {recorded : Intent Attempt Name Selection Evidence → Key → Prop} {retained : Intent Attempt Name Selection Evidence → Prop}
    {requested secured : Set (Intent Attempt Name Selection Evidence)} (checked : Checkpoint batch encodeSource before after secured)
    (working : Path batch.selected recorded retained .ready (.working requested secured)) :
    Path batch.selected recorded retained .ready (.checkpointed secured) :=
  working.tail ⟨.checkpoint checked.covered⟩
end Checkpoint

private def testIntent : Intent Attempt Unit Unit Bool := ⟨⟨⟨1, 0⟩, (), ()⟩, 0, true⟩
private def batch : Batch Unit (Unit × Except Unit Bool) Unit Unit Unit Bool where
  cursor := .initial ⟨1, 0⟩ (); limit := 2; positive := by decide
  page := ⟨⟨1, 0⟩, (), 0, #[⟨0, ((), .ok true)⟩, ⟨1, ((), .ok false)⟩], some ⟨2, ()⟩⟩
  accepted := {
    sameAttempt := rfl, sameSource := rfl, sameStart := rfl, withinLimit := by decide
    contiguous := by intro index; match index with | ⟨0, _⟩ | ⟨1, _⟩ => rfl
    sameTerminal := by simp [Cursor.initial], withinTerminal := by intro _ known; cases known; decide
    includesUnread := by intros; decide }
  intents := [testIntent]
  justifies := fun _ answer requested => answer = (requested.origin.name, .ok requested.evidence)
  attributed := by intro _ member; cases List.mem_singleton.mp member; exact ⟨rfl, ⟨⟨0, by decide⟩, rfl, rfl⟩⟩

/-- A valid page reaching its terminal count can justify and register the
first positive report and reach a receipt-only checkpoint. The guarded
checkpoint refuses the subsequent contradiction at ordinal one. It preserves
the original acceptance and the exact registration still replays. -/
public theorem receipt_checkpoint_can_contain_conflicting_report :
    ∃ (batch : Batch Unit (Unit × Except Unit Bool) Unit Unit Unit Bool)
      (intent : Intent Attempt Unit Unit Bool) (registry : State Attempt Unit Unit Bool) (key : Key),
      batch.intents = [intent] ∧ batch.next.Drained ∧
      (State.empty 0).ensure 1 intent = (.registered key, registry) ∧
      Path batch.selected (recorded registry) (fun _ => False) .ready (.checkpointed batch.selected) ∧
      ∃ first later : Fin batch.page.reports.size,
        first.val = 0 ∧ later.val = 1 ∧ intent.ordinal = batch.page.reports[first].ordinal ∧
        let before : Prefix Unit Unit Unit Unit Bool Unit Unit := .initial ⟨(), (), ()⟩
        let earlier := before.offer batch.page.reports[first].report.1 batch.page.reports[first].report.2
        let conflict := earlier.2.offer batch.page.reports[later].report.1 batch.page.reports[later].report.2
        earlier.1 = .inserted ∧ conflict.1 = .conflict ∧ conflict.2 = earlier.2 ∧
        conflict.2.report intent.origin.name = some (.ok intent.evidence) ∧
        registry.ensure 1 intent = (.registered key, registry) ∧
        acceptReports before batch.page.reports.toList = .error (1, (), .conflict) ∧
        ∀ after secured, ¬ Checkpoint batch (fun _ => ()) before after secured := by
  let empty : State Attempt Unit Unit Bool := .empty 0
  let room : empty.next < 1 ∧ empty.next < UInt64.size := by decide
  let key : Key := ⟨UInt64.ofNatLT empty.next room.2, 0⟩
  let registry : State Attempt Unit Unit Bool :=
    ⟨empty.next.succ, Function.update empty.bindings testIntent.origin (some ⟨testIntent.ordinal, testIntent.evidence, key⟩)⟩
  have firstReceipt : recorded registry testIntent key := by simp [recorded, registry]
  have path : Path batch.selected (recorded registry) (fun _ => False) .ready (.checkpointed (insert testIntent ∅)) :=
    .tail (.tail (.tail (.single ⟨.receivePage⟩) ⟨.request testIntent (by simp [Batch.selected, batch])⟩)
      ⟨.registered testIntent key (Set.mem_insert _ _) firstReceipt⟩) ⟨.checkpoint (by simp [Batch.selected, batch])⟩
  refine ⟨batch, testIntent, registry, key, rfl, ⟨⟨2, ()⟩, rfl, rfl⟩, empty.ensure_fresh 1 testIntent rfl room,
    (by simp [Batch.selected, batch] : insert testIntent ∅ = batch.selected) ▸ path, ⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl, rfl, ?_⟩
  let before : Prefix Unit Unit Unit Unit Bool Unit Unit := .initial ⟨(), (), ()⟩
  let earlier := before.offer () (.ok true)
  let conflict := earlier.2.offer () (.ok false)
  change earlier.1 = .inserted ∧ conflict.1 = .conflict ∧ conflict.2 = earlier.2 ∧
    conflict.2.report () = some (.ok true) ∧ registry.ensure 1 testIntent = (.registered key, registry) ∧
    acceptReports before batch.page.reports.toList = .error (1, (), .conflict) ∧
    ∀ after secured, ¬ Checkpoint batch (fun _ => ()) before after secured
  have accepted : earlier.2.report () = some (.ok true) :=
    (earlier.2.discovery.lookup_present_iff () true).mp (before.offer_lookup_of_inserted () _ rfl)
  have rejected : conflict.1 = .conflict := by
    change earlier.2.phase.offerDisposition (earlier.2.report ()) (.ok false) = .conflict
    simp [show earlier.2.phase = .open from rfl, accepted, Hydra.Evaluation.Phase.offerDisposition]
  have preserved : conflict.2 = earlier.2 := earlier.2.offer_unchanged () (.ok false) (by change conflict.1 ≠ .inserted; simp [rejected])
  have rejectedPage : acceptReports before batch.page.reports.toList = .error (1, (), .conflict) := by
    simp [acceptReports, batch, acceptReport, show (before.offer () (.ok true)).1 = .inserted from rfl,
      show ((before.offer () (.ok true)).2.offer () (.ok false)).1 = .conflict from rejected, Bind.bind, Except.bind]
  exact ⟨rfl, rejected, preserved, show conflict.2.report () = some (.ok true) from preserved ▸ accepted,
    registry.ensure_replay 1 testIntent key firstReceipt, rejectedPage, fun _ _ c => by
      have h := c.reportsAccepted; change acceptReports before batch.page.reports.toList = .ok _ at h; rw [rejectedPage] at h; cases h⟩

end Hydra.Controller.ReportMaterialization
