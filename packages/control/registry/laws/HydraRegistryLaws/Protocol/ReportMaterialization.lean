module

public import HydraEvaluationSession.Protocol.EvaluationPages
public import HydraRegistryLaws.Execution.RealizationRegistration
public import HydraSessions.EndpointSteps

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
      Message selected Recorded Retained (.working requested secured)
        (.working (insert intent requested) secured)
  /-- The registration call has no observed reply, leaving its effect uncertain. -/
  | replyLost {requested secured : Set Item} (intent : Item) (sent : intent ∈ requested) :
      Message selected Recorded Retained (.working requested secured) (.working requested secured)
  /-- A reply identifies the exact recorded intent and its completion generation. -/
  | registered {requested secured : Set Item} (intent : Item) (key : Key)
      (sent : intent ∈ requested) (receipt : Recorded intent key) :
      Message selected Recorded Retained (.working requested secured)
        (.working requested (insert intent secured))
  /-- Retained evidence suffices to reconstruct the exact selected intent. -/
  | retained {requested secured : Set Item} (intent : Item) (chosen : intent ∈ selected)
      (rebuild : Retained intent) : Message selected Recorded Retained (.working requested secured)
        (.working requested (insert intent secured))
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
  | .ready => ∅
  | .working _ secured | .checkpointed secured => secured

/-- An intent can be recovered by its recorded binding or retained reconstruction evidence. -/
public def recoverable (Recorded : Item → Key → Prop) (Retained : Item → Prop) : Set Item :=
  {intent | (∃ key, Recorded intent key) ∨ Retained intent}

private theorem Message.preserves_recoverability {before after : Phase Item}
    (message : Message selected Recorded Retained before after)
    (secured : before.secured ⊆ recoverable Recorded Retained) :
    after.secured ⊆ recoverable Recorded Retained := by
  cases message with
  | receivePage => exact Set.empty_subset _
  | request | replyLost | checkpoint => exact secured
  | registered _ key _ receipt =>
    exact Set.insert_subset_iff.mpr ⟨Or.inl ⟨key, receipt⟩, secured⟩
  | retained _ _ rebuild =>
    exact Set.insert_subset_iff.mpr ⟨Or.inr rebuild, secured⟩

/-- A checkpoint reached from page reception covers every selected intent
by an exact registration or retained reconstruction evidence. -/
public theorem Path.checkpoint_recoverable {secured : Set Item}
    (path : Path selected Recorded Retained .ready (.checkpointed secured)) :
    selected ⊆ recoverable Recorded Retained := by
  have support : ∀ {target : Phase Item}, Path selected Recorded Retained .ready target →
      target.secured ⊆ recoverable Recorded Retained := by
    intro target reached
    induction reached with
    | refl => exact Set.empty_subset _
    | tail _ step prior =>
      obtain ⟨message⟩ := step
      exact message.preserves_recoverability prior
  have securedSound := support path
  cases path with
  | tail _ last =>
    obtain ⟨message⟩ := last
    cases message with
    | checkpoint covered => exact covered.trans securedSound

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
public theorem lost_reply_then_replay [DecidableEq (Origin Attempt Name Selection)]
    [DecidableEq Evidence] (state : State Attempt Name Selection Evidence)
    (upper : Nat) (intent : Obligation Name Selection Evidence) (key : Key)
    (binding : recorded state intent key) :
    let selected : Set (Obligation Name Selection Evidence) := insert intent ∅
    let working := Phase.working selected (∅ : Set (Obligation Name Selection Evidence))
    let retained := fun _ : Obligation Name Selection Evidence => False
    Path selected (recorded state) retained .ready working ∧
    (¬ Step selected (recorded state) retained working (.checkpointed ∅)) ∧
    state.ensure upper intent = (.registered key, state) ∧
    Path selected (recorded state) retained working (.checkpointed selected) := by
  dsimp only
  let selected : Set (Obligation Name Selection Evidence) := insert intent ∅
  have chosen : intent ∈ selected := Set.mem_insert _ _
  have requested : Path selected (recorded state) (fun _ => False) .ready (.working selected ∅) :=
    .tail (.single ⟨.receivePage⟩) ⟨.request intent chosen⟩
  refine ⟨requested.tail ⟨.replyLost intent chosen⟩, ?_, state.ensure_replay upper intent key binding, ?_⟩
  · rintro ⟨message⟩
    cases message with
    | checkpoint covered => exact covered chosen
  · have retry : Step selected (recorded state) (fun _ => False) (.working selected ∅)
        (.working (insert intent selected) ∅) := ⟨.request intent chosen⟩
    exact .tail (.tail (.single retry) ⟨.registered intent key (Set.mem_insert _ _) binding⟩)
      ⟨.checkpoint fun _ found => found⟩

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
public def Payload.roles : Payload PageData Item Position → Role × Role
  | .page _ => (.journal, .consumer)
  | .request _ => (.consumer, .registry)
  | .receipt .. => (.registry, .consumer)
  | .checkpoint _ => (.consumer, .checkpoints)

private theorem Payload.distinct_roles (payload : Payload PageData Item Position) :
    payload.roles.1 ≠ payload.roles.2 := by
  cases payload <;> simp [roles]

/-- Interpret a typed step as communication. A lost reply or an already retained
reconstruction witness contributes no new communication. -/
public def Message.payload (page : PageData) (next : Position) {before after : Phase Item} :
    Message selected Recorded Retained before after → Option (Payload PageData Item Position)
  | .receivePage => some (.page page)
  | .request intent _ => some (.request intent)
  | .replyLost .. | .retained .. => none
  | .registered intent key _ _ => some (.receipt intent key)
  | .checkpoint _ => some (.checkpoint next)

/-- The labeled consumer session associated with this exact page and target checkpoint. -/
public def Batch.session (batch : Batch Source Report Outcome Name Selection Evidence)
    (Recorded : Obligation Name Selection Evidence → Key → Prop)
    (Retained : Obligation Name Selection Evidence → Prop) :
    LTS (Phase (Obligation Name Selection Evidence))
      (Option (Payload (Page Source Report Outcome) (Obligation Name Selection Evidence) (Cursor Source Outcome))) :=
  ⟨fun before event after =>
    ∃ message : Message batch.selected Recorded Retained before after,
      message.payload batch.page batch.next = event⟩

private theorem Batch.path_of_trace (batch : Batch Source Report Outcome Name Selection Evidence)
    {Recorded : Obligation Name Selection Evidence → Key → Prop}
    {Retained : Obligation Name Selection Evidence → Prop} {before events after}
    (trace : (batch.session Recorded Retained).MTr before events after) :
    Path batch.selected Recorded Retained before after := by
  induction trace with
  | refl => exact .refl
  | stepL first _ rest =>
    obtain ⟨message, _⟩ := first
    exact (Relation.ReflTransGen.single ⟨message⟩).trans rest

/-- Local signature for each participant in one page's materialization exchange. -/
public abbrev localSig (PageData Item Position : Type) : Mech.LocalSig :=
  EndpointSteps.uniformLocalSig Unit (Payload PageData Item Position)

/-- Network signature for one page's materialization exchange. -/
public abbrev sig (PageData Item Position : Type) : Mech.Sig Role :=
  EndpointSteps.uniformSig Role Unit (Payload PageData Item Position)

/-- The single local state variable of each participant. -/
public abbrev cell {PageData Item Position : Type} :
    (localSig PageData Item Position).Var (Payload PageData Item Position) :=
  EndpointSteps.uniformVar ()

/-- The finite communication language used for one page's exchange. -/
public abbrev Choreography (PageData Item Position : Type) :=
  Languages.Mech.Choreography Role (sig PageData Item Position) Empty Empty

/-- Assemble the global exchange from the communications of a finite typed trace. -/
public def exchange (events : List (Option (Payload PageData Item Position))) :
    Choreography PageData Item Position :=
  (events.filterMap id).foldr (fun payload rest =>
    .pre (.com payload.roles.1 (.val payload) payload.roles.2 cell) rest) .nil

/-- A role process in the straight-line communication fragment. -/
public abbrev Endpoint (PageData Item Position : Type) :=
  Process Role (localSig PageData Item Position) Empty Empty

private def localCommunication (role sender receiver : Role)
    (payload : Payload PageData Item Position)
    (rest : Endpoint PageData Item Position) : Endpoint PageData Item Position :=
  if role = sender then .pre (.sendValue receiver (.val payload)) rest
  else if role = receiver then .pre (.recvValue sender cell) rest
  else rest

private def endpoints (events : List (Option (Payload PageData Item Position)))
    (role : Role) : Endpoint PageData Item Position :=
  (events.filterMap id).foldr (fun payload => localCommunication role payload.roles.1 payload.roles.2 payload) .nil

/-- Project straight-line literal communications between distinct roles. -/
public def project (role : Role) :
    Choreography PageData Item Position → Option (Endpoint PageData Item Position)
  | .nil => some .nil
  | .pre (.com sender (.val payload) receiver ⟨_, rfl⟩) rest =>
    if sender = receiver then none
    else (project role rest).map (localCommunication role sender receiver payload)
  | _ => none

private theorem project_exchange (events : List (Option (Payload PageData Item Position)))
    (role : Role) : project role (exchange events) = some (endpoints events role) := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | none => exact ih
    | some payload =>
      change project role (.pre (.com payload.roles.1 (.val payload) payload.roles.2 cell)
        (exchange rest)) = some (localCommunication role payload.roles.1 payload.roles.2 payload
          (endpoints rest role))
      simp [project, payload.distinct_roles, ih]

/-- Network configurations of the materialization endpoints. -/
public abbrev Configuration (PageData Item Position : Type) :=
  Cfg Role (sig PageData Item Position) Empty Empty

/-- Concrete labels of the synchronous endpoint network. -/
public abbrev Label (_PageData _Item _Position : Type) :=
  Cfg.TrLabel.{0} Role Empty

/-- The native CSLib semantics of the endpoint network. -/
public def endpointLts (PageData Item Position : Type) :
    LTS (Configuration PageData Item Position) (Label PageData Item Position) :=
  Cfg.lts

/-- The synchronous label for a communicated payload. -/
public def Payload.label (payload : Payload PageData Item Position) : Label PageData Item Position :=
  .com payload.roles.1 payload.roles.2 payload

private theorem headStep (payload : Payload PageData Item Position)
    (tail : List (Option (Payload PageData Item Position)))
    (store : (sig PageData Item Position).Store) :
    (endpointLts PageData Item Position).Tr ⟨endpoints (some payload :: tail), store⟩ payload.label
      ⟨endpoints tail, store[⟨payload.roles.2, cell⟩ := payload]⟩ := by
  refine .com (Network.Tr.com (prP := endpoints tail payload.roles.1)
    (prQ := endpoints tail payload.roles.2) ?_ ?_ ?_) (.val payload) rfl
  · change Process.lts.Tr
      (localCommunication payload.roles.1 payload.roles.1 payload.roles.2 payload
        (endpoints tail payload.roles.1)) _ _
    simp only [localCommunication]
    exact .pre
  · change Process.lts.Tr
      (localCommunication payload.roles.2 payload.roles.1 payload.roles.2 payload
        (endpoints tail payload.roles.2)) _ _
    simp only [localCommunication, ite_eq_right (Ne.symm payload.distinct_roles)]
    exact .pre
  · funext role
    change endpoints tail role =
      (Function.update (Function.update (endpoints (some payload :: tail)) payload.roles.1
        (endpoints tail payload.roles.1)) payload.roles.2 (endpoints tail payload.roles.2)) role
    by_cases receiver : role = payload.roles.2
    · subst role
      rw [Function.update_self]
    by_cases sender : role = payload.roles.1
    · rw [Function.update_of_ne receiver, sender, Function.update_self]
    · simp [Function.update_of_ne, receiver, sender, endpoints, localCommunication]

private theorem messagesTrace (events : List (Option (Payload PageData Item Position)))
    (store : (sig PageData Item Position).Store) :
    ∃ final, (endpointLts PageData Item Position).MTr
      ⟨endpoints events, store⟩ ((events.filterMap id).map Payload.label) final ∧
      ∀ role, final.net role = .nil := by
  induction events generalizing store with
  | nil => exact ⟨_, .refl, fun _ => rfl⟩
  | cons event tail ih =>
    cases event with
    | none => exact ih store
    | some payload =>
      obtain ⟨final, trace, halted⟩ := ih (store[⟨payload.roles.2, cell⟩ := payload])
      exact ⟨final, .stepL (headStep payload tail store) trace, halted⟩

/-- A typed checkpointing trace has full recovery evidence and a synchronous
endpoint run of its actual communication labels. The run concerns the given
messages and leaves persistence and transport correspondence to their contracts. -/
public theorem Batch.exchange_trace (batch : Batch Source Report Outcome Name Selection Evidence)
    {Recorded : Obligation Name Selection Evidence → Key → Prop}
    {Retained : Obligation Name Selection Evidence → Prop} {events secured}
    (trace : (batch.session Recorded Retained).MTr .ready events (.checkpointed secured)) :
    batch.selected ⊆ recoverable Recorded Retained ∧
      ∃ programs final, (∀ role, project role (exchange events) = some (programs role)) ∧
        (endpointLts _ _ _).MTr ⟨programs, fun _ _ => .page batch.page⟩
          ((events.filterMap id).map Payload.label) final ∧ ∀ role, final.net role = .nil := by
  obtain ⟨final, delivered, halted⟩ := messagesTrace events (fun _ _ => .page batch.page)
  exact ⟨(batch.path_of_trace trace).checkpoint_recoverable, endpoints events, final,
    project_exchange events, delivered, halted⟩

end Hydra.Protocol.ReportMaterialization
