module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraAuthority.DispatchDiscovery
public import HydraAuthoritySession.Execution.Protocol.CompletionSession

/-!
One finite reconciliation exchange. Discovery and dispatch consult separate authority
observations. Authorization at resolution is checked again. A replacement starts with a
new scoped observation. The choice of when to retry, concurrent cycles, transport failure
semantics, and promotion of the authoritative service are environmental obligations.
-/

namespace Hydra.Protocol.Reconciliation

open Cslib Cslib.StatefulProcesses Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch State)

variable {OperationId Claimant Descriptor : Type}

/-- A worker report identifies the generation and the assignment it received. -/
public abbrev Identity := Key × Authorized.Assignment

/-- Progress of one local cycle. A read error and a successful empty reply are distinct.
A failed resolution leaves its effect uncertain. -/
public inductive Phase (OperationId Claimant Descriptor : Type) where
  /-- A fresh cycle awaits its scoped observation request. -/
  | ready
  /-- A scoped key request awaits its reply. -/
  | awaitingKeys
  /-- The enumeration returned the eligible generation keys in scope. -/
  | listed (keys : List Key)
  /-- The dispatch lookup for the selected generation awaits its reply. -/
  | awaitingDispatch (key : Key)
  /-- The lookup found the generation lacked a current dispatch. -/
  | noDispatch (key : Key)
  /-- The lookup returned the dispatch recorded for the generation at that read. -/
  | dispatchFound (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor)
  /-- The assignment has been issued to the worker. -/
  | assigned (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor)
  /-- A matching worker report supplies a proposed outcome. -/
  | reported (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor) (outcome : Outcome)
  /-- The proposal has been submitted for guarded resolution. -/
  | resolving (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor) (outcome : Outcome)
  /-- The caller received the authority's classification of the proposal. -/
  | resolved (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor) (outcome : Outcome)
      (receipt : Authorized.ResolveResult)
  /-- An enumeration or dispatch lookup failed. -/
  | readFailed
  /-- The resolution attempt ended without a receipt, so its effect is uncertain. -/
  | resolutionUncertain (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor)
      (outcome : Outcome)

/-- An exchange or local choice with typed source and target phases. The worker
boundary uses the existing completion session. Resolution remains the authority's step. -/
public inductive Message : Phase OperationId Claimant Descriptor →
    Phase OperationId Claimant Descriptor → Type where
  /-- Ask the authority for the eligible generation keys within the configured scope. -/
  | requestKeys : Message .ready .awaitingKeys
  /-- Receive the keys returned by the scoped enumeration. -/
  | keys (keys : List Key) : Message .awaitingKeys (.listed keys)
  /-- Select a listed generation and ask for its current dispatch. -/
  | chooseKey {keys : List Key} (key : Key) (listed : key ∈ keys) :
      Message (.listed keys) (.awaitingDispatch key)
  /-- Receive a successful lookup reply containing no current dispatch. -/
  | noDispatch (key : Key) : Message (.awaitingDispatch key) (.noDispatch key)
  /-- Receive the dispatch returned for the selected generation. -/
  | dispatch (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor) :
      Message (.awaitingDispatch key) (.dispatchFound key dispatch)
  /-- Observe failure of the scoped enumeration. -/
  | scopeReadFailed : Message .awaitingKeys .readFailed
  /-- Observe failure of the selected generation's dispatch lookup. -/
  | dispatchReadFailed (key : Key) : Message (.awaitingDispatch key) .readFailed
  /-- Issue the dispatch with its generation and assignment as the worker identity. -/
  | assignWork (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor)
      (assign : CompletionSession.Message (Outcome := Outcome) .ready
        (.assigned (key, dispatch.assignment))) :
      Message (.dispatchFound key dispatch) (.assigned key dispatch)
  /-- Receive the outcome for the issued generation and assignment. -/
  | workerReport (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor) (outcome : Outcome)
      (report : CompletionSession.Message (.assigned (key, dispatch.assignment))
        (.completed (key, dispatch.assignment) outcome)) :
      Message (.assigned key dispatch) (.reported key dispatch outcome)
  /-- Submit the reported outcome for guarded resolution under the dispatch's authority. -/
  | resolutionRequested (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor)
      (outcome : Outcome) : Message (.reported key dispatch outcome) (.resolving key dispatch outcome)
  /-- Receive the authority's classification of the submitted proposal. -/
  | resolutionReply (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor)
      (outcome : Outcome) (receipt : Authorized.ResolveResult) :
      Message (.resolving key dispatch outcome) (.resolved key dispatch outcome receipt)
  /-- Observe a failed attempt whose effect on the authoritative history is uncertain. -/
  | resolutionFailed (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor)
      (outcome : Outcome) :
      Message (.resolving key dispatch outcome) (.resolutionUncertain key dispatch outcome)

/-- A phase transition supported by a typed message. -/
public abbrev Step (before after : Phase OperationId Claimant Descriptor) :=
  Nonempty (Message before after)

/-- Reachability by a nonempty finite sequence of session messages. -/
public abbrev Path (before after : Phase OperationId Claimant Descriptor) :=
  Relation.TransGen Step before after

/-- A fresh cycle, including after a replacement, requests a new scoped observation first. -/
public theorem ready_requests_keys {after : Phase OperationId Claimant Descriptor}
    (step : Step .ready after) : after = .awaitingKeys := by
  obtain ⟨message⟩ := step
  cases message
  rfl

/-- A failed observation ends the local cycle. A later attempt begins a fresh cycle. -/
public theorem read_failure_stops (after : Phase OperationId Claimant Descriptor) :
    ¬ Path .readFailed after := by
  intro path
  induction path with
  | single step =>
    obtain ⟨message⟩ := step
    cases message
  | tail _ _ ih => exact ih

/-- A successful follow-up may stop after enumeration or look up one listed generation.
The lookup can lose eligibility or expose a replacement. The decision can see a later state. -/
public inductive FollowUp (keys : List Key) (lookup : State OperationId Claimant Descriptor) where
  | observeOnly
  | missing (key : Key) (listed : key ∈ keys) (absent : lookup.pendingDispatch key = none)
  | work (key : Key) (listed : key ∈ keys) (dispatch : Dispatch OperationId Claimant Descriptor)
      (found : lookup.pendingDispatch key = some dispatch) (outcome : Outcome)
      (decisionState : State OperationId Claimant Descriptor)

/-- Data for one successful enumeration and a finite optional follow-up.
The observations stand for the committed states at their respective operations. -/
public structure Cycle (OperationId Claimant Descriptor : Type) where
  /-- The generations covered by the enumeration. -/
  scope : Set Key
  /-- The authority state observed at enumeration time. -/
  enumerationState : State OperationId Claimant Descriptor
  /-- The generation keys returned by the enumeration. -/
  keys : List Key
  /-- The list contains each eligible in-scope generation exactly once. -/
  observed : DispatchDiscovery.Observes scope enumerationState keys
  /-- The authority state observed at the per-generation lookup. -/
  lookupState : State OperationId Claimant Descriptor
  /-- The optional per-generation exchange supported by the returned keys and lookup. -/
  followUp : FollowUp keys lookupState

/-- A listed key had a recoverable current dispatch at enumeration time. -/
public theorem Cycle.listed_has_dispatch (cycle : Cycle OperationId Claimant Descriptor)
    (key : Key) (listed : key ∈ cycle.keys) :
    key ∈ cycle.scope ∧ ∃ dispatch, cycle.enumerationState.pendingDispatch key = some dispatch :=
  (cycle.observed.mem_iff key).mp listed

/-- The final local phase of the cycle, with its exact authoritative receipt when present. -/
public def Cycle.finalPhase [DecidableEq Claimant] (cycle : Cycle OperationId Claimant Descriptor) :
    Phase OperationId Claimant Descriptor :=
  match cycle.followUp with
  | .observeOnly => .listed cycle.keys
  | .missing key _ _ => .noDispatch key
  | .work key _ dispatch _ outcome decisionState =>
    let receipt := (decisionState.resolve key dispatch.claimant dispatch.assignment outcome).1
    .resolved key dispatch outcome receipt

/-- Every successful scan and chosen follow-up has a typed path with correlated worker messages.
A reply can record a commit, replay, conflict, unknown generation, or stale assignment. -/
public theorem Cycle.sessionPath [DecidableEq Claimant] (cycle : Cycle OperationId Claimant Descriptor) :
    Path .ready cycle.finalPhase := by
  have discovered : Path (.ready : Phase OperationId Claimant Descriptor) (.listed cycle.keys) :=
    .tail (.single ⟨.requestKeys⟩) ⟨.keys cycle.keys⟩
  cases followUp : cycle.followUp with
  | observeOnly => simpa [finalPhase, followUp] using discovered
  | missing key listed _ =>
    rw [finalPhase, followUp]
    exact .tail (.tail discovered ⟨.chooseKey key listed⟩) ⟨.noDispatch key⟩
  | work key listed dispatch _ outcome decisionState =>
    rw [finalPhase, followUp]
    have chosen := discovered.tail ⟨Message.chooseKey key listed⟩
    have found := chosen.tail ⟨Message.dispatch key dispatch⟩
    have assigned := found.tail ⟨Message.assignWork key dispatch (.assign (key, dispatch.assignment))⟩
    have reported := assigned.tail ⟨Message.workerReport key dispatch outcome
      (.complete (key, dispatch.assignment) outcome)⟩
    exact (reported.tail ⟨.resolutionRequested key dispatch outcome⟩).tail
      ⟨.resolutionReply key dispatch outcome _⟩

/-- Roles in one reconciliation exchange. -/
public inductive Role where
  | scheduler
  | authority
  | worker
  deriving DecidableEq

/-- The messages of the finite choreography. The authority's read and resolution
replies carry values from their stated observations. -/
public inductive Payload (OperationId Claimant Descriptor : Type) where
  | requestKeys
  | keys (keys : List Key)
  | requestDispatch (key : Key)
  | dispatch (key : Key) (answer : Option (Dispatch OperationId Claimant Descriptor))
  | assignment (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor)
  | workerReport (identity : Identity) (outcome : Outcome)
  | resolve (key : Key) (claimant : Claimant) (assignment : Authorized.Assignment) (outcome : Outcome)
  | receipt (key : Key) (value : Authorized.ResolveResult)

/-- The sender and receiver of each global message. -/
public def Payload.roles : Payload OperationId Claimant Descriptor → Role × Role
  | .requestKeys | .requestDispatch _ | .resolve .. => (.scheduler, .authority)
  | .keys _ | .dispatch .. | .receipt .. => (.authority, .scheduler)
  | .assignment .. => (.scheduler, .worker)
  | .workerReport .. => (.worker, .scheduler)

/-- Interpret a session message as its communication payload. A failed call
adds no reply. A request payload records that the caller attempted the call. -/
public def Message.payload {before after : Phase OperationId Claimant Descriptor} :
    Message before after → Option (Payload OperationId Claimant Descriptor)
  | .requestKeys => some .requestKeys
  | .keys received => some (.keys received)
  | .chooseKey key _ => some (.requestDispatch key)
  | .noDispatch key => some (.dispatch key none)
  | .dispatch key work => some (.dispatch key (some work))
  | .scopeReadFailed | .dispatchReadFailed _ | .resolutionFailed .. => none
  | .assignWork key work _ => some (.assignment key work)
  | .workerReport key work outcome _ => some (.workerReport (key, work.assignment) outcome)
  | .resolutionRequested key work outcome =>
    some (.resolve key work.claimant work.assignment outcome)
  | .resolutionReply key _ _ receipt => some (.receipt key receipt)

private theorem Payload.roles_distinct (payload : Payload OperationId Claimant Descriptor) :
    payload.roles.1 ≠ payload.roles.2 := by
  cases payload <;> simp [roles]

/-- The finite exchange sends the scoped keys, optionally retrieves one dispatch,
and records the matching worker report and guarded decision when there is work. -/
public def Cycle.messages [DecidableEq Claimant] (cycle : Cycle OperationId Claimant Descriptor) :
    List (Payload OperationId Claimant Descriptor) :=
  .requestKeys :: .keys cycle.keys :: match cycle.followUp with
  | .observeOnly => []
  | .missing key _ _ => [.requestDispatch key, .dispatch key none]
  | .work key _ dispatch _ outcome decisionState =>
    let receipt := (decisionState.resolve key dispatch.claimant dispatch.assignment outcome).1
    [.requestDispatch key, .dispatch key (some dispatch), .assignment key dispatch,
     .workerReport (key, dispatch.assignment) outcome,
     .resolve key dispatch.claimant dispatch.assignment outcome, .receipt key receipt]

/-- Local signature for each participant in `Reconciliation`. -/
public abbrev localSig (OperationId Claimant Descriptor : Type) : Mech.LocalSig :=
  ⟨Unit, fun _ => Payload OperationId Claimant Descriptor⟩

/-- Network signature for `Reconciliation`. -/
public abbrev sig (OperationId Claimant Descriptor : Type) : Mech.Sig Role :=
  fun _ => localSig OperationId Claimant Descriptor

/-- The single local cell of each participant. -/
public abbrev cell {OperationId Claimant Descriptor : Type} :
    (localSig OperationId Claimant Descriptor).Var (Payload OperationId Claimant Descriptor) :=
  ⟨(), rfl⟩

/-- The global language of the CSLib reconciliation example. -/
public abbrev Choreography (OperationId Claimant Descriptor : Type) :=
  Languages.Mech.Choreography Role (sig OperationId Claimant Descriptor) Empty Empty

/-- Interpret a finite message list as literal global communications in CSLib. -/
public def payloadChoreography (messages : List (Payload OperationId Claimant Descriptor)) :
    Choreography OperationId Claimant Descriptor :=
  messages.foldr (fun message rest =>
    .pre (.com message.roles.1 (.val message) message.roles.2 cell) rest) .nil

/-- A concrete global exchange in CSLib. A `Cycle` selects one permitted finite
branch and supplies its observations, including an empty dispatch if eligibility changed. -/
public def Cycle.exchange [DecidableEq Claimant] (cycle : Cycle OperationId Claimant Descriptor) :
    Choreography OperationId Claimant Descriptor := payloadChoreography cycle.messages

/-- The role process for this message fragment. -/
public abbrev Endpoint (OperationId Claimant Descriptor : Type) :=
  Process Role (localSig OperationId Claimant Descriptor) Empty Empty

private def localCommunication (role sender receiver : Role)
    (message : Payload OperationId Claimant Descriptor)
    (rest : Endpoint OperationId Claimant Descriptor) : Endpoint OperationId Claimant Descriptor :=
  if role = sender then .pre (.sendValue receiver (.val message)) rest
  else if role = receiver then .pre (.recvValue sender cell) rest
  else rest

private def endpoints (messages : List (Payload OperationId Claimant Descriptor))
    (role : Role) : Endpoint OperationId Claimant Descriptor :=
  messages.foldr (fun message => localCommunication role message.roles.1 message.roles.2 message) .nil

/-- Project literal communications between distinct roles in this finite fragment. -/
public def project (role : Role) :
    Choreography OperationId Claimant Descriptor → Option (Endpoint OperationId Claimant Descriptor)
  | .nil => some .nil
  | .pre (.com sender (.val message) receiver ⟨_, rfl⟩) rest =>
    if sender = receiver then none
    else (project role rest).map (localCommunication role sender receiver message)
  | _ => none

private theorem project_payloadChoreography (messages : List (Payload OperationId Claimant Descriptor))
    (role : Role) : project role (payloadChoreography messages) = some (endpoints messages role) := by
  induction messages with
  | nil => rfl
  | cons message rest ih =>
    change project role (.pre (.com message.roles.1 (.val message) message.roles.2 cell)
      (payloadChoreography rest)) = some (localCommunication role message.roles.1 message.roles.2 message
        (endpoints rest role))
    simp [project, message.roles_distinct, ih]

/-- The local program induced by the communication prefixes of `exchange`. -/
public def Cycle.endpoint [DecidableEq Claimant]
    (cycle : Cycle OperationId Claimant Descriptor) (role : Role) :
    Endpoint OperationId Claimant Descriptor := endpoints cycle.messages role

/-- Projecting the global syntax gives each role its corresponding local program. -/
public theorem Cycle.endpoint_projection [DecidableEq Claimant]
    (cycle : Cycle OperationId Claimant Descriptor) (role : Role) :
    project role cycle.exchange = some (cycle.endpoint role) :=
  project_payloadChoreography cycle.messages role

/-- A configuration of the synchronous role programs. -/
public abbrev Configuration (OperationId Claimant Descriptor : Type) :=
  Cfg Role (sig OperationId Claimant Descriptor) Empty Empty

/-- A concrete observed synchronous transition. -/
public abbrev Label (_OperationId _Claimant _Descriptor : Type) :=
  Cfg.TrLabel.{0} Role Empty

/-- CSLib's concrete network semantics for the literal message fragment. -/
public def endpointLts (OperationId Claimant Descriptor : Type) :
    LTS (Configuration OperationId Claimant Descriptor) (Label OperationId Claimant Descriptor) :=
  Cfg.lts

/-- Interpret a payload as its synchronous observation. -/
public def Payload.label (message : Payload OperationId Claimant Descriptor) :
    Label OperationId Claimant Descriptor := .com message.roles.1 message.roles.2 message

private theorem headStep (message : Payload OperationId Claimant Descriptor)
    (tail : List (Payload OperationId Claimant Descriptor))
    (store : (sig OperationId Claimant Descriptor).Store) :
    (endpointLts OperationId Claimant Descriptor).Tr ⟨endpoints (message :: tail), store⟩ message.label
      ⟨endpoints tail, store[⟨message.roles.2, cell⟩ := message]⟩ := by
  refine .com (Network.Tr.com (prP := endpoints tail message.roles.1)
    (prQ := endpoints tail message.roles.2) ?_ ?_ ?_) (.val message) rfl
  · simp only [endpoints, List.foldr_cons, localCommunication]
    exact .pre
  · simp only [endpoints, List.foldr_cons, localCommunication, ite_eq_right (Ne.symm message.roles_distinct)]
    exact .pre
  · funext role
    change endpoints tail role =
      (Function.update (Function.update (endpoints (message :: tail)) message.roles.1
        (endpoints tail message.roles.1)) message.roles.2 (endpoints tail message.roles.2)) role
    by_cases receiver : role = message.roles.2
    · subst role
      rw [Function.update_self]
    by_cases sender : role = message.roles.1
    · rw [Function.update_of_ne receiver, sender, Function.update_self]
    · simp [Function.update_of_ne, receiver, sender, endpoints, localCommunication]

private theorem messagesTrace (messages : List (Payload OperationId Claimant Descriptor))
    (store : (sig OperationId Claimant Descriptor).Store) :
    ∃ final, (endpointLts OperationId Claimant Descriptor).MTr
      ⟨endpoints messages, store⟩ (messages.map Payload.label) final ∧ ∀ role, final.net role = .nil := by
  induction messages generalizing store with
  | nil => exact ⟨_, .refl, fun _ => rfl⟩
  | cons message tail ih =>
    obtain ⟨final, trace, terminated⟩ := ih (store[⟨message.roles.2, cell⟩ := message])
    exact ⟨final, .stepL (headStep message tail store) trace, terminated⟩

/-- Project and deliver a supplied list of messages in the synchronous network.
This lemma is about delivery of the given messages. A typed path or authority
model is still needed to establish which lists describe permitted behavior. -/
public theorem payloadsExchangeTrace (messages : List (Payload OperationId Claimant Descriptor)) :
    ∃ (programs : Role → Endpoint OperationId Claimant Descriptor)
      (final : Configuration OperationId Claimant Descriptor),
      (∀ role, project role (payloadChoreography messages) = some (programs role)) ∧
      (endpointLts OperationId Claimant Descriptor).MTr
        ⟨programs, fun _ _ => .requestKeys⟩ (messages.map Payload.label) final ∧
      ∀ role, final.net role = .nil := by
  obtain ⟨final, trace, halted⟩ := messagesTrace messages (fun _ _ => .requestKeys)
  exact ⟨endpoints messages, final, project_payloadChoreography messages, trace, halted⟩

/-- The endpoint network can deliver the observations of any finite successful cycle in order.
All its local programs terminate after the last rendezvous. -/
public theorem Cycle.exchangeTrace [DecidableEq Claimant]
    (cycle : Cycle OperationId Claimant Descriptor) :
    ∃ final, (endpointLts OperationId Claimant Descriptor).MTr
      ⟨cycle.endpoint, fun _ _ => .requestKeys⟩ (cycle.messages.map Payload.label) final ∧
      ∀ role, final.net role = .nil :=
  messagesTrace cycle.messages (fun _ _ => .requestKeys)

end Hydra.Protocol.Reconciliation
