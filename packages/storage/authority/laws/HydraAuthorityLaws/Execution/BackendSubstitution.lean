module

public import HydraAuthority.AuthorityPromotion
public import HydraAuthority.CompletionJournal
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraSemantics.BackendSubstitution
public import Mathlib.Data.Set.Function
import all HydraAuthority.CompletionJournal
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion
import all HydraCompletionApi.GrantRecovery
import all HydraSemantics.BackendSubstitution

/-!
# Completion failover and backend substitution

A covered promotion and serving snapshot preserve acknowledged reply history,
terminal decisions, and exact grant receipts. Under fixed snapshots, read-only
and port-partitioned backends substitute transparently when their scoped
observations agree, whereas losing prefix protection, reading stale cuts,
checking ports separately on coupled specifications, or dropping keys can break
safety.
-/

namespace Hydra.Completion.Journal.Failover

open GrantRecovery (Request State)

variable {OperationId Claimant Descriptor : Type*}
variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

private theorem steps_of_prefix {earlier later : Journal OperationId Claimant Descriptor}
    (covers : earlier <+: later) : Relation.ReflTransGen State.Step earlier.recover later.recover := by
  obtain ⟨suffix, rfl⟩ := covers; exact steps_of_append earlier suffix

/-- A covered promotion and a serving snapshot preserve acknowledged reply history
and all caller-visible terminal decisions in that history. -/
public theorem acknowledged_observations_survive
    {acknowledged protectedLog promoted served : Journal OperationId Claimant Descriptor}
    (protects : acknowledged <+: protectedLog) (promotion : protectedLog <+: promoted)
    (serving : promoted <+: served) :
    repliesFrom State.empty acknowledged <+: repliesFrom State.empty served ∧
      acknowledged.recover.authority.history.decisions ⊆ served.recover.authority.history.decisions := by
  have covered := protects.trans (promotion.trans serving)
  refine ⟨?_, Authorized.State.decisions_subset_steps (State.authority_steps (steps_of_prefix covered))⟩
  obtain ⟨suffix, rfl⟩ := covered; rw [repliesFrom_append]; exact List.prefix_append _ _

end Hydra.Completion.Journal.Failover

namespace Hydra.AuthorityPromotion

open Hydra.Completion

variable {Operation Claimant Descriptor : Type*}
variable [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Descriptor]

/-- Two observations through the active authority in one history see an
extension of the earlier completion state. This applies to an earlier read
that exposed a terminal decision despite the resolver losing its own reply. -/
public theorem completion_observations_survive
    {before after : State (Journal.Command Operation Claimant Descriptor)}
    {oldEpoch servedEpoch : Nat} {oldSnapshot servedSnapshot : Journal Operation Claimant Descriptor}
    (oldRead : before.CanServe oldEpoch oldSnapshot)
    (history : Relation.ReflTransGen State.Step (before.protect oldEpoch oldSnapshot oldRead) after)
    (served : after.CanServe servedEpoch servedSnapshot) :
    Journal.repliesFrom GrantRecovery.State.empty oldSnapshot <+:
        Journal.repliesFrom GrantRecovery.State.empty servedSnapshot ∧
      oldSnapshot.recover.authority.history.decisions ⊆ servedSnapshot.recover.authority.history.decisions :=
  Journal.Failover.acknowledged_observations_survive List.prefix_rfl
    List.prefix_rfl (State.served_prefix_of_steps history served)

/-- A later authoritative read of the same generation returns the very
terminal decision that the earlier protected read exposed. -/
public theorem terminal_read_survives
    {before after : State (Journal.Command Operation Claimant Descriptor)}
    {oldEpoch servedEpoch : Nat} {oldSnapshot servedSnapshot : Journal Operation Claimant Descriptor}
    (oldRead : before.CanServe oldEpoch oldSnapshot)
    (history : Relation.ReflTransGen State.Step (before.protect oldEpoch oldSnapshot oldRead) after)
    (served : after.CanServe servedEpoch servedSnapshot) (key : Key) (outcome : Outcome)
    (observed : oldSnapshot.recover.authority.read key = .terminal outcome) :
    servedSnapshot.recover.authority.read key = .terminal outcome := by
  have settled := (completion_observations_survive oldRead history served).2
  exact settled (a := (key, outcome)) observed

/-- A receiver may have durably received the deciding command while its read
snapshot still shows the generation pending. The stale snapshot cannot serve,
even if a router supplies the expected epoch, or activate a newer writer. -/
public theorem received_does_not_mean_applied :
    let key : Key := ⟨0, 0⟩
    let request : GrantRecovery.Request Unit Unit := ⟨(), none, ()⟩
    let pending : Journal Unit Unit Unit := [.reserve key, .grant key () request]
    let decided := (pending.commit (.resolve key () 0 .succeeded)).2
    let active : State (Journal.Command Unit Unit Unit) :=
      ⟨⟨1, decided⟩, decided, List.prefix_rfl⟩
    active.CanServe 1 decided ∧ pending <+: decided ∧
      decided.recover.authority.read key = .terminal .succeeded ∧
      pending.recover.authority.read key = .pending ∧
      ¬ active.CanServe 1 pending ∧ ¬ active.CanPromote ⟨2, pending⟩ := by
  intro key request pending decided active
  have longer : ¬ decided <+: pending := fun h => by have := h.length_le; simp [decided, Journal.commit] at this; omega
  refine ⟨⟨rfl, List.prefix_rfl, List.prefix_rfl⟩, List.prefix_append _ _, ?_, ?_, fun s => longer s.2.1, fun e => longer e.2⟩ <;>
    simp [decided, pending, request, key, Journal.commit, Journal.recover, Journal.replayFrom, Journal.Command.run, GrantRecovery.State.resolve, GrantRecovery.State.grant, GrantRecovery.State.remember, GrantRecovery.State.reserve, GrantRecovery.State.empty, GrantRecovery.State.currentRecord, Authorized.State.resolve, Authorized.State.assign, Authorized.State.reserve, Authorized.State.empty, Authorized.State.read, Authorized.State.history, Authorized.Entry.observe, Completion.History.read, Hydra.Semantics.WithReceipts.updateKey]

end Hydra.AuthorityPromotion

namespace Hydra.BackendSubstitution

open Cslib

section Scoped

variable {Key Query Reply Client Local : Type*}

/-- Read fixed answers for the admitted queries. The admission set describes
which observations are possible at this cut. An answer can itself report
absence, independently of whether its query was available. -/
public def querySnapshot (admitted : Set Query) (answer : Query → Reply) :
    LTS Unit (Option (Query × Reply)) where
  Tr _ action _ :=
    match action with
    | none => False
    | some (query, reply) => query ∈ admitted ∧ reply = answer query

/-- A single reply exposes both admission and the exact answer to its query. -/
public theorem querySnapshot_singleton {admitted : Set Query} {answer : Query → Reply}
    (query : Query) (reply : Reply) :
    [(query, reply)] ∈ observations (querySnapshot admitted answer) () ↔
      query ∈ admitted ∧ reply = answer query := by
  refine ⟨fun ⟨last, trace⟩ => ?_, fun queried => ⟨(), .stepL (.single queried) (.refl _ _)⟩⟩
  obtain ⟨next, step, _⟩ := (observes_cons _ () last (query, reply) []).mp trace
  obtain ⟨_, _, _, queried, _⟩ := (visible_step_iff _ () next _).mp step; exact queried

/-- Agreement on admitted observations gives the same read-only interface. -/
public theorem querySnapshot_eq {admitted : Set Query} {before after : Query → Reply}
    (agree : Set.EqOn before after admitted) :
    querySnapshot admitted before = querySnapshot admitted after := by
  apply LTS.ext; funext _ action _
  cases action <;> [rfl; exact propext ⟨fun ⟨p, e⟩ => ⟨p, e.trans (agree p)⟩, fun ⟨p, e⟩ => ⟨p, e.trans (agree p).symm⟩⟩]

/-- Two snapshots have the same finite read language exactly when they admit
the same queries and agree on their exact answers. -/
public theorem querySnapshot_observations_eq_iff {beforeReady afterReady : Set Query}
    {before after : Query → Reply} :
    observations (querySnapshot beforeReady before) () = observations (querySnapshot afterReady after) () ↔
      beforeReady = afterReady ∧ Set.EqOn before after beforeReady := by
  refine ⟨fun same => ?_, fun ⟨rfl, agree⟩ => by rw [querySnapshot_eq agree]⟩
  have transfer {oldReady newReady : Set Query} {old new : Query → Reply}
      (equal : observations (querySnapshot oldReady old) () = observations (querySnapshot newReady new) ()) (q : Query) (h : q ∈ oldReady) :
      q ∈ newReady ∧ old q = new q :=
    (querySnapshot_singleton q (old q)).mp (equal ▸ (querySnapshot_singleton q (old q)).mpr ⟨h, rfl⟩)
  exact ⟨Set.ext fun q => ⟨fun h => (transfer same q h).1, fun h => (transfer same.symm q h).1⟩, fun q h => (transfer same q h).2⟩

/-- Replace a snapshot in an arbitrary finite read context. The scope is
checked against each query's key. Both snapshots must offer the same covered
queries, and their answers must agree on those queries. -/
public theorem scoped_queries_substitute (key : Query → Key) (scope : Set Key)
    (beforeReady afterReady : Set Query) (before after : Query → Reply)
    (availability : (key ⁻¹' scope ∩ beforeReady) = (key ⁻¹' scope ∩ afterReady))
    (agree : ∀ query, key query ∈ scope → query ∈ beforeReady → before query = after query)
    (client : LTS Client (Option ((Query × Reply) ⊕ Local))) (start : Client) :
    observations (connect client (querySnapshot (key ⁻¹' scope ∩ beforeReady) before)) (start, ()) =
      observations (connect client (querySnapshot (key ⁻¹' scope ∩ afterReady) after)) (start, ()) := by
  rw [querySnapshot_eq (admitted := key ⁻¹' scope ∩ beforeReady) (fun _ permitted => agree _ permitted.1 permitted.2), availability]

end Scoped

section Completion

open Hydra.Completion (History Key Observation)

/-- One atomic authoritative read observes its exact generation and answer.
This backend allows reads in the caller's scope at a fixed snapshot. -/
public def completionReads (history : History) (scope : Set Key) :
    LTS Unit (Option (Key × Observation)) where
  Tr _ action _ :=
    match action with
    | none => False
    | some (key, answer) => key ∈ scope ∧ answer = history.read key

private theorem completionReads_eq (before after : History) (scope : Set Key)
    (agree : ∀ key ∈ scope, before.read key = after.read key) :
    completionReads before scope = completionReads after scope := by
  apply LTS.ext; funext _ action _
  cases action <;> [rfl; exact propext ⟨fun ⟨o, e⟩ => ⟨o, e.trans (agree _ o)⟩, fun ⟨o, e⟩ => ⟨o, e.trans (agree _ o).symm⟩⟩]

/-- Across covered journal promotion, any client that rereads only already
terminal decisions has the same finite read-context traces. The client may
make arbitrary private steps, retry the read, or publish its observations.
The promotion premises concern the protected log and the actually serving
snapshot. The operation describes reads once those snapshots serve the client. -/
public theorem protected_completion_reads {OperationId Claimant Descriptor : Type*}
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {acknowledged protectedLog promoted served : Hydra.Completion.Journal OperationId Claimant Descriptor}
    (protects : acknowledged <+: protectedLog) (promotion : protectedLog <+: promoted)
    (serving : promoted <+: served) (scope : Set Key)
    (terminal : ∀ key ∈ scope, ∃ outcome, acknowledged.recover.authority.history.read key = .terminal outcome)
    (client : LTS Client (Option ((Key × Observation) ⊕ Local))) (state : Client) :
    observations (connect client (completionReads acknowledged.recover.authority.history scope)) (state, ()) =
      observations (connect client (completionReads served.recover.authority.history scope)) (state, ()) := by
  have retained := (Hydra.Completion.Journal.Failover.acknowledged_observations_survive protects promotion serving).2
  rw [completionReads_eq _ served.recover.authority.history scope fun key owned =>
    let ⟨outcome, before⟩ := terminal key owned; before.trans (retained (a := (key, outcome)) before).symm]

end Completion

section Ports

variable {X Y A B : Type*}

/-- Accept arbitrary actions of the other port without touching this state.
Private steps remain private and local to the original backend. -/
private def listen (A : Type*) (right : LTS Y (Option B)) : LTS Y (Option (A ⊕ B)) where
  Tr s event t := match event with
    | none => right.Tr s none t
    | some (.inl _) => s = t
    | some (.inr b) => right.Tr s (some b) t

/-- Independent interleaving. As in `connect`, the listening state comes
first in the state pair and the shared action comes first in the event sum. -/
public def ports (left : LTS X (Option A)) (right : LTS Y (Option B)) :
    LTS (Y × X) (Option (A ⊕ B)) :=
  connect (listen A right) left

/-- Every proposed port history has a legal explanation.
The two explanations may come from different specification runs. -/
@[expose] public def Portwise (actual legal : Set (List (A ⊕ B))) : Prop :=
  List.filterMap Sum.getLeft? '' actual ⊆ List.filterMap Sum.getLeft? '' legal ∧
  List.filterMap Sum.getRight? '' actual ⊆ List.filterMap Sum.getRight? '' legal

open Completion

/-- One generation, no other writers. The left event means a successful
commit. The right event means reading that success. -/
public def completionPorts (key : Key) : LTS History (Option (Unit ⊕ Unit)) where
  Tr before event after := match event with
    | none => False
    | some (.inl _) => before.resolve key .succeeded = (.committed, after)
    | some (.inr _) => before.read key = .terminal .succeeded ∧ after = before

end Ports

section Keys

variable {Input Key Event : Type*}

/-- Retain only the input key alongside the whole trace. Different traces
may have different witnesses, but all events in a trace share one witness. -/
public def RefinesBy (key : Input → Key) (actual spec : Input → Set (List Event)) : Prop :=
  ∀ u trace, trace ∈ actual u → ∃ v, key u = key v ∧ trace ∈ spec v

/-- Checking just the key suffices for every family of implementation languages
exactly when every matching specification trace is legal at the original input. -/
public theorem refinesBy_sound_iff (key : Input → Key) (spec legal : Input → Set (List Event)) :
    (∀ actual, RefinesBy key actual spec → ∀ u, actual u ⊆ legal u) ↔
      ∀ u v, key u = key v → spec v ⊆ legal u := by
  refine ⟨fun sound u v same t member => sound (fun i => {t | ∃ j, key i = key j ∧ t ∈ spec j}) (fun _ _ h => h) u ⟨v, same, member⟩,
    fun compatible actual refines u t observed => let ⟨v, same, witness⟩ := refines u t observed; compatible u v same witness⟩

/-- When the specification gives exactly the legal prefixes, the key must
determine their language. -/
public theorem refinesBy_sound_iff_factorsThrough (key : Input → Key)
    (legal : Input → Set (List Event)) :
    (∀ actual, RefinesBy key actual legal → ∀ u, actual u ⊆ legal u) ↔
      Function.FactorsThrough legal key := by
  rw [refinesBy_sound_iff]
  exact ⟨fun compatible _ _ same => Set.Subset.antisymm (compatible _ _ same.symm) (compatible _ _ same),
    fun factors _ _ same => (factors same).symm.subset⟩

/-- A fixed client can use a matching specification state for each input.
Synchronization precedes projection to public events. -/
public theorem refinesBy_connect {Client Backend Spec Interface Local : Type*}
    (key : Input → Key) (client : LTS Client (Option (Interface ⊕ Local))) (start : Client)
    (backend : LTS Backend (Option Interface)) (actual : Input → Backend)
    (spec : LTS Spec (Option Interface)) (initial : Input → Spec)
    (observe : Interface ⊕ Local → Option Event)
    (matchesInput : ∀ u, ∃ v, key u = key v ∧
      observations backend (actual u) ⊆ observations spec (initial v)) :
    RefinesBy key
      (fun u => List.filterMap observe '' observations (connect client backend) (start, actual u))
      (fun v => List.filterMap observe '' observations (connect client spec) (start, initial v)) := by
  intro u _ seen; obtain ⟨v, same, refines⟩ := matchesInput u
  exact ⟨v, same, projected_observations_connect_mono client start backend (actual u) spec (initial v) observe refines seen⟩

end Keys

end Hydra.BackendSubstitution

namespace Hydra.Completion.ScopedObservations

open Cslib Hydra.BackendSubstitution
open GrantRecovery (Request Result State)

variable {OperationId Claimant Descriptor Client Local : Type*}
variable [DecidableEq Claimant] [DecidableEq Descriptor]

/-- A keyed read of the exact current authority or of a particular first
grant receipt. A receipt query includes the original grant parameters. -/
public inductive Query (OperationId Claimant Descriptor : Type*) where
  | read (key : Key)
  | receipt (key : Key) (operation : OperationId) (request : Request Claimant Descriptor)

/-- The authority entry, or the full receipt lookup response. -/
public abbrev Reply := Authorized.Entry ⊕ Option Result

/-- The generation that owns this observation. -/
public def Query.key : Query OperationId Claimant Descriptor → Key
  | .read key | .receipt key .. => key

/-- Construct the observation from recovered authority and first receipts,
irrespective of the representation from which that state was obtained. -/
public def answer (state : State OperationId Claimant Descriptor) :
    Query OperationId Claimant Descriptor → Reply
  | .read key => .inl (state.authority key)
  | .receipt key operation request => .inr (state.lookupGrantReceipt key operation request)

/-- A retained first record fixes lookup for its original request as well as
the conflict observations for callers presenting a different request. -/
public theorem lookup_agrees_of_record {before after : State OperationId Claimant Descriptor}
    {key : Key} {operation : OperationId}
    (retained : before.records (key, operation) = after.records (key, operation))
    (request : Request Claimant Descriptor) :
    before.lookupGrantReceipt key operation request = after.lookupGrantReceipt key operation request := by
  unfold State.lookupGrantReceipt; rw [retained]

/-- Equality of the scoped authority entries and receipt lookup answers
preserves every finite read-context trace at the fixed cut. The serving sets
give an explicit availability condition. -/
public theorem replace
    (before after : State OperationId Claimant Descriptor) (scope : Set Key)
    (beforeReady afterReady : Set (Query OperationId Claimant Descriptor))
    (availability :
      (Query.key ⁻¹' scope ∩ beforeReady) = (Query.key ⁻¹' scope ∩ afterReady))
    (reads : ∀ key ∈ scope, Query.read key ∈ beforeReady → before.authority key = after.authority key)
    (receipts : ∀ key ∈ scope, ∀ operation request,
      Query.receipt key operation request ∈ beforeReady →
      before.lookupGrantReceipt key operation request = after.lookupGrantReceipt key operation request)
    (client : LTS Client (Option ((Query OperationId Claimant Descriptor × Reply) ⊕ Local))) (start : Client) :
    observations (connect client (querySnapshot (Query.key ⁻¹' scope ∩ beforeReady) (answer before))) (start, ()) =
      observations (connect client (querySnapshot (Query.key ⁻¹' scope ∩ afterReady) (answer after))) (start, ()) := by
  apply scoped_queries_substitute Query.key scope beforeReady afterReady (answer before) (answer after) availability
  rintro (_ | _) owned ready <;> [exact congrArg Sum.inl (reads _ owned ready); exact congrArg Sum.inr (receipts _ owned _ _ ready)]

end Hydra.Completion.ScopedObservations
