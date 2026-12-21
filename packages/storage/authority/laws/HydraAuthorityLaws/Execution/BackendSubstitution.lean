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

private theorem lookup_after_grant (state : State OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) :
    let committed := state.grant key operation request
    committed.2.lookupGrantReceipt key operation request = some committed.1 := by
  dsimp only
  cases stored : state.records (key, operation) with
  | none =>
    exact (State.lookupGrantReceipt_recorded _ key operation request _ (state.fresh_grant_record key operation request stored)).trans
      (congrArg some (congrArg Prod.fst (state.fresh_grant_refines key operation request stored)).symm)
  | some record => simp [State.grant, State.lookupGrantReceipt, stored]

/-- The reply supplied by an acknowledged grant is observable by lookup and by
exact retry after covered promotion. A retry leaves the served state unchanged. -/
public theorem acknowledged_grant_survives
    (before : Journal OperationId Claimant Descriptor) (key : Key) (operation : OperationId)
    (request : Request Claimant Descriptor)
    {protectedLog promoted served : Journal OperationId Claimant Descriptor}
    (protects : (before.commit (.grant key operation request)).2 <+: protectedLog)
    (promotion : protectedLog <+: promoted) (serving : promoted <+: served) :
    let result := (before.recover.grant key operation request).1
    (before.commit (.grant key operation request)).1 = .grant result ∧
      served.recover.lookupGrantReceipt key operation request = some result ∧
      served.recover.grant key operation request = (result, served.recover) := by
  dsimp only
  have refines := commit_refines before (.grant key operation request)
  have steps := steps_of_prefix (protects.trans (promotion.trans serving))
  rw [show (before.commit (.grant key operation request)).2.recover = (before.recover.grant key operation request).2 from congrArg Prod.snd refines] at steps
  have found := State.lookupGrantReceipt_survives_steps steps key operation request (lookup_after_grant before.recover key operation request)
  exact ⟨congrArg Prod.fst refines, found, served.recover.lookupGrantReceipt_agrees_with_replay key operation request found⟩

/-- A promoted journal can preserve an earlier protected prefix and still lose
an acknowledgement issued beyond it. A competing grant consumes the assignment,
and retry of the acknowledged grant returns a refusal. -/
public theorem acknowledgement_beyond_protection_can_be_lost :
    let key : Key := ⟨0, 0⟩
    let request : Request Unit Unit := ⟨(), none, ()⟩
    let protectedLog : Journal Bool Unit Unit := [.reserve key]
    let acknowledged := protectedLog.commit (.grant key false request)
    let promoted : Journal Bool Unit Unit := protectedLog ++ [.grant key true request]
    acknowledged.1 = .grant (.recorded (.granted 0)) ∧
      protectedLog <+: acknowledged.2 ∧ protectedLog <+: promoted ∧ ¬ acknowledged.2 <+: promoted ∧
      promoted.recover.lookupGrantReceipt key false request = none ∧
      (promoted.commit (.grant key false request)).1 = .grant (.recorded .rejected) := by
  refine ⟨rfl, List.prefix_append _ _, List.prefix_append _ _, ?_, rfl, rfl⟩
  rintro ⟨_, same⟩; cases congrArg (fun commands : Journal Bool Unit Unit => commands[1]?) same

/-- A route that still serves a snapshot from before the grant can hide the
receipt even when the promoted journal includes the protected prefix. -/
public theorem stale_read_can_hide_acknowledgement :
    let key : Key := ⟨0, 0⟩
    let request : Request Unit Unit := ⟨(), none, ()⟩
    let stale : Journal Unit Unit Unit := [.reserve key]
    let protectedLog := (stale.commit (.grant key () request)).2
    let promoted : Journal Unit Unit Unit := protectedLog ++ [.reserve key]
    protectedLog <+: promoted ∧ stale <+: promoted ∧
      promoted.recover.lookupGrantReceipt key () request = some (.recorded (.granted 0)) ∧
      stale.recover.lookupGrantReceipt key () request = none :=
  ⟨List.prefix_append _ _, (List.prefix_append _ _).trans (List.prefix_append _ _), rfl, rfl⟩

/-- Two writers can extend the same protected grant and both accept a terminal
decision. Their later reads can disagree even though both preserve the prefix. -/
public theorem protected_prefix_permits_conflicting_writers :
    let key : Key := ⟨0, 0⟩
    let request : Request Unit Unit := ⟨(), none, ()⟩
    let protectedLog : Journal Unit Unit Unit := [.reserve key, .grant key () request]
    let former := protectedLog.commit (.resolve key () 0 .succeeded)
    let promoted := protectedLog.commit (.resolve key () 0 .failed)
    protectedLog <+: former.2 ∧ protectedLog <+: promoted.2 ∧
      former.1 = .resolve .committed ∧ promoted.1 = .resolve .committed ∧
      former.2.recover.authority.read key = .terminal .succeeded ∧
      promoted.2.recover.authority.read key = .terminal .failed := by
  refine ⟨List.prefix_append _ _, List.prefix_append _ _, ?_, ?_, ?_, ?_⟩ <;>
    simp [commit, recover, replayFrom, Command.run, GrantRecovery.State.resolve, GrantRecovery.State.grant, GrantRecovery.State.remember, GrantRecovery.State.reserve, GrantRecovery.State.empty, GrantRecovery.State.currentRecord, Authorized.State.resolve, Authorized.State.assign, Authorized.State.reserve, Authorized.State.empty, Authorized.State.read, Authorized.State.history, Authorized.Entry.observe, Completion.History.read, Semantics.WithReceipts.updateKey, Function.update_self]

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

/-- An exact grant receipt covered by the watermark is still present at an
authoritative read after any finite history of covered promotions and appends.
Exact retry preserves the recovered state. -/
public theorem completion_receipt_survives
    {before after : State (Journal.Command Operation Claimant Descriptor)}
    (original : Journal Operation Claimant Descriptor) (key : Key) (operation : Operation)
    (request : GrantRecovery.Request Claimant Descriptor)
    (protectedGrant : (original.commit (.grant key operation request)).2 <+: before.protectedLog)
    (history : Relation.ReflTransGen State.Step before after)
    {epoch : Nat} {snapshot : Journal Operation Claimant Descriptor}
    (served : after.CanServe epoch snapshot) :
    let result := (original.recover.grant key operation request).1
    snapshot.recover.lookupGrantReceipt key operation request = some result ∧
      snapshot.recover.grant key operation request = (result, snapshot.recover) :=
  (Journal.Failover.acknowledged_grant_survives original key operation request protectedGrant
    List.prefix_rfl (State.served_prefix_of_steps history served)).2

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

/-- An in-scope change of observed answer can be detected by one read. The
observed label retains the generation even when answers agree elsewhere. -/
public theorem changed_completion_read_distinguished (before after : History) (scope : Set Key)
    (key : Key) (owned : key ∈ scope) (changed : before.read key ≠ after.read key) :
    [(key, before.read key)] ∈ observations (completionReads before scope) () ∧
      [(key, before.read key)] ∉ observations (completionReads after scope) () := by
  refine ⟨⟨(), .stepL (.single ⟨owned, rfl⟩) (.refl _ _)⟩, fun ⟨_, trace⟩ => ?_⟩
  obtain ⟨next, step, _⟩ := (observes_cons _ () _ _ []).mp trace
  obtain ⟨_, _, _, read, _⟩ := (visible_step_iff _ () next _).mp step; exact changed read.2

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

private theorem observes_listen (right : LTS Y (Option B)) (s t : Y) (events : List (A ⊕ B)) :
    Observes (listen A right) s events t ↔ Observes right s (events.filterMap Sum.getRight?) t := by
  induction events generalizing s with
  | nil => rw [observes_nil, List.filterMap_nil, observes_nil]; rfl
  | cons label events ih => cases label with
    | inl a =>
      simp only [List.filterMap_cons, Sum.getRight?_inl, observes_cons, ih, visible_step_iff]
      refine ⟨fun ⟨_, ⟨_, _, before, eq, after⟩, rest⟩ => ?_, fun rest => ⟨s, ⟨s, s, .refl, rfl, .refl⟩, rest⟩⟩
      change _ = _ at eq; subst_vars; exact ((observes_nil right _ _).mpr (before.trans after)).comp rest
    | inr b => simp only [List.filterMap_cons, Sum.getRight?_inr, observes_cons, ih, visible_step_iff]; rfl

/-- Independent interleaving. As in `connect`, the listening state comes
first in the state pair and the shared action comes first in the event sum. -/
public def ports (left : LTS X (Option A)) (right : LTS Y (Option B)) :
    LTS (Y × X) (Option (A ⊕ B)) :=
  connect (listen A right) left

/-- The endpoints are the actual derivatives of these two runs, even
when one projection contains only silent steps. -/
public theorem observes_ports_iff (left : LTS X (Option A)) (right : LTS Y (Option B))
    (s t : Y × X) (events : List (A ⊕ B)) :
    Observes (ports left right) s events t ↔
      Observes left s.2 (events.filterMap Sum.getLeft?) t.2 ∧
      Observes right s.1 (events.filterMap Sum.getRight?) t.1 := by
  rw [ports, observes_connect_iff, observes_listen, and_comm]

/-- Every proposed port history has a legal explanation.
The two explanations may come from different specification runs. -/
@[expose] public def Portwise (actual legal : Set (List (A ⊕ B))) : Prop :=
  List.filterMap Sum.getLeft? '' actual ⊆ List.filterMap Sum.getLeft? '' legal ∧
  List.filterMap Sum.getRight? '' actual ⊆ List.filterMap Sum.getRight? '' legal

/-- Exactly when checking ports separately suffices for arbitrary sets of
candidate traces. The two projections must permit their proposed joint
ordering, including the case where both came from one legal trace. -/
public theorem portwise_sound_iff (legal : Set (List (A ⊕ B))) :
    (∀ actual, Portwise actual legal → actual ⊆ legal) ↔
    ∀ events : List (A ⊕ B),
      events.filterMap Sum.getLeft? ∈ List.filterMap Sum.getLeft? '' legal →
      events.filterMap Sum.getRight? ∈ List.filterMap Sum.getRight? '' legal →
      events ∈ legal := by
  refine ⟨fun sound events l r => sound {events} (by simpa [Portwise] using And.intro l r) (Set.mem_singleton events),
    fun closed _ checked events seen => closed events (checked.1 ⟨events, seen, rfl⟩) (checked.2 ⟨events, seen, rfl⟩)⟩

/-- For an independent specification the implementation may have arbitrary
internal coupling. It suffices to check each entire port history. -/
public theorem refines_ports_iff (left : LTS X (Option A)) (right : LTS Y (Option B))
    (x : X) (y : Y) (actual : Set (List (A ⊕ B))) :
    actual ⊆ observations (ports left right) (y, x) ↔
      List.filterMap Sum.getLeft? '' actual ⊆ observations left x ∧
      List.filterMap Sum.getRight? '' actual ⊆ observations right y := by
  refine ⟨fun refines => ⟨?_, ?_⟩, fun ⟨l, r⟩ events seen => ?_⟩
  · rintro _ ⟨e, h, rfl⟩; exact ⟨_, ((observes_ports_iff left right _ _ _).mp (refines h).choose_spec).1⟩
  · rintro _ ⟨e, h, rfl⟩; exact ⟨_, ((observes_ports_iff left right _ _ _).mp (refines h).choose_spec).2⟩
  · obtain ⟨a, lrun⟩ := l ⟨events, seen, rfl⟩; obtain ⟨b, rrun⟩ := r ⟨events, seen, rfl⟩
    exact ⟨(b, a), (observes_ports_iff left right _ _ _).mpr ⟨lrun, rrun⟩⟩

/-- Independence of the specification is sufficient for the two tests to
recover joint inclusion. There is no independence assumption on the caller
or on the generator of the candidate language. -/
public theorem portwise_independent (left : LTS X (Option A)) (right : LTS Y (Option B))
    (x : X) (y : Y) (actual : Set (List (A ⊕ B))) :
    Portwise actual (observations (ports left right) (y, x)) ↔
      actual ⊆ observations (ports left right) (y, x) := by
  refine ⟨fun h => ?_, fun h => ⟨Set.image_mono h, Set.image_mono h⟩⟩
  obtain ⟨l, r⟩ := (refines_ports_iff left right x y _).mp Set.Subset.rfl
  exact (refines_ports_iff _ _ _ _ _).mpr ⟨h.1.trans l, h.2.trans r⟩

/-- Replacing both independent ports in a fixed client preserves its
projected observations. A live handoff needs the inclusions at the actual
handoff states. Agreement at startup alone concerns runs from startup. -/
public theorem ports_substitution {Client Local Public U V : Type*}
    (client : LTS Client (Option ((A ⊕ B) ⊕ Local))) (start : Client)
    (publish : (A ⊕ B) ⊕ Local → Option Public)
    {left : LTS X (Option A)} {right : LTS Y (Option B)} {x : X} {y : Y}
    {leftSpec : LTS U (Option A)} {rightSpec : LTS V (Option B)} {u : U} {v : V}
    (l : observations left x ⊆ observations leftSpec u)
    (r : observations right y ⊆ observations rightSpec v) :
    List.filterMap publish '' observations (connect client (ports left right)) (start, y, x) ⊆
      List.filterMap publish '' observations (connect client (ports leftSpec rightSpec))
        (start, v, u) := by
  apply projected_observations_connect_mono
  obtain ⟨a, b⟩ := (refines_ports_iff left right x y _).mp Set.Subset.rfl; exact (refines_ports_iff _ _ _ _ _).mpr ⟨a.trans l, b.trans r⟩

open Completion

/-- One generation, no other writers. The left event means a successful
commit. The right event means reading that success. -/
public def completionPorts (key : Key) : LTS History (Option (Unit ⊕ Unit)) where
  Tr before event after := match event with
    | none => False
    | some (.inl _) => before.resolve key .succeeded = (.committed, after)
    | some (.inr _) => before.read key = .terminal .succeeded ∧ after = before

/-- From a pending generation, reporting success before the only commit
passes both separate checks, even on every prefix. The combined trace
cannot be explained. Both projections of the full trace match a single
valid execution, but they have lost its ordering. -/
public theorem read_before_commit (key : Key) (history : History)
    (pending : history.read key = .pending) :
    let legal := observations (completionPorts key) history
    let write : Unit ⊕ Unit := .inl ()
    let read : Unit ⊕ Unit := .inr ()
    [write, read] ∈ legal ∧
      Portwise {events | events <+: [read, write]} legal ∧
      [read, write] ∉ legal := by
  intro legal write read
  let next := (history.resolve key .succeeded).2
  obtain ⟨commit, observed⟩ := history.resolve_commits key .succeeded pending
  have good : [write, read] ∈ legal := ⟨next, .stepL (.single (show (completionPorts key).Tr history (some write) next from Prod.ext commit rfl))
    (.stepL (.single ⟨observed, rfl⟩) (.refl _ _))⟩
  have empty : [] ∈ legal := ⟨history, .refl _ _⟩
  have prefixes : ∀ e : List (Unit ⊕ Unit), e <+: [read, write] → e = [] ∨ e = [read] ∨ e = [read, write] := by
    rintro (_ | ⟨_, _ | ⟨_, _ | _⟩⟩) ⟨_, eq⟩ <;> simp_all
  refine ⟨good, ⟨?_, ?_⟩, fun ⟨_, bad⟩ => ?_⟩
  · rintro _ ⟨e, he, rfl⟩; rcases prefixes e he with rfl | rfl | rfl <;> [exact ⟨_, empty, rfl⟩; exact ⟨_, empty, rfl⟩; exact ⟨_, good, rfl⟩]
  · rintro _ ⟨e, he, rfl⟩; rcases prefixes e he with rfl | rfl | rfl <;> [exact ⟨_, empty, rfl⟩; exact ⟨_, good, rfl⟩; exact ⟨_, good, rfl⟩]
  · obtain ⟨_, first, _⟩ := (observes_cons _ _ _ _ _).mp bad
    obtain ⟨_, _, quiet, seen, _⟩ := (visible_step_iff _ _ _ _).mp first
    cases quiet <;> [exact absurd (pending.symm.trans seen.1) (by decide); exact False.elim ‹_›]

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

/-- A client asks once for generation 0 or 1 of request 7 and exposes only
the answer. Swapping the generations passes a check by request alone. -/
public theorem generation_swap :
    let query : Bool → Completion.Key := fun g => ⟨7, if g then 1 else 0⟩
    let answer : Completion.History := fun k =>
      if k.generation = 0 then .pending else .terminal .succeeded
    let reads := observations (querySnapshot Set.univ answer) ()
    let replies := fun g => {t : List Completion.Observation |
      t = [] ∨ ∃ a, t = [a] ∧ [(query g, a)] ∈ reads}
    let swapped := fun g => replies (!g)
    RefinesBy (fun g => (query g).request) swapped replies ∧
      [.terminal .succeeded] ∈ swapped false ∧ [.terminal .succeeded] ∉ replies false := by
  intro query answer reads replies swapped
  refine ⟨fun g _ h => ⟨!g, rfl, h⟩, Or.inr ⟨_, rfl, (querySnapshot_singleton _ _).mpr ⟨Set.mem_univ _, rfl⟩⟩, fun h => ?_⟩
  rcases h with h | ⟨a, h, read⟩ <;> [cases h; (cases h; cases ((querySnapshot_singleton _ _).mp read).2)]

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

/-- A shorter journal can change the order of an unrelated reservation and
compact a covered exact retry while preserving all scoped client traces. -/
public theorem compacted_journal_indistinguishable
    (client : LTS Client (Option ((Query Unit Unit Unit × Reply) ⊕ Local))) (start : Client) :
    let selected : Key := ⟨7, 0⟩
    let unrelated : Key := ⟨8, 0⟩
    let scope : Set Key := {selected}
    let request : Request Unit Unit := ⟨(), none, ()⟩
    let grant : Journal.Command Unit Unit Unit := .grant selected () request
    let finish : Journal.Command Unit Unit Unit := .resolve selected () 0 .succeeded
    let original : Journal Unit Unit Unit := [.reserve unrelated, .reserve selected, grant, grant, finish]
    let compacted : Journal Unit Unit Unit := [.reserve selected, grant, finish, .reserve unrelated]
    ¬ original <+: compacted ∧
      observations
        (connect client (querySnapshot (Query.key ⁻¹' scope) (answer original.recover))) (start, ()) =
      observations
        (connect client (querySnapshot (Query.key ⁻¹' scope) (answer compacted.recover))) (start, ()) := by
  intro selected unrelated scope request grant finish original compacted
  refine ⟨fun h => by have := h.length_le; simp [original, compacted] at this, ?_⟩
  simpa using replace original.recover compacted.recover scope Set.univ Set.univ rfl (by rintro k (rfl : k = selected) _; rfl)
    (by rintro k (rfl : k = selected) ⟨⟩ req _; exact lookup_agrees_of_record rfl req) client start

/-- Erasing a rejected first receipt can preserve the exact authoritative
read while changing a single receipt observation in the same scope. -/
public theorem omitted_receipt_distinguished :
    let selected : Key := ⟨7, 0⟩
    let scope : Set Key := {selected}
    let request : Request Unit Unit := ⟨(), none, ()⟩
    let finish : Journal Bool Unit Unit :=
      [.reserve selected, .grant selected true request, .resolve selected () 0 .succeeded]
    let original : Journal Bool Unit Unit := .grant selected false request :: finish
    let query : Query Bool Unit Unit := .receipt selected false request
    let observed : Query Bool Unit Unit × Reply := (query, .inr (some (.recorded .rejected)))
    original.recover.authority selected = finish.recover.authority selected ∧
      [observed] ∈ observations (querySnapshot (Query.key ⁻¹' scope) (answer original.recover)) () ∧
      [observed] ∉ observations (querySnapshot (Query.key ⁻¹' scope) (answer finish.recover)) () := by
  dsimp only; refine ⟨rfl, (querySnapshot_singleton _ _).mpr ⟨rfl, rfl⟩, fun w => by cases ((querySnapshot_singleton _ _).mp w).2⟩

end Hydra.Completion.ScopedObservations
