module

public import Hydra.Denotation.CompletionFailover
public import Hydra.Denotation.EvaluationFailover
public import Hydra.Denotation.Fencing
import all Hydra.Denotation.AuthorizedCompletion
import all Hydra.Denotation.Completion
import all Hydra.Denotation.CompletionJournal
import all Hydra.Denotation.Fencing

/-!
# Promotion of a journal authority

One coordination scope has an active writer and a prefix protected by the
observation contract. Protect the relevant command prefix before authorizing
an external acknowledgement or exposing the state represented by a read. A reply
that is already in flight keeps that protection through promotion. A protected
read can expose a write whose own reply was lost.

A promotion installs a newer writer only after its applied journal extends the
protected prefix. A read must come from the active epoch and include that
prefix. An authorized append can extend a writer's journal before the
additional history is protected. Promotion can discard such a suffix.

The scope and the epoch guard are logical. A storage adapter must enforce the
guard at the committing resource, retain covered prefixes, and establish
which snapshots have applied those prefixes. Durable receipt of journal bytes
alone supplies no read observation. External publication has its own fence.
-/

namespace Hydra.AuthorityPromotion

/-- One active journal and the prefix the service promises to preserve. -/
public structure State (Entry : Type*) where
  /-- The active epoch and the journal it interprets. -/
  writer : Fencing.State (List Entry)
  /-- The journal prefix that covers the protected observations. -/
  protectedLog : List Entry
  /-- The active journal includes every protected position. -/
  covers : protectedLog <+: writer.observation

namespace State

variable {Entry : Type*}

/-- An authoritative read uses the active epoch and an applied snapshot
between the observation watermark and the active journal. -/
public def CanServe (state : State Entry) (epoch : Nat) (snapshot : List Entry) : Prop :=
  epoch = state.writer.epoch ∧ state.protectedLog <+: snapshot ∧ snapshot <+: state.writer.observation

/-- Activation requires a newer epoch and an applied journal that includes
the existing observation watermark. -/
public def CanPromote (state : State Entry) (candidate : Fencing.State (List Entry)) : Prop :=
  state.writer.epoch < candidate.epoch ∧ state.protectedLog <+: candidate.observation

/-- Add the batch using the same atomic epoch check as guarded publication.
Acknowledgement, if promised, also requires protection of the relevant prefix. -/
public def append (state : State Entry) (epoch : Nat) (batch : List Entry) : State Entry :=
  { writer := state.writer.publish epoch (state.writer.observation ++ batch)
    protectedLog := state.protectedLog
    covers := by
      by_cases authorized : epoch = state.writer.epoch
      · simpa [Fencing.State.publish, authorized] using
          state.covers.trans (List.prefix_append state.writer.observation batch)
      · simpa [Fencing.State.publish, authorized] using state.covers }

/-- Protect an applied observation from the active epoch before exposing it.
The watermark covers every earlier exposed prefix as well. -/
public def protect (state : State Entry) (epoch : Nat) (snapshot : List Entry)
    (allowed : state.CanServe epoch snapshot) : State Entry :=
  ⟨state.writer, snapshot, allowed.2.2⟩

/-- Switch the active writer, preserving the already protected observations.
The candidate may take a different continuation beyond the protected prefix. -/
public def promote (state : State Entry) (candidate : Fencing.State (List Entry))
    (allowed : state.CanPromote candidate) : State Entry :=
  ⟨candidate, state.protectedLog, allowed.2⟩

/-- A write from a revoked epoch leaves the logical authority unchanged. -/
public theorem append_stale (state : State Entry) {epoch : Nat} (older : epoch < state.writer.epoch)
    (batch : List Entry) : state.append epoch batch = state := by
  cases state
  simp [append, Fencing.State.publish, Nat.ne_of_lt older]

/-- State transitions of the observable journal authority. An adapter must
interpret admission of a writer, a commit, and its observation in this order. -/
public inductive Step : State Entry → State Entry → Prop where
  /-- Attempt to append under the given writer epoch. -/
  | append (state : State Entry) (epoch : Nat) (batch : List Entry) :
      Step state (state.append epoch batch)
  /-- Protect an applied snapshot that an authoritative action can expose. -/
  | protect (state : State Entry) (epoch : Nat) (snapshot : List Entry)
      (allowed : state.CanServe epoch snapshot) : Step state (state.protect epoch snapshot allowed)
  /-- Make an eligible candidate the active writer. -/
  | promote (state : State Entry) (candidate : Fencing.State (List Entry))
      (allowed : state.CanPromote candidate) : Step state (state.promote candidate allowed)

private theorem Step.preserves {before after : State Entry} (step : Step before after) :
    before.writer.epoch ≤ after.writer.epoch ∧ before.protectedLog <+: after.protectedLog := by
  cases step with
  | append epoch batch =>
      exact ⟨Fencing.State.epoch_le_of_steps (.single (.publish _ epoch _)), List.prefix_rfl⟩
  | protect _ _ allowed => exact ⟨Nat.le_refl _, allowed.2.1⟩
  | promote _ allowed => exact ⟨Nat.le_of_lt allowed.1, List.prefix_rfl⟩

/-- Every finite history preserves the protected observation order and advances
the writer epoch monotonically, including across repeated promotions. -/
public theorem preserves_of_steps {before after : State Entry}
    (history : Relation.ReflTransGen Step before after) :
    before.writer.epoch ≤ after.writer.epoch ∧ before.protectedLog <+: after.protectedLog := by
  induction history with
  | refl => exact ⟨Nat.le_refl _, List.prefix_rfl⟩
  | tail _ step ih =>
      exact ⟨ih.1.trans step.preserves.1, ih.2.trans step.preserves.2⟩

/-- An authoritative view in any later state covers the earlier watermark. -/
public theorem served_prefix_of_steps {before after : State Entry}
    (history : Relation.ReflTransGen Step before after)
    {epoch : Nat} {snapshot : List Entry} (served : after.CanServe epoch snapshot) :
    before.protectedLog <+: snapshot :=
  (preserves_of_steps history).2.trans served.2.1

/-- After promotion, a delayed append from the replaced writer is inert at any
later authority state. Its old epoch cannot serve an authoritative read either. -/
public theorem old_epoch_fenced {before after : State Entry}
    {candidate : Fencing.State (List Entry)} (admitted : before.CanPromote candidate)
    (history : Relation.ReflTransGen Step (before.promote candidate admitted) after)
    (batch delayedSnapshot : List Entry) :
    after.append before.writer.epoch batch = after ∧
      ¬ after.CanServe before.writer.epoch delayedSnapshot := by
  have older : before.writer.epoch < after.writer.epoch :=
    Nat.lt_of_lt_of_le admitted.1 (preserves_of_steps history).1
  exact ⟨after.append_stale older batch, fun served => (Nat.ne_of_lt older) served.1⟩

end State

section Completion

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
  have preserved := (completion_observations_survive oldRead history served).2
  exact preserved (a := (key, outcome)) observed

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
  have longer : ¬ decided <+: pending := by
    intro impossible
    have bound := impossible.length_le
    simp [decided, Journal.commit] at bound
    exact (Nat.not_succ_le_self _) bound
  exact ⟨⟨rfl, List.prefix_rfl, List.prefix_rfl⟩, List.prefix_append _ _,
    rfl, rfl, fun served => longer served.2.1, fun eligible => longer eligible.2⟩

end Completion

section Evaluation

open Hydra.Evaluation
open Hydra.Evaluator.ReportDelivery (Event)
open Hydra.Evaluator.ReportStream (EndMarker)

variable {Invocation Id Key Provenance Name Job Diagnostic Terminal : Type*} [DecidableEq Invocation]

/-- An authoritative read retains the accepted evaluation report at its exact
position and observes the same named result after any covered history. -/
public theorem evaluation_report_survives
    {before after : State (Invocation × Event Name Job Diagnostic Terminal)}
    (history : Relation.ReflTransGen State.Step before after)
    {epoch : Nat} {snapshot : List (Invocation × Event Name Job Diagnostic Terminal)}
    (served : after.CanServe epoch snapshot) (invocation : Invocation)
    (checkpoint : Hydra.Evaluator.ReportDelivery.State Name Job Diagnostic Terminal)
    (source : InputObservation Id Key Provenance) (position : Nat) (name : Name)
    (answer : Except Diagnostic Job)
    (accepted : (Journal.replay invocation checkpoint before.protectedLog).reports.positions[position]? =
      some (name, answer)) :
    let recovered := Journal.replay invocation checkpoint snapshot
    recovered.reports.positions[position]? = some (name, answer) ∧
      (recovered.project source).discovery.lookup name = answer.recOn Outcome.error Outcome.present ∧
      recovered.deliver (.report position name answer) = recovered ∧
      recovered.actions (.report position name answer) = [] :=
  Journal.Failover.acknowledged_report_survives invocation checkpoint List.prefix_rfl
    List.prefix_rfl (State.served_prefix_of_steps history served) source position name answer accepted

/-- Once protection covers a retained terminal marker and its full report
range, a later authoritative read reconstructs the same evaluation inbox. -/
public theorem evaluation_seal_survives
    {before after : State (Invocation × Event Name Job Diagnostic Terminal)}
    (history : Relation.ReflTransGen State.Step before after)
    {epoch : Nat} {snapshot : List (Invocation × Event Name Job Diagnostic Terminal)}
    (served : after.CanServe epoch snapshot) (invocation : Invocation)
    (checkpoint : Hydra.Evaluator.ReportDelivery.State Name Job Diagnostic Terminal)
    (marker : EndMarker Name Terminal)
    (retained : (Journal.replay invocation checkpoint before.protectedLog).marker = some marker)
    (complete : (Journal.replay invocation checkpoint before.protectedLog).reports.Complete
      marker.reportCount) :
    Journal.replay invocation checkpoint snapshot = Journal.replay invocation checkpoint before.protectedLog :=
  Journal.Failover.acknowledged_seal_survives invocation checkpoint List.prefix_rfl
    List.prefix_rfl (State.served_prefix_of_steps history served) marker retained complete

end Evaluation

end Hydra.AuthorityPromotion
