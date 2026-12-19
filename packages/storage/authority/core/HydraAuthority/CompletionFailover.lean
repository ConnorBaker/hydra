module

public import HydraAuthority.CompletionJournal
import HydraCompletionApi.AuthorizedCompletion
import HydraCompletionApi.Completion
import all HydraAuthority.CompletionJournal
import HydraCompletionApi.GrantRecovery

/-!
# Completion observations after promotion

The acknowledged logical prefix covers the commands with acknowledged replies
and the terminal decisions to be preserved from authoritative reads. It can
include earlier commands whose replies were lost. A covered promotion carries
the protected prefix into the new writer's journal. A serving snapshot extends
the promoted journal and interprets its observations from that snapshot.

The prefix premises support this recovery argument for the journal interpreted
from storage and serving observations. The writer can process further commands
beyond the prefix it protects. Fencing the old writer is a separate obligation.
-/

namespace Hydra.Completion.Journal.Failover

open GrantRecovery (Request State)

variable {OperationId Claimant Descriptor : Type*}
variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

private theorem steps_of_prefix {earlier later : Journal OperationId Claimant Descriptor}
    (covers : earlier <+: later) : Relation.ReflTransGen State.Step earlier.recover later.recover := by
  obtain ⟨suffix, rfl⟩ := covers
  exact steps_of_append earlier suffix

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
  obtain ⟨suffix, rfl⟩ := covered
  rw [repliesFrom_append]
  exact List.prefix_append _ _

private theorem lookup_after_grant (state : State OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) :
    let committed := state.grant key operation request
    committed.2.lookupGrantReceipt key operation request = some committed.1 := by
  dsimp only
  cases stored : state.records (key, operation) with
  | none =>
    have recorded := state.fresh_grant_record key operation request stored
    have reply := congrArg Prod.fst (state.fresh_grant_refines key operation request stored)
    exact (State.lookupGrantReceipt_recorded _ key operation request _ recorded).trans (congrArg some reply.symm)
  | some record =>
    simp [State.grant, State.lookupGrantReceipt, stored]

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
  have state : (before.commit (.grant key operation request)).2.recover =
      (before.recover.grant key operation request).2 := congrArg Prod.snd refines
  have steps := steps_of_prefix (protects.trans (promotion.trans serving))
  rw [state] at steps
  have found := State.lookupGrantReceipt_survives_steps steps key operation request
    (lookup_after_grant before.recover key operation request)
  exact ⟨congrArg Prod.fst refines, found,
    served.recover.lookupGrantReceipt_agrees_with_replay key operation request found⟩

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
  intro covers
  obtain ⟨suffix, same⟩ := covers
  have grant := congrArg (fun commands : Journal Bool Unit Unit => commands[1]?) same
  cases grant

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
      stale.recover.lookupGrantReceipt key () request = none := by
  exact ⟨List.prefix_append _ _, (List.prefix_append _ _).trans (List.prefix_append _ _), rfl, rfl⟩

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
    simp [commit, recover, replayFrom, Command.run, GrantRecovery.State.resolve,
      GrantRecovery.State.grant, GrantRecovery.State.remember, GrantRecovery.State.reserve,
      GrantRecovery.State.empty, GrantRecovery.State.currentRecord, Authorized.State.resolve,
      Authorized.State.assign, Authorized.State.reserve, Authorized.State.empty,
      Authorized.State.read, Authorized.State.history, Authorized.Entry.observe,
      Completion.History.read, Function.update_self]

end Hydra.Completion.Journal.Failover
