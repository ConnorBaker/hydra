module

public import HydraCompletionLaws.RecoverableRows
public import HydraAuthorityLaws.AuthorityHandoff
public import HydraAuthority.CompletionJournal
import all HydraAuthorityLaws.AuthorityHandoff
import all HydraAuthority.CompletionJournal
import HydraAuthorityLaws.CompletionJournal
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionLaws.RecoverableRows

/-! A protected terminal observation can outlive the resolver's connection.
Recover the deciding command from its journal before reasoning about retry. -/

namespace Hydra.Completion.GrantRecovery

variable {Op Worker Work : Type*} [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work]
local notation "Log" => Journal Op Worker Work
local notation "Writer" => AuthorityHandoff.State (Journal.Command Op Worker Work)

variable {k : Key} {d : Outcome}

private theorem changed_to_terminal (s : State Op Worker Work)
    (reached : Relation.ReflTransGen State.Step .empty s)
    (cmd : Journal.Command Op Worker Work)
    (old : (project s).status k ≠ .terminal d)
    (seen : (project (cmd.run s).2).status k = .terminal d) :
    ∃ who stamp, cmd = .resolve k who stamp d ∧
      ((project s).resolve k who stamp d).1 = .committed := by
  cases cmd with
  | reserve target =>
    change ((s.authority.reserve target) k).observe = .terminal d at seen
    change (s.authority k).observe ≠ .terminal d at old
    by_cases eq : k = target <;> cases h : s.authority target <;>
      simp [Authorized.State.reserve, h, eq] at seen old <;> contradiction
  | grant target op req =>
    simp only [Journal.Command.run, State.grant, State.remember, Prod.map, id_eq, project] at seen old
    split at seen
    · unfold Authorized.State.assign at seen
      split at seen
      · split at seen
        · by_cases eq : k = target <;> simp [eq, old] at seen; contradiction
        · contradiction
      · contradiction
    · contradiction
  | resolve target who stamp outcome =>
    have after : ((project s).resolve target who stamp outcome).2.status k = .terminal d := by
      rw [resolve_project reached]
      exact seen
    unfold Projection.resolve at after
    split at after
    · contradiction
    · split at after
      · rename_i pending winner
        by_cases eq : k = target
        · subst target
          simp [Projection.commit] at after
          subst outcome
          exact ⟨who, stamp, rfl, by simp [Projection.resolve, pending, winner]⟩
        · simp [Projection.commit, eq, old] at after
      · contradiction
    · split at after <;> contradiction

/-- A terminal row identifies a deciding command in this journal without
any premise that its caller received the resolver's acknowledgement. -/
public theorem terminal_origin {log : Log}
    (seen : (project log.recover).status k = .terminal d) :
    ∃ prior : Log, ∃ who stamp, prior ++ [.resolve k who stamp d] <+: log ∧
      ((project prior.recover).resolve k who stamp d).1 = .committed := by
  induction log using List.reverseRecOn with
  | nil => cases seen
  | append_singleton prior cmd ih =>
    by_cases old : (project (Journal.recover prior)).status k = .terminal d
    · obtain ⟨earlier, who, stamp, covered, first⟩ := ih old
      exact ⟨earlier, who, stamp, covered.trans (List.prefix_append _ _), first⟩
    have reached := Journal.steps_of_append ([] : Log) prior
    have appended : Journal.recover (prior ++ [cmd]) = (cmd.run (Journal.recover prior)).2 :=
      congrArg Prod.snd (Journal.commit_refines prior cmd)
    rw [appended] at seen
    obtain ⟨who, stamp, rfl, first⟩ :=
      changed_to_terminal (Journal.recover prior) reached cmd old seen
    exact ⟨prior, who, stamp, List.prefix_rfl, first⟩

/-- Locate the first comparison that wrote this exact grant record.
Later replays of the same operation cannot supply this witness. -/
public theorem record_origin {log : Log} {op : Op} {req : Request Worker Work} {receipt : Receipt}
    (saved : log.recover.records (k, op) = some ⟨req, receipt⟩) :
    ∃ earlier : Log, earlier ++ [.grant k op req] <+: log ∧
      earlier.recover.records (k, op) = none ∧
      (earlier.recover.grant k op req).1 = .recorded receipt := by
  induction log using List.reverseRecOn with
  | nil => cases saved
  | append_singleton prior cmd ih =>
    by_cases held : (Journal.recover prior).records (k, op) = some ⟨req, receipt⟩
    · obtain ⟨earlier, covered, rest⟩ := ih held
      exact ⟨earlier, covered.trans (List.prefix_append _ _), rest⟩
    have appended : Journal.recover (prior ++ [cmd]) = (cmd.run (Journal.recover prior)).2 :=
      congrArg Prod.snd (Journal.commit_refines prior cmd)
    rw [appended] at saved
    cases cmd with
    | reserve => exact (held saved).elim
    | resolve target who stamp outcome =>
      simp only [Journal.Command.run, State.resolve] at saved
      split at saved
      · exact (held saved).elim
      split at saved <;> exact (held saved).elim
    | grant target id request =>
      simp only [Journal.Command.run, State.grant, Prod.map, id_eq] at saved
      split at saved
      · rename_i fresh
        by_cases same : (k, op) = (target, id)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
          simp [State.remember, Semantics.WithReceipts.updateKey] at saved
          obtain ⟨rfl, rfl⟩ := saved
          exact ⟨prior, List.prefix_rfl, fresh,
            congrArg Prod.fst (State.fresh_grant_refines _ _ _ _ fresh)⟩
        · exact (held (by simpa [State.remember, Semantics.WithReceipts.updateKey, same] using saved)).elim
      · exact (held saved).elim

/-- After closing admission, a later authorized snapshot includes the
deciding command and the original winning grant. Both decoded resolution
orders classify retries against that winner and leave all rows unchanged. -/
public theorem terminal_handoff {reader closed successor : Writer} {old fresh : Nat}
    {observed current : Log}
    (allowed : reader.CanAuthorize old observed)
    (seen : (project observed.recover).status k = .terminal d)
    (drain : Relation.ReflTransGen AuthorityHandoff.State.Step
      (reader.authorize old observed allowed) closed)
    (fenced : closed.admission = .fenced)
    (history : Relation.ReflTransGen AuthorityHandoff.State.Step closed successor)
    (later : successor.CanAuthorize fresh current) :
    ¬ successor.CanUse closed.authority.writer.epoch ∧ old < fresh ∧ observed <+: current ∧
    ∃ prior : Log, ∃ op, ∃ request : Request Worker Work, ∃ stamp,
      prior ++ [.resolve k request.claimant stamp d] <+: observed ∧
      (∃ earlier : Log, earlier ++ [.grant k op request] <+: prior ∧
        earlier.recover.records (k, op) = none ∧
        (earlier.recover.grant k op request).1 = .recorded (.granted stamp)) ∧
      prior.recover.pendingDispatch k = some ⟨op, request.claimant, stamp, request.descriptor⟩ ∧
      ((project prior.recover).resolve k request.claimant stamp d).1 = .committed ∧
      (project current.recover).status k = .terminal d ∧
      (project current.recover).winning k = some op ∧
      current.recover.grant k op request = (.recorded (.granted stamp), current.recover) ∧
      current.recover.pendingDispatch k = none ∧
      ∀ caller assignment proposed,
        let rows := project current.recover
        let reply := retryResult request.claimant stamp d caller assignment proposed
        rows.postgresResolve k caller assignment proposed = (reply, rows) ∧
        rows.sqliteResolve k caller assignment proposed = (reply, rows) := by
  have excluded := AuthorityHandoff.State.cached_route_fenced fenced history
  have prefixKept := AuthorityHandoff.State.authorized_reply_survives allowed (drain.trans history) later
  have le := (AuthorityPromotion.State.preserves_of_steps (AuthorityHandoff.State.refines drain)).1
  have advance : closed.authority.writer.epoch < fresh := by
    refine Nat.lt_of_le_of_ne ?_ fun same => excluded (same.symm ▸ later.1)
    exact (AuthorityPromotion.State.preserves_of_steps
      (AuthorityHandoff.State.refines history)).1.trans_eq later.1.2.symm
  refine ⟨excluded, Nat.lt_of_le_of_lt (allowed.1.2.trans_le le) advance, prefixKept, ?_⟩
  obtain ⟨prior, who, stamp, covered, first⟩ := terminal_origin seen
  have reached : Relation.ReflTransGen State.Step .empty prior.recover :=
    Journal.steps_of_append ([] : Log) prior
  have suffix : Relation.ReflTransGen State.Step
      (prior.recover.resolve k who stamp d).2 current.recover := by
    obtain ⟨tail, eq⟩ := covered.trans prefixKept
    rw [← eq]
    have bridge : Journal.recover (prior ++ [.resolve k who stamp d]) =
        (prior.recover.resolve k who stamp d).2 :=
      congrArg Prod.snd (Journal.commit_refines prior (.resolve k who stamp d))
    rw [← bridge]
    exact Journal.steps_of_append _ _
  obtain ⟨op, request, rfl, dispatch, terminal, winner, unique, replay, done', _⟩ :=
    committed_grant reached first suffix
  have write : (project prior.recover).GuardedWrite
      (project (prior.recover.resolve k request.claimant stamp d).2) k request.claimant stamp d := by
    rw [guarded_write_iff, ← resolve_orders_agree, and_self, sqlite_resolve_refines reached]
    rw [resolve_project reached] at first
    exact Prod.ext first rfl
  have recorded : prior.recover.records (k, op) = some ⟨request, .granted stamp⟩ := by
    have guarded := write.2.1
    obtain ⟨id, req, _, record, _, _⟩ := guarded
    have stored := State.records_survive_steps
      (Relation.ReflTransGen.head (State.Step.resolve prior.recover k request.claimant stamp d) suffix)
      (show prior.recover.records (k, id) = _ from record)
    obtain ⟨rfl, rfl⟩ := (unique id req).mp stored
    exact record
  refine ⟨prior, op, request, stamp, covered, record_origin recorded, dispatch, first,
    ?_, winner, replay, done', ?_⟩
  · simp [project, terminal, Authorized.Entry.observe]
  · intro caller assignment proposed
    exact (retry_after_write reached write suffix caller assignment proposed).2.2.2

/-- Eligibility alone is insufficient. Closing without protecting the
terminal read can leave the successor serving the same grant as pending. -/
public theorem unprotected_terminal_read :
    let key : Key := ⟨0, 1⟩
    let pending : Journal Unit Unit Unit := [.reserve key, .grant key () ⟨(), none, ()⟩]
    let resolved := pending ++ [.resolve key () 0 .succeeded]
    let reader : AuthorityHandoff.State (Journal.Command Unit Unit Unit) :=
      ⟨⟨⟨1, resolved⟩, pending, List.prefix_append _ _⟩, .draining⟩
    ∃ closed next,
      reader.CanAuthorize 1 resolved ∧ reader.Step closed ∧ closed.admission = .fenced ∧
      closed.Step next ∧
      next.CanAuthorize 2 pending ∧
      (project (Journal.recover resolved)).status key = .terminal .succeeded ∧
      (project pending.recover).status key = .pending ∧
      ((project pending.recover).resolve key () 0 .succeeded).1 = .committed := by
  intro key pending resolved reader
  let closed := reader.close pending ⟨rfl, List.prefix_rfl, reader.authority.covers⟩
  let next := closed.publish ⟨2, pending⟩ ⟨by decide, List.prefix_rfl⟩
  exact ⟨closed, next, ⟨⟨by decide, rfl⟩, rfl, reader.authority.covers, List.prefix_rfl⟩,
    .close reader rfl pending ⟨rfl, List.prefix_rfl, reader.authority.covers⟩, rfl,
    .publish closed rfl ⟨2, pending⟩ ⟨by decide, List.prefix_rfl⟩,
    ⟨⟨by decide, rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩, rfl, rfl, rfl⟩

end Hydra.Completion.GrantRecovery
