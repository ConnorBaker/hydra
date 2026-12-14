module

public import HydraAuthority.AuthorityHandoff
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraAuthority.AuthorityHandoff
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraAuthority.AuthorityPromotion

namespace Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.AuthorityHandoff (State)
open Hydra.Agent.Control (DispatchHandle)
variable {E : Type} {view : List E → Ledger} {xs ys snapshot : List E}

private theorem extend
    (valid : ∀ l e, l ++ [e] <+: snapshot → Relation.ReflTransGen Step (view l) (view (l ++ [e])))
    (earlier : xs <+: ys) (later : ys <+: snapshot) :
    Relation.ReflTransGen Step (view xs) (view ys) := by
  obtain ⟨rest, rfl⟩ := earlier
  induction rest using List.reverseRecOn with
  | nil => simp; exact .refl
  | append_singleton rest e ih =>
    rw [← List.append_assoc] at later ⊢
    exact (ih ((List.prefix_append _ _).trans later)).trans (valid _ e later)

/-- A protected dispatch may be resolved by a successor. Interpret each
entry on the final served prefix by zero or more decision transitions.
The entry at the admitted writer must project to the state of the positive
guard and be covered by a later protected cut, even if no reply arrives.
Epoch assertions concern admission at the indicated cuts only. -/
public theorem served_after_handoff
    {first writer cut reader : State E} {e₁ e₂ e₃ : Nat} {dispatch : List E}
    {entry : E} {h : DispatchHandle} {bytes : ByteArray}
    (allowed : first.CanAuthorize e₁ dispatch)
    (pending : (view dispatch).authority.pendingDispatch h.key = some h.dispatch)
    (before : Relation.ReflTransGen State.Step (first.authorize e₁ dispatch allowed) writer)
    (admitted : writer.CanUse e₂)
    (recorded : view (writer.authority.writer.observation ++ [entry]) =
      ((view writer.authority.writer.observation).resolve h.key h.dispatch.claimant
        h.dispatch.assignment (.succeeded bytes)).2)
    (positive : ((view writer.authority.writer.observation).resolve h.key h.dispatch.claimant
        h.dispatch.assignment (.succeeded bytes)).1 = .committed ∨
      ((view writer.authority.writer.observation).resolve h.key h.dispatch.claimant
        h.dispatch.assignment (.succeeded bytes)).1 = .alreadyCommitted)
    (protectedByCut : Relation.ReflTransGen State.Step
      { writer with authority := writer.authority.append e₂ [entry] } cut)
    (covers : writer.authority.writer.observation ++ [entry] <+: cut.authority.protectedLog)
    (after : Relation.ReflTransGen State.Step cut reader)
    (observed : reader.CanAuthorize e₃ snapshot)
    (valid : ∀ l e, l ++ [e] <+: snapshot → Relation.ReflTransGen Step (view l) (view (l ++ [e]))) :
    completed (view snapshot) h.key = some (.completed h (.succeeded bytes)) ∧
    (view snapshot).read h.key = .terminal (.succeeded bytes) ∧
    (view snapshot).resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) =
      (.alreadyCommitted, view snapshot) ∧
    e₁ ≤ e₂ ∧ e₂ ≤ e₃ ∧
    (e₁ < e₂ → ¬ writer.CanUse e₁) ∧
    (e₁ < e₃ → ¬ reader.CanUse e₁) ∧
    (e₂ < e₃ → ¬ reader.CanUse e₂) := by
  have full : writer.CanAuthorize e₂ writer.authority.writer.observation :=
    ⟨admitted, admitted.2, writer.authority.covers, List.prefix_rfl⟩
  have previous := State.authorized_reply_survives allowed before full
  have next := covers.trans (AuthorityPromotion.State.served_prefix_of_steps (State.refines after) observed.2)
  have suffix := extend valid next List.prefix_rfl
  rw [recorded] at suffix
  obtain ⟨a, b, c⟩ := confirmed (h := h) pending
    (extend valid previous ((List.prefix_append _ _).trans next)) positive suffix
  have le := (AuthorityPromotion.State.preserves_of_steps (State.refines
    ((protectedByCut.head (.append writer e₂ [entry] admitted)).trans after))).1
  have prior := (AuthorityPromotion.State.preserves_of_steps (State.refines before)).1
  change first.authority.writer.epoch ≤ _ at prior
  have start : e₁ ≤ e₂ := allowed.1.2 ▸ admitted.2 ▸ prior
  have finish : e₂ ≤ e₃ := admitted.2 ▸ observed.1.2 ▸ le
  exact ⟨a, b, c, start, finish,
    fun lt stale => (Nat.ne_of_lt lt) (stale.2.trans admitted.2.symm),
    fun lt stale => (Nat.ne_of_lt lt) (stale.2.trans observed.1.2.symm),
    fun lt stale => (Nat.ne_of_lt lt) (stale.2.trans observed.1.2.symm)⟩

/-- One entry beyond a pending checkpoint commits locally. If no reply
protected that entry, a legal handoff can omit it and still serve pending.
The successor cannot authorize a new reply under the old epoch. A reply
authorized earlier can still arrive. -/
public theorem uncovered_resolution (bytes : ByteArray) :
    let key : Completion.Key := ⟨1, 0⟩
    let initial := (Completion.Evidenced.State.empty : Ledger).reserve key
    let pending := (initial.grant key 14 ⟨4, none, "A"⟩).2
    let result := pending.resolve key 4 0 (.succeeded bytes)
    let view : List Unit → Ledger := fun xs => if xs.isEmpty then pending else result.2
    let writer : State Unit := ⟨⟨⟨1, []⟩, [], List.prefix_rfl⟩, .draining⟩
    let committed : State Unit := { writer with authority := writer.authority.append 1 [()] }
    let reader : State Unit := ⟨⟨⟨2, []⟩, [], List.prefix_rfl⟩, .serving⟩
    writer.CanAuthorize 1 [] ∧ pending.authority.pendingDispatch key = some ⟨14, 4, 0, "A"⟩ ∧
      State.Step writer committed ∧ result.1 = .committed ∧
      (view committed.authority.writer.observation).read key = .terminal (.succeeded bytes) ∧
      Relation.ReflTransGen State.Step committed reader ∧
      reader.CanAuthorize 2 [] ∧ (view []).read key = .pending ∧ ¬ reader.CanUse 1 := by
  intro key initial pending result view writer committed reader
  have admitted : writer.CanUse 1 := ⟨by decide, rfl⟩
  have cut : committed.authority.CanServe 1 [] := ⟨rfl, List.prefix_rfl, List.nil_prefix⟩
  refine ⟨⟨admitted, rfl, List.prefix_rfl, List.prefix_rfl⟩, rfl, .append writer 1 [()] admitted, rfl, rfl, ?_,
    ⟨⟨by decide, rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩, rfl, fun use => ?_⟩
  · exact (.single (.close committed rfl [] cut) : Relation.ReflTransGen State.Step _ _).tail
      (.publish _ rfl ⟨2, []⟩ ⟨(by decide : 1 < 2), List.prefix_rfl⟩)
  · exact (by decide : (1 : Nat) ≠ 2) use.2

end Hydra.Agent.ExecutionAuthority.CompletionHistory
