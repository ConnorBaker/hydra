module

public import HydraWorker.WorkerDispatch
public import HydraWorkerLaws.WorkerDispatch.Grant
public import HydraCompletionApi.ResourceReservation
public import HydraAuthorityLaws.Execution.ExecutionSettlement
public import HydraFoundationProof.WP
import all HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraCompletionApi.Capacity
import all HydraAuthority.WorkerExecution

/-! Recovering an old grant and subsequently observing it as the current
held dispatch constrains the entire interval between those two reads. -/

namespace Hydra.Completion.GrantRecovery.State

variable {Op Claimant Work : Type*} [DecidableEq Op] [DecidableEq Claimant] [DecidableEq Work]
  {s t : State Op Claimant Work} {k : Key} {d : Dispatch Op Claimant Work}
  {r : Record Claimant Work}

omit [DecidableEq Op] [DecidableEq Claimant] [DecidableEq Work] in
private theorem pending_iff_record :
    s.pendingDispatch k = some d ↔ s.authority k = .pending (some d.assignment) ∧
      s.latest k = some d.operation ∧ ∃ expected, s.records (k, d.operation) =
        some ⟨⟨d.claimant, expected, d.descriptor⟩, .granted d.assignment⟩ := by
  constructor
  · intro current
    unfold pendingDispatch at current
    split at current
    · rename_i a op record auth latest
      split at current
      · rename_i win
        cases current
        refine ⟨auth, ?_⟩
        unfold currentRecord at latest
        split at latest
        · contradiction
        · rename_i h
          simp at latest
          obtain ⟨found, rfl⟩ := latest
          exact ⟨h, record.request.expected, by simp [found, ← win]⟩
      · contradiction
    · contradiction
  · rintro ⟨pending, latest, expected, stored⟩
    simp [pendingDispatch, currentRecord, pending, latest, stored]

private theorem current_before (step : Step s t)
    (known : s.records (k, d.operation) = some r)
    (current : t.pendingDispatch k = some d) : s.pendingDispatch k = some d := by
  obtain ⟨pending, latest, expected, win⟩ := pending_iff_record.mp current
  have saved := records_survive_steps (.single step) known
  suffices s.authority k = .pending (some d.assignment) ∧ s.latest k = some d.operation from
    pending_iff_record.mpr ⟨this.1, this.2, expected, known.trans (saved.symm.trans win)⟩
  cases step with
  | reserve key =>
    refine ⟨?_, latest⟩
    cases h : s.authority key with
    | unknown =>
      by_cases eq : k = key
      · subst key
        simp [State.reserve, Authorized.State.reserve, h] at pending
      · simpa [State.reserve, Authorized.State.reserve, h, eq] using pending
    | _ => simpa [State.reserve, Authorized.State.reserve, h] using pending
  | resolve key claimant assignment outcome =>
    unfold State.resolve at pending latest
    refine ⟨?_, by split at latest; exact latest; split at latest <;> exact latest⟩
    split at pending
    · exact pending
    · split at pending
      ·
        simp only [Prod.map, Authorized.State.resolve] at pending
        split at pending
        · exact pending
        · split at pending
          · by_cases same : k = key
            · subst key
              simp at pending
            · simpa [same] using pending
          · exact pending
        · split at pending <;> exact pending
      · exact pending
  | grant key op request =>
    cases h : s.records (key, op) with
    | some _ => simpa [grant, h] using And.intro pending latest
    | none =>
      have entry := authority_assign_entry s.authority key k request.expected
      simp only [grant, h, remember, Prod.map, id_eq, entry] at pending latest
      by_cases same : k = key
      · subst key
        cases issued : (s.authority.assign k request.expected).1 with
        | none => simpa [issued] using And.intro pending latest
        | some a =>
          simp [issued] at latest
          simp [← latest, h] at known
      · simpa [same, ite_apply] using And.intro pending latest

/-- Once this operation has a record, a later current dispatch for it
was already current. A competing grant cannot restore an old operation. -/
public theorem pending_of_later (path : Relation.ReflTransGen Step s t)
    (known : s.records (k, d.operation) = some r)
    (current : t.pendingDispatch k = some d) : s.pendingDispatch k = some d := by
  induction path with
  | refl => exact current
  | tail init step ih => exact ih (current_before step (records_survive_steps init known) current)

end Hydra.Completion.GrantRecovery.State

namespace Hydra.Controller.WorkerDispatch

open Completion ExecutionAuthority
open Completion.GrantRecovery (Dispatch)
open Relation (ReflTransGen)
open Hydra.WP

local notation "Ledger" => Completion.GrantRecovery.State UInt64 UInt64 String

variable {Context Principal Worker Work Resource : Type*}
  {p : Policy Context Principal Worker Work Resource}
  {first middle last : Ledger} {x y z : State Context}

/-- The three successful reads on the current-dispatch branch of the named
consumer. At any intermediate cut a read of the winning operation and its
record must return the recovered dispatch. This uses the old receipt, the
later current held dispatch, and two histories sharing the initial assignment.
No conclusion about permission at launch follows. -/
public theorem recovered_interval (store : ResourceReservation.Store)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) (g : Grant)
    (winner : Dispatch UInt64 UInt64 String)
    {s t a b u v : World}
    (recovered : recover store.authority call s = .ok (.granted g) t)
    (read : store.winnerWhileHeld g.handle.key g.handle.dispatch a = .ok (some winner) b)
    (dispatch : store.authority.dispatch g.handle.key u = .ok (some g.handle.dispatch) v)
    (lookup : ∀ answer, store.authority.lookupGrantReceipt call.key call.operation call.request s =
        .ok answer t → first.lookupGrantReceipt call.key call.operation call.request = answer)
    (joined : ∀ w, store.winnerWhileHeld g.handle.key g.handle.dispatch a = .ok (some w) b →
      middle.latest g.handle.key = some w.operation ∧
      ∃ expected, middle.records (g.handle.key, w.operation) =
        some ⟨⟨w.claimant, expected, w.descriptor⟩, .granted w.assignment⟩)
    (runnable : ∀ d, store.authority.dispatch g.handle.key u = .ok (some d) v →
      last.pendingDispatch g.handle.key = some d ∧
      (g.handle.key, d.assignment) ∈ z.reservation.held)
    (earlier : ReflTransGen GrantRecovery.State.Step first middle)
    (later : ReflTransGen GrantRecovery.State.Step middle last)
    (same : (x.authority g.handle.key).assignment = (first.authority g.handle.key).assignment)
    (before : ReflTransGen (Step p) x y) (after : ReflTransGen (Step p) y z) :
    winner = g.handle.dispatch ∧
    middle.pendingDispatch g.handle.key = some g.handle.dispatch ∧
    (g.handle.key, g.handle.dispatch.assignment) ∈ y.reservation.held := by
  obtain ⟨assignment, receipt, handle⟩ := (recover_iff ..).mp recovered
  obtain ⟨current, held⟩ := runnable _ dispatch
  have known : first.records (g.handle.key, g.handle.dispatch.operation) ≠ none := by
    rw [handle]
    intro missing
    have absent := (first.lookupGrantReceipt_eq_none_iff call.key call.operation call.request).mpr missing
    cases absent.symm.trans (lookup _ receipt)
  obtain ⟨_, stored⟩ := Option.ne_none_iff_exists'.mp known
  have atRead := GrantRecovery.State.pending_of_later later
    (GrantRecovery.State.records_survive_steps earlier stored) current
  have atStart := GrantRecovery.State.pending_of_later earlier stored atRead
  refine ⟨?_, atRead, ?_⟩
  · obtain ⟨_, latest, expected, record⟩ := GrantRecovery.State.pending_iff_record.mp atRead
    obtain ⟨op, _, win⟩ := joined _ read
    rw [Option.some.inj (op.symm.trans latest), record] at win
    cases winner
    simp_all only [Option.some.injEq, Semantics.WithReceipts.Record.mk.injEq,
      GrantRecovery.Request.mk.injEq, GrantRecovery.Receipt.granted.injEq]
  · by_contra gone
    apply no_regrant p (g.handle.key, g.handle.dispatch.assignment) _ before gone after held
    exact same.trans (by rw [first.pending_dispatch_authority _ atStart]; rfl)

/-- Without alignment, a grant ledger can already show the dispatch
while the execution history is still one grant behind. The hold at the
end then says nothing about the earlier cut, even with safe accounting. -/
public theorem lagging_assignment :
    let k : Key := ⟨101, 7⟩
    let request : GrantRecovery.Request UInt64 String := ⟨9, none, "out"⟩
    let d : Dispatch UInt64 UInt64 String := ⟨42, 9, 0, "out"⟩
    let pending : Ledger := GrantRecovery.State.empty.reserve k
    let granted := (pending.grant k d.operation request).2
    let policy : Policy Unit UInt64 UInt64 String Unit :=
      ⟨fun _ => (9, "out"), fun _ => 9, fun _ _ _ => True, fun _ _ _ => True,
       fun _ _ _ => True, fun _ _ => 1, fun _ _ => 1⟩
    let early : State Unit := ⟨⟨∅, ()⟩, pending.authority, fun _ => .settled⟩
    let attempt := (k, d.assignment)
    let late := early.install attempt none
    granted.lookupGrantReceipt k d.operation request = some (.recorded (.granted d.assignment)) ∧
      granted.pendingDispatch k = some d ∧ Safe policy early ∧ Step policy early late ∧
      (early.authority k).assignment ≠ (granted.authority k).assignment ∧
      attempt ∉ early.reservation.held ∧ attempt ∈ late.reservation.held := by
  intro k request d pending granted policy early attempt late
  refine ⟨rfl, rfl, ⟨?_, ?_⟩, .grant _ _ _ rfl ?_, by decide +revert,
    by simp [early], Finset.mem_insert_self ..⟩
  · intro r
    simp [early, Capacity.load, policy]
  · intro a
    simp [early, WorkerExecution.Phase.holds]
  · apply (Admissible.iff ..).mpr
    exact ⟨by simp [early], trivial, trivial, by intro r; simp [early, Capacity.load, policy]⟩

end Hydra.Controller.WorkerDispatch
