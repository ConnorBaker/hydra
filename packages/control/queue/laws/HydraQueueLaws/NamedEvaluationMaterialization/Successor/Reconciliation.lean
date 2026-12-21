module

public import HydraQueue.NamedEvaluationMaterialization.Delivery
public import HydraQueue.NamedEvaluationMaterialization.PlacementSet
public import HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation
public import HydraQueue.NamedEvaluationMaterialization.Successor.VisitM
public import HydraCompletionApi.EvidencedCompletion
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraFoundationProof.WP
public import Cslib.Foundations.Control.Monad.IsMonadHom
import all HydraQueue.NamedEvaluationMaterialization.Delivery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.EvidencedCompletion
import all HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation
import all HydraQueue.NamedEvaluationMaterialization.Successor.VisitM

namespace Hydra.Controller.NamedEvaluationMaterialization.Delivery

namespace Repair

end Repair

end Hydra.Controller.NamedEvaluationMaterialization.Delivery

/-! ### Placement set resolution laws -/

namespace Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery

open Hydra.Completion
open RealizationHandoff (SelectedIntent)

local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Dispatch" => GrantRecovery.Dispatch UInt64 UInt64 String

variable {rule : Rule} {limits : Array ResourceReservation.Limit} {expected retained : SelectedIntent} {key : Key}
  {group : Fin rule.placements.size → Input} (d : Discovery rule limits expected retained) (ok : d.inputs key = .ok group)

/-- First-assignment dispatch supplied to the worker for one alternative. -/
public def Input.initial (row : Input) : Dispatch :=
  ⟨row.call.operation, row.call.request.claimant, 0, row.call.request.descriptor⟩

include ok in
/-- Exactly the selected index can commit at this pending comparison. The
guard compares claimant and assignment. Distinct claimants are essential. -/
public theorem resolve_initial {cut : Ledger} {i : Fin rule.placements.size}
    (selected : cut.pendingDispatch key = some (group i).initial) (j : Fin rule.placements.size) (outcome : Outcome) :
    (cut.resolve key (group j).call.request.claimant 0 outcome).1 = if j = i then .committed else .stale := by
  have pending := cut.pending_dispatch_authority key selected
  unfold GrantRecovery.State.pendingDispatch at selected; rw [pending] at selected
  cases current : cut.currentRecord key with
  | none => simp [current] at selected
  | some pair =>
    simp only [current, Input.initial] at selected pending
    split at selected <;> try contradiction
    rename_i granted; have owner := congrArg (Option.map (·.claimant)) selected; simp only [Option.map_some, Option.some.injEq] at owner
    by_cases same : j = i
    · subst j; simp [GrantRecovery.State.resolve, pending, current, granted, owner, Authorized.State.resolve]
    · simp [GrantRecovery.State.resolve, pending, current, granted, owner, same, Ne.symm (d.separate ok same).2.2.2]

include ok in
/-- A fresh replacement of this pending dispatch wins assignment one,
even if it reuses the claimant and descriptor. The exact first operation
continues to replay assignment zero but can no longer resolve anything. -/
public theorem replaced {cut : Ledger} {i : Fin rule.placements.size}
    (selected : cut.pendingDispatch key = some (group i).initial)
    (recorded : cut.records (key, (group i).call.operation) = some ⟨(group i).call.request, .granted 0⟩)
    (operation : UInt64) (fresh : cut.records (key, operation) = none) (who : UInt64) (descriptor : String) :
    let replacement : GrantRecovery.Request UInt64 String := ⟨who, some 0, descriptor⟩
    let next := cut.grant key operation replacement
    (∀ outcome, (cut.resolve key (group i).call.request.claimant 0 outcome).1 = .committed) ∧
    next.1 = .recorded (.granted 1) ∧ next.2.pendingDispatch key = some ⟨operation, who, 1, descriptor⟩ ∧
    ∀ last, Relation.ReflTransGen GrantRecovery.State.Step next.2 last →
      ∀ outcome, last.grant key (group i).call.operation (group i).call.request = (.recorded (.granted 0), last) ∧
        last.resolve key (group i).call.request.claimant 0 outcome = (.stale, last) := by
  intro request next
  have pending : cut.authority key = .pending (some 0) := cut.pending_dispatch_authority key selected
  have won : (cut.authority.assign key request.expected).1 = some 1 := by simp [request, Authorized.State.assign, pending]
  have dispatch := cut.fresh_grant_dispatch key operation request 1 fresh won
  refine ⟨fun outcome => by simpa using d.resolve_initial ok selected i outcome,
    by simp [next, GrantRecovery.State.grant, fresh, GrantRecovery.State.remember, won], dispatch, fun last steps outcome => ?_⟩
  have distinct : (group i).call.operation ≠ operation := fun same => by rw [same, fresh] at recorded; contradiction
  exact GrantRecovery.State.replay_superseded steps key _ _ outcome
    (by simp [next, GrantRecovery.State.grant, fresh, GrantRecovery.State.remember, Semantics.WithReceipts.updateKey, distinct, recorded])
    (newer := 1) (by rw [next.2.pending_dispatch_authority key dispatch]; rfl) (by decide)

end Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery

/-! ### Successor reconciliation laws -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation

open Hydra.WP Std.WP

/-- A confirmed transfer either reused a ticket or accepted one while
active. Both paths completed repair for that same discovered transfer. -/
public theorem confirmed {a : Actions α} {s t : World} (ok : run a s = .ok true t) :
    (∃ u, a.discover s = .ok none u ∧ a.ordinary u = .ok true t) ∨
    ∃ d u v, a.discover s = .ok (some d) u ∧
      (a.selected d u = .ok true v ∨
        ∃ w, a.selected d u = .ok false w ∧ a.active d = true ∧ a.accept d w = .ok true v) ∧
      a.repair d v = .ok () t := by
  apply Triple.of_ok ok; unfold run runM; set_option experimental.vcgen true in vcgen; all_goals try (exfalso; grind)
  · subst_vars; exact .inr ⟨_, _, _, ‹_›, .inl ‹_›, ‹_›⟩
  · simp only [Bool.not_eq_true] at *; subst_vars; exact .inr ⟨_, _, _, ‹_›, .inr ⟨_, ‹_›, ‹_›, ‹_›⟩, ‹_›⟩
  · subst_vars; cases Option.eq_none_iff_forall_ne_some.mpr ‹_›; exact .inl ⟨_, ‹_›, ‹_›⟩

/-- Without a ticket the inactive path returns at the read cut. -/
public theorem inactive {a : Actions α} {s u t : World} {d : α}
    (found : a.discover s = .ok (some d) u) (empty : a.selected d u = .ok false t) (stale : a.active d = false) :
    run a s = .ok false t := by
  apply Triple.ok_of; unfold run runM; set_option experimental.vcgen true in vcgen <;> simp_all

/-- With a ticket even a terminal transfer uses only repair after the read. -/
public theorem retained {a : Actions α} {s u v t : World} {d : α}
    (found : a.discover s = .ok (some d) u) (seen : a.selected d u = .ok true v) (repaired : a.repair d v = .ok () t) :
    run a s = .ok true t := by
  apply Triple.ok_of; unfold run runM; set_option experimental.vcgen true in vcgen <;> simp_all

/-- Pure trace events for `Reconciliation.runM`. -/
public inductive TraceEvent (α : Type) where
  | discover | ordinary | selected (transfer : α) | accept (transfer : α) | repair (transfer : α)
  deriving DecidableEq, Repr

/-- Pure execution trace for `Reconciliation.runM`. -/
public abbrev Trace (α : Type) := List (TraceEvent α)

/-- Pure `StateT Trace Id` instance recording each reconciliation callback. -/
@[expose] public def traceOps {α : Type} (discover : Option α) (ordinary : Bool) (selected active accept : α → Bool) :
    Ops (StateT (Trace α) Id) α where
  discover := fun tr => (discover, tr ++ [.discover]); ordinary := fun tr => (ordinary, tr ++ [.ordinary])
  selected := fun d tr => (selected d, tr ++ [.selected d]); active := active
  accept := fun d tr => (accept d, tr ++ [.accept d]); repair := fun d tr => ((), tr ++ [.repair d])

end Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation

/-! ### Visit and poll laws -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Successor

open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Invert a successful `visitM` returning `.matched result` in `EIO`. -/
public theorem visitM_ok_matched
    {ε Recovered Store Admission Error Matched : Type} {Confirmed : Recovered → Type}
    {ops : VisitOps (EIO ε) Recovered Store Admission Error Matched Confirmed} {result : Matched} {s t : World}
    (ok : visitM ops s = .ok (.matched result) t) :
    ∃ rec store admission confirmed a b d f,
      ops.recover s = .ok (some rec) a ∧ ops.reopen rec a = .ok store b ∧ ops.begin store rec b = .ok (some admission) d ∧
      ops.compare rec d = .ok (.ok (some confirmed)) f ∧ ops.dispatched store rec f = .ok true t ∧
      result = ops.finish rec admission confirmed := by
  unfold visitM at ok
  obtain ⟨_ | rec, a, hrec, rest⟩ := EIO.bind_ok ok; · cases (EIO.pure_ok rest).1
  obtain ⟨store, b, hreopen, rest⟩ := EIO.bind_ok rest
  obtain ⟨_ | adm, d, hbegin, rest⟩ := EIO.bind_ok rest; · cases (EIO.pure_ok rest).1
  obtain ⟨_ | _ | conf, f, hcmp, rest⟩ := EIO.bind_ok rest <;> try cases (EIO.pure_ok rest).1
  obtain ⟨_ | _, g, hdisp, done⟩ := EIO.bind_ok rest; · cases (EIO.pure_ok done).1
  obtain ⟨hm, rfl⟩ := EIO.pure_ok done
  exact ⟨rec, store, adm, conf, a, b, d, f, hrec, hreopen, hbegin, hcmp, hdisp, (VisitResult.matched.inj hm).symm⟩

/-- Invert any successful `pollM` in `EIO` into its four outcome branches. -/
public theorem pollM_ok {ε Discovery Visit : Type} {ops : PollOps (EIO ε) Discovery Visit}
    {result : PollResult Visit} {s t : World} (ok : pollM ops s = .ok result t) :
    match result with
    | .ordinary => ops.discover s = .ok none t
    | .repaired => ∃ d a b, ops.discover s = .ok (some d) a ∧ ops.ticket d a = .ok true b ∧ ops.repair d b = .ok () t
    | .inactive => ∃ d a, ops.discover s = .ok (some d) a ∧ ops.ticket d a = .ok false t ∧ ops.active d = false
    | .visited v => ∃ d a b, ops.discover s = .ok (some d) a ∧
        ops.ticket d a = .ok false b ∧ ops.active d = true ∧ ops.visit d b = .ok v t := by
  apply Triple.of_ok ok; unfold pollM; vcgen <;> subst_vars <;> dsimp only
  · exact ⟨_, _, _, ‹_›, ‹_›, ‹_›⟩
  · exact ⟨_, _, ‹_›, by simp_all, by grind⟩
  · refine ⟨_, _, _, ‹_›, ?_, by grind, ‹_›⟩; simp_all
  · cases Option.eq_none_iff_forall_ne_some.mpr ‹_›; exact ‹_›

end

end Hydra.Controller.NamedEvaluationMaterialization.Successor
