module

public import HydraQueue.NamedEvaluationMaterialization.Delivery
public import HydraQueue.NamedEvaluationMaterialization.PlacementSet
public import HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation
public import HydraQueue.NamedEvaluationMaterialization.Successor.VisitM
public import HydraCompletionApi.EvidencedCompletion
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraFoundationProof.WP
import all HydraQueue.NamedEvaluationMaterialization.Delivery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.EvidencedCompletion
import all HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation
import all HydraQueue.NamedEvaluationMaterialization.Successor.VisitM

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
private theorem resolve_initial {cut : Ledger} {i : Fin rule.placements.size}
    (selected : cut.pendingDispatch key = some (group i).initial) (j : Fin rule.placements.size) (outcome : Outcome) :
    (cut.resolve key (group j).call.request.claimant 0 outcome).1 = if j = i then .committed else .stale := by
  obtain ⟨pending, latest, _, record⟩ := GrantRecovery.State.pending_iff_record.mp selected
  simp only [Input.initial] at pending latest record
  by_cases same : j = i
  · subst j; simp [GrantRecovery.State.resolve, pending, GrantRecovery.State.currentRecord, latest, record, Authorized.State.resolve]
  · simp [GrantRecovery.State.resolve, pending, GrantRecovery.State.currentRecord, latest, record,
      same, Ne.symm (d.separate ok same).2.2.2]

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

/-- A late winner resumes the pinned policy exactly once with a failing
absence continuation, independently of the evidence used by standalone repair. -/
public theorem late {a : Ops IO α b} {original : IO (Original β)} {w : β} {s u v : World}
    (empty : a.discover s = .ok none u) (won : original u = .ok (.transferred w) v) :
    poll a original s = run a (throw (IO.userError "missing grouped successor transfer")) v := by
  unfold poll run
  rw [EIO.bind_of_ok _ empty]
  exact EIO.bind_of_ok _ won

/-- At the callback boundary passive completion can only request mirroring
of the same transfer. The adapter still owes the effects of each callback. -/
public theorem passive {a : Ops IO α false} (d : α) :
    a.complete d = (do a.repair d; a.afterDelivery (.mirror d)) := rfl

variable {a : Ops IO α b} {absent : IO Bool}

/-- A confirmed transfer either reused a ticket or accepted one while
active. Both paths completed repair and the authorized follow-up for that same discovered transfer. -/
public theorem confirmed {s t : World} (ok : run a absent s = .ok true t) :
    (∃ u, a.discover s = .ok none u ∧ absent u = .ok true t) ∨
    ∃ d u v, a.discover s = .ok (some d) u ∧
      (a.selected d u = .ok true v ∨
        ∃ w, a.selected d u = .ok false w ∧ a.active d = true ∧ a.accept d w = .ok true v) ∧
      a.complete d v = .ok () t := by
  apply Triple.of_ok ok; unfold run; set_option experimental.vcgen true in vcgen; all_goals try (exfalso; grind)
  · subst_vars; exact .inr ⟨_, _, _, ‹_›, .inl ‹_›, ‹_›⟩
  · simp only [Bool.not_eq_true] at *; subst_vars; exact .inr ⟨_, _, _, ‹_›, .inr ⟨_, ‹_›, ‹_›, ‹_›⟩, ‹_›⟩
  · subst_vars; cases Option.eq_none_iff_forall_ne_some.mpr ‹_›; exact .inl ⟨_, ‹_›, ‹_›⟩

/-- Without a ticket the inactive path returns at the read cut. -/
public theorem inactive {s u t : World} {d : α}
    (found : a.discover s = .ok (some d) u) (empty : a.selected d u = .ok false t) (stale : a.active d = false) :
    run a absent s = .ok false t := by
  apply Triple.ok_of; unfold run; set_option experimental.vcgen true in vcgen <;> simp_all

/-- With a ticket even a terminal transfer uses the repair path after the read. -/
public theorem retained {s u v t : World} {d : α}
    (found : a.discover s = .ok (some d) u) (seen : a.selected d u = .ok true v) (repaired : a.complete d v = .ok () t) :
    run a absent s = .ok true t := by
  apply Triple.ok_of; unfold run; set_option experimental.vcgen true in vcgen <;> simp_all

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
