module

public import HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery
public import HydraRegistryShardSQLite.Delegation
public import HydraRegistryShards.ShardAuthority.Materialize
public import HydraFoundationProof.WP
import all HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery
import all HydraEvaluationLaws.Execution.ShardReportIdentity
import all HydraRegistryShardSQLite.Registry
import all HydraRegistryShardSQLite.Delegation
import all HydraEvaluationShards.ShardAuthority.Registry
import all HydraRegistryShards.ShardAuthority.Materialize
import Std.Data.HashSet.Lemmas
import Batteries.Lean.LawfulMonad

/-! Relate the installed dynamic SQLite root and a successful joint
checkpoint read to the typed interpretation, and recover the realization
attempt for a protected first citation. -/

namespace Hydra.Controller.ShardAuthority.SQLite

open Delegation.Joint Hydra.WP
open scoped Hydra.WP
set_option experimental.vcgen true

variable {exe db : System.FilePath} {pin : Ledger.Roster} {s t u v : World}

private theorem distinct_before {seen : Std.HashSet ReceiptKey} {before after : List Ledger.Committed}
    {row : Ledger.Committed} (valid : distinctKeys seen (before ++ row :: after) = true) :
    receiptKey row ∉ seen ∧ ∀ prior ∈ before, receiptKey row ≠ receiptKey prior := by
  induction before generalizing seen with
  | nil => simp only [List.nil_append, distinctKeys] at valid; split at valid <;> simp_all
  | cons prior rest ih =>
    simp only [List.cons_append, distinctKeys] at valid; split at valid; · contradiction
    obtain ⟨absent, earlier⟩ := ih valid; simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or] at absent
    exact ⟨absent.2, fun x mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ Ne.symm absent.1) (earlier x)⟩

private theorem fenced_before {live : Assignments} {before after : List Ledger.Committed}
    {r first : Ledger.Report} (valid : fenced live (before ++ .report r first :: after) = true) :
    (before.foldl updateAssignment live)[r.shard]? = some r.assignment := by
  induction before generalizing live with
  | nil => simp [fenced] at valid; exact valid.1
  | cons prior rest ih => simp only [List.cons_append, fenced] at valid; split at valid <;> simp_all

private theorem address_ne_of_receiptKey {r other : Ledger.Report} {a₁ a₂ : Ledger.Report}
    (h : receiptKey (.report r a₁) ≠ receiptKey (.report other a₂)) :
    (ReportRefinement.cite r).address ≠ (ReportRefinement.cite other).address := fun eq => h (by
  simpa [receiptKey, ReportRefinement.cite, Hydra.Evaluation.ShardReportIdentity.Report.address, and_assoc] using eq)

/-- Ordered reads on a fixed partition preserve the original peers and
check the submitting assignment at each position. A replacement may
return the first producer's citation. Order completeness, command policy
and the authenticity of the worker identities remain provider obligations. -/
private theorem static_history {parent : Parent} {scopes : Array Obligation} {view : Checkpoint}
    (heard : readStaticCheckpoint exe db parent scopes s = .ok view t) :
    view.frontier.parent = parent ∧ view.frontier.peers.toList.Perm scopes.toList ∧
    (∀ before op cmd reply after,
      view.history.toList = before ++ .command op cmd reply :: after →
      ∀ prior answer, Ledger.Committed.command op prior answer ∉ before) ∧
    ∀ before submitted first after,
      view.history.toList = before ++ .report submitted first :: after →
      submitted.parent = parent ∧ first.parent = parent ∧
      assignedAt before submitted.shard = some submitted.assignment ∧
      ∀ other answer, Ledger.Committed.report other answer ∈ before →
        (ReportRefinement.cite submitted).address ≠ (ReportRefinement.cite other).address := by
  cases normalized : initialPartition scopes with
  | none => apply False.elim <| Triple.of_ok heard ?_; unfold readStaticCheckpoint; simp [normalized]; vcgen
  | some canonical =>
    have accepted : view.frontier.matchesInitial parent canonical ∧ distinctKeys {} view.history.toList = true ∧
        fenced {} view.history.toList = true ∧ view.canonical.all (fun r => decide (r.parent = parent)) = true ∧
        view.history.all (fun | .command .. => true | .report submitted first => decide (submitted.parent = parent ∧ first.parent = parent)) = true := by
      apply Triple.of_ok heard; unfold readStaticCheckpoint; simp only [normalized]; vcgen; all_goals grind
    obtain ⟨binding, keys, guard, _, rows⟩ := accepted; obtain ⟨same, peers⟩ := (Ledger.Snapshot.matchesInitial_iff normalized).mp binding
    refine ⟨same, peers, fun before op cmd reply after order _ _ mem => by rw [order] at keys; exact (distinct_before keys).2 _ mem rfl, fun before r first after order => ?_⟩
    rw [order] at keys guard
    have parents := (Array.all_eq_true_iff_forall_mem.mp rows) _ (Array.mem_toList_iff.mp (order ▸ List.mem_append_right _ List.mem_cons_self))
    simp only [decide_eq_true_eq] at parents
    exact ⟨parents.1, parents.2, fenced_before guard, fun _ _ mem => address_ne_of_receiptKey ((distinct_before keys).2 _ mem)⟩

/-- The retained initial peers and the request present the same starting
frontier even if the caller enumerated the peers in a different order. -/
private theorem static_frontier {view : Checkpoint} {parent : Parent} {scopes : Array Obligation}
    (heard : readStaticCheckpoint exe db parent scopes s = .ok view t) :
    (scopes.toList.map Ledger.Obligation.id).Nodup ∧ peerFrontier view.frontier.peers = peerFrontier scopes := by
  cases normalized : initialPartition scopes with
  | none => apply False.elim <| Triple.of_ok heard ?_; unfold readStaticCheckpoint; simp [normalized]; vcgen
  | some canonical =>
    obtain ⟨perm, unique, _⟩ := initialPartition_exact normalized; have d := (perm.map _).nodup_iff.mp unique
    exact ⟨d, peer_permutation d (static_history heard).2.1⟩

/-- Connect two actual reads across a protected handoff. The caller can
reorder the static peers. The served order must extend the protected prefix,
and the same interpretation must justify its checked effects. -/
public theorem static_recovery {earlier later : Checkpoint} {c : Delegation.Config} {before after : Array Obligation}
    {initial final : Hydra.AuthorityPromotion.State Ledger.Committed} {epoch : Nat} {otherExe otherDb : System.FilePath}
    (original : readStaticCheckpoint exe db c.parent before s = .ok earlier t) (covered : earlier.history.toList <+: initial.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step initial final)
    (returned : readStaticCheckpoint otherExe otherDb c.parent after u = .ok later v) (same : before.toList.Perm after.toList)
    (served : final.CanServe epoch later.history.toList) (checked : CheckedFrom c (peerFrontier after) later.history.toList) :
    earlier.history.toList <+: later.history.toList ∧
    Delegation.Progress c (restoreFrom c (peerFrontier earlier.frontier.peers) earlier.history.toList)
      (restoreFrom c (peerFrontier later.frontier.peers) later.history.toList) ∧
    (restoreFrom c (peerFrontier after) later.history.toList).1.accounted c.policy.denote = (children after).names c.policy.denote ∧
    (restoreFrom c (peerFrontier after) later.history.toList).2.Valid := by
  obtain ⟨distinct, peers⟩ := static_frontier returned
  rw [(static_frontier original).2, peers, peer_permutation distinct same]
  have kept := covered.trans (Hydra.AuthorityPromotion.State.served_prefix_of_steps steps served)
  obtain ⟨progress, accounted, valid⟩ := checked.recovery kept
  exact ⟨kept, progress, accounted.trans (peer_accounted _ _), valid⟩

end Hydra.Controller.ShardAuthority.SQLite

namespace Hydra.Controller.ShardAuthority.Materialize

open Hydra.Evaluator Delegation Delegation.Joint Hydra.WP Std.WP
set_option experimental.vcgen true

local notation "Row" => Ledger.Committed

/-- The binding passed to the realization registry, including the first
producer, its epoch and ordinal inside the encoded report. -/
@[expose] public def citation (attempt : Journal.Attempt) (canonical : Ledger.Report)
    (selection : String) : SelectedIntent :=
  ⟨⟨attempt, canonical.name, selection⟩, canonical.ordinal, (Lean.toJson canonical).compress.toUTF8⟩

end Hydra.Controller.ShardAuthority.Materialize
