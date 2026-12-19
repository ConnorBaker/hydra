module

public import HydraRegistryShardSQLiteLaws.ShardAuthority.SQLite
public import HydraRegistryShards.ShardAuthority.Materialize
import all HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery
import all HydraRegistryShards.ShardAuthority.Materialize
import all HydraEvaluationShards.ShardAuthority.Registry
import all HydraEvaluationLaws.Execution.ShardReportIdentity
import HydraFoundationProof.WP
import Batteries.Lean.LawfulMonad

/-! Recover the realization attempt for a protected first citation.
The report inventory and the realization registry are separate providers. -/

namespace Hydra.Controller.ShardAuthority.Materialize

open Hydra.Evaluator
open Delegation Delegation.Joint
open scoped Hydra.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Row" => Ledger.Committed

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Token} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u =>
      rw [Hydra.WP.EIO.bind_of_ok _ hx] at h
      exact ⟨a, u, rfl, h⟩
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ hx] at h
      cases h
  · rintro ⟨a, u, hx, hk⟩
    exact (Hydra.WP.EIO.bind_of_ok _ hx).trans hk

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

private theorem visited {α β : Type} {f : α → IO β} {xs : Array α} {ys : Array β}
    {x : α} {s t : Token} (mem : x ∈ xs) (done : xs.mapM f s = .ok ys t) :
    ∃ y ∈ ys, ∃ u v, f x u = .ok y v := by
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp (Array.mem_toList_iff.mpr mem)
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp, split, List.mapM_append,
    List.mapM_cons] at done
  obtain ⟨_, _, traversed, array⟩ := io_bind_ok.mp done
  obtain ⟨left, _, _, tail⟩ := io_bind_ok.mp traversed
  obtain ⟨_, _, rest, joined⟩ := io_bind_ok.mp tail
  obtain ⟨y, _, issued, suffix⟩ := io_bind_ok.mp rest
  obtain ⟨right, _, _, found⟩ := io_bind_ok.mp suffix
  obtain ⟨hf, _⟩ := eio_pure_ok found
  cases hf
  obtain ⟨hj, _⟩ := eio_pure_ok joined
  cases hj
  obtain ⟨ha, _⟩ := eio_pure_ok array
  cases ha
  exact ⟨y, by simp, _, _, issued⟩

variable {attempt : Journal.Attempt} {canonical : Ledger.Report}
    {job : Iets.Job} {select : Select} {selection : String} {registry : RegistrationRegistry}

/-- The binding passed to the realization registry, including the first
producer, its epoch and ordinal inside the encoded report. -/
@[expose] public def citation (attempt : Journal.Attempt) (canonical : Ledger.Report)
    (selection : String) : SelectedIntent :=
  ⟨⟨attempt, canonical.name, selection⟩, canonical.ordinal, (Lean.toJson canonical).compress.toUTF8⟩

private theorem selected {s t : Token} {item : Materialized}
    (parent : canonical.parent.id = parentId attempt)
    (decoded : Report.job canonical = .ok job)
    (required : selection ∈ select canonical.name job)
    (done : register registry attempt select canonical s = .ok item t) :
    item.canonical = canonical ∧ ∃ registrations reply u v,
      item.registrations = .ok registrations ∧
      (citation attempt canonical selection, reply) ∈ registrations ∧
      (registry.ensure (citation attempt canonical selection)).toBaseIO u = ⟨reply, v⟩ := by
  have make : intentFor attempt canonical =
      fun value => (pure (citation attempt canonical value) : Except String SelectedIntent) := by
    funext value
    simp [intentFor, parent, citation]
  unfold register at done
  simp only [decoded, make, Array.mapM_pure] at done
  obtain ⟨xs, _, mapped, last⟩ := io_bind_ok.mp done
  obtain ⟨hl, rfl⟩ := eio_pure_ok last
  cases hl
  obtain ⟨⟨_, reply⟩, found, u, v, called⟩ := visited
    (Array.mem_map.mpr ⟨selection, required, rfl⟩) mapped
  obtain ⟨result, w, ensured, ret⟩ := io_bind_ok.mp called
  obtain ⟨hr, rfl⟩ := eio_pure_ok ret
  cases hr
  cases reply with
  | ok ans =>
    refine ⟨rfl, _, .ok ans, u, w, rfl, found, Hydra.WP.EIO.toBaseIO_eq_ok.mpr ?_⟩
    apply Hydra.WP.Triple.of_ok ensured
    vcgen
    all_goals grind
  | error err =>
    refine ⟨rfl, _, .error err, u, w, rfl, found, Hydra.WP.EIO.toBaseIO_eq_error.mpr ?_⟩
    apply Hydra.WP.Triple.of_ok ensured
    vcgen
    all_goals grind

/-- Reconciliation includes the result of the actual registration call
for this report and selection. Even a successful outer IO action can
return an uncertain or conflicting individual registration. -/
@[expose] public def Attempted (registry : RegistrationRegistry) (attempt : Journal.Attempt)
    (canonical : Ledger.Report) (selection : String) (items : Array Materialized) : Prop :=
  ∃ item ∈ items, item.canonical = canonical ∧ ∃ registrations reply u v,
    item.registrations = .ok registrations ∧
    (citation attempt canonical selection, reply) ∈ registrations ∧
    (registry.ensure (citation attempt canonical selection)).toBaseIO u = ⟨reply, v⟩

variable {authority : Ledger.Registry} {items : Array Materialized} {s t u : Token}

/-- Follow both traversals in the controller, including unrelated reports
and selections before and after the requested one. -/
public theorem reconcile_selected {rows : Array Ledger.Report}
    (parent : canonical.parent.id = parentId attempt)
    (decoded : Report.job canonical = .ok job)
    (required : selection ∈ select canonical.name job)
    (read : authority.reports (parentId attempt) s = .ok (some rows) u)
    (included : canonical ∈ rows)
    (done : reconcile authority registry select attempt s = .ok (some items) t) :
    Attempted registry attempt canonical selection items := by
  unfold reconcile at done
  obtain ⟨_, _, observed, rest⟩ := io_bind_ok.mp done
  cases read.symm.trans observed
  obtain ⟨_, _, mapped, last⟩ := io_bind_ok.mp rest
  obtain ⟨hl, _⟩ := eio_pure_ok last
  cases hl
  obtain ⟨item, found, _, _, call⟩ := visited included mapped
  exact ⟨item, found, selected parent decoded required call⟩

/-- A static shard may have changed owners between protected checkpoints.
The first publication was authorized at its own cut. Reconciliation
attempts its selection with that citation, even if a newer worker has
since published the same fact at another position. -/
public theorem protected_reconcile
    {c : Config} {earlier later : SQLite.Checkpoint} {before after : Array Ledger.Obligation}
    {initial final : Hydra.AuthorityPromotion.State Row} {epoch : Nat}
    {exe db otherExe otherDb : System.FilePath} {a b x y : Token}
    {prior tail : List Row}
    (original : SQLite.readStaticCheckpoint exe db c.parent before a = .ok earlier b)
    (first : earlier.history.toList = prior ++ .report canonical canonical :: tail)
    (covered : earlier.history.toList <+: initial.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step initial final)
    (returned : SQLite.readStaticCheckpoint otherExe otherDb c.parent after x = .ok later y)
    (same : before.toList.Perm after.toList)
    (served : final.CanServe epoch later.history.toList)
    (checked : CheckedFrom c (peerFrontier after) later.history.toList)
    (faithful : ∀ report, (restoreFrom c (peerFrontier after) later.history.toList).2.canonical
      (ReportRefinement.cite report).logicalKey = some (ReportRefinement.cite report) → report ∈ later.canonical)
    (parent : c.parent.id = parentId attempt)
    (decoded : Report.job canonical = .ok job)
    (required : selection ∈ select canonical.name job)
    (read : authority.reports (parentId attempt) s = .ok (some later.canonical) u)
    (done : reconcile authority registry select attempt s = .ok (some items) t) :
    (canonical.shard, canonical.assignment.worker) ∈ c.roster ∧
    Hydra.Evaluation.ShardReportAuthority.Authorized (restoreFrom c (peerFrontier after) prior).1
      c.policy.denote c.parent c.boundInput (ReportRefinement.cite canonical) ∧
    Attempted registry attempt canonical selection items := by
  obtain ⟨⟨suffix, kept⟩, _⟩ := SQLite.static_recovery original covered steps returned same served checked
  rw [first, List.append_assoc, List.cons_append] at kept
  obtain ⟨member, authorized, known, _⟩ := checked.report kept.symm
  have bound : canonical.parent = c.parent := authorized.1
  exact ⟨member, authorized, reconcile_selected (by rw [bound, parent]) decoded required read
    (faithful canonical known) done⟩

end Hydra.Controller.ShardAuthority.Materialize
