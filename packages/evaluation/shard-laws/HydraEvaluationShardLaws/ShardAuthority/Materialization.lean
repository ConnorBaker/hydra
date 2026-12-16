module

public import HydraEvaluationShardLaws.ShardAuthority.SQLite
public import HydraEvaluationShards.ShardAuthority.Materialize
import all HydraEvaluationShardLaws.ShardAuthority.Recovery
import all HydraEvaluationShards.ShardAuthority.Materialize
import all HydraEvaluationShards.ShardAuthority.Registry
import all HydraExecutionLaws.ShardReportIdentity
import HydraFoundation.EST
import Batteries.Lean.LawfulMonad
import all Init.System.IO
import all Init.System.ST

/-! Recover the realization attempt for a protected first citation.
The report inventory and the realization registry are separate providers. -/

namespace Hydra.Controller.ShardAuthority.Materialize

open Hydra.Evaluator
open Delegation Delegation.Joint

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Row" => Ledger.Committed

private theorem visited {α β : Type} {f : α → IO β} {xs : Array α} {ys : Array β}
    {x : α} {s t : Token} (mem : x ∈ xs) (done : xs.mapM f s = .ok ys t) :
    ∃ y ∈ ys, ∃ u v, f x u = .ok y v := by
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp (Array.mem_toList_iff.mpr mem)
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp, split, List.mapM_append,
    List.mapM_cons] at done
  obtain ⟨_, _, traversed, array⟩ := EST.bind_ok.mp done
  obtain ⟨left, _, _, tail⟩ := EST.bind_ok.mp traversed
  obtain ⟨_, _, rest, joined⟩ := EST.bind_ok.mp tail
  obtain ⟨y, _, issued, suffix⟩ := EST.bind_ok.mp rest
  obtain ⟨right, _, _, found⟩ := EST.bind_ok.mp suffix
  cases found
  cases joined
  cases array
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
  obtain ⟨xs, _, mapped, last⟩ := EST.bind_ok.mp done
  cases last
  obtain ⟨⟨_, reply⟩, found, u, v, called⟩ := visited
    (Array.mem_map.mpr ⟨selection, required, rfl⟩) mapped
  obtain ⟨result, _, ensured, ret⟩ := EST.bind_ok.mp called
  cases ret
  refine ⟨rfl, _, reply, u, v, rfl, found, ?_⟩
  cases h : (registry.ensure (citation attempt canonical selection)).toBaseIO u with
  | mk ans w =>
    change EST.Out.ok ((registry.ensure (citation attempt canonical selection)).toBaseIO u).val
      ((registry.ensure (citation attempt canonical selection)).toBaseIO u).state = _ at ensured
    rw [h] at ensured
    cases ensured
    rfl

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
  obtain ⟨_, _, observed, rest⟩ := EST.bind_ok.mp done
  cases read.symm.trans observed
  obtain ⟨_, _, mapped, last⟩ := EST.bind_ok.mp rest
  cases last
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
