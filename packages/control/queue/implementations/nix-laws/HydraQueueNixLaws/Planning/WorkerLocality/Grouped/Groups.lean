module

public import HydraQueueNix.Planning.WorkerLocality.Grouped
import all HydraQueueNix.Planning.WorkerLocality.Grouped
public import HydraFoundationProof.WP
import HydraFoundationProof.Distinct
import Std.Data.HashSet.Lemmas
public import HydraQueueNixLaws.Planning.WorkerLocality

/-! Coverage of actual grouped pricing, including the stores skipped
because the ordered choices there did not change. -/

namespace Hydra.Controller.Planning.WorkerLocality.Grouped

open Hydra.Scheduler Hydra.Controller.DurableQueue.RealizationEligibility
open Hydra.Scheduler.Locality.Grouped (Change Reading)
open Hydra.WP Std.WP

variable {offers : Capture} {policy : Policy} {clock : IO Nat} {observe : ObserveGroup}
  {deadline last cut : Nat} {s t : World} {estimate : Locality.Estimate}

private theorem map_result {α β γ : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) (left : α → γ) (right : β → γ)
    (step : ∀ x y, f x = some y → left x = right y) :
    xs.map left = ys.map right := by
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.Forall₂.imp step (List.mapM_eq_some_iff_forall₂.mp ok)

private def key (target : Target offers policy) :=
  (target.route.claimant, target.selection.expected.derivationPath)

private theorem selected_exact {batch group : Batch offers policy} {plan : Snapshot.Plan}
    (found : selected batch plan = some group)
    (dest : Snapshot.Selection → UInt64 × String)
    (aligned : ∀ x ∈ batch, dest x.choice = key x) :
    plan.selected.toList.map dest = group.toList.map key ∧
    ∀ x ∈ group, dest x.choice = key x := by
  have result := congrArg (Array.toList <$> ·) found
  unfold selected at result
  rw [Array.toList_mapM] at result
  have pick (x : Snapshot.Selection) (y : Target offers policy)
      (h : batch.find? (·.choice == x) = some y) : dest x = dest y.choice := by
    have same := Array.find?_some h
    exact congrArg dest (beq_iff_eq.mp same).symm
  have choices := map_result result dest (fun x => dest x.choice) pick
  have roots := map_result result dest key fun x y h =>
    (pick x y h).trans (aligned y (Array.mem_of_find?_eq_some h))
  refine ⟨roots, ?_⟩
  simpa only [Array.mem_toList_iff] using List.map_eq_map_iff.mp (choices.symm.trans roots)

private theorem read_exact {group : Batch offers policy} {r : Reading}
    (ok : read clock observe deadline last estimate group s = .ok (some (cut, r)) t) :
    ∀ path, path ∈ r.scores.map Prod.fst ↔
      path ∈ group.toList.map (·.selection.expected.derivationPath) := by
  have exactScores : ∃ values, scores estimate group = some values ∧ r.scores = values := by
    apply Triple.of_ok ok
    unfold read
    set_option experimental.vcgen true in vcgen
    all_goals subst_vars
    all_goals grind
  obtain ⟨values, h, eq⟩ := exactScores
  unfold scores at h
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Bind.bind] at h
  obtain ⟨xs, listed, rfl⟩ := h
  have keys := map_result listed (·.selection.expected.derivationPath) Prod.fst fun x y found => by
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
    obtain ⟨_, _, rfl⟩ := found
    rfl
  intro path
  rw [eq, keys]
  simp only [List.mem_map, List.mem_distinct]

private theorem filtered (xs : Batch offers policy) (k : UInt64) (p : String) :
    p ∈ (xs.filter (·.route.claimant == k)).toList.map (·.selection.expected.derivationPath) ↔
      (k, p) ∈ xs.toList.map key := by
  simp only [List.mem_map, Array.mem_toList_iff, Array.mem_filter, beq_iff_eq, key,
    Prod.mk.injEq, and_assoc]

private theorem paths (xs : Batch offers policy) (k : UInt64) (p : String)
    (dest : Snapshot.Selection → UInt64 × String)
    (aligned : ∀ x ∈ xs, dest x.choice = key x) :
    (k, p) ∈ xs.toList.map key ↔ p ∈
      ((xs.filter (·.route.claimant == k)).map (·.choice)).toList.map (fun c => (dest c).2) := by
  rw [← filtered, Array.toList_map, List.map_map]
  apply iff_of_eq
  congr 1
  apply List.map_eq_map_iff.mpr
  intro x mem
  simp only [Array.mem_toList_iff, Array.mem_filter] at mem
  exact (congrArg Prod.snd (aligned x mem.1)).symm

private def Exact (old new : Batch offers policy) (c : Change) : Prop :=
  (∀ p, p ∈ c.before.scores.map Prod.fst ↔ (c.store, p) ∈ old.toList.map key) ∧
  (∀ p, p ∈ c.after.scores.map Prod.fst ↔ (c.store, p) ∈ new.toList.map key)

/-- Each store omitted by the actual pricing loop retains its roots.
The scores on both sides of every returned change cover exactly the
selected roots at its store. No truth assumption on byte counts is used. -/
public theorem costs_groups {batch : Array (Target offers policy)}
    {incumbent proposed : Snapshot.Plan} {cs : List Change}
    (ok : costs clock observe deadline last batch estimate incumbent proposed s =
      .ok (some (cut, cs)) t)
    (dest : Snapshot.Selection → UInt64 × String)
    (aligned : ∀ x ∈ batch,
      dest x.choice = (x.route.claimant, x.selection.expected.derivationPath)) :
    (∀ store : UInt64, (∀ path : String, (store, path) ∈ incumbent.selected.toList.map dest ↔
      (store, path) ∈ proposed.selected.toList.map dest) ∨ ∃ c ∈ cs, c.store = store) ∧
    ∀ c ∈ cs,
      (∀ path, path ∈ c.before.scores.map Prod.fst ↔
        (c.store, path) ∈ incumbent.selected.toList.map dest) ∧
      (∀ path, path ∈ c.after.scores.map Prod.fst ↔
        (c.store, path) ∈ proposed.selected.toList.map dest) := by
  unfold costs at ok
  split at ok
  case isFalse => cases (EIO.pure_ok ok).1
  cases initial : selected batch incumbent <;> rw [initial] at ok
  case none => cases (EIO.pure_ok ok).1
  rename_i old
  cases final : selected batch proposed <;> rw [final] at ok
  case none => cases (EIO.pure_ok ok).1
  rename_i new
  obtain ⟨before, oldKey⟩ := selected_exact initial dest aligned
  obtain ⟨after, newKey⟩ := selected_exact final dest aligned
  simp only [before, after]
  dsimp only at ok
  obtain ⟨⟨exit, acc, time⟩, u, run, done⟩ := EIO.bind_ok ok
  clear ok
  let Same := fun k => ∀ p, (k, p) ∈ old.toList.map key ↔ (k, p) ∈ new.toList.map key
  have remaining : ∀ k, k ∈ ((old ++ new).toList.map (·.route.claimant)).distinct ∨
      Same k ∨ ∃ c ∈ ([] : List Change), c.store = k := by
    intro k
    simp only [List.mem_distinct, List.mem_map, Array.mem_toList_iff, Array.mem_append]
    by_cases h : ∃ x, (x ∈ old ∨ x ∈ new) ∧ x.route.claimant = k
    · exact .inl h
    right; left; intro p
    simp only [List.mem_map, Array.mem_toList_iff, key, Prod.mk.injEq]
    grind
  have exactSoFar : ∀ c ∈ ([] : List Change), Exact old new c := by simp
  generalize ((old ++ new).toList.map (·.route.claimant)).distinct = todo at run remaining
  generalize ([] : List Change) = seen at run remaining exactSoFar
  induction todo generalizing seen last s with
  | nil =>
    rw [List.forIn_nil] at run
    obtain ⟨hEq, rfl⟩ := EIO.pure_ok run
    cases hEq
    obtain ⟨hEq, rfl⟩ := EIO.pure_ok done
    cases hEq
    exact ⟨fun k => (remaining k).resolve_left (by simp), exactSoFar⟩
  | cons store rest ih =>
    rw [List.forIn_cons] at run
    obtain ⟨step, b, acted, next⟩ := EIO.bind_ok run
    dsimp only at acted
    cases head : ((old.filter (·.route.claimant == store)) ++
      (new.filter (·.route.claimant == store)))[0]? <;> rw [head] at acted
    case none =>
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok acted
      obtain ⟨hEq, rfl⟩ := EIO.pure_ok next; cases hEq; cases (EIO.pure_ok done).1
    dsimp only at acted
    split at acted
    case isFalse =>
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok acted
      obtain ⟨hEq, rfl⟩ := EIO.pure_ok next; cases hEq; cases (EIO.pure_ok done).1
    split at acted
    · rename_i unchanged
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok acted
      refine ih _ next (fun k => ?_) exactSoFar
      rcases remaining k with h | h
      · rcases List.mem_cons.mp h with rfl | mem
        · right; left; intro p
          rw [paths old _ p dest oldKey, paths new _ p dest newKey, beq_iff_eq.mp unchanged]
        · exact .inl mem
      · exact .inr h
    · obtain ⟨left, _, first, step⟩ := EIO.bind_ok acted
      rcases left with _ | ⟨middle, prev⟩
      · obtain ⟨rfl, rfl⟩ := EIO.pure_ok step
        obtain ⟨hEq, rfl⟩ := EIO.pure_ok next; cases hEq; cases (EIO.pure_ok done).1
      obtain ⟨right, _, second, step⟩ := EIO.bind_ok step
      rcases right with _ | ⟨finish, curr⟩
      · obtain ⟨rfl, rfl⟩ := EIO.pure_ok step
        obtain ⟨hEq, rfl⟩ := EIO.pure_ok next; cases hEq; cases (EIO.pure_ok done).1
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok step
      apply ih _ next
      · intro k
        rcases remaining k with h | h | ⟨c, mem, eq⟩
        · rcases List.mem_cons.mp h with rfl | mem
          · exact .inr (.inr ⟨_, List.mem_cons_self, rfl⟩)
          · exact .inl mem
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨c, List.mem_cons_of_mem _ mem, eq⟩)
      · intro c mem
        rcases List.mem_cons.mp mem with rfl | prior
        · exact ⟨fun p => (read_exact first p).trans (filtered old store p),
                 fun p => (read_exact second p).trans (filtered new store p)⟩
        · exact exactSoFar c prior

end Hydra.Controller.Planning.WorkerLocality.Grouped
