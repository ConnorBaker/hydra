module

public import HydraQueueNix.Planning.WorkerLocality.Grouped
import all HydraQueueNix.Planning.WorkerLocality.Grouped
import HydraFoundationProof.WP
import HydraFoundationProof.Distinct
import Std.Data.HashSet.Lemmas
public import HydraQueueNixLaws.Planning.WorkerLocality

/-! Coverage of actual grouped pricing, including the stores skipped
because the ordered choices there did not change. -/

namespace Hydra.Controller.Planning.WorkerLocality.Grouped

open Hydra.Scheduler Hydra.Controller.DurableQueue.RealizationEligibility
open Hydra.Scheduler.Locality.Grouped (Change Reading)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

end

variable {offers : Capture} {policy : Policy} {clock : IO Nat} {observe : ObserveGroup}
  {deadline last cut : Nat} {s t : Token} {estimate : Locality.Estimate}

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
  unfold read at ok
  cases h : scores estimate group <;> rw [h] at ok
  case none => dsimp only at ok; rw [pure_apply] at ok; cases ok
  rename_i values
  have exactScores : r.scores = values := by
    dsimp only at ok
    split at ok
    · rw [pure_apply] at ok; cases ok; rfl
    split at ok
    case h_2 => rw [pure_apply] at ok; cases ok
    obtain ⟨_, _, _, rest⟩ := bind_ok.mp ok
    split at rest
    case isFalse => rw [pure_apply] at rest; cases rest
    obtain ⟨amount, _, _, rest⟩ := bind_ok.mp rest
    cases amount <;> dsimp only at rest <;> rw [pure_apply] at rest <;> cases rest
    rfl
  unfold scores at h
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Bind.bind] at h
  obtain ⟨xs, listed, rfl⟩ := h
  have keys := map_result listed (·.selection.expected.derivationPath) Prod.fst fun x y found => by
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
    obtain ⟨_, _, rfl⟩ := found
    rfl
  intro path
  rw [exactScores, keys]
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
  case isFalse => rw [pure_apply] at ok; cases ok
  cases initial : selected batch incumbent <;> rw [initial] at ok
  case none => dsimp only at ok; rw [pure_apply] at ok; cases ok
  rename_i old
  cases final : selected batch proposed <;> rw [final] at ok
  case none => dsimp only at ok; rw [pure_apply] at ok; cases ok
  rename_i new
  obtain ⟨before, oldKey⟩ := selected_exact initial dest aligned
  obtain ⟨after, newKey⟩ := selected_exact final dest aligned
  simp only [before, after]
  dsimp only at ok
  obtain ⟨⟨exit, acc, time⟩, u, run, done⟩ := bind_ok.mp ok
  clear ok
  -- Every store is still pending, unchanged, or covered by a recorded
  -- change. Every recorded change has the exact roots on both sides.
  let Same := fun k => ∀ p, (k, p) ∈ old.toList.map key ↔ (k, p) ∈ new.toList.map key
  generalize loop : ((old ++ new).toList.map (·.route.claimant)).distinct = todo at run
  have remaining : ∀ k, k ∈ todo ∨ Same k ∨ ∃ c ∈ ([] : List Change), c.store = k := by
    rw [← loop]
    intro k
    simp only [List.mem_distinct, List.mem_map, Array.mem_toList_iff, Array.mem_append]
    by_cases h : ∃ x, (x ∈ old ∨ x ∈ new) ∧ x.route.claimant = k
    · exact .inl h
    right; left
    intro p
    simp only [List.mem_map, Array.mem_toList_iff, key, Prod.mk.injEq]
    constructor
    · rintro ⟨x, mem, eq, _⟩
      exact False.elim (h ⟨x, .inl mem, eq⟩)
    · rintro ⟨x, mem, eq, _⟩
      exact False.elim (h ⟨x, .inr mem, eq⟩)
  have exactSoFar : ∀ c ∈ ([] : List Change), Exact old new c := by simp
  clear loop
  generalize ([] : List Change) = seen at run remaining exactSoFar
  induction todo generalizing seen last s with
  | nil =>
    rw [List.forIn_nil] at run
    rw [pure_apply] at run
    cases run
    dsimp only at done
    rw [pure_apply] at done
    cases done
    exact ⟨fun k => (remaining k).resolve_left (by simp), exactSoFar⟩
  | cons store rest ih =>
    rw [List.forIn_cons] at run
    obtain ⟨step, b, acted, next⟩ := bind_ok.mp run
    dsimp only at acted
    cases head : ((old.filter (·.route.claimant == store)) ++
      (new.filter (·.route.claimant == store)))[0]? <;> rw [head] at acted
    case none =>
      dsimp only at acted; rw [pure_apply] at acted; cases acted
      dsimp only at next; rw [pure_apply] at next; cases next
      dsimp only at done; rw [pure_apply] at done; cases done
    dsimp only at acted
    split at acted
    case isFalse =>
      rw [pure_apply] at acted; cases acted
      dsimp only at next; rw [pure_apply] at next; cases next
      dsimp only at done; rw [pure_apply] at done; cases done
    split at acted
    · rename_i unchanged
      rw [pure_apply] at acted
      cases acted
      refine ih _ next ?_ exactSoFar
      intro k
      rcases remaining k with h | h
      · rcases List.mem_cons.mp h with rfl | mem
        · right; left; intro p
          rw [paths old _ p dest oldKey, paths new _ p dest newKey, beq_iff_eq.mp unchanged]
        · exact .inl mem
      · exact .inr h
    · obtain ⟨left, _, first, step⟩ := bind_ok.mp acted
      rcases left with _ | ⟨middle, prev⟩
      · dsimp only at step; rw [pure_apply] at step; cases step
        dsimp only at next; rw [pure_apply] at next; cases next
        dsimp only at done; rw [pure_apply] at done; cases done
      obtain ⟨right, _, second, step⟩ := bind_ok.mp step
      rcases right with _ | ⟨finish, curr⟩
      · dsimp only at step; rw [pure_apply] at step; cases step
        dsimp only at next; rw [pure_apply] at next; cases next
        dsimp only at done; rw [pure_apply] at done; cases done
      dsimp only at step
      rw [pure_apply] at step
      cases step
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
