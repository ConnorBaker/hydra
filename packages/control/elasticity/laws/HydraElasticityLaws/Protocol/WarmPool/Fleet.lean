module

public import HydraElasticitySession.Protocol.WarmPool
public import HydraElasticity.WarmPool.Fleet
public import HydraFoundationProof.WP
public import HydraElasticityLaws.Protocol.WarmPool
import all HydraElasticitySession.Protocol.WarmPool
import all HydraElasticity.WarmPool.Fleet
import Mathlib.Data.List.SplitLengths
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Balance, preservation, disjointness, and protocol interleaving laws for
warm-pool fleet lanes. -/

namespace Hydra.Controller.WarmPool.Fleet

private theorem splitLengths_eq {α : Type} (ns : List Nat) (xs : List α) :
    splitLengths ns xs = ns.splitLengths xs := by
  induction ns generalizing xs with
  | nil => simp [splitLengths, List.splitLengths]
  | cons n ns ih => simp [splitLengths, List.splitLengths, List.splitAt_eq, ih]

private theorem widths_sum (size : Nat) {limit : Nat} (positive : 0 < limit) :
    (widths size (min limit size)).sum = size := by
  by_cases zero : size = 0
  · simp [widths, zero]
  have smaller := Nat.mod_lt size (show 0 < min limit size by omega)
  simp only [widths, List.sum_append, List.sum_const_nat, Nat.mul_add, Nat.mul_one, Nat.sub_mul]
  have le := Nat.mul_le_mul_right (size / min limit size) smaller.le
  have total := Nat.mod_add_div size (min limit size)
  omega

variable {parallelism : Nat}

/-- The lanes are nonempty and differ by at most one worker. -/
public theorem lanes_balanced (positive : 0 < parallelism) (roster : Array Descriptor)
    (lane : Array State) (member : lane ∈ lanes parallelism roster) :
    let count := min parallelism roster.size
    0 < lane.size ∧ (lane.size = roster.size / count ∨ lane.size = roster.size / count + 1) := by
  have sizes : (lanes parallelism roster).toList.map Array.size =
      widths roster.size (min parallelism roster.size) := by
    simp only [lanes, Nat.ne_of_gt positive, ↓reduceIte, List.toList_toArray, List.map_map,
      Function.comp_def, List.size_toArray, splitLengths_eq]
    apply List.map_splitLengths_length
    simp [widths_sum roster.size positive]
  have width := List.mem_map_of_mem (f := Array.size)
    (show lane ∈ (lanes parallelism roster).toList by simpa using member)
  rw [sizes] at width
  simp only [widths, List.mem_append, List.mem_replicate] at width
  have present : 0 < roster.size := by
    by_contra! empty; simp [Nat.eq_zero_of_le_zero empty] at width
  have lower := Nat.div_pos (min_le_right parallelism roster.size) (by omega)
  omega

end Hydra.Controller.WarmPool.Fleet

namespace Hydra.Protocol.WarmPool.Fleet

open Cslib

variable {Lane : Type} [DecidableEq Lane]

/-- Retain just the communications attributable to one serial lane. -/
@[expose] public def inLane (i : Lane) (events : List (Lane × Label)) : List Label :=
  events.filterMap fun (j, label) => if i = j then some label else none

/-- One tagged rendezvous advances just that lane's projected roles. -/
@[expose] public def parallel (Lane : Type) : LTS (Lane → Configuration) (Lane × Label) where
  Tr x event y := network.Tr (x event.1) event.2 (y event.1) ∧
    ∀ j, j ≠ event.1 → y j = x j

variable {x y : Lane → Configuration} {events : List (Lane × Label)}

/-- A proposed interleaving is admitted exactly when each lane follows
the existing warm-pool network, including for unfinished turns. -/
public theorem run_iff :
    (parallel Lane).MTr x events y ↔
      ∀ i, network.MTr (x i) (inLane i events) (y i) := by
  constructor
  · intro run
    induction run with
    | refl => exact fun _ => .refl
    | @stepL _ event _ _ _ step _ ih =>
      obtain ⟨i, label⟩ := event
      obtain ⟨move, same⟩ := step
      intro j
      by_cases h : j = i
      · subst j; simpa [inLane] using LTS.MTr.stepL move (ih i)
      · simpa [inLane, h, same j h] using ih j
  · induction events generalizing x with
    | nil =>
      intro lanes
      have : x = y := funext fun i => LTS.MTr.nil_eq network (lanes i)
      rw [this]; exact .refl
    | cons event tail ih =>
      obtain ⟨i, label⟩ := event
      intro lanes
      obtain ⟨mid, move, more⟩ := LTS.MTr.cons_iff.mp (by simpa [inLane] using lanes i)
      refine .stepL (s2 := Function.update x i mid) ⟨by simpa using move,
        fun j ne => Function.update_of_ne ne _ _⟩ (ih fun j => ?_)
      by_cases h : j = i
      · subst j; simpa [inLane] using more
      · simpa [inLane, h, Function.update_of_ne h] using lanes j

variable (messages : Lane → List Message) (stores : Lane → Store)

/-- Start one network per lane on its ordered transcript. -/
@[expose] public def initial (messages : Lane → List Message) (stores : Lane → Store)
    (i : Lane) : Configuration := ⟨endpoint (messages i), stores i⟩

open Hydra.Controller.WarmPool Hydra.WP Std.WP
open Hydra.Controller.WarmPool.Fleet (State turn)

section
set_option experimental.vcgen true

/-- A turn retains its target and the consumed pressure watermark,
including on an uncertain reconciliation. Expose the exact invocation
to which the activation and contraction traces apply. -/
public theorem turn_result {ledger : Ledger} {grace : Nat}
    {check : Pressure.Rule → Worker → Nat → IO (Nat × Option Nat)}
    {state next : State} {hint : Option Nat} {result : Except IO.Error Action} {s t : World}
    (ok : turn ledger grace check state s = .ok (next, hint, result) t) :
    let worker := state.descriptor.worker
    let pressure := match state.descriptor.link with
      | some rule => check rule worker state.seen
      | none => pure (state.seen, none)
    let call := reconcile ledger state.descriptor.provider grace IO.monoMsNow
      (Pressure.effective worker hint) state.idle
    next.descriptor = state.descriptor ∧ ∃ u,
      (pressure s = .ok (next.seen, hint) u ∨
        (∃ error, pressure s = .error error u) ∧ next.seen = state.seen ∧ hint = none) ∧
      match result with
      | .ok action => call u = .ok (next.idle, action) t
      | .error error => next.idle = none ∧ call u = .error error t := by
  unfold turn at ok
  dsimp only at ok ⊢
  let pressure := match state.descriptor.link with
    | some rule => check rule state.descriptor.worker state.seen
    | none => pure (state.seen, none)
  obtain ⟨⟨seen, signal⟩, u, read, rest⟩ := EIO.bind_ok ok
  have observed : pressure s = .ok (seen, signal) u ∨
      (∃ error, pressure s = .error error u) ∧ seen = state.seen ∧ signal = none := by
    apply Triple.of_ok read
    vcgen
    all_goals subst_vars
    all_goals cases ‹_ = (_, _)›
    · exact .inl (by simp [pressure, ‹_ = some _›, ‹_ = EST.Out.ok _ _›])
    · exact .inr ⟨⟨_, by simp [pressure, ‹_ = some _›]; exact ‹_ = EST.Out.error _ _›⟩, rfl, rfl⟩
    · exact .inl (by simp [pressure, ‹_ = none›, EIO.pure_eq])
  dsimp only at rest
  change id _
  apply Triple.of_ok rest
  vcgen
  all_goals subst_vars
  all_goals cases ‹_ = (_, _, _)›
  · exact ⟨rfl, u, observed, ‹reconcile _ _ _ _ _ _ _ = EST.Out.ok _ _›⟩
  · exact ⟨rfl, u, observed, rfl, ‹reconcile _ _ _ _ _ _ _ = EST.Out.error _ _›⟩

end

/-- One projected turn finishes with every other lane still at its
initial program. This asserts no scheduler or provider progress. -/
@[expose] public def Alone (messages : Lane → List Message) (stores : Lane → Store)
    (i : Lane) (turn : List Message) : Prop :=
  ∃ final, (parallel Lane).MTr (initial (Function.update messages i turn) stores)
      (turn.map fun m => (i, m.label)) final ∧
    (∀ role, (final i).net role = .nil) ∧
    ∀ j, j ≠ i → final j = initial messages stores j

private theorem alone (i : Lane) (turn : List Message) :
    Alone messages stores i turn := by
  obtain ⟨done, run, stopped⟩ := trace turn (stores i)
  refine ⟨Function.update (initial messages stores) i done, run_iff.mpr fun j => ?_,
    by simpa using stopped, fun j ne => Function.update_of_ne ne _ _⟩
  by_cases same : j = i
  · subst j; simpa [initial, inLane, List.filterMap_map, Function.comp_def] using run
  · simp [initial, inLane, List.filterMap_map, same, Function.update_of_ne, LTS.MTr.nil_iff]

end Hydra.Protocol.WarmPool.Fleet
