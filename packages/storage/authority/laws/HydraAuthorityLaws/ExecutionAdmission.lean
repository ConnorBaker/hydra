module

public import HydraAuthority.ExecutionAdmission
public import HydraAuthority.InvocationNamespace
public import HydraAuthority.WorkerRecovery
public import HydraSemantics.FencedCell
public import HydraSemantics.FiniteSupport
public import Init.Data.List.Perm
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Fin.Basic
import all HydraAuthority.InvocationNamespace
import all HydraAuthority.WorkerRecovery

/-! # Execution admission, configuration edits, demand support, namespace monotonicity, and routed quiescence
Preservation laws and counterexamples for execution admission accounting,
partial configuration edits, finite shared-input demand, allocator interval
monotonicity, and routed recovery quiescence. -/

namespace Hydra.ExecutionAdmission

variable {Attempt Allocation : Type*}

/-- Starting one pending physical attempt preserves the outstanding identities
used for capacity accounting. -/
public theorem start_preserves_outstanding [DecidableEq Attempt]
    (active pending : Finset Attempt) (attempt : Attempt) (authorized : attempt ∈ pending) :
    insert attempt active ∪ pending.erase attempt = active ∪ pending := by
  ext c; by_cases h : c = attempt <;> simp [h, authorized]
/-- Starting an authorized attempt preserves joint coverage and exclusivity.
The new active count is bounded by the held allocation count. -/
public theorem start_preserves_accounting [DecidableEq Attempt]
    (allocation : Attempt → Allocation) (active pending : Finset Attempt) (held : Finset Allocation)
    (attempt : Attempt) (authorized : attempt ∈ pending)
    (covered : Set.MapsTo allocation ↑(active ∪ pending) ↑held) (exclusive : Set.InjOn allocation ↑(active ∪ pending)) :
    let next := insert attempt active
    let outstanding := next ∪ pending.erase attempt
    Set.MapsTo allocation ↑outstanding ↑held ∧ Set.InjOn allocation ↑outstanding ∧ next.card ≤ held.card := by
  have unchanged := start_preserves_outstanding active pending attempt authorized
  dsimp only; rw [unchanged]
  exact ⟨covered, exclusive, le_trans (Finset.card_le_card (unchanged ▸ Finset.subset_union_left))
    (Finset.card_le_card_of_injOn allocation covered exclusive)⟩
/-- A hold can be removed while maintaining coverage precisely when its
allocation is absent from the images of the active and pending attempts. -/
public theorem erase_preserves_coverage_iff [DecidableEq Allocation]
    (allocation : Attempt → Allocation) (held : Finset Allocation) (active pending : Set Attempt)
    (released : Allocation) (covered : Set.MapsTo allocation (active ∪ pending) ↑held) :
    Set.MapsTo allocation (active ∪ pending) ↑(held.erase released) ↔
      ∀ attempt ∈ active ∪ pending, allocation attempt ≠ released :=
  ⟨fun r _ o => (Finset.mem_erase.mp (r o)).1, fun u _ o => Finset.mem_erase.mpr ⟨u _ o, covered o⟩⟩
/-- Two physical attempts can both present one held allocation and exceed its
unit capacity. Checking membership alone accepts both attempts. -/
public theorem shared_allocation_counterexample :
    let active : Finset Bool := {false, true}
    let held : Finset Unit := {()}
    let allocation (_ : Bool) : Unit := ()
    Set.MapsTo allocation ↑active ↑held ∧ ¬ Set.InjOn allocation ↑active ∧ held.card < active.card :=
  ⟨fun _ _ => by simp, fun ex => Bool.noConfusion (ex (x₁ := false) (x₂ := true) (by simp) (by simp) rfl), by decide⟩
/-- Active-only exclusivity holds for a single active attempt even when a
pending launch shares its allocation. Exercising that permission overloads
the hold while preserving coverage. -/
public theorem active_only_exclusivity_counterexample :
    let active : Finset Bool := {false}
    let pending : Finset Bool := {true}
    let held : Finset Unit := {()}
    let allocation (_ : Bool) : Unit := ()
    let next := insert true active
    true ∈ pending ∧ Set.MapsTo allocation ↑(active ∪ pending) ↑held ∧ Set.InjOn allocation ↑active ∧
      Set.MapsTo allocation ↑next ↑held ∧ ¬ Set.InjOn allocation ↑next ∧ held.card < next.card := by
  intro active pending held allocation next
  have both : next = ({false, true} : Finset Bool) := by ext a; cases a <;> simp [next, active]
  exact ⟨by simp [pending], fun _ _ => by simp [held, allocation], by simp [active],
    both ▸ shared_allocation_counterexample⟩
/-- With no active attempts and one pending launch, releasing its allocation
passes an active-only check. A later start would execute without coverage. -/
public theorem pending_launch_counterexample :
    let active : Finset Unit := ∅
    let pending : Finset Unit := {()}
    let held : Finset Unit := {()}
    Set.MapsTo id (↑(active ∪ pending) : Set Unit) (↑held : Set Unit) ∧
      Set.MapsTo id (↑active : Set Unit) (↑(held.erase ()) : Set Unit) ∧
      ¬ Set.MapsTo id (↑(insert () active) : Set Unit) (↑(held.erase ()) : Set Unit) := by
  intro active pending held
  exact ⟨fun _ _ => by simp [held], fun _ h => by simp [active] at h,
    fun after => by have h := after (x := ()) (by simp [active]); simp [held] at h⟩

end Hydra.ExecutionAdmission

namespace Hydra.Configuration

/-- Check authority and validity in the state at this edit, including
any conditions on the proposed result. -/
public structure Edit (State : Type u) where
  /-- Authorization and validity checks at the point of the edit. -/
  allowed : State → Prop
  /-- State change applied when the check succeeds. -/
  write : State → State

variable {State : Type u}

/-- The partial effect of an edit. An undefined prefix stays undefined. -/
@[expose] public noncomputable def step (s : Option State) (e : Edit State) : Option State := by
  classical exact s.bind fun x => if e.allowed x then some (e.write x) else none

/-- Interpret edits in submission order. -/
@[expose] public noncomputable def apply (edits : List (Edit State)) (s : State) : Option State :=
  edits.foldl step (some s)

/-- The second batch sees exactly the first batch's result. -/
public theorem apply_append (xs ys : List (Edit State)) (s : State) :
    apply (xs ++ ys) s = (apply xs s).bind (apply ys) := by
  unfold apply; rw [List.foldl_append]
  cases xs.foldl step (some s) with
  | some => rfl
  | none => induction ys with | nil => rfl | cons _ _ ih => exact ih
/-- Even when the writes commute, both orders must have the same domain. -/
public theorem swap_iff (a b : Edit State) (s : State)
    (writes : b.write (a.write s) = a.write (b.write s)) :
    apply [a, b] s = apply [b, a] s ↔
      (a.allowed s ∧ b.allowed (a.write s) ↔ b.allowed s ∧ a.allowed (b.write s)) := by
  by_cases ha : a.allowed s <;> by_cases hb : b.allowed s <;>
    by_cases hab : b.allowed (a.write s) <;> by_cases hba : a.allowed (b.write s) <;>
      simp [apply, step, ha, hb, hab, hba, writes]
/-- Reordering preserves the partial result when distinct edits commute
and each enabled edit preserves both truth values of the other's guard. -/
public theorem apply_perm {xs ys : List (Edit State)} (p : xs.Perm ys) (s : State)
    (writes : ∀ a ∈ xs, ∀ b ∈ xs, ∀ x, b.write (a.write x) = a.write (b.write x))
    (stable : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ x, a.allowed x → (b.allowed (a.write x) ↔ b.allowed x)) :
    apply xs s = apply ys s := by
  refine p.foldl_eq' ?_ (some s)
  rintro a ha b hb (rfl | x); · rfl
  by_cases eq : a = b; · rw [eq]
  refine (swap_iff a b x (writes a ha b hb x)).mpr ⟨fun ⟨aa, after⟩ => ?_, fun ⟨bb, after⟩ => ?_⟩
  · have bb := (stable a ha b hb eq x aa).mp after; exact ⟨bb, (stable b hb a ha (Ne.symm eq) x bb).mpr aa⟩
  · have aa := (stable b hb a ha (Ne.symm eq) x bb).mp after; exact ⟨aa, (stable a ha b hb eq x aa).mpr bb⟩

end Hydra.Configuration

namespace Hydra.Demand.Shared

public inductive Input where
  | compiler | library
  deriving DecidableEq

public inductive Package where
  | a | b | c
  deriving DecidableEq

@[expose] public def prerequisites : Package → List Input
  | .a => [.compiler]
  | .b => [.compiler, .library]
  | .c => [.library]

@[expose] public def ready : Demand Input Package := Demand.ofSupports fun p => {(prerequisites p).toFinset}

@[expose] public def packages : List Package := [.a, .b, .c]

@[expose] public def edges : List (Input × Package) := packages.flatMap fun p => (prerequisites p).map (·, p)

/-- The diagram includes exactly the inputs whose omission blocks a package. -/
public theorem edge_iff (i : Input) (p : Package) : (i, p) ∈ edges ↔ p ∉ ready {j | j ≠ i} := by
  have all : p ∈ packages := by cases p <;> simp [packages]
  simp [edges, all, ready, Demand.mem_ofSupports, Set.subset_def]
/-- Once the compiler is accepted, the library is the sole remaining
prerequisite for both B and C. A is already ready. -/
public theorem after_compiler (later : Set Input) (p : Package) :
    p ∈ ready.residual {.compiler} later ↔ p = .a ∨ .library ∈ later := by
  cases p <;> simp [ready, Demand.residual_apply, Demand.mem_ofSupports, prerequisites, Set.subset_def]
/-- With the library alone, the missing compiler blocks A and B. -/
public theorem library_only : ready {.library} = {.c} := by
  ext p; cases p <;> simp [ready, Demand.mem_ofSupports, prerequisites, Set.subset_def]

end Hydra.Demand.Shared

namespace Hydra.Evaluation.InvocationNamespace

variable {Allocator : Type*}

/-- Numeric comparisons used for one allocator's pagination preserve the
order of its local ordinals. -/
public theorem disjointIntervals_strictMono {limit : Nat} (start width : Allocator → Nat)
    (fits : ∀ owner, start owner + width owner ≤ limit)
    (separate : (Set.univ : Set Allocator).PairwiseDisjoint fun owner => Set.Ico (start owner) (start owner + width owner))
    (owner : Allocator) : StrictMono fun offset : Fin (width owner) =>
      disjointIntervals start width fits separate ⟨owner, offset⟩ :=
  fun _ _ less => Nat.add_lt_add_left less (start owner)

end Hydra.Evaluation.InvocationNamespace

namespace Hydra.WorkerRecovery.RoutedQuiescence

variable {Occurrence Route : Type*}

/-- After a fence takes effect, a work occurrence in this scope cannot become
outstanding unless it was already outstanding. Consuming an accounted permit
may leave that occurrence outstanding as live work. -/
public def NoNewOutstanding (history : ℕ → Inventory Occurrence) (scope : Set Occurrence) (observedAt : ℕ) : Prop :=
  ∀ cut, observedAt ≤ cut → scope ∩ (history (cut + 1)).outstanding ⊆ (history cut).outstanding

/-- Once an exactly inspected fence scope is quiet, it stays quiet across
future cuts of the same attempt. -/
public theorem quiet_persists (history : ℕ → Inventory Occurrence) (scope : Set Occurrence)
    {observedAt effect : ℕ} (fenced : NoNewOutstanding history scope observedAt)
    (quiet : scope ∩ (history observedAt).outstanding = ∅) (later : observedAt ≤ effect) :
    scope ∩ (history effect).outstanding = ∅ := by
  induction effect, later using Nat.le_induction with
  | base => exact quiet
  | succ cut atOrAfter prev => exact Set.subset_empty_iff.mp fun _ h => by rw [← prev]; exact ⟨h.1, fenced cut atOrAfter h⟩
/-- Quiet receipts from different routes can compose without simultaneous
reads. Each receipt needs a stable fence, and all possible outstanding work
at the settlement effect needs to be covered by the receipt scopes. -/
public theorem quiet_of_closed_routes (history : ℕ → Inventory Occurrence)
    (scope : Route → Set Occurrence) (observedAt : Route → ℕ) (effect : ℕ)
    (byEffect : ∀ route, observedAt route ≤ effect)
    (fenced : ∀ route, NoNewOutstanding history (scope route) (observedAt route))
    (quiet : ∀ route, scope route ∩ (history (observedAt route)).outstanding = ∅)
    (covers : (history effect).outstanding ⊆ ⋃ route, scope route) :
    (history effect).outstanding = ∅ := by
  refine Set.subset_empty_iff.mp fun o h => ?_
  obtain ⟨route, inScope⟩ := Set.mem_iUnion.mp (covers h)
  rw [← quiet_persists history (scope route) (fenced route) (quiet route) (byEffect route)]
  exact ⟨inScope, h⟩
/-- Even exact observations of every route can miss a delayed permission.
The first route is quiet when inspected. By the time the second route is quiet,
a permission has become exercisable at the first route. -/
public theorem staggered_quiet_without_fences :
    let history (cut : ℕ) : Inventory Bool := if cut = 0 then ⟨{true}, ∅⟩ else ⟨∅, {false}⟩
    let scope (route : Bool) : Set Bool := {route}
    let observedAt (route : Bool) : ℕ := if route then 1 else 0
    (∀ route, observedAt route ≤ 1) ∧ (∀ route, scope route ∩ (history (observedAt route)).outstanding = ∅) ∧
    ((history 1).outstanding ⊆ ⋃ route, scope route) ∧ false ∈ (history 1).outstanding := by
  dsimp only
  exact ⟨fun r => by cases r <;> decide, fun r => by cases r <;> simp [Inventory.outstanding],
    fun o _ => Set.mem_iUnion.mpr ⟨o, Set.mem_singleton _⟩, by simp [Inventory.outstanding]⟩

end Hydra.WorkerRecovery.RoutedQuiescence

namespace Hydra.WorkerRecovery

open Hydra.Semantics.FencedCell (Cell)

/-- Once a newer epoch has been installed, the older snapshot cannot change
the hold even after more authority or publication steps at the boundary. -/
public theorem stale_confirmation_after_install {Attempt Occurrence : Type*}
    {before after : Cell (HeldExecution Attempt)} {installed : Nat} (required : Set Occurrence)
    (launchClosed : Prop) (observation : Observation Attempt Occurrence) (older : observation.epoch < installed)
    (steps : Relation.ReflTransGen Cell.Step (before.install installed) after) :
    confirm after required launchClosed observation = after := by
  classical by_cases eligible : observation.Eligible after.observation.attempt required launchClosed
  · simp only [confirm, ite_eq_left eligible]; exact Cell.stale_after_install older steps _
  · simp [confirm, eligible]

end Hydra.WorkerRecovery
