module

public import Lean.Data.Json
public import Hydra.Denotation.InvocationNamespace
import all Hydra.Denotation.InvocationNamespace

/-! A deployment distributes the same finite range assignment to every
independent registry sharing one journal key space. Each registry exclusively
owns one authority and retains its selected assignment across restarts. -/

namespace Hydra.Controller.JobsetRunRegistry

open Lean (FromJson ToJson toJson)

/-- An inclusive interval of positive invocation identifiers. -/
public structure InvocationRange where
  /-- Stable logical identity of the registry owning this interval. -/
  authority : String
  /-- Smallest invocation this registry may issue. -/
  first : Nat
  /-- Largest invocation this registry may issue. -/
  last : Nat
  deriving FromJson, ToJson

/-- Different entries have distinct authorities and disjoint closed intervals. -/
@[expose] public def Separate (ranges : Array InvocationRange) : Prop :=
  ∀ i j : Fin ranges.size, i ≠ j →
    ranges[i].authority ≠ ranges[j].authority ∧
      (ranges[i].last < ranges[j].first ∨ ranges[j].last < ranges[i].first)

public instance (ranges : Array InvocationRange) : Decidable (Separate ranges) := by
  unfold Separate
  infer_instance

private def checkedFields (authority : String) (ranges : Array InvocationRange) :
    Except String (Nat × Nat × ByteArray) :=
  if ¬ Separate ranges then .error "duplicate registry authorities or overlapping invocation ranges"
  else if !ranges.all (fun entry => !entry.authority.trimAscii.isEmpty && entry.authority.utf8ByteSize ≤ 1024 &&
      0 < entry.first && entry.first ≤ entry.last && entry.last ≤ 9223372036854775807) then
    .error "expected a registry authority and positive ordered signed 64-bit invocation bounds"
  else match ranges.find? (·.authority == authority) with
    | none => .error "no invocation range assigned to this registry authority"
    | some selected =>
      let ordered := ranges.qsort (fun a b => a.first < b.first)
      .ok ⟨selected.first, selected.last, (toJson (authority, ordered)).compress.toUTF8⟩

/-- An owner's checked interval and the canonical assignment of all owners. -/
public structure Allocation where
  private mk ::
  /-- Smallest invocation this registry may issue. -/
  first : Nat
  /-- Largest invocation this registry may issue. -/
  last : Nat
  /-- Canonical bytes identifying the selected owner and all assigned intervals. -/
  binding : ByteArray
  private checked : ∃ authority ranges, checkedFields authority ranges = .ok (first, last, binding)

/-- Check the whole deployment assignment before selecting this registry.
Sort only for encoding so an irrelevant reordering keeps the same binding.
All SQL adapters and the queue reserve the positive signed 64-bit space. -/
public def Allocation.reserve (authority : String) (ranges : Array InvocationRange) : Except String Allocation :=
  match h : checkedFields authority ranges with
  | .error message => .error message
  | .ok (first, last, binding) => .ok ⟨first, last, binding, ⟨authority, ranges, h⟩⟩

/-- Both adapters receive only allocations produced by checking a complete
assignment. In particular, the bounds and binding come from the same check. -/
public theorem Allocation.exists_reserve (allocation : Allocation) :
    ∃ authority ranges, Allocation.reserve authority ranges = .ok allocation := by
  obtain ⟨authority, ranges, h⟩ := allocation.checked
  refine ⟨authority, ranges, ?_⟩
  unfold Allocation.reserve
  split <;> simp_all

private theorem fields_of_reserve {authority : String} {ranges : Array InvocationRange}
    {allocation : Allocation} (checked : Allocation.reserve authority ranges = .ok allocation) :
    checkedFields authority ranges = .ok (allocation.first, allocation.last, allocation.binding) := by
  unfold Allocation.reserve at checked
  split at checked
  · contradiction
  cases checked
  assumption

/-- The returned interval is the one listed for this owner. -/
public theorem Allocation.reserve_owner {authority : String} {ranges : Array InvocationRange}
    {allocation : Allocation} (checked : Allocation.reserve authority ranges = .ok allocation) :
    ∃ i : Fin ranges.size, ranges[i].authority = authority ∧
      allocation.first = ranges[i].first ∧ allocation.last = ranges[i].last := by
  have checked := fields_of_reserve checked
  unfold checkedFields at checked
  split at checked
  · contradiction
  split at checked
  · contradiction
  split at checked
  · contradiction
  rename_i selected found
  obtain ⟨i, bound, same⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some found)
  have fields := Except.ok.inj checked
  simp only [Prod.mk.injEq] at fields
  subst selected
  have identified := Array.find?_some found
  exact ⟨⟨i, bound⟩, eq_of_beq identified, fields.1.symm, fields.2.1.symm⟩

/-- Under the same checked manifest, erasing the registry index from
a key in the owner's inclusive range never conflates two distinct qualified keys.
Different manifests and writable copies of one owner require deployment
coordination. -/
public theorem Allocation.reserve_key_injective {authority : String} {ranges : Array InvocationRange}
    {allocation : Allocation} (checked : Allocation.reserve authority ranges = .ok allocation) :
    Function.Injective (Hydra.Evaluation.InvocationNamespace.key (ranges := fun i : Fin ranges.size =>
      Set.Ico ranges[i].first (ranges[i].last + 1))) := by
  have separated : Separate ranges := by
    by_contra denied
    have checked := fields_of_reserve checked
    simp [checkedFields, denied] at checked
  apply (Hydra.Evaluation.InvocationNamespace.key_injective_iff _).mpr
  intro i _ j _ different
  apply Set.disjoint_left.mpr
  intro key left right
  obtain ⟨a, b⟩ := Set.mem_Ico.mp left
  obtain ⟨c, d⟩ := Set.mem_Ico.mp right
  have apart := (separated i j different).2
  omega

/-- Two different owners cannot issue a common invocation from their
returned intervals when both opened under the same manifest. -/
public theorem Allocation.reserve_disjoint {ranges : Array InvocationRange} {a b : String}
    {left right : Allocation} (one : Allocation.reserve a ranges = .ok left)
    (two : Allocation.reserve b ranges = .ok right) (different : a ≠ b) :
    Disjoint (Set.Icc left.first left.last) (Set.Icc right.first right.last) := by
  obtain ⟨i, leftOwner, l, h⟩ := Allocation.reserve_owner one
  obtain ⟨j, rightOwner, m, n⟩ := Allocation.reserve_owner two
  apply Set.disjoint_left.mpr
  intro id inLeft inRight
  obtain ⟨a, b⟩ := Set.mem_Icc.mp inLeft
  obtain ⟨c, d⟩ := Set.mem_Icc.mp inRight
  have equal := Allocation.reserve_key_injective one
    (a₁ := ⟨i, ⟨id, Set.mem_Ico.mpr ⟨by omega, by omega⟩⟩⟩)
    (a₂ := ⟨j, ⟨id, Set.mem_Ico.mpr ⟨by omega, by omega⟩⟩⟩) rfl
  have same : i = j := congrArg Sigma.fst equal
  subst j
  exact different (leftOwner.symm.trans rightOwner)

end Hydra.Controller.JobsetRunRegistry
