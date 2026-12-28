module

public import HydraCompletionApi.DispatchHandle
public import HydraCompletionApi.Reserved
public import Std.Data.ExtTreeMap

/-! A named-capacity authority binds each grant to its exact demand and work.
The current capacity observation informs planning. Every fresh grant still
checks all dimensions at its committing authority. -/

namespace Hydra.Completion.ResourceReservation

/-- A limit on one named resource in this scope. -/
public structure Limit where
  /-- The stable resource identifier. -/
  name : String
  /-- The maximum simultaneous charge. -/
  maximum : Nat
  deriving DecidableEq

/-- An allocation's demand in one named resource. -/
public structure Charge where
  /-- The resource that receives this demand. -/
  name : String
  /-- The exact nonnegative number of units requested. -/
  units : Nat
  deriving DecidableEq

private theorem string_lt_of_compare_eq_lt {a b : String} (h : compare a b = .lt) : a < b := by
  have hnot : ¬ b ≤ a := fun hba => by
    have hge := (Std.LawfulOrderOrd.isGE_compare a b).mpr hba
    rw [h] at hge; cases hge
  exact Std.not_le.mp hnot

/-- Distinct row types share one representation, not a meaning: a limit and
an allocation can never be interchanged in a canonical vector. -/
public class Dimension (α : Type) where
  name : α → String
  value : α → Nat
  row : String → Nat → α
  roundtrip : ∀ a, row (name a) (value a) = a
  value_row : ∀ k v, value (row k v) = v
  name_row : ∀ k v, name (row k v) = k
  description : String
  requirement : String

public instance : Dimension Charge :=
  ⟨Charge.name, Charge.units, Charge.mk, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    "resource demand", "resource demand requires"⟩
public instance : Dimension Limit :=
  ⟨Limit.name, Limit.maximum, Limit.mk, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    "resource limits", "resource limits require"⟩

/-- An ordered resource vector with unique, nonblank names. -/
public structure Canonical (α : Type) where
  private mk ::
  map : Std.ExtTreeMap String Nat compare
  nonblank : ∀ k ∈ map, (!k.trimAscii.isEmpty) = true
  deriving DecidableEq

namespace Canonical

open Dimension
open Std (ExtTreeMap)
variable {α : Type} [d : Dimension α]

private def add (m : ExtTreeMap String Nat compare) (item : α) : Except String (ExtTreeMap String Nat compare) :=
  let (seen, next) := m.containsThenInsertIfNew (name item) (value item)
  if seen then .error s!"{d.requirement} distinct names" else .ok next

/-- Validate names once. Duplicates take precedence over blank names. -/
public def ofArray (raw : Array α) : Except String (Canonical α) := do
  let m ← raw.foldlM add ∅
  if h : m.keys.all (fun k => !k.trimAscii.isEmpty) then
    return ⟨m, fun k hk => List.all_eq_true.mp h k (ExtTreeMap.mem_keys.mpr hk)⟩
  else throw s!"{d.requirement} nonblank names"

private theorem keys_fold {xs : List α} {m result : ExtTreeMap String Nat compare}
    (ok : xs.foldlM add m = .ok result) (k : String) :
    k ∈ result ↔ k ∈ m ∨ ∃ x ∈ xs, name x = k := by
  induction xs generalizing m with
  | nil => cases ok; simp
  | cons a xs ih =>
    simp only [List.foldlM_cons, add, ExtTreeMap.containsThenInsertIfNew_fst,
      ExtTreeMap.containsThenInsertIfNew_snd] at ok
    split at ok
    · contradiction
    · rw [ih (m := m.insertIfNew (name a) (value a)) ok]
      simp only [ExtTreeMap.mem_insertIfNew, List.mem_cons]
      grind

public theorem mem_ofArray {raw : Array α} {v : Canonical α} (ok : ofArray raw = .ok v) (k : String) :
    k ∈ v.map ↔ ∃ x ∈ raw.toList, name x = k := by
  unfold ofArray at ok
  rw [← Array.foldlM_toList] at ok
  cases h : raw.toList.foldlM add (∅ : ExtTreeMap String Nat compare) <;>
    simp only [h, Bind.bind, Except.bind] at ok
  · contradiction
  · split at ok
    · cases ok; simpa using keys_fold h k
    · contradiction

/-- Entries in strictly ascending name order, independently of insertion order. -/
@[expose] public def entries (v : Canonical α) : Array α :=
  (v.map.toList.map (fun p => row p.1 p.2)).toArray

public theorem sorted (v : Canonical α) :
    v.entries.toList.Pairwise (fun a b => name a < name b) := by
  simp only [entries, List.toList_toArray, List.pairwise_map, name_row]
  exact (ExtTreeMap.ordered_keys_toList (t := v.map)).imp fun h => string_lt_of_compare_eq_lt h

public theorem names_nodup (v : Canonical α) :
    (v.entries.toList.map name).Nodup := by
  simpa [entries, Function.comp_def, name_row, ExtTreeMap.map_fst_toList_eq_keys] using
    ExtTreeMap.nodup_keys (t := v.map)

public theorem nodup (v : Canonical α) : v.entries.toList.Nodup :=
  List.Nodup.of_map name v.names_nodup

/-- Look up the original, optional quantity without collapsing zero and absence. -/
public theorem find_charge (charges : Canonical Charge) (k : String) :
    (charges.entries.toList.find? (·.name == k)).map (·.units) = charges.map[k]? := by
  have pred : (fun p : String × Nat => p.1 == k) = (fun p => compare p.1 k == Ordering.eq) := by
    funext p; exact Bool.eq_iff_iff.mpr (by simp)
  simp only [entries, List.toList_toArray, List.find?_map, Function.comp_def]
  change Option.map Charge.units (Option.map (fun p => Charge.mk p.1 p.2)
    (charges.map.toList.find? fun p => p.1 == k)) = _
  rw [pred]
  cases hf : charges.map.toList.find? (fun p => compare p.1 k == Ordering.eq) with
  | none => exact (ExtTreeMap.getElem?_eq_none (ExtTreeMap.find?_toList_eq_none_iff_not_mem.mp hf)).symm
  | some p => exact (ExtTreeMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some.mp hf).2.symm

/-- Every charge, even a zero, requires a configured dimension. -/
public def covers (limits : Canonical Limit) (demand : Canonical Charge) : Bool :=
  demand.map.all fun k units => limits.map[k]?.any (units ≤ ·)

/-- Validate limits and reject unconfigured charges. Preserve the caller's
order, including for noncanonical input; `none` differs from `some 0`. -/
public def alignTo (charges : Canonical Charge) (limits : Array Limit)
    (unknown : String := "resource demand references unconfigured resource") :
    Except String { out : Array (Option Nat) // out.size = limits.size } := do
  let configured ← ofArray limits
  unless charges.map.keys.all configured.map.contains do throw unknown
  return ⟨limits.map (fun l => charges.map[l.name]?), by simp⟩

public theorem alignTo_size (charges : Canonical Charge) (limits : Array Limit) (unknown : String)
    {out : { arr : Array (Option Nat) // arr.size = limits.size }}
    (_h : charges.alignTo limits unknown = .ok out) : out.val.size = limits.size := out.property

public theorem alignTo_spec (charges : Canonical Charge) (limits : Array Limit) (unknown : String)
    {out : { arr : Array (Option Nat) // arr.size = limits.size }}
    (h : charges.alignTo limits unknown = .ok out) :
    out.val.toList = limits.toList.map
        (fun l => (charges.entries.toList.find? (fun c => c.name == l.name)).map (·.units)) ∧
      ∀ c ∈ charges.entries.toList, ∃ l ∈ limits.toList, l.name = c.name := by
  unfold alignTo at h
  cases hv : ofArray limits <;> simp only [hv, Bind.bind, Except.bind] at h
  · contradiction
  · split at h
    · rename_i sub
      cases h
      refine ⟨by simp only [Array.toList_map, find_charge], ?_⟩
      intro c hc
      simp only [entries, List.toList_toArray, List.mem_map] at hc
      obtain ⟨⟨k,v⟩, hmem, rfl⟩ := hc
      apply (mem_ofArray hv k).mp
      rw [ExtTreeMap.mem_iff_contains]
      exact List.all_eq_true.mp sub k (by
        rw [← ExtTreeMap.map_fst_toList_eq_keys]; exact List.mem_map.mpr ⟨(k,v),hmem,rfl⟩)
    · contradiction

end Canonical

/-- The named capacity and currently charged load in an authority observation. -/
public structure Load where
  /-- The resource observed by the writer. -/
  name : String
  /-- Its configured capacity. -/
  limit : Nat
  /-- The combined charge from all its unsettled allocations. -/
  held : Nat
  deriving DecidableEq, Repr

/-- The exact work and named resource demands bound by one grant operation. -/
public structure Binding where
  /-- The original work descriptor consumed by the dispatch adapter. -/
  work : String
  /-- The resource demand, independent of the supplied row order. -/
  demand : Array Charge
  deriving DecidableEq

/-- One authority for a shared set of named capacities, parameterized over the
effect monad `m` and the five type parameters of `ReservedStoreM`. -/
public structure StoreM (m : Type → Type) (OperationId : Type := UInt64)
    (Claimant : Type := UInt64) (Descriptor : Type := String)
    (Decision : Type := Outcome) (Read : Type := Observation Decision) where
  /-- Exact grant, dispatch, and settlement operations. Grant descriptors
  bind the work and demand. Each fresh grant checks all limits at commit. -/
  authority : ReservedStoreM m OperationId Claimant Descriptor Decision Read
  /-- Every configured resource and its charged load from one committed read. -/
  capacity : m (Array Load)
  /-- Observe the generation's winning assignment and original work only
  while the supplied exact grant is still charged. This single snapshot
  includes a winner that has already resolved or settled. A missing result
  conveys no evidence of replacement or permission to act. -/
  winnerWhileHeld : Agent.ExecutionAuthority.Handle OperationId Claimant Descriptor →
    m (Option (GrantRecovery.Dispatch OperationId Claimant Descriptor))

/-- IO-specialized named-capacity store over any `ReservedStore` decision/read pair. -/
public abbrev Store (OperationId : Type := UInt64) (Claimant : Type := UInt64)
    (Descriptor : Type := String) (Decision : Type := Outcome) (Read : Type := Observation Decision) :=
  StoreM IO OperationId Claimant Descriptor Decision Read

end Hydra.Completion.ResourceReservation
