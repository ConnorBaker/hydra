module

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

private def insertUnique {α : Type} (key : α → String) (val : α → Nat)
    (dupMsg : String) (raw : List α) (acc : Std.ExtTreeMap String Nat compare) :
    Except String (Std.ExtTreeMap String Nat compare) :=
  match raw with
  | [] => .ok acc
  | item :: rest =>
    let k := key item
    if acc.contains k then .error dupMsg
    else insertUnique key val dupMsg rest (acc.insert k (val item))

private def ofNamedArray {α : Type} (key : α → String) (val : α → Nat)
    (dupMsg blankMsg : String) (raw : Array α) :
    Except String { m : Std.ExtTreeMap String Nat compare // ∀ k ∈ m, (!k.trimAscii.isEmpty) = true } := do
  let m ← insertUnique key val dupMsg raw.toList ∅
  if h : m.keys.all (fun k => !k.trimAscii.isEmpty) = true then
    return ⟨m, fun k hk => by
      have hkm : k ∈ m.keys := by
        rw [← Std.ExtTreeMap.map_fst_toList_eq_keys]
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp hk)
        exact List.mem_map.mpr ⟨(k, v), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hv, rfl⟩
      exact List.all_eq_true.mp h k hkm⟩
  else
    throw blankMsg

private theorem pairwise_lt_of_namedMap {α : Type} (mk : String → Nat → α) (name : α → String)
    (hname : ∀ k v, name (mk k v) = k) (m : Std.ExtTreeMap String Nat compare) :
    (m.toList.map (fun p => mk p.1 p.2)).Pairwise (fun a b => name a < name b) := by
  have hord := Std.ExtTreeMap.ordered_keys_toList (t := m)
  rw [List.pairwise_map]
  exact hord.imp fun h => by
    simp only [hname]
    exact string_lt_of_compare_eq_lt h

private theorem keys_nodup_of_namedMap {α : Type} (mk : String → Nat → α) (name : α → String)
    (hname : ∀ k v, name (mk k v) = k) (m : Std.ExtTreeMap String Nat compare) :
    ((m.toList.map (fun p => mk p.1 p.2)).map name).Nodup := by
  have h := Std.ExtTreeMap.nodup_keys (t := m)
  rw [List.map_map]
  simpa [Function.comp_def, hname, Std.ExtTreeMap.map_fst_toList_eq_keys] using h

private theorem nodup_of_namedMap {α : Type} (mk : String → Nat → α) (name : α → String)
    (hname : ∀ k v, name (mk k v) = k) (m : Std.ExtTreeMap String Nat compare) :
    (m.toList.map (fun p => mk p.1 p.2)).Nodup :=
  List.Nodup.of_map name (keys_nodup_of_namedMap mk name hname m)

/-- Canonical, strictly name-sorted, nonblank resource limits. -/
public structure CanonicalLimits where
  private mk ::
  /-- Backing extensional ordered map from resource name to limit. -/
  map : Std.ExtTreeMap String Nat compare
  /-- Every resource name is nonblank after ASCII trimming. -/
  nonblank : ∀ k ∈ map, (!k.trimAscii.isEmpty) = true
  deriving DecidableEq

/-- Resource limits in strictly ascending resource-name order. -/
@[expose] public def CanonicalLimits.entries (limits : CanonicalLimits) : Array Limit :=
  (limits.map.toList.map (fun p => ⟨p.1, p.2⟩)).toArray

/-- Strict ascending order of resource names (implies uniqueness). -/
public theorem CanonicalLimits.sorted (limits : CanonicalLimits) :
    limits.entries.toList.Pairwise (fun a b => a.name < b.name) := by
  simpa [entries] using pairwise_lt_of_namedMap Limit.mk Limit.name (fun _ _ => rfl) limits.map

/-- Canonical, strictly name-sorted, nonblank resource charges. -/
public structure CanonicalCharges where
  private mk ::
  /-- Backing extensional ordered map from resource name to charge units. -/
  map : Std.ExtTreeMap String Nat compare
  /-- Every resource name is nonblank after ASCII trimming. -/
  nonblank : ∀ k ∈ map, (!k.trimAscii.isEmpty) = true
  deriving DecidableEq

/-- Resource charges in strictly ascending resource-name order. -/
@[expose] public def CanonicalCharges.entries (charges : CanonicalCharges) : Array Charge :=
  (charges.map.toList.map (fun p => ⟨p.1, p.2⟩)).toArray

/-- Strict ascending order of resource names (implies uniqueness). -/
public theorem CanonicalCharges.sorted (charges : CanonicalCharges) :
    charges.entries.toList.Pairwise (fun a b => a.name < b.name) := by
  simpa [entries] using pairwise_lt_of_namedMap Charge.mk Charge.name (fun _ _ => rfl) charges.map

/-- Validate resource limits into canonical `Std.ExtTreeMap` form. Rejects blank or
duplicate resource names. -/
public def CanonicalLimits.ofArray (raw : Array Limit) : Except String CanonicalLimits := do
  let ⟨m, h⟩ ← ofNamedArray (·.name) (·.maximum)
    "resource limits require distinct names"
    "resource limits require nonblank names" raw
  return ⟨m, h⟩

/-- Validate resource charges into canonical `Std.ExtTreeMap` form. Rejects blank or
duplicate resource names. -/
public def CanonicalCharges.ofArray (raw : Array Charge) : Except String CanonicalCharges := do
  let ⟨m, h⟩ ← ofNamedArray (·.name) (·.units)
    "resource demand requires distinct names"
    "resource demand requires nonblank names" raw
  return ⟨m, h⟩

/-- Strict sorting implies all resource limits have distinct names. -/
public theorem CanonicalLimits.names_nodup (limits : CanonicalLimits) :
    (limits.entries.toList.map (·.name)).Nodup := by
  simpa [entries] using keys_nodup_of_namedMap Limit.mk Limit.name (fun _ _ => rfl) limits.map

/-- Strict sorting implies all resource limit entries are distinct. -/
public theorem CanonicalLimits.nodup (limits : CanonicalLimits) :
    limits.entries.toList.Nodup := by
  simpa [entries] using nodup_of_namedMap Limit.mk Limit.name (fun _ _ => rfl) limits.map

/-- Strict sorting implies all resource charges have distinct names. -/
public theorem CanonicalCharges.names_nodup (charges : CanonicalCharges) :
    (charges.entries.toList.map (·.name)).Nodup := by
  simpa [entries] using keys_nodup_of_namedMap Charge.mk Charge.name (fun _ _ => rfl) charges.map

/-- Strict sorting implies all resource charge entries are distinct. -/
public theorem CanonicalCharges.nodup (charges : CanonicalCharges) :
    charges.entries.toList.Nodup := by
  simpa [entries] using nodup_of_namedMap Charge.mk Charge.name (fun _ _ => rfl) charges.map

/-- Align canonical charges to canonical limits via `Std.ExtTreeMap` lookup.
Missing resources produce `none` (distinct from `some 0`).
Returns an error if any charge references a resource absent from `limits`. -/
public def CanonicalCharges.alignTo (charges : CanonicalCharges) (limits : CanonicalLimits) :
    Except String { out : Array (Option Nat) // out.size = limits.entries.size } :=
  if charges.map.keys.all (fun k => limits.map.contains k) then
    .ok ⟨limits.entries.map (fun l => charges.map[l.name]?), by simp⟩
  else
    .error "resource demand references unconfigured resource"

/-- `alignTo` always produces one slot per configured limit. -/
public theorem CanonicalCharges.alignTo_size (charges : CanonicalCharges) (limits : CanonicalLimits)
    {out : { arr : Array (Option Nat) // arr.size = limits.entries.size }}
    (_h : charges.alignTo limits = .ok out) :
    out.val.size = limits.entries.size :=
  out.property

private theorem cmp_eq_beq (a b : String) : (compare a b == Ordering.eq) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨Std.LawfulEqOrd.eq_of_compare, fun h => h ▸ Std.ReflCmp.compare_self⟩

private theorem find?_map_eq_getElem? (m : Std.ExtTreeMap String Nat compare) (k : String) :
    ((m.toList.map (fun p => (⟨p.1, p.2⟩ : Charge))).find? (fun c => c.name == k)).map (·.units) =
      m[k]? := by
  have hpred : (fun p : String × Nat => (⟨p.1, p.2⟩ : Charge).name == k) =
      (fun x : String × Nat => compare x.1 k == Ordering.eq) := by
    funext p; exact (cmp_eq_beq p.1 k).symm
  rw [List.find?_map, Function.comp_def, hpred]
  cases hf : m.toList.find? (fun x : String × Nat => compare x.1 k == Ordering.eq) with
  | none =>
    simp only [Option.map_none]
    have hnot : k ∉ m := (Std.ExtTreeMap.find?_toList_eq_none_iff_not_mem (t := m) (k := k)).mp hf
    exact (Std.ExtTreeMap.getElem?_eq_none hnot).symm
  | some p =>
    simp only [Option.map_some]
    have ⟨_, hval⟩ := (Std.ExtTreeMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some
      (t := m) (k := k) (k' := p.1) (v := p.2)).mp hf
    exact hval.symm

/-- Soundness specification for `CanonicalCharges.alignTo`: the returned array
matches a name-keyed lookup over `charges` for every limit in `limits`, and
every charge names a configured limit. -/
public theorem CanonicalCharges.alignTo_spec (charges : CanonicalCharges) (limits : CanonicalLimits)
    {out : { arr : Array (Option Nat) // arr.size = limits.entries.size }}
    (h : charges.alignTo limits = .ok out) :
    out.val.toList = limits.entries.toList.map
        (fun l => (charges.entries.toList.find? (fun c => c.name == l.name)).map (·.units)) ∧
      ∀ c ∈ charges.entries.toList, ∃ l ∈ limits.entries.toList, l.name = c.name := by
  unfold CanonicalCharges.alignTo at h
  split at h
  · rename_i hsub
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨?_, ?_⟩
    · simp only [Array.toList_map, CanonicalCharges.entries]
      exact List.map_congr_left fun l _ => (find?_map_eq_getElem? charges.map l.name).symm
    · intro c hc
      simp only [CanonicalCharges.entries, List.mem_map] at hc
      obtain ⟨⟨k, v⟩, hmem, rfl⟩ := hc
      have hk_mem : k ∈ charges.map.keys := by
        rw [← Std.ExtTreeMap.map_fst_toList_eq_keys]
        exact List.mem_map.mpr ⟨(k, v), hmem, rfl⟩
      have hcont : limits.map.contains k = true := (List.all_eq_true.mp hsub) k hk_mem
      have hlim_mem : k ∈ limits.map := (Std.ExtTreeMap.contains_iff_mem).mp hcont
      obtain ⟨lv, hget⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp hlim_mem)
      refine ⟨⟨k, lv⟩, ?_, rfl⟩
      simp only [CanonicalLimits.entries, List.mem_map]
      exact ⟨(k, lv), (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hget, rfl⟩
  · simp at h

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
    (Decision : Type := Outcome) (Read : Type := Observation) where
  /-- Exact grant, dispatch, and settlement operations. Grant descriptors
  bind the work and demand. Each fresh grant checks all limits at commit. -/
  authority : ReservedStoreM m OperationId Claimant Descriptor Decision Read
  /-- Every configured resource and its charged load from one committed read. -/
  capacity : m (Array Load)
  /-- Observe the generation's winning assignment and original work only
  while the supplied exact grant is still charged. This single snapshot
  includes a winner that has already resolved or settled. A missing result
  conveys no evidence of replacement or permission to act. -/
  winnerWhileHeld : Key → GrantRecovery.Dispatch OperationId Claimant Descriptor →
    m (Option (GrantRecovery.Dispatch OperationId Claimant Descriptor))

/-- IO-specialized named-capacity store over any `ReservedStore` decision/read pair. -/
public abbrev StoreWith (OperationId : Type := UInt64) (Claimant : Type := UInt64)
    (Descriptor : Type := String) (Decision : Type := Outcome) (Read : Type := Observation) :=
  StoreM IO OperationId Claimant Descriptor Decision Read

/-- Default status-only named-capacity store. -/
public abbrev Store := StoreWith

/-- Named-capacity store retaining exact success evidence references. -/
public abbrev EvidenceStore (OperationId : Type := UInt64) (Claimant : Type := UInt64)
    (Descriptor : Type := String) (Reference : Type := ByteArray) :=
  StoreWith OperationId Claimant Descriptor (Evidenced.Decision Reference)
    (Evidenced.Observation Reference)

end Hydra.Completion.ResourceReservation
