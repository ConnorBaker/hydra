module

public import HydraStore.Retention
public import HydraStoreNixLaws.Closure
import Std.Data.TreeMap.Lemmas

/-! Laws for retained store closures. -/

namespace Hydra.Store.Retention

open PublicationEvidence

/-- Looking up any address in the verified observation gives the metadata
originally recorded for the retention operation. -/
public theorem Retained.metadata_eq (retained : Retained) (address : String) :
    retained.original[address]? = retained.observation.table[address]? :=
  sameMetadata_lookup retained.exactMetadata

/-- The current receipt justifies usability under a coherent view. Keeping
the root live and preserving store contents through an interval are separate
deployment premises. -/
public theorem Retained.usable (retained : Retained) {declared : Artifact → Set String}
    {resolution : String → Option Artifact} {accepted : Set Artifact}
    (coherent : Coherent retained.observation.table declared resolution accepted) :
    AddressedClosure.usable declared resolution accepted
      {root | root ∈ retained.observation.roots} :=
  retained.observation.usable coherent

/-- The table of a retained observation is closed under `tableClosureOp`. -/
public theorem Retained.table_isClosed (retained : Retained) :
    (Closure.tableClosureOp retained.observation.table).IsClosed
      {path : String | path ∈ retained.observation.table} :=
  Closure.checkClosure_table_isClosed retained.observation.checked

/-- The closure of the retained root paths stays inside the observed table. -/
public theorem Retained.closure_subset_table (retained : Retained) :
    Closure.tableClosureOp retained.observation.table
        {path : String | ∃ root ∈ retained.observation.roots, root.path = path} ⊆
      {path : String | path ∈ retained.observation.table} := by
  refine (retained.table_isClosed).closure_le_iff.mpr ?_
  rintro path ⟨root, hroot, rfl⟩
  have checked := retained.observation.checked
  simp only [checkClosure, Bool.and_eq_true] at checked
  have hroots := Array.all_eq_true_iff_forall_mem.mp checked.1.2 root hroot
  have hres := of_decide_eq_true hroots
  change resolve retained.observation.table root.path = some root at hres
  unfold resolve at hres
  obtain ⟨metadata, hmeta, _⟩ := Option.map_eq_some_iff.mp hres
  exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [hmeta])
