module

public import HydraStore.Retention
public import HydraStoreApi.Capabilities
import HydraNixApi.Nix.Path
import all HydraStore.PublicationEvidence
import Std.Data.TreeMap.Lemmas

/-!
# Audited reads of a retained selection

The reader uses the local registry's handles to obtain one fresh receiving
observation. The requested identities constrain the result. Neither a worker
receipt nor a delivery route is needed to perform the read.
-/

namespace Hydra.Store.Retention

open PublicationEvidence Capabilities

/-- An operator supplies the registry and the handles to observe together.
The observation tag is a label, with the full receipt identifying the read. -/
public structure ReadContext where
  /-- The receiving registry that supplies the store selector and verification tools. -/
  registry : Registry
  /-- The retained bindings to check together, including any aliases. -/
  handles : Array Handle
  /-- The caller’s label for this receiving observation. -/
  observation : String

/-- A missing joint binding need not imply the absence of any store path. -/
public inductive ReadFailure where
  /-- The requested destination differs from the configured registry destination. -/
  | wrongDestination
  /-- The registry could not supply one live selection for all the handles. -/
  | noJointBinding
  /-- The captured set of root artifacts differs from the requested set. -/
  | differentRoots
  /-- A captured address failed the canonical store path check. -/
  | invalidAddress

/-- The recorded view certifies exactly the registrations checked by the
reader. Its acceptance set describes the capture, subject to the physical
store and trust correspondence established by the operator. -/
private def certificate (receipt : Receipt) (destination : String)
    (roots : Finset Artifact) (same : receipt.roots.toList.toFinset = roots) :
    CertifiedView destination Receipt Artifact String roots where
  view := {
    revision := receipt
    declared := fun source => {address | ∃ row, receipt.table[source.path]? = some row ∧
      row.artifact source.path = source ∧ address ∈ row.references}
    resolve := resolve receipt.table
    accepted := {a | resolve receipt.table a.path = some a}
  }
  artifacts := {a | resolve receipt.table a.path = some a}
  covers := by
    intro root requested
    have checked := receipt.checked
    simp only [checkClosure, Bool.and_eq_true] at checked
    have present : root ∈ receipt.roots := by simpa [← same] using requested
    exact of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp checked.1.2 root present)
  included := Set.Subset.rfl
  closed := by
    rintro source _ address ⟨row, found, _, edge⟩
    have checked := receipt.checked
    simp only [checkClosure, Bool.and_eq_true] at checked
    have refs := List.all_eq_true.mp checked.2 (source.path, row)
      (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
    obtain ⟨target, resolved⟩ := Option.isSome_iff_exists.mp
      (Array.all_eq_true_iff_forall_mem.mp refs address edge)
    exact ⟨target, by change resolve _ _ = _; rw [resolve_path resolved]; exact resolved, resolved⟩

/-- Observe all handles before comparing the exact root set. A released
alias prevents success even if another handle protects the same artifact.
Keep cooperating mutations excluded through the direct queries. I/O
errors propagate, distinct from a completed read without a joint binding. -/
public def destinationReader :
    DestinationReader ReadContext String Receipt Artifact String ReadFailure where
  read context destination roots := do
    unless context.registry.destination = destination do
      return .error (.refused .wrongDestination)
    let result ← context.registry.withSelectedObservation context.handles context.observation
      fun receipt _ => do
        if same : receipt.roots.toList.toFinset = roots then
          unless receipt.table.keys.all (fun p => (Nix.pathName? receipt.scope.storeDir p).isSome) do
            return .error (.uncertain .invalidAddress)
          receipt.auditSelection context.registry.client
          return .ok (certificate receipt destination roots same)
        else
          return .error (.uncertain .differentRoots)
    return result.getD (.error (.uncertain .noJointBinding))

end Hydra.Store.Retention
