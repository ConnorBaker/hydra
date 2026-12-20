module

public import HydraSystemLaws.Store.PublicationRefinement.Joint
import all HydraStore.PublicationEvidence
import all HydraSystemLaws.Store.PublicationRefinement
import Mathlib.Data.Set.Lattice.Indexed
public import HydraFoundationProof.WP

/-! Group the closed single-output bindings of a joint receiving capture
by job. A projection is a logical certificate from that capture. It does
not assert that a second sequence of store commands ran. -/

namespace Hydra.Store.PublicationRefinement.Joint

open PublicationEvidence JobPublication
open Hydra.Protocol.JointObservation

/-- Two bindings that disagree even on a dependency cannot both be included
in a single expected table. -/
public theorem conflicting_rows {left right : Table} {path : String} {a b : Metadata}
    (first : left[path]? = some a) (second : right[path]? = some b) (different : a ≠ b) :
    ¬ ∃ merged, agreesOnRows merged left = true ∧ agreesOnRows merged right = true := by
  rintro ⟨_, l, r⟩
  exact different (Option.some.inj ((agreesOnRows_lookup l first).symm.trans
    (agreesOnRows_lookup r second)))

private theorem closed_union {Name : Type} [Nonempty Name] {selected : Name → Artifact}
    {binding : Name → Table} {table : Table} {roots : Array Artifact}
    (closed : ∀ k, checkClosure (binding k) #[selected k] = true)
    (rows : ∀ (path : String) (m : Metadata), table[path]? = some m ↔ ∃ k, (binding k)[path]? = some m)
    (covered : ∀ a, a ∈ roots ↔ a ∈ Set.range selected) :
    checkClosure table roots = true := by
  simp only [checkClosure, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
    List.all_eq_true, Bool.not_eq_true', Array.isEmpty_eq_false_iff] at closed ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨k⟩ := (inferInstance : Nonempty Name)
    have mem := (covered _).mpr (Set.mem_range_self k)
    rintro rfl
    simp at mem
  · intro a ha
    obtain ⟨k, rfl⟩ := (covered a).mp ha
    have root : resolve (binding k) (selected k).path = some (selected k) :=
      of_decide_eq_true ((closed k).1.2 _ (by simp))
    unfold resolve at root
    obtain ⟨m, found, same⟩ := Option.map_eq_some_iff.mp root
    exact decide_eq_true (Option.map_eq_some_iff.mpr ⟨m, (rows _ _).mpr ⟨k, found⟩, same⟩)
  · rintro ⟨path, m⟩ found address ref
    obtain ⟨k, row⟩ := (rows _ _).mp (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found)
    have dep := (closed k).2 (path, m) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row)
      address ref
    obtain ⟨a, resolved⟩ := Option.isSome_iff_exists.mp dep
    unfold resolve at resolved
    obtain ⟨metadata, lookup, same⟩ := Option.map_eq_some_iff.mp resolved
    exact Option.isSome_iff_exists.mpr ⟨a, Option.map_eq_some_iff.mpr
      ⟨metadata, (rows _ _).mpr ⟨k, lookup⟩, same⟩⟩

/-- One capture against a merged table supplies all the receiving premises
for a run. Each selected name contributes a closed binding whose rows
occur both in the merge and at its job's origin. Other jobs need not share
that origin. The caller identifies the bindings, scopes and selectors and
supplies one live interpretation of the captured table. -/
public theorem capture_projections {Job : Type*}
    {request : Job → Capabilities.Request String String}
    {transcript : Job → Realization.ChainObservation} {origin : Job → Receipt}
    (query : ∀ n, Query (request n) (transcript n) (origin n))
    {nix : System.FilePath} {client : Nix.Client} {scope : Scope} {roots : Array Artifact}
    {expected : Table} {s t : Hydra.WP.World} {whole : Receipt}
    (captured : capture nix client scope roots (some expected) s = .ok whole t)
    (target : ∀ n, (query n).scope = scope ∧ (query n).selector = client.store ∧
      (origin n).scope.storeDir = scope.storeDir)
    (nonempty : ∀ n, (request n).names.Nonempty)
    (coverage : {a | a ∈ roots} = ⋃ n, Set.range (query n).selected.result.output)
    (binding : ∀ n, (request n).names → Table)
    (closed : ∀ n k, checkClosure (binding n k) #[(query n).selected.result.output k] = true)
    (merged : ∀ n k, agreesOnRows expected (binding n k) = true)
    (original : ∀ n k, agreesOnRows (origin n).table (binding n k) = true)
    {view : DestinationObservation Artifact String}
    (coherent : Coherent whole.table view.references view.resolve view.accepted) :
    ∃ receiving : Job → Receipt,
      (∀ n, Delivered check (query n) (receiving n)) ∧
      (∀ n, Coherent (receiving n).table view.references view.resolve view.accepted) ∧
      (∀ n, (receiving n).roots = whole.roots.filter
        (fun a => decide (a ∈ (query n).selected.result.roots))) ∧
      (∀ n, agreesOnRows whole.table (receiving n).table = true) ∧
      ∀ n (path : String) (m : Metadata), (receiving n).table[path]? = some m ↔
        ∃ k, (binding n k)[path]? = some m := by
  classical
  obtain ⟨address, selector, asked, equal, _⟩ := capture_calls captured
  have same : sameMetadata whole.table expected = true :=
    decide_eq_true (equal expected (by simp))
  let part (n : Job) := whole.table.filter fun path m =>
    decide (∃ k, (binding n k)[path]? = some m)
  have rows (n : Job) (path : String) (m : Metadata) :
      (part n)[path]? = some m ↔ ∃ k, (binding n k)[path]? = some m := by
    simp only [part, Std.TreeMap.getElem?_filter', Option.filter_eq_some_iff, decide_eq_true_eq]
    refine and_iff_right_of_imp ?_
    rintro ⟨k, found⟩
    exact (sameMetadata_lookup same).trans (agreesOnRows_lookup (merged n k) found)
  let selected (n : Job) := whole.roots.filter
    (fun a => decide (a ∈ (query n).selected.result.roots))
  have covered (n : Job) (a : Artifact) :
      a ∈ selected n ↔ a ∈ Set.range (query n).selected.result.output := by
    simp only [selected, Array.mem_filter, decide_eq_true_eq, asked]
    rw [← Finset.mem_coe, (query n).selected.result.coe_roots]
    apply and_iff_right_of_imp
    intro member
    change a ∈ {x | x ∈ roots}
    rw [coverage]
    exact Set.mem_iUnion_of_mem n member
  have valid (n : Job) : checkClosure (part n) (selected n) = true := by
    obtain ⟨k, hk⟩ := nonempty n
    let : Nonempty (request n).names := ⟨⟨k, hk⟩⟩
    exact closed_union (closed n) (rows n) (covered n)
  let receiving (n : Job) : Receipt :=
    ⟨whole.scope, whole.selector, part n, selected n, valid n⟩
  have included (n : Job) : agreesOnRows whole.table (part n) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨path, m⟩ found
    have row := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found
    simp only [part, Std.TreeMap.getElem?_filter', Option.filter_eq_some_iff] at row
    exact decide_eq_true row.1
  refine ⟨receiving, ?_, ?_, fun _ => rfl, included, rows⟩
  · intro n
    have exactRoots : (selected n).toList.toFinset = (query n).selected.result.roots := by
      ext a
      rw [List.mem_toFinset, Array.mem_toList_iff, covered, ← (query n).selected.result.coe_roots]
      rfl
    have agree : agreesOnRows (origin n).table (part n) = true := by
      apply List.all_eq_true.mpr
      rintro ⟨path, m⟩ found
      obtain ⟨k, row⟩ := (rows n path m).mp (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found)
      exact decide_eq_true (agreesOnRows_lookup (original n k) row)
    obtain ⟨label, store, directory⟩ := target n
    rw [delivered_iff]
    simp [check, checkDestination, receiving, address, selector, label, store, directory,
      exactRoots, agree]
  · intro n path m found
    exact coherent (agreesOnRows_lookup (included n) found)

end Hydra.Store.PublicationRefinement.Joint
