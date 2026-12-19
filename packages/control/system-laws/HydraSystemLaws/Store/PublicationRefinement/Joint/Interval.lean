module

public import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
public import HydraStoreLaws.Execution.PublicationRetention
import HydraEvaluationLaws.Execution.JobPublication.Reads
import HydraStoreLaws.Execution.PublicationCompletion
import all HydraSystemLaws.Store.PublicationTransfer
import all HydraStore.PublicationEvidence
import all HydraStoreLaws.Execution.StoreObservation

/-! Follow a checked multi-root receipt through collection and changes of
policy. GC protection can change hands. Its physical effect must cover the
selected closure at each transition. Trust is a separate observation. -/

namespace Hydra.Store.PublicationRefinement.Joint

open Availability PublicationEvidence JobPublication RetentionRelease
local notation "View" => DestinationObservation Artifact String

/-- Artifacts reachable from the requested roots, excluding any unrelated
rows in a closed upper bound. -/
@[expose] public def required (receipt : Receipt) : Set Artifact :=
  referenceClosure (recordedView receipt.table).resolved.refersTo {a | a ∈ receipt.roots}

/-- Exact registration and complete outgoing addresses at the selected
objects. Other objects and trust policy can vary independently. -/
@[expose] public def Present (receipt : Receipt) (view : View) : Prop :=
  ∀ a ∈ required receipt, view.resolve a.path = some a ∧
    (recordedView receipt.table).references a = view.references a

variable {receipt : Receipt} {view : View}

private theorem recorded (receipt : Receipt) :
    Transfer (recordedView receipt.table) (recordedView receipt.table)
      {a | a ∈ receipt.roots} :=
  transfer_of_receipt receipt (agreesOnRows_of_sameMetadata (by simp [sameMetadata]))
    (recorded_coherent _) (recorded_coherent _)

/-- A coherent receiving read initializes both registration and trust. -/
public theorem present_of_coherent
    (coherent : Coherent receipt.table view.references view.resolve view.accepted) :
    Present receipt view ∧ required receipt ⊆ view.accepted := by
  have exactRows := recorded_coherent receipt.table
  have subset := (recorded receipt).exact.2.2
  have each (a : Artifact) (member : a ∈ required receipt) :
      view.resolve a.path = some a ∧ a ∈ view.accepted ∧
        (recordedView receipt.table).references a = view.references a := by
    have found : resolve receipt.table a.path = some a := subset member
    unfold resolve at found
    obtain ⟨row, entry, same⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨resolved, accepted, refs⟩ := coherent entry
    rw [same] at resolved accepted refs
    have source := (exactRows entry).2.2
    rw [same] at source
    exact ⟨resolved, accepted, source.trans refs.symm⟩
  exact ⟨fun a ha => ⟨(each a ha).1, (each a ha).2.2⟩, fun a ha => (each a ha).2.1⟩

/-- Restrict the recorded transfer certificate to its actual reachable
objects and transport all resolutions to a later view. -/
public theorem Present.transfer (present : Present receipt view) :
    Transfer (recordedView receipt.table) {view with accepted := required receipt}
      {a | a ∈ receipt.roots} := by
  obtain ⟨objects, roots, _, closed⟩ := recorded receipt
  have inside : required receipt ⊆ objects := by
    intro a member
    obtain ⟨root, selected, reachable⟩ := (mem_referenceClosure ..).mp member
    clear member
    induction reachable with
    | refl => exact roots selected
    | tail _ edge ih =>
      obtain ⟨p, declared, resolves⟩ := edge
      obtain ⟨_, found, same, _⟩ := (closed _ ih).2 p declared
      exact Option.some.inj (same.symm.trans resolves) ▸ found
  refine ⟨required receipt, fun r hr => (mem_referenceClosure ..).mpr ⟨r, hr, .refl⟩,
    Set.Subset.rfl, ?_⟩
  intro a member
  refine ⟨(present a member).2, ?_⟩
  intro address declared
  obtain ⟨child, _, resolved, _⟩ := (closed a (inside member)).2 address declared
  obtain ⟨r, hr, reaches⟩ := (mem_referenceClosure ..).mp member
  have next : child ∈ required receipt :=
    (mem_referenceClosure ..).mpr ⟨r, hr, reaches.tail ⟨address, declared, resolved⟩⟩
  have registered := (present child next).1
  rw [resolve_path resolved] at registered
  exact ⟨child, next, resolved, registered⟩

/-- With the recorded graph present, acceptance of the exact closure
is sufficient for an address-total transfer in the actual receiving view.
An unresolved reference cannot disappear by dropping unsuccessful lookups. -/
public theorem Present.transfer_iff (present : Present receipt view) :
    Transfer (recordedView receipt.table) view {a | a ∈ receipt.roots} ↔
      required receipt ⊆ view.accepted := by
  refine ⟨fun transferred => transferred.exact.2.2, ?_⟩
  intro accepted
  obtain ⟨objects, covers, subset, closed⟩ := present.transfer
  exact ⟨objects, covers, subset.trans accepted, closed⟩

/-- The protection needed between adjacent cuts. A selected root can
be protected by a different, still registered ancestor. Preserve the exact
registration and direct addresses of what the active roots protect. -/
public structure Protected (roots active : Set Artifact) (before after : View) : Prop where
  /-- Every selected root has coverage before a possible collection. -/
  covered : roots ⊆ referenceClosure before.resolved.refersTo active
  /-- No removal, substitution or change of outgoing references under a live root. -/
  preserve : ∀ a ∈ referenceClosure before.resolved.refersTo active,
    before.resolve a.path = some a →
    after.resolve a.path = some a ∧ before.references a = after.references a

/-- Coverage of the roots propagates registration through the entire
selected closure, with no assumption about the next acceptance policy. -/
public theorem Present.next {after : View} {active : Set Artifact}
    (present : Present receipt view)
    (protection : Protected {a | a ∈ receipt.roots} active view after) :
    Present receipt after := by
  intro a member
  have same : referenceClosure view.resolved.refersTo {a | a ∈ receipt.roots} = required receipt :=
    present.transfer.exact.2.1
  obtain ⟨root, selected, reaches⟩ := (mem_referenceClosure ..).mp (same.symm ▸ member)
  obtain ⟨pin, held, path⟩ := (mem_referenceClosure ..).mp (protection.covered selected)
  obtain ⟨read, declared⟩ := present a member
  obtain ⟨retained, agrees⟩ := protection.preserve a
    ((mem_referenceClosure ..).mpr ⟨pin, held, path.trans reaches⟩) read
  exact ⟨retained, declared.trans agrees⟩

/-- A fixed destination owes the exact captured closure through the
inclusive last cut. Time zero is the final receiving observation. -/
@[expose] public def promise (receipt : Receipt) (last : Nat) : Promise Nat String Artifact :=
  ⟨{a | a ∈ receipt.roots}, {i | i ≤ last}, fun _ route => route = receipt.scope.destination,
    some (required receipt)⟩

/-- Loss of acceptance at a reachable identity, even temporarily, is
the remaining obstruction under uninterrupted physical protection. -/
public theorem kept_iff (views : String → Nat → View) (last : Nat) (active : Nat → Set Artifact)
    (coherent : let first := views receipt.scope.destination 0
      Coherent receipt.table first.references first.resolve first.accepted)
    (protect : let atCut := views receipt.scope.destination
      ∀ i < last, Protected {a | a ∈ receipt.roots} (active i) (atCut i) (atCut (i+1))) :
    let atCut := views receipt.scope.destination
    (∀ i ≤ last, Present receipt (atCut i)) ∧
      ((promise receipt last).kept (fun dest i => (views dest i).resolved) ↔
        ∀ i < last, ∀ a ∈ required receipt, a ∈ (atCut i).accepted → a ∈ (atCut (i+1)).accepted) := by
  intro atCut
  obtain ⟨start, accepted⟩ := present_of_coherent (receipt := receipt) (view := atCut 0) coherent
  have allCuts : ∀ i ≤ last, Present receipt (atCut i) := by
    intro i h
    induction i with
    | zero => exact start
    | succ i ih => exact (ih (Nat.le_of_succ_le h)).next (protect i h)
  refine ⟨allCuts, ?_⟩
  unfold promise
  rw [kept_iff_exact]
  constructor
  · intro kept i h a ha _
    exact (kept (i+1) h).2 ha
  · intro trust i h
    refine ⟨(allCuts i h).transfer.exact.2.1, ?_⟩
    change i ≤ last at h
    intro a ha
    induction i with
    | zero => exact accepted ha
    | succ i ih => exact trust i h a ha (ih (Nat.le_of_succ_le h))

/-- Carry the recorded roots to one receiving view through zero or more
changes of protection. The caller identifies these views with actual
observations. This relation alone does not date them or promise acceptance
between them. -/
@[expose] public def ProtectedUntil (receipt : Receipt) : View → View → Prop :=
  Relation.ReflTransGen fun before after =>
    ∃ active, Protected {a | a ∈ receipt.roots} active before after

/-- Each handoff preserves the registered closure, including its direct references. -/
public theorem ProtectedUntil.present {receipt first last}
    (steps : ProtectedUntil receipt first last) (initial : Present receipt first) :
    Present receipt last := by
  induction steps with
  | refl => exact initial
  | tail _ step ih =>
    obtain ⟨_, protectedStep⟩ := step
    exact ih.next protectedStep

/-- The caller identifies all endpoint views with the same physical
receiving observation. One interpretation must explain all names.
Acceptance is needed exactly on the union of reachable closures. -/
public theorem protected_direct_iff {Fact : Type*}
    (allowed : Demand Fact (Hydra.Realization.Interpretation String String Artifact))
    (facts : Set Fact) (drv : String) (names : Set String)
    (answer : names → Artifact) (receipts : names → Receipt) (view : View)
    (reads : ∀ i, (receipts i).roots = #[answer i] ∧
      ∃ first, Present (receipts i) first ∧ ProtectedUntil (receipts i) first view) :
    answer ∈ directResults allowed (fun _ => none) drv [] names view facts ↔
    (∃ interpretation ∈ allowed facts, ∀ i, interpretation.output drv i.val = some (answer i)) ∧
      (⋃ i, required (receipts i)) ⊆ view.accepted := by
  rw [mem_directResults_iff, ← AddressedClosure.usable_iff_exists_closed_subset,
    usable_range_iff, Set.iUnion_subset_iff]
  apply and_congr
  · simp only [Hydra.Realization.Interpretation.resolveChain_nil, Option.some.injEq,
      exists_eq_left']
  · apply forall_congr'
    intro i
    obtain ⟨one, _, initial, steps⟩ := reads i
    have present := steps.present initial
    have roots : {a | a ∈ (receipts i).roots} = ({answer i} : Set Artifact) := by
      ext a
      simp [one]
    rw [← roots]
    constructor
    · intro usable
      have resolved := ((AddressedClosure.usable_iff_resolved_usable_and_total
        _ _ _ _ view.resolved.refersTo (fun _ _ => Iff.rfl)).mp usable).1
      have closure : referenceClosure view.resolved.refersTo
          {a | a ∈ (receipts i).roots} = required (receipts i) :=
        present.transfer.exact.2.1
      rw [Availability.usable_iff, closure] at resolved
      exact resolved
    · exact fun accepted => (present.transfer_iff.mpr accepted).exact.1

local notation "World" => ST.Internal.Void IO.RealWorld

/-- Recover the selected registry capture and its actual verification
and final query. Pair their interpretation with the initial cut. The
lock supplies no evidence about subsequent protection or trust. -/
public theorem selected_interval {registry : Retention.Registry} {handles : Array Retention.Handle}
    {tag : String} {s t : World} {attachments : Array (Option String)}
    (observed : registry.observeSelectedWithAttachments handles tag s =
      .ok (some (receipt, attachments)) t) :
    receipt.scope = ⟨registry.destination, tag, registry.storeDir⟩ ∧
    receipt.selector = registry.client.store ∧
    ∃ u v b stdout live,
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      PublicationEvidence.Query registry.nix registry.client receipt.scope receipt.roots live v b ∧
      ∀ (views : String → Nat → View) (last : Nat) (active : Nat → Set Artifact),
        let atCut := views receipt.scope.destination
        (∀ path row, live[path]? = some row →
          (atCut 0).resolve path = some (row.artifact path) ∧
          (atCut 0).references (row.artifact path) = {a | a ∈ row.references}) →
        (∀ path ∈ receipt.table.toList.map Prod.fst, ∀ artifact,
          (atCut 0).resolve path = some artifact → artifact ∈ (atCut 0).accepted) →
        (∀ i < last, Protected {a | a ∈ receipt.roots} (active i) (atCut i) (atCut (i+1))) →
        ((promise receipt last).kept (fun dest i => (views dest i).resolved) ↔
          ∀ i < last, ∀ a ∈ required receipt, a ∈ (atCut i).accepted → a ∈ (atCut (i+1)).accepted) := by
  obtain ⟨_, _, _, b, captured⟩ := selected_capture observed
  obtain ⟨scope, selector, _, _, u, v, stdout, _, live, _, _, verify, lastRead, same⟩ :=
    capture_calls captured
  refine ⟨scope, selector, u, v, b, stdout, live, verify, by rw [scope]; exact lastRead, ?_⟩
  intro views last active atCut rows trusted protection
  exact (kept_iff (receipt := receipt) views last active
    (verified_rows (receiver := atCut 0) same rows trusted) protection).2

/-- A single temporary policy change defeats the interval promise, even
with every root continuously protected and identical endpoint views.
The omitted object can be a dependency rather than a selected root. -/
public theorem temporary_loss {object : Artifact} (needed : object ∈ required receipt)
    (coherent : Coherent receipt.table view.references view.resolve view.accepted) :
    let atCut := fun i : Nat =>
      {view with accepted := if i = 1 then view.accepted \ {object} else view.accepted}
    let roots := {a | a ∈ receipt.roots}
    atCut 0 = view ∧ atCut 2 = view ∧
    (∀ i < 2, Protected roots roots (atCut i) (atCut (i+1))) ∧
    ¬ (promise receipt 2).kept (fun _ i => (atCut i).resolved) := by
  intro atCut roots
  have protect : ∀ i < 2, Protected roots roots (atCut i) (atCut (i+1)) := by
    intro i _
    exact ⟨fun a ha => (mem_referenceClosure ..).mpr ⟨a, ha, .refl⟩,
      fun _ _ registered => ⟨registered, rfl⟩⟩
  refine ⟨rfl, rfl, protect, ?_⟩
  have criterion := (kept_iff (receipt := receipt) (fun _ => atCut) 2 (fun _ => roots)
    coherent protect).2
  intro kept
  have missing := criterion.mp kept 0 (by decide) object needed
    ((present_of_coherent (receipt := receipt) (view := view) coherent).2 needed)
  exact missing.2 rfl

end Hydra.Store.PublicationRefinement.Joint
