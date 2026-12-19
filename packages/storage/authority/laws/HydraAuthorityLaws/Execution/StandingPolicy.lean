module

public import HydraAuthorityLaws.StandingDemand
public import Mathlib.Basic.Rel
import all HydraAuthorityLaws.StandingDemand

/-!
# Request withdrawal and shared work

Each outstanding request generation may justify work. Several generations
may justify the same work item when the request policies permit sharing.
Withdrawal changes the active generations. Physical execution and
publication have their own authority and effects.
-/

namespace Hydra.StandingPolicy

variable {Request Work : Type*}

/-- The active request generations that justify this work item. -/
public def reasons (supports : SetRel Request Work) (active : Set Request) (work : Work) :
    Set Request :=
  active ∩ supports.preimage {work}

public theorem mem_reasons_iff {supports : SetRel Request Work} {active : Set Request}
    {work : Work} {request : Request} :
    request ∈ reasons supports active work ↔ request ∈ active ∧ (request, work) ∈ supports := by
  simp [reasons, SetRel.mem_preimage]

/-- The work justified by active generations is the relational image.
Membership means that at least one reason remains. -/
public theorem mem_image_iff_reasons {supports : SetRel Request Work} {active : Set Request}
    {work : Work} : work ∈ supports.image active ↔ (reasons supports active work).Nonempty := by
  simp only [SetRel.mem_image, Set.nonempty_def, mem_reasons_iff]

/-- Withdrawing generations removes precisely their own reasons for each work item. -/
public theorem reasons_withdraw (supports : SetRel Request Work) (active withdrawn : Set Request)
    (work : Work) :
    reasons supports (active \ withdrawn) work = reasons supports active work \ withdrawn := by
  ext request
  simp only [mem_reasons_iff, Set.mem_sdiff]
  exact ⟨fun ⟨⟨isActive, keep⟩, justifies⟩ => ⟨⟨isActive, justifies⟩, keep⟩,
    fun ⟨⟨isActive, justifies⟩, keep⟩ => ⟨⟨isActive, keep⟩, justifies⟩⟩

/-- A previously justified item loses its last reason exactly when every
active generation justifying it was withdrawn. -/
public theorem work_removed_iff (supports : SetRel Request Work) (active withdrawn : Set Request)
    (work : Work) :
    work ∈ supports.image active \ supports.image (active \ withdrawn) ↔
      (reasons supports active work).Nonempty ∧ reasons supports active work ⊆ withdrawn := by
  rw [Set.mem_sdiff, mem_image_iff_reasons, mem_image_iff_reasons, reasons_withdraw,
    Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty]

variable {Id Key Provenance Name Job Diagnostic : Type*}

/-- Accepted requests that still need evidence determine the standing work
obligations at this observation. -/
public abbrev outstandingWork (supports : SetRel Request Work) (permitted : Request → Set (Id × Key))
    (accepted : Set Request) (observed : Set (Evaluation.Result Id Key Provenance Name Job Diagnostic)) :
    Set Work :=
  supports.image (StandingDemand.outstanding permitted accepted observed)

/-- Withdrawal and reconciliation commute at the level of request identities.
Qualifying evidence and prior request attribution are unchanged. -/
public theorem outstanding_withdraw (permitted : Request → Set (Id × Key)) (accepted withdrawn : Set Request)
    (observed : Set (Evaluation.Result Id Key Provenance Name Job Diagnostic)) :
    StandingDemand.outstanding permitted (accepted \ withdrawn) observed =
      StandingDemand.outstanding permitted accepted observed \ withdrawn := by
  simp only [StandingDemand.outstanding, Set.sdiff_sdiff, Set.union_comm]

/-- A withdrawal can remove standing work only by removing every one of its
outstanding reasons at the same evidence observation. -/
public theorem outstandingWork_removed_iff (supports : SetRel Request Work)
    (permitted : Request → Set (Id × Key)) (accepted withdrawn : Set Request)
    (observed : Set (Evaluation.Result Id Key Provenance Name Job Diagnostic)) (work : Work) :
    work ∈ outstandingWork supports permitted accepted observed \
      outstandingWork supports permitted (accepted \ withdrawn) observed ↔
      let priorReasons := reasons supports (StandingDemand.outstanding permitted accepted observed) work
      priorReasons.Nonempty ∧ priorReasons ⊆ withdrawn := by
  simp only [outstandingWork, outstanding_withdraw]
  exact work_removed_iff supports (StandingDemand.outstanding permitted accepted observed) withdrawn work

/-- Combining two evidence batches retains work with an accepted reason
that survives both batches. The common reason is one request generation. -/
public theorem mem_outstandingWork_union_iff (supports : SetRel Request Work)
    (permitted : Request → Set (Id × Key)) (accepted : Set Request)
    (left right : Set (Evaluation.Result Id Key Provenance Name Job Diagnostic)) (work : Work) :
    work ∈ outstandingWork supports permitted accepted (left ∪ right) ↔
      (reasons supports (StandingDemand.outstanding permitted accepted left) work ∩
        reasons supports (StandingDemand.outstanding permitted accepted right) work).Nonempty := by
  simp only [outstandingWork, StandingDemand.outstanding_union, mem_image_iff_reasons,
    Set.nonempty_def, Set.mem_inter_iff, mem_reasons_iff]
  exact ⟨fun ⟨request, ⟨leftActive, rightActive⟩, justifies⟩ =>
      ⟨request, ⟨leftActive, justifies⟩, rightActive, justifies⟩,
    fun ⟨request, ⟨leftActive, justifies⟩, rightActive, _⟩ =>
      ⟨request, ⟨leftActive, rightActive⟩, justifies⟩⟩

/-- Two generations can justify the same item. Each evidence batch can
leave a different reason active, while the union discharges both. -/
public theorem work_projection_loses_reconciliation :
    let evidence (id : Bool) : Evaluation.Result Bool Unit Unit Unit Unit Unit :=
      ⟨⟨id, (), ()⟩, ⟨fun _ => some (.ok ()), Set.univ⟩⟩
    let permitted (request : Bool) : Set (Bool × Unit) := {(request, ())}
    let supports : SetRel Bool Unit := Set.univ
    () ∈ outstandingWork supports permitted Set.univ {evidence false} ∧
      () ∈ outstandingWork supports permitted Set.univ {evidence true} ∧
      () ∉ outstandingWork supports permitted Set.univ ({evidence false} ∪ {evidence true}) := by
  simp only [outstandingWork, SetRel.mem_image, StandingDemand.outstanding, StandingDemand.discharged,
    Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_univ, Set.mem_singleton_iff, Set.mem_union, true_and,
    and_true]
  refine ⟨⟨true, ?_⟩, ⟨false, ?_⟩, ?_⟩
  · rintro ⟨result, rfl, incompatible⟩
    exact Bool.noConfusion (Prod.mk.inj incompatible).1
  · rintro ⟨result, rfl, incompatible⟩
    exact Bool.noConfusion (Prod.mk.inj incompatible).1
  · rintro ⟨request, still⟩
    cases request
    · exact still ⟨_, Or.inl rfl, rfl⟩
    · exact still ⟨_, Or.inr rfl, rfl⟩

/-- Equal active generations and equal work sets can have different results
after withdrawal. An implementation must retain evidence of who justifies
the work to preserve this operation. -/
public theorem work_projection_loses_withdrawal :
    let shared : SetRel Bool Bool := {(false, false), (true, false), (true, true)}
    let separate : SetRel Bool Bool := {(false, false), (true, true)}
    shared.image Set.univ = separate.image Set.univ ∧
      false ∈ shared.image (Set.univ \ {false}) ∧ false ∉ separate.image (Set.univ \ {false}) := by
  refine ⟨?_, ?_, ?_⟩
  · ext work
    rw [SetRel.mem_image, SetRel.mem_image]
    constructor
    · intro _
      refine ⟨work, Set.mem_univ _, ?_⟩
      cases work <;> simp
    · rintro ⟨request, active, supports⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at supports
      exact ⟨request, active, supports.elim Or.inl (Or.inr ∘ Or.inr)⟩
  · exact SetRel.mem_image.mpr ⟨true, by simp, by simp⟩
  · rw [SetRel.mem_image]
    rintro ⟨request, surviving, supports⟩
    cases request <;> simp_all

end Hydra.StandingPolicy
