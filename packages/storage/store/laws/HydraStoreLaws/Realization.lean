module

public import HydraStoreApi.AdmissibleRealization
public import HydraStoreApi.Realization
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Directed
import all HydraStoreApi.AdmissibleRealization
import Mathlib.Data.Set.Finite.Lattice

/-! Joint-projection, admissibility, extension, usability, citation, and acceptance laws for realizations. -/

namespace Hydra.Realization

section
variable {A B : Type*}

/-- Querying the outputs independently preserves the joint answer exactly
when every recombination of outputs from two admissible pairs is admissible. -/
public theorem independent_projections_exact_iff (joint : Set (A × B)) :
    (Prod.fst '' joint) ×ˢ (Prod.snd '' joint) = joint ↔
      ∀ x ∈ joint, ∀ y ∈ joint, (x.1, y.2) ∈ joint :=
  ⟨fun equal x hx y hy => equal ▸ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, fun recombine => Set.ext fun ⟨a, b⟩ =>
    ⟨fun ⟨⟨x, hx, ha⟩, ⟨y, hy, hb⟩⟩ => by simpa only [ha, hb] using recombine x hx y hy,
     fun hp => ⟨⟨(a, b), hp, rfl⟩, ⟨(a, b), hp, rfl⟩⟩⟩⟩

/-- The two equal-coordinate Boolean pairs permit a mixed pair in the
product of their projections. No admissible pair witnesses that answer. -/
public theorem independent_projections_can_add_outcomes :
    ∃ joint : Set (Bool × Bool),
      (false, true) ∈ (Prod.fst '' joint) ×ˢ (Prod.snd '' joint) ∧ (false, true) ∉ joint :=
  ⟨{p | p.1 = p.2}, ⟨⟨(false, false), rfl, rfl⟩, ⟨(true, true), rfl, rfl⟩⟩, Bool.noConfusion⟩

variable {Fact Derivation Name Artifact : Type*}

/-- A family of partial observations has a common extension exactly when
every two reports agree where both supply an output. Extension alone places
no acceptance requirements on the combined interpretation. -/
private theorem Interpretation.exists_extension_iff_agree {Index : Type*}
    (reports : Index → Interpretation Derivation Name Artifact) :
    (∃ combined, ∀ i, (reports i).Extends combined) ↔
      ∀ i j d, Set.EqOn ((reports i).output d) ((reports j).output d)
        {name | ((reports i).output d name).isSome ∧ ((reports j).output d name).isSome} := by
  simp only [Interpretation.extends_iff]
  classical
  constructor
  · rintro ⟨combined, ext⟩ i j d name ⟨hl, hr⟩
    let ⟨a, ha⟩ := Option.isSome_iff_exists.mp hl; let ⟨b, hb⟩ := Option.isSome_iff_exists.mp hr
    exact ha.trans (((ext i d name a ha).symm.trans (ext j d name b hb)).trans hb.symm)
  · intro agree
    refine ⟨fun d => some fun name => if h : ∃ i, ((reports i).output d name).isSome then (reports h.choose).output d name else none,
      fun i d name a seen => ?_⟩
    have present := Option.isSome_iff_exists.mpr ⟨a, seen⟩; have found : ∃ j, ((reports j).output d name).isSome := ⟨i, present⟩
    rw [Interpretation.output_eq]
    change (if h : ∃ j, ((reports j).output d name).isSome then (reports h.choose).output d name else none) = some a
    rw [dite_eq_left found]; exact (agree found.choose i d ⟨found.choose_spec, present⟩).trans seen

/-- Each singleton report comes from a complete admitted witness. The
reports combine consistently, but the policy allows only witnesses whose
two outputs agree, so the combined answer is inadmissible. -/
public theorem compatible_reports_without_joint_answer :
    let reports : Bool → Interpretation Unit Bool Bool :=
      fun i _ => some fun name => if name = i then some i else none
    let allowed : Demand Unit (Interpretation Unit Bool Bool) :=
      fun _ => Set.range fun i : Bool => fun _ : Unit => some fun _ : Bool => some i
    (∃ combined, ∀ i, (reports i).Extends combined) ∧
      (∀ i, (fun _ => i) ∈ admissibleResults allowed (fun _ => none) () [] {i} ∅) ∧
      (fun name => name.val) ∉ admissibleResults allowed (fun _ => none) () [] Set.univ ∅ := by
  intro reports allowed
  refine ⟨(Interpretation.exists_extension_iff_agree reports).mpr fun i j d name both => ?_,
    fun i => ⟨_, ⟨i, rfl⟩, (), Interpretation.resolveChain_nil .., fun _ => by simp [Interpretation.output_eq]⟩,
    fun ⟨_, ⟨i, rfl⟩, _, _, sup⟩ => by have h := sup ⟨!i, Set.mem_univ _⟩; cases i <;> simp [Interpretation.output_eq] at h⟩
  simp [reports, Interpretation.output_eq] at both; rw [← both.1, ← both.2]

variable {Id Key Provenance JobName Job Diagnostic Answer : Type*}

end

/-!
# Accepting a realization

The caller chooses the identity of the resolved input, what provenance
to retain about an attempt or import, and the criteria at the time of
the query. A single observation can bundle several supporting records.
The result of interest here is the selected artifacts. A caller asking
for provenance as part of its answer can still distinguish observations.
-/

namespace Acceptance

/-- A reported interpretation with the input and root it concerns.
Provenance may include how an address was resolved and by whom. -/
public structure Evidence (Input Derivation Name Artifact Provenance : Type*) where
  /-- Resolved input identity at the granularity chosen by the caller. -/
  input : Input
  /-- The derivation for which the evidence was obtained. -/
  root : Derivation
  /-- One interpretation, including any generated derivations. -/
  interpretation : Interpretation Derivation Name Artifact
  /-- Evidence about this observation's origin and freshness. -/
  provenance : Provenance

/-- Criteria fixed for one query. A caller can ignore a criterion by
making it constantly true, or change policy between queries. -/
public structure Policy (Record : Type*) where
  /-- Does this observation establish a valid realization? -/
  valid : Record → Prop
  /-- Does the caller accept its origin and resolution? -/
  trusted : Record → Prop
  /-- Does the observation meet the caller's current freshness requirement? -/
  fresh : Record → Prop

variable {Input Derivation Name Artifact Provenance : Type*}
local notation "Record" => Evidence Input Derivation Name Artifact Provenance

variable (policy : Policy (Evidence Input Derivation Name Artifact Provenance))
  (input : Input) (root : Derivation)

/-- All three criteria apply to the same evidence for this request. -/
@[expose] public def Accepts (e : Record) : Prop :=
  e.input = input ∧ e.root = root ∧ policy.valid e ∧ policy.trusted e ∧ policy.fresh e

/-- Only project to an interpretation after checking its evidence. -/
@[expose] public def allowed : Demand Record (Interpretation Derivation Name Artifact) :=
  fun facts => Evidence.interpretation '' {e ∈ facts | Accepts policy input root e}

variable (asDerivation : Artifact → Option Derivation) (chain : List Name) {names : Set Name}

/-- The evidence supplies the entire selection through one terminal
derivation, even when the set of requested names is empty. -/
@[expose] public def Supplies (e : Record) (answer : names → Artifact) : Prop :=
  ∃ terminal, e.interpretation.resolveChain asDerivation root chain = some terminal ∧
    ∀ name : names, e.interpretation.output terminal name = some (answer name)

/-- Characterize a justified answer by one observation satisfying both
the policy and the joint selection. -/
public theorem answer_iff (facts : Set Record) (answer : names → Artifact) :
    answer ∈ admissibleResults (allowed policy input root) asDerivation root chain names facts ↔
      ∃ e ∈ facts, Accepts policy input root e ∧ Supplies root asDerivation chain e answer := by
  rw [mem_admissibleResults_iff]
  exact ⟨fun ⟨_, ⟨e, ⟨h1, h2⟩, rfl⟩, h3⟩ => ⟨e, h1, h2, h3⟩,
    fun ⟨e, h1, h2, h3⟩ => ⟨_, ⟨e, ⟨h1, h2⟩, rfl⟩, h3⟩⟩

private theorem unique {e : Record} {left right : names → Artifact}
    (a : Supplies root asDerivation chain e left) (b : Supplies root asDerivation chain e right) : left = right := by
  obtain ⟨_, path, first⟩ := a; obtain ⟨_, path', second⟩ := b
  cases Option.some.inj (path.symm.trans path')
  exact funext fun name => Option.some.inj ((first name).symm.trans (second name))

/-- One newly accepted observation adds exactly its joint answer to
the query. Other accepted observations can justify other answers. -/
private theorem results_insert {e : Record} {answer : names → Artifact}
    (ok : Accepts policy input root e) (supplies : Supplies root asDerivation chain e answer)
    (facts : Set Record) :
    admissibleResults (allowed policy input root) asDerivation root chain names (insert e facts) =
      insert answer (admissibleResults (allowed policy input root) asDerivation root chain names facts) := by
  ext result; rw [answer_iff, Set.mem_insert_iff, answer_iff]
  exact ⟨fun ⟨item, mem, acc, obs⟩ => mem.elim (fun eq => .inl (unique root asDerivation chain obs (eq ▸ supplies)))
      (fun h => .inr ⟨item, h, acc, obs⟩),
    fun h => h.elim (fun eq => eq ▸ ⟨e, Set.mem_insert _ _, ok, supplies⟩)
      (fun ⟨item, mem, acc, obs⟩ => ⟨item, Set.mem_insert_of_mem _ mem, acc, obs⟩)⟩

/-- Replacing an accepted observation by another accepted one supplying
the same selected artifacts preserves all answers in any surrounding
evidence set. They need not agree on provenance or unrequested outputs. -/
public theorem substitute {a b : Record} {answer : names → Artifact}
    (ha : Accepts policy input root a) (hb : Accepts policy input root b)
    (sa : Supplies root asDerivation chain a answer) (sb : Supplies root asDerivation chain b answer)
    (facts : Set Record) :
    admissibleResults (allowed policy input root) asDerivation root chain names (insert a facts) =
    admissibleResults (allowed policy input root) asDerivation root chain names (insert b facts) := by
  rw [results_insert policy input root asDerivation chain ha sa,
    results_insert policy input root asDerivation chain hb sb]

end Acceptance

end Hydra.Realization
