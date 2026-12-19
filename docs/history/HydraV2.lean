module

public import Mathlib

/-! # Hydra — denotational design, second prototype

A semantic reference model, not an implementation or executable scheduler.
The boundary parameters are Nix semantics, observations, authority, and the
possible behavior of the environment. The denotations do not prescribe a
transport, persistence model, execution topology, or data structure.

Finite evidence describes *what is sufficient*, not a sequence of commands.
An obligation concerning future time is not a fact established in the present.
-/

public section

namespace HydraV2
open Set Classical
open scoped BigOperators
noncomputable section

abbrev Time := ℝ
abbrev View (X A : Type) := X → A
abbrev Behavior (A : Type) := Time → A
abbrev Ref (X A : Type) := X → Option A
abbrev Ident := Nat

/-! ## 1. The meaning of demand: finitary, monotone observations.

Extensional equality is equality of results under every evidence context.
Finite supports are derived from the meaning; redundant supports disappear.
Finitarity is a deliberate restriction to positively witnessed observations.
Temporal contracts and revocable acceptance are modeled separately.
-/
structure Demand (F A : Type) where
  run : Set F → Set A
  mono : Monotone run
  finite : ∀ {K : Set F} {a : A}, a ∈ run K →
    ∃ w : Finset F, (↑w : Set F) ⊆ K ∧ a ∈ run (↑w : Set F)

namespace Demand
variable {F A B C : Type}

@[ext] theorem ext {d e : Demand F A} (h : ∀ K, d.run K = e.run K) : d = e := by
  cases d with
  | mk dr dm df =>
    cases e with
    | mk er em ef =>
      have hr : dr = er := funext h
      subst er
      rfl

def ofSupports (s : A → Set (Finset F)) : Demand F A where
  run K := {a | ∃ w ∈ s a, (↑w : Set F) ⊆ K}
  mono := by
    intro K L h a ha
    obtain ⟨w, hw, hK⟩ := ha
    exact ⟨w, hw, fun _ hf => h (hK hf)⟩
  finite := by
    intro K a ha
    obtain ⟨w, hw, hK⟩ := ha
    exact ⟨w, hK, w, hw, fun _ h => h⟩

def supports (d : Demand F A) (a : A) : Set (Finset F) :=
  {w | a ∈ d.run (↑w : Set F)}

theorem support_iff (d : Demand F A) (K : Set F) (a : A) :
    a ∈ d.run K ↔ ∃ w ∈ d.supports a, (↑w : Set F) ⊆ K := by
  constructor
  · intro h
    obtain ⟨w, hw, ha⟩ := d.finite h
    exact ⟨w, ha, hw⟩
  · rintro ⟨w, hw, hK⟩
    exact d.mono hK hw

theorem support_complete (d : Demand F A) : ofSupports d.supports = d := by
  apply ext; intro K; apply Set.ext; intro a
  exact (support_iff d K a).symm

theorem support_upward (d : Demand F A) (a : A) {u v : Finset F}
    (h : u ⊆ v) (hu : u ∈ d.supports a) : v ∈ d.supports a := by
  exact d.mono (show (↑u : Set F) ⊆ ↑v from fun _ hf => h hf) hu

/-- The inclusion order of observable results; no equality of plans required. -/
def entails (d e : Demand F A) : Prop := ∀ K, d.run K ⊆ e.run K

theorem entails_iff (d e : Demand F A) :
    entails d e ↔ ∀ a, d.supports a ⊆ e.supports a := by
  constructor
  · intro h a w hw; exact h _ hw
  · intro h K a ha
    obtain ⟨w, hw, hK⟩ := (support_iff d K a).mp ha
    exact (support_iff e K a).mpr ⟨w, h a hw, hK⟩

theorem entails_antisymm {d e : Demand F A} (h : entails d e) (h' : entails e d) : d = e := by
  apply ext; intro K; exact le_antisymm (h K) (h' K)

def minimalSupports (d : Demand F A) (a : A) : Set (Finset F) :=
  {w | w ∈ d.supports a ∧ ∀ v ∈ d.supports a, v ⊆ w → w ⊆ v}

/-- Each finite sufficient support contains an inclusion-minimal one. -/
theorem minimal_below (d : Demand F A) (a : A) (w : Finset F)
    (hw : w ∈ d.supports a) : ∃ v ∈ d.minimalSupports a, v ⊆ w := by
  classical
  let P : ℕ → Prop := fun n => ∃ v : Finset F,
    v ∈ d.supports a ∧ v ⊆ w ∧ v.card = n
  have hex : ∃ n, P n := ⟨w.card, w, hw, fun _ h => h, rfl⟩
  obtain ⟨v, hv, hvw, hcard⟩ := Nat.find_spec hex
  refine ⟨v, ⟨hv, ?_⟩, hvw⟩
  intro u hu huv
  by_contra hn
  have hp : P u.card := ⟨u, hu, fun _ hx => hvw (huv hx), rfl⟩
  have hmin := Nat.find_min' hex hp
  have hle : v.card ≤ u.card := by omega
  have he : u = v := Finset.eq_of_subset_of_card_le huv hle
  subst u
  exact hn (fun _ hx => hx)

theorem minimal_complete (d : Demand F A) : ofSupports d.minimalSupports = d := by
  apply ext; intro K; apply Set.ext; intro a
  constructor
  · rintro ⟨w, hw, hK⟩
    exact (support_iff d K a).mpr ⟨w, hw.1, hK⟩
  · intro ha
    obtain ⟨w, hw, hK⟩ := (support_iff d K a).mp ha
    obtain ⟨v, hv, hvw⟩ := minimal_below d a w hw
    exact ⟨v, hv, fun _ hf => hK (hvw hf)⟩

def choose (s : Set A) : Demand F A where
  run _ := s
  mono := fun _ _ _ _ h => h
  finite := by intro K a h; exact ⟨∅, by simp, h⟩

def pure (a : A) : Demand F A := choose {a}
def impossible : Demand F A := choose ∅
def require (w : Finset F) : Demand F Unit := ofSupports (fun _ => {w})
def fact (f : F) : Demand F Unit := require {f}

def alt (d e : Demand F A) : Demand F A where
  run K := d.run K ∪ e.run K
  mono := by
    intro K L h a ha
    exact ha.elim (fun hd => Or.inl (d.mono h hd)) (fun he => Or.inr (e.mono h he))
  finite := by
    intro K a ha
    rcases ha with hd | he
    · obtain ⟨w, hw, hd'⟩ := d.finite hd
      exact ⟨w, hw, Or.inl hd'⟩
    · obtain ⟨w, hw, he'⟩ := e.finite he
      exact ⟨w, hw, Or.inr he'⟩

def bind (d : Demand F A) (f : A → Demand F B) : Demand F B where
  run K := {b | ∃ a ∈ d.run K, b ∈ (f a).run K}
  mono := by
    intro K L h b hb
    obtain ⟨a, ha, hb'⟩ := hb
    exact ⟨a, d.mono h ha, (f a).mono h hb'⟩
  finite := by
    classical
    intro K b hb
    obtain ⟨a, ha, hb'⟩ := hb
    obtain ⟨u, hu, ha'⟩ := d.finite ha
    obtain ⟨v, hv, hb''⟩ := (f a).finite hb'
    refine ⟨u ∪ v, ?_, a, ?_, ?_⟩
    · intro x hx
      exact (Finset.mem_union.mp hx).elim (fun h => hu h) (fun h => hv h)
    · exact d.mono (show (↑u : Set F) ⊆ ↑(u ∪ v) from
        fun _ h => Finset.mem_union.mpr (Or.inl h)) ha'
    · exact (f a).mono (show (↑v : Set F) ⊆ ↑(u ∪ v) from
        fun _ h => Finset.mem_union.mpr (Or.inr h)) hb''

def map (f : A → B) (d : Demand F A) : Demand F B := bind d (fun a => pure (f a))
def both (d : Demand F A) (e : Demand F B) : Demand F (A × B) :=
  bind d fun a => map (fun b => (a,b)) e

def restrict (d : Demand F A) (p : A → Prop) : Demand F A :=
  bind d fun a => choose {b | a = b ∧ p a}

def ofOption (o : Option A) : Demand F A := choose {a | o = some a}
def holds (d : Demand F A) (K : Set F) : Prop := (d.run K).Nonempty

theorem bind_pure (d : Demand F A) : bind d pure = d := by
  apply ext; intro K; ext a
  change (∃ x ∈ d.run K, a = x) ↔ a ∈ d.run K
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro h; exact ⟨a, h, rfl⟩

theorem pure_bind (a : A) (f : A → Demand F B) : bind (pure a) f = f a := by
  apply ext; intro K; ext b
  change (∃ x, x = a ∧ b ∈ (f x).run K) ↔ b ∈ (f a).run K
  constructor
  · rintro ⟨x, rfl, h⟩; exact h
  · intro h; exact ⟨a, rfl, h⟩

theorem bind_assoc (d : Demand F A) (f : A → Demand F B) (g : B → Demand F C) :
    bind (bind d f) g = bind d (fun a => bind (f a) g) := by
  apply ext; intro K; ext c
  change (∃ b, (∃ a ∈ d.run K, b ∈ (f a).run K) ∧ c ∈ (g b).run K) ↔
    ∃ a ∈ d.run K, ∃ b ∈ (f a).run K, c ∈ (g b).run K
  constructor
  · rintro ⟨b, ⟨a, ha, hb⟩, hc⟩; exact ⟨a, ha, b, hb, hc⟩
  · rintro ⟨a, ha, b, hb, hc⟩; exact ⟨b, ⟨a, ha, hb⟩, hc⟩

theorem alt_idem (d : Demand F A) : alt d d = d := by
  apply ext; intro K; exact Set.union_self _

theorem alt_comm (d e : Demand F A) : alt d e = alt e d := by
  apply ext; intro K; exact Set.union_comm _ _

theorem alt_assoc (d e f : Demand F A) : alt (alt d e) f = alt d (alt e f) := by
  apply ext; intro K; exact Set.union_assoc _ _ _

theorem bind_alt (d e : Demand F A) (f : A → Demand F B) :
    bind (alt d e) f = alt (bind d f) (bind e f) := by
  apply ext; intro K; ext b
  change (∃ a, (a ∈ d.run K ∨ a ∈ e.run K) ∧ b ∈ (f a).run K) ↔
    (∃ a ∈ d.run K, b ∈ (f a).run K) ∨ (∃ a ∈ e.run K, b ∈ (f a).run K)
  constructor
  · rintro ⟨a, ha, hb⟩
    exact ha.elim (fun h => Or.inl ⟨a,h,hb⟩) (fun h => Or.inr ⟨a,h,hb⟩)
  · rintro (⟨a, ha, hb⟩ | ⟨a, ha, hb⟩)
    · exact ⟨a, Or.inl ha, hb⟩
    · exact ⟨a, Or.inr ha, hb⟩

/-- Partial satisfaction, the semantic basis of caching and incremental work. -/
def residual (d : Demand F A) (K : Set F) : Demand F A where
  run L := d.run (K ∪ L)
  mono := by
    intro L L' h
    exact d.mono (show K ∪ L ⊆ K ∪ L' from fun _ hx =>
      hx.elim Or.inl (fun hl => Or.inr (h hl)))
  finite := by
    classical
    intro L a ha
    obtain ⟨w, hw, ha'⟩ := d.finite ha
    let v := w.filter (fun x => x ∉ K)
    refine ⟨v, ?_, ?_⟩
    · intro x hx
      have h := Finset.mem_filter.mp (show x ∈ w.filter (fun x => x ∉ K) from hx)
      exact (hw h.1).resolve_left h.2
    · apply d.mono _ ha'
      intro x hx
      by_cases hk : x ∈ K
      · exact Or.inl hk
      · exact Or.inr (Finset.mem_filter.mpr ⟨hx,hk⟩)

theorem residual_empty (d : Demand F A) : residual d ∅ = d := by
  apply ext; intro L; change d.run (∅ ∪ L) = d.run L; rw [Set.empty_union]

theorem residual_union (d : Demand F A) (K L : Set F) :
    residual (residual d K) L = residual d (K ∪ L) := by
  apply ext; intro X
  change d.run (K ∪ (L ∪ X)) = d.run ((K ∪ L) ∪ X)
  rw [Set.union_assoc]

theorem residual_bind (d : Demand F A) (f : A → Demand F B) (K : Set F) :
    residual (bind d f) K = bind (residual d K) (fun a => residual (f a) K) := by
  apply ext; intro L; rfl

theorem require_iff (w : Finset F) (K : Set F) :
    holds (require w) K ↔ (↑w : Set F) ⊆ K := by
  constructor
  · rintro ⟨u, v, hv, hK⟩
    have he : v = w := hv
    simpa [he] using hK
  · intro h; exact ⟨(), w, rfl, h⟩

end Demand

/-! ## 2. Possible fulfillment: finite inference, not execution order.
Rules describe possible effects, never promises of successful execution.
Both an execution and an import may establish the same fact by different rules.
-/
structure Rule (F : Type) where
  needs : Finset F
  establishes : F

inductive Derivable {F : Type} (R : Set (Rule F)) (K : Set F) : F → Prop where
  | known {f} : f ∈ K → Derivable R K f
  | step {r} : r ∈ R → (∀ f ∈ r.needs, Derivable R K f) → Derivable R K r.establishes

def deductiveClosure {F : Type} (R : Set (Rule F)) (K : Set F) : Set F :=
  {f | Derivable R K f}

def closed {F : Type} (R : Set (Rule F)) (S : Set F) : Prop :=
  ∀ r ∈ R, (↑r.needs : Set F) ⊆ S → r.establishes ∈ S

theorem deduction_least {F : Type} {R : Set (Rule F)} {K S : Set F}
    (h : K ⊆ S) (hc : closed R S) : deductiveClosure R K ⊆ S := by
  intro f hf
  change Derivable R K f at hf
  induction hf with
  | known hk => exact h hk
  | step hr _ ih => exact hc _ hr (fun f hf => ih f hf)

theorem deduction_closed {F : Type} (R : Set (Rule F)) (K : Set F) :
    closed R (deductiveClosure R K) := by
  intro r hr hn; exact Derivable.step hr (fun f hf => hn hf)

theorem deduction_extensive {F : Type} (R : Set (Rule F)) (K : Set F) :
    K ⊆ deductiveClosure R K := fun _ h => Derivable.known h

theorem deduction_mono {F : Type} (R : Set (Rule F)) {K L : Set F} (h : K ⊆ L) :
    deductiveClosure R K ⊆ deductiveClosure R L :=
  deduction_least (fun _ hf => Derivable.known (h hf)) (deduction_closed R L)

theorem deduction_idem {F : Type} (R : Set (Rule F)) (K : Set F) :
    deductiveClosure R (deductiveClosure R K) = deductiveClosure R K := by
  exact le_antisymm (deduction_least (fun _ h => h) (deduction_closed R K))
    (deduction_extensive R _)

def possible {F A : Type} (R : Set (Rule F)) (K : Set F) (d : Demand F A) : Prop :=
  d.holds (deductiveClosure R K)

/-- Viable minimal evidence sets, excluding circular, ungrounded branches. -/
def viable {F A : Type} (R : Set (Rule F)) (K : Set F) (d : Demand F A) : Set (A × Finset F) :=
  {aw | aw.2 ∈ d.minimalSupports aw.1 ∧ (↑aw.2 : Set F) ⊆ deductiveClosure R K}

theorem possible_iff_viable {F A : Type} (R : Set (Rule F)) (K : Set F) (d : Demand F A) :
    possible R K d ↔ (viable R K d).Nonempty := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨w, hw, hK⟩ := (Demand.support_iff d _ a).mp ha
    obtain ⟨v, hv, hvw⟩ := Demand.minimal_below d a w hw
    exact ⟨(a,v), hv, fun _ hf => hK (hvw hf)⟩
  · rintro ⟨⟨a,w⟩, hw, hK⟩
    exact ⟨a, (Demand.support_iff d _ a).mpr ⟨w, hw.1, hK⟩⟩

/-- A prerequisite is relevant if it lies on a possible, unsatisfied branch.
The policy may select a smaller subset (or explicitly permit speculation). -/
def prerequisite {F : Type} (R : Set (Rule F)) (K : Set F) (goal need : F) : Prop :=
  goal ∉ K ∧ ∃ r ∈ R, r.establishes = goal ∧ need ∈ r.needs ∧
    (↑r.needs : Set F) ⊆ deductiveClosure R K

def relevant {F A : Type} (R : Set (Rule F)) (K : Set F) (d : Demand F A) (r : Rule F) : Prop :=
  r ∈ R ∧ r.establishes ∉ K ∧ (↑r.needs : Set F) ⊆ deductiveClosure R K ∧
    ∃ aw ∈ viable R K d, ∃ f ∈ aw.2,
      Relation.ReflTransGen (prerequisite R K) f r.establishes

/-- Unlike graph reachability, ungrounded self-justification proves nothing. -/
theorem unsupported_cycle {F : Type} (R : Set (Rule F)) (K : Set F) (U : Set F)
    (hk : Disjoint K U) (hu : ∀ r ∈ R, r.establishes ∈ U → ∃ f ∈ r.needs, f ∈ U) :
    Disjoint (deductiveClosure R K) U := by
  have hc : closed R Uᶜ := by
    intro r hr hn he
    obtain ⟨f,hf,hfu⟩ := hu r hr he
    exact hn hf hfu
  have hbase : K ⊆ Uᶜ := by
    intro f hf hfu
    exact Set.disjoint_left.mp hk hf hfu
  exact Set.disjoint_left.mpr (fun _ hf hu' => deduction_least hbase hc hf hu')

/-! ## 3. Time and evidence.
Accepted information can shrink when authority, trust, or relevance changes.
The monotone algebra above acts on a *fixed* context of accepted claims.
-/
structure Occurrence (A : Type) where
  id : Ident
  time : Time
  value : A

abbrev History (A : Type) := Set (Occurrence A)

def through {A : Type} (H : History A) (t : Time) : History A := {e ∈ H | e.time ≤ t}
def filterEvents {A : Type} (p : A → Prop) (H : History A) : History A := {e ∈ H | p e.value}

theorem filter_comp {A : Type} (p q : A → Prop) (H : History A) :
    filterEvents p (filterEvents q H) = filterEvents (fun a => q a ∧ p a) H := by
  ext e; simp only [filterEvents, Set.mem_setOf_eq, and_assoc]

theorem through_mono {A : Type} (H : History A) {s t : Time} (h : s ≤ t) :
    through H s ⊆ through H t := by
  intro e he; exact ⟨he.1, le_trans he.2 h⟩

structure Evidence (P F : Type) where
  issuer : P
  claim : F

abbrev EvidenceHistory (P F : Type) := History (Evidence P F)

def accepted {P F : Type} (trust : P → Occurrence (Evidence P F) → Prop)
    (consumer : P) (H : EvidenceHistory P F) (t : Time) : Set F :=
  {f | ∃ e ∈ through H t, trust consumer e ∧ e.value.claim = f}

theorem evidence_sound {P F A : Type} (d : Demand F A)
    (trust : P → Occurrence (Evidence P F) → Prop) (p : P)
    (H : EvidenceHistory P F) (t : Time) (truth : Set F)
    (sound : ∀ e ∈ through H t, trust p e → e.value.claim ∈ truth) :
    d.run (accepted trust p H t) ⊆ d.run truth := by
  apply d.mono
  rintro f ⟨e,he,ht,rfl⟩; exact sound e he ht

abbrev Temporal := Time → Prop

def always (I : Set Time) (p : Temporal) : Prop := ∀ t ∈ I, p t
def sometime (I : Set Time) (p : Temporal) : Prop := ∃ t ∈ I, p t

theorem always_union (I J : Set Time) (p : Temporal) :
    always (I ∪ J) p ↔ always I p ∧ always J p := by
  constructor
  · intro h; exact ⟨fun t ht => h t (Or.inl ht), fun t ht => h t (Or.inr ht)⟩
  · rintro ⟨hi,hj⟩ t ht; exact ht.elim (hi t) (hj t)

theorem always_and (I : Set Time) (p q : Temporal) :
    always I (fun t => p t ∧ q t) ↔ always I p ∧ always I q := by
  constructor
  · intro h; exact ⟨fun t ht => (h t ht).1, fun t ht => (h t ht).2⟩
  · rintro ⟨hp,hq⟩ t ht; exact ⟨hp t ht,hq t ht⟩

/-! ## 4. Nix semantics: scoped, coherent bindings; no global determinism.
The same derivation may have different witnesses in different interpretations.
Path equality and object equality are intentionally distinct.
-/
structure Object (Path Content : Type) where
  path : Path
  content : Content
  refs : Set Path

inductive DrvRef (D N : Type) where
  | known : D → DrvRef D N
  | produced : DrvRef D N → N → DrvRef D N

inductive InputRef (D N Path : Type) where
  | opaque : Path → InputRef D N Path
  | output : DrvRef D N → N → InputRef D N Path

abbrev Bundle (N A : Type) := N → Option A

inductive ComputeOutcome (A E : Type) where
  | success : A → ComputeOutcome A E
  | failure : E → ComputeOutcome A E
  | diverges : ComputeOutcome A E

structure Nix where
  Drv : Type
  Name : Type
  Path : Type
  Content : Type
  Resolved : Type
  Env : Type
  Error : Type
  inputs : Drv → Name → Option (InputRef Drv Name Path)
  outputs : Drv → Set Name
  outputPath : Drv → Name → Option Path
  asDrv : Object Path Content → Option Drv
  resolve : Drv → Bundle Name (Object Path Content) → Option Resolved
  semantics : Resolved → Env → Set (ComputeOutcome (Bundle Name (Object Path Content)) Error)
  validObject : Object Path Content → Prop
  finiteInputs : ∀ d, Set.Finite {n | (inputs d n).isSome = true}
  finiteOutputs : ∀ d, (outputs d).Finite

abbrev Artifact (M : Nix) := Object M.Path M.Content

structure Witness (M : Nix) where
  drv : M.Drv
  resolved : M.Resolved
  env : M.Env
  inputs : Bundle M.Name (Artifact M)
  outputs : Bundle M.Name (Artifact M)

structure Interpretation (M : Nix) where
  selected : M.Drv → Option (Witness M)
  objects : M.Path → Option (Artifact M)

def resolveDrv (M : Nix) (ρ : Interpretation M) : DrvRef M.Drv M.Name → Option M.Drv
  | .known d => some d
  | .produced r n => (resolveDrv M ρ r).bind fun d =>
    (ρ.selected d).bind fun w => (w.outputs n).bind M.asDrv

def resolveInput (M : Nix) (ρ : Interpretation M) : InputRef M.Drv M.Name M.Path → Option (Artifact M)
  | .opaque p => ρ.objects p
  | .output r n => (resolveDrv M ρ r).bind fun d => (ρ.selected d).bind fun w => w.outputs n

def Extends {M : Nix} (ρ σ : Interpretation M) : Prop :=
  (∀ d w, ρ.selected d = some w → σ.selected d = some w) ∧
  (∀ p a, ρ.objects p = some a → σ.objects p = some a)

theorem resolve_stable {M : Nix} {ρ σ : Interpretation M} (h : Extends ρ σ)
    (r : DrvRef M.Drv M.Name) (d : M.Drv) (hr : resolveDrv M ρ r = some d) :
    resolveDrv M σ r = some d := by
  induction r generalizing d with
  | known x => exact hr
  | produced r n ih =>
    cases he : resolveDrv M ρ r with
    | none => simp [resolveDrv, he] at hr
    | some x =>
      have hs := ih x he
      cases hw : ρ.selected x with
      | none => simp [resolveDrv, he, hw] at hr
      | some w =>
        have hs' := h.1 x w hw
        simpa [resolveDrv, hs, hs'] using (show (w.outputs n).bind M.asDrv = some d from by
          simpa [resolveDrv, he, hw] using hr)

/-- Input dependencies include all intermediate generated derivations. -/
def consulted (M : Nix) (ρ : Interpretation M) : DrvRef M.Drv M.Name → Set M.Drv
  | .known d => {d}
  | .produced r n => consulted M ρ r ∪ {d | resolveDrv M ρ (.produced r n) = some d}

def depends (M : Nix) (ρ : Interpretation M) (e d : M.Drv) : Prop :=
  ∃ n r o, M.inputs d n = some (.output r o) ∧ e ∈ consulted M ρ r

def validInputs (M : Nix) (ρ : Interpretation M) (d : M.Drv)
    (i : Bundle M.Name (Artifact M)) : Prop :=
  (∀ n, i n = (M.inputs d n).bind (resolveInput M ρ)) ∧
  (∀ n ref, M.inputs d n = some ref → ∃ a, i n = some a)

def validWitness (M : Nix) (ρ : Interpretation M) (w : Witness M) : Prop :=
  validInputs M ρ w.drv w.inputs ∧ M.resolve w.drv w.inputs = some w.resolved ∧
  ComputeOutcome.success w.outputs ∈ M.semantics w.resolved w.env ∧
  (∀ n, n ∈ M.outputs w.drv ↔ ∃ a, w.outputs n = some a) ∧
  (∀ n a, w.outputs n = some a → (∀ p, M.outputPath w.drv n = some p → a.path = p)) ∧
  (∀ n a, w.inputs n = some a ∨ w.outputs n = some a → ρ.objects a.path = some a)

/-- Coherence is local to a selected interpretation; other evidence is retained. -/
def Coherent (M : Nix) (ρ : Interpretation M) : Prop :=
  (∀ p a, ρ.objects p = some a → a.path = p ∧ M.validObject a) ∧
  (∀ d w, ρ.selected d = some w → w.drv = d ∧ validWitness M ρ w) ∧
  WellFounded (fun e d => (ρ.selected d).isSome = true ∧ depends M ρ e d)

/-- One path in one coherent interpretation cannot denote two unequal objects. -/
theorem same_path_in_context {M : Nix} (ρ : Interpretation M) (a b : Artifact M)
    (ha : ρ.objects a.path = some a) (hb : ρ.objects b.path = some b)
    (h : a.path = b.path) : a = b := by
  rw [h, hb] at ha
  exact Option.some.inj ha.symm

inductive AttemptOutcome (M : Nix) where
  | realized : Witness M → AttemptOutcome M
  | failed : M.Error → AttemptOutcome M
  | limit : String → AttemptOutcome M
  | infrastructure : String → AttemptOutcome M
  | cancelled : AttemptOutcome M

structure Attempt (M : Nix) where
  id : Ident
  drv : M.Drv
  resolved : M.Resolved
  env : M.Env
  inputs : Bundle M.Name (Artifact M)
  started : Time
  ended : Time
  outcome : AttemptOutcome M

def Attempt.valid {M : Nix} (a : Attempt M) : Prop :=
  a.started ≤ a.ended ∧ M.resolve a.drv a.inputs = some a.resolved ∧
  (∃ ρ, Coherent M ρ ∧ validInputs M ρ a.drv a.inputs ∧
    match a.outcome with
    | .realized w => w.drv = a.drv ∧ w.resolved = a.resolved ∧ w.env = a.env ∧
        w.inputs = a.inputs ∧ validWitness M ρ w
    | .failed e => ComputeOutcome.failure e ∈ M.semantics a.resolved a.env
    | _ => True)

/-! ## 5. Artifact accessibility: transitive references and temporal interests. -/
def closure {A : Type} (refs : A → Set A) (roots : Set A) : Set A :=
  {b | ∃ a ∈ roots, Relation.ReflTransGen (fun x y => y ∈ refs x) a b}

theorem closure_extensive {A : Type} (refs : A → Set A) (roots : Set A) : roots ⊆ closure refs roots :=
  fun a ha => ⟨a,ha,Relation.ReflTransGen.refl⟩

theorem closure_union {A : Type} (refs : A → Set A) (S T : Set A) :
    closure refs (S ∪ T) = closure refs S ∪ closure refs T := by
  ext b
  constructor
  · rintro ⟨a, ha, hab⟩
    exact ha.elim (fun h => Or.inl ⟨a,h,hab⟩) (fun h => Or.inr ⟨a,h,hab⟩)
  · rintro (⟨a,ha,hab⟩ | ⟨a,ha,hab⟩)
    · exact ⟨a,Or.inl ha,hab⟩
    · exact ⟨a,Or.inr ha,hab⟩

theorem closure_idem {A : Type} (refs : A → Set A) (S : Set A) :
    closure refs (closure refs S) = closure refs S := by
  apply le_antisymm
  · rintro b ⟨a,⟨c,hc,hca⟩,hab⟩; exact ⟨c,hc,hca.trans hab⟩
  · exact closure_extensive refs _

def paths {M : Nix} (ρ : Interpretation M) (a : Artifact M) : Set M.Path :=
  closure (fun p => match ρ.objects p with | some b => b.refs | none => ∅) {a.path}

def completeClosure {M : Nix} (ρ : Interpretation M) (a : Artifact M) : Prop :=
  ρ.objects a.path = some a ∧ ∀ p ∈ paths ρ a, ∃ b, ρ.objects p = some b

abbrev Availability (M : Nix) (Scope : Type) := Scope → Artifact M → Time → Prop

def usable {M : Nix} {Scope : Type} (V : Availability M Scope) (ρ : Interpretation M)
    (s : Scope) (a : Artifact M) (t : Time) : Prop :=
  completeClosure ρ a ∧ ∀ p ∈ paths ρ a, ∃ b, ρ.objects p = some b ∧ V s b t

structure Retention (M : Nix) (Scope : Type) where
  interpretation : Interpretation M
  scope : Scope
  root : Artifact M
  interval : Set Time

def protected {M : Nix} {Scope : Type} (R : Set (Retention M Scope)) (s : Scope) (t : Time) : Set (Artifact M) :=
  {b | ∃ r ∈ R, r.scope = s ∧ t ∈ r.interval ∧ ∃ p ∈ paths r.interpretation r.root,
    r.interpretation.objects p = some b}

def retain {M : Nix} {Scope : Type} (V : Availability M Scope) (R : Set (Retention M Scope)) : Prop :=
  ∀ r ∈ R, always r.interval (usable V r.interpretation r.scope r.root)

theorem protected_union {M : Nix} {Scope : Type} (R S : Set (Retention M Scope)) (s : Scope) (t : Time) :
    protected (R ∪ S) s t = protected R s t ∪ protected S s t := by
  ext b
  constructor
  · rintro ⟨r,hr,h⟩
    exact hr.elim (fun hl => Or.inl ⟨r,hl,h⟩) (fun hl => Or.inr ⟨r,hl,h⟩)
  · rintro (⟨r,hr,h⟩ | ⟨r,hr,h⟩)
    · exact ⟨r,Or.inl hr,h⟩
    · exact ⟨r,Or.inr hr,h⟩

/-! ## 6. Evaluation: observation, provenance, and standing interests. -/
inductive Discovery (A E : Type) where
  | present : A → Discovery A E
  | absent : Discovery A E
  | error : E → Discovery A E
  | unknown : Discovery A E

structure Job (M : Nix) (Key Meta : Type) where
  drv : DrvRef M.Drv M.Name
  outputs : Finset M.Name
  constituents : Set Key
  meta : Meta

structure CI (M : Nix) where
  Spec : Type
  InputName : Type
  Value : Type
  Provenance : Type
  Context : Type
  Key : Type
  Meta : Type
  Error : Type
  discover : Spec → (InputName → Option Value) → Context →
    Set (Key → Discovery (Job M Key Meta) Error)

abbrev Snapshot {M : Nix} (C : CI M) := C.InputName → Option (C.Value × C.Provenance)
def effective {M : Nix} {C : CI M} (s : Snapshot C) : C.InputName → Option C.Value :=
  fun n => (s n).map Prod.fst

structure Evaluation {M : Nix} (C : CI M) where
  id : Ident
  jobset : Ident
  configuration : Ident
  spec : C.Spec
  snapshot : Snapshot C
  context : C.Context
  started : Time
  ended : Time
  result : C.Key → Discovery (Job M C.Key C.Meta) C.Error

def Evaluation.valid {M : Nix} {C : CI M} (e : Evaluation C) : Prop :=
  e.started ≤ e.ended ∧ e.result ∈ C.discover e.spec (effective e.snapshot) e.context

def Evaluation.complete {M : Nix} {C : CI M} (e : Evaluation C) : Prop :=
  ∀ k, e.result k ≠ .unknown

def Evaluation.equivInput {M : Nix} {C : CI M} (a b : Evaluation C) : Prop :=
  a.spec = b.spec ∧ effective a.snapshot = effective b.snapshot ∧ a.context = b.context

theorem evaluation_reuse {M : Nix} {C : CI M} {a b : Evaluation C}
    (h : a.equivInput b) (ha : a.valid) :
    a.result ∈ C.discover b.spec (effective b.snapshot) b.context := by
  rcases h with ⟨hs,hi,hc⟩
  rw [← hs, ← hi, ← hc]
  exact ha.2

structure InputObservation {M : Nix} (C : CI M) where
  trigger : Ident
  jobset : Ident
  configuration : Ident
  spec : C.Spec
  snapshot : Snapshot C
  context : C.Context
  observed : Time

structure EvaluationFailure {M : Nix} (C : CI M) where
  id : Ident
  input : InputObservation C
  started : Time
  ended : Time
  diagnostic : String

/-- One occurrence per observation request; a repeated specification can be reused
without identifying occurrences or deleting their original provenance. -/
structure Membership {M : Nix} (C : CI M) where
  evaluation : Evaluation C
  name : C.Key
  job : Job M C.Key C.Meta
  request : Ident
  original : evaluation.result name = .present job

structure Standing {M : Nix} (C : CI M) (World : Type) where
  select : World → Option (Snapshot C)
  specification : C.Spec
  context : C.Context
  trigger : History World → Set Ident
  wanted : C.Key → Job M C.Key C.Meta → Prop

/-- Trigger identities determine which observations are owed, independently of
how checking/coalescing is implemented. Each policy may choose its own triggers. -/
def pendingTriggers {W : Type} (triggers : History W → Set Ident)
    (seen : Set Ident) (h : History W) : Set Ident := triggers h \ seen

/-! ## 7. Claims and compositional fulfillment of Hydra requests.
The interpretation is returned/bound before outputs are combined. No global
single-output choice, and no independent selection of correlated outputs.
-/
inductive Claim (M : Nix) (C : CI M) (Scope : Type) where
  | realized : Witness M → Claim M C Scope
  | offered : Scope → Witness M → Claim M C Scope
  | inputObserved : InputObservation C → Claim M C Scope
  | evaluationFailed : EvaluationFailure C → Claim M C Scope
  | attempted : Attempt M → Claim M C Scope
  | evaluated : Evaluation C → Claim M C Scope
  | accessible : Scope → Artifact M → Time → Claim M C Scope
  | observed : Ident → Claim M C Scope
  | delivered : Scope → Ident → Claim M C Scope

namespace Goal
variable {M : Nix} {C : CI M} {S : Type}
abbrev D (A : Type) := Demand (Claim M C S) A

def realize (ρ : Interpretation M) (d : M.Drv) : D (M := M) (C := C) (S := S) (Witness M) :=
  Demand.bind (Demand.choose {w | Coherent M ρ ∧ ρ.selected d = some w}) fun w =>
    Demand.map (fun _ => w) (Demand.fact (.realized w))

def drv (ρ : Interpretation M) : DrvRef M.Drv M.Name → D (M := M) (C := C) (S := S) M.Drv
  | .known d => Demand.pure d
  | .produced r n => Demand.bind (drv ρ r) fun d =>
    Demand.bind (realize ρ d) fun w =>
    Demand.bind (Demand.ofOption (w.outputs n)) fun a => Demand.ofOption (M.asDrv a)

def output (ρ : Interpretation M) (r : DrvRef M.Drv M.Name) (n : M.Name) :
    D (M := M) (C := C) (S := S) (Artifact M) :=
  Demand.bind (drv ρ r) fun d => Demand.bind (realize ρ d) fun w => Demand.ofOption (w.outputs n)

def job (ρ : Interpretation M) (j : Job M C.Key C.Meta) : D (M := M) (C := C) (S := S) (Witness M) :=
  Demand.bind (drv ρ j.drv) fun d => Demand.restrict (realize ρ d)
    (fun w => ∀ n ∈ j.outputs, ∃ a, w.outputs n = some a)

/-- Choose a single coherent context for a family, not one context per output. -/
def inContext (f : Interpretation M → D (M := M) (C := C) (S := S) A) : D (M := M) (C := C) (S := S) A :=
  Demand.bind (Demand.choose {ρ | Coherent M ρ}) f

def access (s : S) (a : Artifact M) (t : Time) : D (M := M) (C := C) (S := S) Unit :=
  Demand.fact (.accessible s a t)

/-- The finite-witness model intentionally cannot certify infinite closures. -/
def usable (ρ : Interpretation M) (s : S) (a : Artifact M) (t : Time) : D (M := M) (C := C) (S := S) Unit :=
  Demand.ofSupports fun _ => {w | completeClosure ρ a ∧
    ∀ p ∈ paths ρ a, ∃ b, ρ.objects p = some b ∧ Claim.accessible s b t ∈ w}

def publish (ρ : Interpretation M) (s : S) (r : DrvRef M.Drv M.Name) (n : M.Name) (t : Time) :
    D (M := M) (C := C) (S := S) (Artifact M) :=
  Demand.bind (output ρ r n) fun a => Demand.map (fun _ => a) (usable ρ s a t)

def evaluated (spec : C.Spec) (snapshot : Snapshot C) (ctx : C.Context) :
    D (M := M) (C := C) (S := S) (Evaluation C) :=
  Demand.bind (Demand.choose {e | e.spec = spec ∧ e.snapshot = snapshot ∧ e.context = ctx ∧ e.valid})
    fun e => Demand.map (fun _ => e) (Demand.fact (.evaluated e))

def build (m : Membership C) (ρ : Interpretation M) : D (M := M) (C := C) (S := S) (Witness M) :=
  Demand.bind (Demand.fact (.evaluated m.evaluation)) fun _ => job ρ m.job

def fresh (d : M.Drv) (since : Time) : D (M := M) (C := C) (S := S) (Attempt M) :=
  Demand.bind (Demand.choose {a | a.drv = d ∧ since ≤ a.started ∧ a.valid})
    fun a => Demand.map (fun _ => a) (Demand.fact (.attempted a))

def reproducible (d : M.Drv) (since : Time) : D (M := M) (C := C) (S := S) (Attempt M × Attempt M) :=
  Demand.restrict (Demand.both (fresh d since) (fresh d since)) fun ab =>
    ab.1.id ≠ ab.2.id ∧ ab.1.resolved = ab.2.resolved ∧ ab.1.inputs = ab.2.inputs ∧ ab.1.env = ab.2.env ∧
    ∃ w v, ab.1.outcome = .realized w ∧ ab.2.outcome = .realized v ∧ w.outputs = v.outputs

def input (ρ : Interpretation M) : InputRef M.Drv M.Name M.Path → D (M := M) (C := C) (S := S) (Artifact M)
  | .opaque p => Demand.ofOption (ρ.objects p)
  | .output r n => output ρ r n

def inputReady (ρ : Interpretation M) (r : InputRef M.Drv M.Name M.Path) (a : Artifact M) (s : S) (t : Time) :
    D (M := M) (C := C) (S := S) Unit :=
  Demand.bind (Demand.restrict (input ρ r) (· = a)) fun b => usable ρ s b t

def delivery (s : S) (e : Ident) : D (M := M) (C := C) (S := S) Unit := Demand.fact (.delivered s e)

/-- Result selection is sound relative to accepted evidence and the local context. -/
theorem realize_sound (ρ : Interpretation M) (d : M.Drv) (K : Set (Claim M C S))
    (w : Witness M) (h : w ∈ (realize ρ d).run K) :
    w.drv = d ∧ validWitness M ρ w := by
  obtain ⟨v, hv, u, hu, he⟩ := h
  change Coherent M ρ ∧ ρ.selected d = some v at hv
  change w = v at he
  subst w
  exact hv.1.2.1 d v hv.2

end Goal

/-! ## 8. Interpretation, releases, and historical identity. -/
structure Judgment where
  positive : Prop
  negative : Prop

namespace Judgment

def unknown : Judgment := ⟨False,False⟩
def accepted : Judgment := ⟨True,False⟩
def rejected : Judgment := ⟨False,True⟩
def conflict : Judgment := ⟨True,True⟩
/-- Combine independent evidence, not truth values. -/
def merge (p q : Judgment) : Judgment := ⟨p.positive ∨ q.positive,p.negative ∨ q.negative⟩
def aggregate {A : Type} (S : Set A) (j : A → Judgment) : Judgment :=
  ⟨∀ a ∈ S, (j a).positive, ∃ a ∈ S, (j a).negative⟩
def passes (j : Judgment) : Prop := j.positive ∧ ¬j.negative

theorem merge_idem (j : Judgment) : merge j j = j := by
  cases j; simp [merge]

theorem merge_comm (p q : Judgment) : merge p q = merge q p := by
  cases p; cases q; simp [merge, or_comm]

theorem aggregate_union {A : Type} (S T : Set A) (j : A → Judgment) :
    (aggregate (S ∪ T) j).positive ↔ (aggregate S j).positive ∧ (aggregate T j).positive := by
  constructor
  · intro h; exact ⟨fun a ha => h a (Or.inl ha),fun a ha => h a (Or.inr ha)⟩
  · rintro ⟨hs,ht⟩ a ha; exact ha.elim (hs a) (ht a)
end Judgment

structure Measurement (UnitName : Type) where
  value : ℝ
  unit : UnitName
  context : Ident

structure Metadata (Product MetricName UnitName Release : Type) where
  products : Set Product
  metrics : MetricName → Option (Measurement UnitName)
  release : Option Release
  judgment : Judgment

abbrev Interpret (M : Nix) (P K U R : Type) := Witness M → Metadata P K U R

/-- A designation is a *greatest* eligible value in a chosen order, not a
maximal element of an arbitrary partial order. It may not exist. -/
def latest {A Rank : Type} [Preorder Rank] (rank : A → Rank) (eligible : Set A) : Set A :=
  {a ∈ eligible | ∀ b ∈ eligible, rank b ≤ rank a}

theorem latest_unique {A Rank : Type} [PartialOrder Rank] (rank : A → Rank)
    (injective : Function.Injective rank) (S : Set A) {a b : A}
    (ha : a ∈ latest rank S) (hb : b ∈ latest rank S) : a = b :=
  injective (le_antisymm (hb.2 a ha.1) (ha.2 b hb.1))

def current {M : Nix} {C : CI M} (es : Set (Evaluation C)) (j : Ident)
    (accepted : Evaluation C → Prop) : Set (Evaluation C) :=
  latest Evaluation.id {e ∈ es | e.jobset = j ∧ e.complete ∧ accepted e}

/-- A release can combine builds from different evaluations if their input
provenance and requested membership satisfy the compatibility contract. -/
def releases {A : Type} (eligible : A → Prop) (compatible required : Finset A → Prop) : Set (Finset A) :=
  {r | (∀ a ∈ r, eligible a) ∧ compatible r ∧ required r}

abbrev Channel (A : Type) := Behavior (Set (Finset A))

/-! ## 9. Intent, request generations, and resolution.
A request's identity is not its goal. A terminal occurrence does not change
when evidence is later revoked or an artifact is collected.
-/
structure RequestId where
  name : Ident
  generation : Nat
  deriving DecidableEq

structure Request (F P A : Type) where
  id : RequestId
  owner : P
  submitted : Time
  positive : Time → Demand F A
  negative : Time → Demand F Unit
  deadline : Option Time
  budget : Option Nat

def restart {F P A : Type} (r : Request F P A) (t : Time) : Request F P A :=
  {r with id := ⟨r.id.name, r.id.generation + 1⟩, submitted := t}

theorem restart_distinct {F P A : Type} (r : Request F P A) (t : Time) :
    (restart r t).id ≠ r.id := by
  intro h
  have hg := congrArg RequestId.generation h
  change r.id.generation + 1 = r.id.generation at hg
  omega

inductive Resolution (A : Type) where
  | fulfilled : A → Resolution A
  | rejected | withdrawn | expired | exhausted

structure Completion (A : Type) where
  request : RequestId
  outcome : Resolution A

abbrev Completions (A : Type) := History (Completion A)

def terminalBy {A : Type} (H : Completions A) (id : RequestId) (t : Time) : Prop :=
  ∃ e ∈ through H t, e.value.request = id

def active {F P A : Type} (R : Set (Request F P A)) (H : Completions A) (t : Time) : Set (Request F P A) :=
  {r ∈ R | r.submitted ≤ t ∧ ¬terminalBy H r.id t}

def admissibleResolution {F P A : Type} (r : Request F P A) (K : Set F)
    (withdrawn : Set RequestId) (failed : Finset Ident) (t : Time) : Resolution A → Prop
  | .fulfilled a => r.submitted ≤ t ∧ a ∈ (r.positive t).run K ∧
    (∀ deadline, r.deadline = some deadline → t ≤ deadline) ∧ r.id ∉ withdrawn
  | .rejected => r.submitted ≤ t ∧ (r.negative t).holds K
  | .withdrawn => r.submitted ≤ t ∧ r.id ∈ withdrawn
  | .expired => r.submitted ≤ t ∧ ∃ deadline, r.deadline = some deadline ∧ deadline < t
  | .exhausted => r.submitted ≤ t ∧ ∃ b, r.budget = some b ∧ b ≤ failed.card

/-- A policy resolves competing terminal possibilities once per generation. -/
def uniqueResolution {A : Type} (H : Completions A) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x.value.request = y.value.request → x = y

theorem terminalBy_mono {A : Type} (H : Completions A) (r : RequestId) {s t : Time}
    (h : s ≤ t) : terminalBy H r s → terminalBy H r t := by
  rintro ⟨e,he,hr⟩; exact ⟨e,through_mono H h he,hr⟩

def cancel (R : Set RequestId) (r : RequestId) : Set RequestId := R \ {r}

theorem cancel_idem (R : Set RequestId) (r : RequestId) : cancel (cancel R r) r = cancel R r := by
  ext s; simp [cancel, and_assoc]

theorem cancel_other (R : Set RequestId) {r s : RequestId} (h : s ≠ r) : s ∈ cancel R r ↔ s ∈ R := by
  simp [cancel,h]

/-- Cancellation removes attribution, not other consumers' interests. -/
def reasons {F : Type} (R : Set RequestId) (selected : RequestId → Finset F) (f : F) : Set RequestId :=
  {r ∈ R | f ∈ selected r}

theorem reasons_cancel {F : Type} (R : Set RequestId) (selected : RequestId → Finset F)
    (f : F) (r : RequestId) : reasons (cancel R r) selected f = cancel (reasons R selected f) r := by
  ext s; simp [reasons,cancel,and_assoc,and_left_comm,and_comm]

/-! ## 10. Configuration and authority as compositional edits.
An absent edit is identity; an explicit absent value is deletion.
This is not a requirement for mutable configuration storage.
-/
abbrev Config (K V : Type) := K → Option V
abbrev Patch (K V : Type) := K → Option (Option V)

namespace Patch
variable {K V : Type}
def apply (p : Patch K V) (c : Config K V) : Config K V :=
  fun k => (p k).getD (c k)
def empty : Patch K V := fun _ => none
def then (p q : Patch K V) : Patch K V := fun k => (q k).orElse (fun _ => p k)
def domain (p : Patch K V) : Set K := {k | (p k).isSome = true}

theorem apply_empty (c : Config K V) : apply empty c = c := by
  funext k; rfl

theorem apply_then (p q : Patch K V) (c : Config K V) :
    apply (then p q) c = apply q (apply p c) := by
  funext k; cases h : q k <;> simp [apply,then,h]

theorem then_assoc (p q r : Patch K V) : then (then p q) r = then p (then q r) := by
  funext k; cases h : r k <;> cases h' : q k <;> simp [then,h,h']

theorem then_comm_disjoint (p q : Patch K V) (h : Disjoint (domain p) (domain q)) :
    then p q = then q p := by
  funext k
  cases hp : p k with
  | none => cases hq : q k <;> simp [then,hp,hq]
  | some v =>
    cases hq : q k with
    | none => simp [then,hp,hq]
    | some w =>
      exact False.elim (Set.disjoint_left.mp h (show k ∈ domain p by simp [domain,hp])
        (show k ∈ domain q by simp [domain,hq]))
end Patch

abbrev Authority (P Capability : Type) := P → Set Capability

def mayEdit {P K V : Type} (allow : Authority P K) (p : P) (edit : Patch K V) : Prop :=
  Patch.domain edit ⊆ allow p

def delegated {P Capability : Type} (parent child : Authority P Capability) : Prop :=
  ∀ p, child p ⊆ parent p

abbrev Project (Name Jobset : Type) := Config Name Jobset

/-! ## 11. Resource semantics.
Feasibility is pointwise; accounting is a measure over time. A charge policy
may distribute physical cost or attribute the full benefit independently.
-/
abbrev Amount (Kind : Type) := Kind → ENNReal
abbrev Usage (Kind : Type) := Kind → MeasureTheory.Measure Time

structure Allocation (Op Resource Kind : Type) where
  id : Ident
  operation : Op
  resource : Resource
  reservation : Amount Kind

def capacityOK {Op Resource Kind : Type} [DecidableEq Resource]
    (capacity : Resource → Amount Kind) (A : Finset (Allocation Op Resource Kind)) : Prop :=
  ∀ r k, (∑ a ∈ A, if a.resource = r then a.reservation k else 0) ≤ capacity r k

def charge {Kind P : Type} (attempts : Finset Ident) (weight : P → Ident → ENNReal)
    (usage : Ident → Usage Kind) (p : P) (k : Kind) (I : Set Time) : ENNReal :=
  ∑ a ∈ attempts, weight p a * usage a k I

theorem charge_conserves {Kind P : Type} (owners : Finset P) (attempts : Finset Ident)
    (weight : P → Ident → ENNReal) (usage : Ident → Usage Kind) (k : Kind) (I : Set Time)
    (normalized : ∀ a ∈ attempts, (∑ p ∈ owners, weight p a) = 1) :
    (∑ p ∈ owners, charge attempts weight usage p k I) = ∑ a ∈ attempts, usage a k I := by
  unfold charge
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_mul, normalized a ha, one_mul]

def normalizedUsage (used share : ENNReal) : Option ENNReal :=
  if share = 0 then none else some (used / share)

def inheritedPriority (R : Set RequestId) (p : RequestId → Nat) : Set Nat :=
  {n | (∃ r ∈ R, n = p r) ∧ ∀ r ∈ R, p r ≤ n}

/-- Fairness is a property of actual service, not of a priority formula. -/
def boundedLag {P : Type} (actual entitlement : P → Time → ENNReal)
    (lag : P → ENNReal) (eligible : P → Time → Prop) : Prop :=
  ∀ p t, eligible p t → entitlement p t ≤ actual p t + lag p

def leadsTo (p q : Nat → Prop) : Prop := ∀ n, p n → ∃ m ≥ n, q m
def weakFair (enabled selected : Nat → Prop) : Prop :=
  ∀ n, (∀ m ≥ n, enabled m) → ∃ m ≥ n, selected m

/-! ## 12. Joint possible fulfillment (not independent fact reachability).
An effect has an entire bundle of possible outcomes. Finite plans compose by
accumulating those bundles in a common, admissible evidence context.
This is an optimistic model: it does not guarantee any outcome.
-/
structure Effect (F : Type) where
  requires : Demand F Unit
  possible : Set (Finset F)

abbrev Plan (F : Type) := List (Effect F × Finset F)

def planResult {F : Type} : Plan F → Set F → Set F
  | [], K => K
  | (_,fs)::p, K => planResult p (K ∪ (↑fs : Set F))

def validPlan {F : Type} (effects : Set (Effect F)) (compatible : Set F → Prop) :
    Plan F → Set F → Prop
  | [], K => compatible K
  | (e,fs)::p, K => compatible K ∧ e ∈ effects ∧ e.requires.holds K ∧
    fs ∈ e.possible ∧ validPlan effects compatible p (K ∪ (↑fs : Set F))

def fulfillsPlan {F A : Type} (effects : Set (Effect F)) (compatible : Set F → Prop)
    (d : Demand F A) (K : Set F) (p : Plan F) : Prop :=
  validPlan effects compatible p K ∧ d.holds (planResult p K)

def mayFulfill {F A : Type} (effects : Set (Effect F)) (compatible : Set F → Prop)
    (d : Demand F A) (K : Set F) : Prop := ∃ p, fulfillsPlan effects compatible d K p

theorem planResult_append {F : Type} (p q : Plan F) (K : Set F) :
    planResult (p ++ q) K = planResult q (planResult p K) := by
  induction p generalizing K with
  | nil => rfl
  | cons e p ih => cases e; simp only [List.cons_append,planResult]; exact ih _

theorem validPlan_append {F : Type} (E : Set (Effect F)) (C : Set F → Prop)
    (p q : Plan F) (K : Set F) :
    validPlan E C (p ++ q) K ↔ validPlan E C p K ∧ validPlan E C q (planResult p K) := by
  induction p generalizing K with
  | nil =>
    cases q with
    | nil => simp [validPlan,planResult]
    | cons e q => cases e; simp [validPlan,planResult,and_assoc]
  | cons e p ih =>
    cases e with
    | mk e fs =>
      simp only [List.cons_append,validPlan,planResult,ih]
      simp only [and_assoc]

/-- A useful effect begins a shortest successful plan. Minimal step count is
only one relevance policy; physical cost and latency are separate objectives. -/
def usefulFirst {F A : Type} (E : Set (Effect F)) (C : Set F → Prop) (d : Demand F A)
    (K : Set F) (e : Effect F) : Prop :=
  ∃ fs p, fulfillsPlan E C d K ((e,fs)::p) ∧
    ∀ q, fulfillsPlan E C d K q → ((e,fs)::p).length ≤ q.length

theorem no_needed_effect_when_satisfied {F A : Type} (E : Set (Effect F)) (C : Set F → Prop)
    (d : Demand F A) (K : Set F) (e : Effect F) (hc : C K) (hd : d.holds K) :
    ¬ usefulFirst E C d K e := by
  rintro ⟨fs,p,_,h⟩
  have hz : fulfillsPlan E C d K [] := ⟨hc,hd⟩
  have hh := h [] hz
  simp at hh

/-! ## 13. Scheduling as causal strategies under adversarial environments.
A game expresses domain constraints, not a particular implementation.
A safe policy must admit a legal decision at *every reachable observation*;
all legal actions admit an environmental response. This rules out vacuous
progress caused by admitting an action with no possible continuation.
-/
structure Game (S O A : Type) where
  initial : Set S
  observe : S → O
  legal : S → Set A
  next : S → A → Set S
  nonblocking : ∀ s a, a ∈ legal s → (next s a).Nonempty

abbrev Strategy (O A : Type) := List O → A

inductive Reachable {S O A : Type} (G : Game S O A) (σ : Strategy O A) : List O → S → Prop where
  | start {s} : s ∈ G.initial → Reachable G σ [G.observe s] s
  | step {h s t} : Reachable G σ h s → σ h ∈ G.legal s → t ∈ G.next s (σ h) →
      Reachable G σ (h ++ [G.observe t]) t

def Safe {S O A : Type} (G : Game S O A) (σ : Strategy O A) : Prop :=
  ∀ h s, Reachable G σ h s → σ h ∈ G.legal s

theorem reachable_extend {S O A : Type} (G : Game S O A) (σ : Strategy O A) (safe : Safe G σ)
    (h : List O) (s : S) (hs : Reachable G σ h s) :
    ∃ t, t ∈ G.next s (σ h) ∧ Reachable G σ (h ++ [G.observe t]) t := by
  obtain ⟨t,ht⟩ := G.nonblocking s (σ h) (safe h s hs)
  exact ⟨t,ht,Reachable.step hs (safe h s hs) ht⟩

/-- An explicit infinite play, including the prefixes actually visible to a strategy. -/
structure Play (S O : Type) where
  state : Nat → S
  prefix : Nat → List O

def legalPlay {S O A : Type} (G : Game S O A) (σ : Strategy O A) (p : Play S O) : Prop :=
  p.state 0 ∈ G.initial ∧ p.prefix 0 = [G.observe (p.state 0)] ∧
  ∀ n, σ (p.prefix n) ∈ G.legal (p.state n) ∧
    p.state (n+1) ∈ G.next (p.state n) (σ (p.prefix n)) ∧
    p.prefix (n+1) = p.prefix n ++ [G.observe (p.state (n+1))]

/-- Nonemptiness follows constructively up to choice from prefix extension.
A strategy cannot satisfy a specification by eliminating all its plays. -/
def Node {S O A : Type} (G : Game S O A) (σ : Strategy O A) :=
  {hs : List O × S // Reachable G σ hs.1 hs.2}

def extendNode {S O A : Type} (G : Game S O A) (σ : Strategy O A) (safe : Safe G σ)
    (node : Node G σ) : Node G σ :=
  let hx := reachable_extend G σ safe node.val.1 node.val.2 node.property
  let t := Classical.choose hx
  ⟨(node.val.1 ++ [G.observe t],t),(Classical.choose_spec hx).2⟩

def nodes {S O A : Type} (G : Game S O A) (σ : Strategy O A) (safe : Safe G σ)
    (s : S) (hs : s ∈ G.initial) : Nat → Node G σ
  | 0 => ⟨([G.observe s],s),Reachable.start hs⟩
  | n+1 => extendNode G σ safe (nodes G σ safe s hs n)

def aPlay {S O A : Type} (G : Game S O A) (σ : Strategy O A) (safe : Safe G σ)
    (s : S) (hs : s ∈ G.initial) : Play S O :=
  ⟨fun n => (nodes G σ safe s hs n).val.2,fun n => (nodes G σ safe s hs n).val.1⟩

theorem aPlay_legal {S O A : Type} (G : Game S O A) (σ : Strategy O A) (safe : Safe G σ)
    (s : S) (hs : s ∈ G.initial) : legalPlay G σ (aPlay G σ safe s hs) := by
  refine ⟨hs,rfl,?_⟩
  intro n
  let z := nodes G σ safe s hs n
  let hx := reachable_extend G σ safe z.val.1 z.val.2 z.property
  exact ⟨safe _ _ z.property,(Classical.choose_spec hx).1,rfl⟩

abbrev Objective (S O : Type) := Play S O → Prop
abbrev Policy (O A : Type) := Set (Strategy O A)

def guarantee {S O A : Type} (G : Game S O A) (objective : Objective S O) : Policy O A :=
  {σ | Safe G σ ∧ ∀ p, legalPlay G σ p → objective p}

theorem guarantee_and {S O A : Type} (G : Game S O A) (p q : Objective S O) :
    guarantee G (fun r => p r ∧ q r) = guarantee G p ∩ guarantee G q := by
  ext σ
  constructor
  · rintro ⟨hs,h⟩; exact ⟨⟨hs,fun r hr => (h r hr).1⟩,⟨hs,fun r hr => (h r hr).2⟩⟩
  · rintro ⟨⟨hs,hp⟩,⟨_,hq⟩⟩; exact ⟨hs,fun r hr => ⟨hp r hr,hq r hr⟩⟩

/-- An objective is constrained by environmental assumptions, rather than
choosing a favorable environmental history. -/
def under {S O : Type} (assumption objective : Objective S O) : Objective S O :=
  fun p => assumption p → objective p

/-- Robust preference over strategies. A metric of an individual play is not
a causal decision rule; compare the sets of possible scores instead. -/
def scores {S O A V : Type} (G : Game S O A) (metric : Play S O → V) (σ : Strategy O A) : Set V :=
  {v | ∃ p, legalPlay G σ p ∧ metric p = v}

def optimal {O A : Type} (allowed : Policy O A) (prefer : Strategy O A → Strategy O A → Prop) : Policy O A :=
  {σ ∈ allowed | ∀ τ ∈ allowed, prefer τ σ}

/-- Independent resource domains compose by product; sharing a constrained
resource instead requires a joint feasibility predicate. -/
def productGame {S O A T P B : Type} (G : Game S O A) (H : Game T P B) : Game (S × T) (O × P) (A × B) where
  initial := {st | st.1 ∈ G.initial ∧ st.2 ∈ H.initial}
  observe st := (G.observe st.1,H.observe st.2)
  legal st := {ab | ab.1 ∈ G.legal st.1 ∧ ab.2 ∈ H.legal st.2}
  next st ab := {xy | xy.1 ∈ G.next st.1 ab.1 ∧ xy.2 ∈ H.next st.2 ab.2}
  nonblocking := by
    rintro st ab ⟨ha,hb⟩
    obtain ⟨x,hx⟩ := G.nonblocking st.1 ab.1 ha
    obtain ⟨y,hy⟩ := H.nonblocking st.2 ab.2 hb
    exact ⟨(x,y),hx,hy⟩

def parallel {O A P B : Type} (σ : Strategy O A) (τ : Strategy P B) : Strategy (O × P) (A × B) :=
  fun h => (σ (h.map Prod.fst),τ (h.map Prod.snd))

/-! ## 14. Hydra's environment and admissible effects.
Claims are observations, not a world-global selected interpretation.
Actual successful outcomes are tied to the operation and attempt that produced
them. The environment may fail an action; the strategy cannot manufacture a
success. Temporal availability is evaluated at the relevant observation time.
-/
structure World (M : Nix) (C : CI M) (Scope : Type) where
  realizations : History (Witness M)
  offers : History (Scope × Witness M)
  inputs : Set (InputObservation C)
  evaluationFailures : Set (EvaluationFailure C)
  attempts : Set (Attempt M)
  evaluations : Set (Evaluation C)
  availability : Availability M Scope
  observations : History Ident
  deliveries : History (Scope × Ident)
  imported : Set (Occurrence (Witness M))
  attemptsValid : ∀ a ∈ attempts, a.valid
  evaluationsValid : ∀ e ∈ evaluations, e.valid
  realizationsValid : ∀ e ∈ realizations, ∃ ρ, Coherent M ρ ∧ ρ.selected e.value.drv = some e.value
  realizationOrigin : ∀ e ∈ realizations, e ∈ imported ∨
    ∃ a ∈ attempts, a.ended ≤ e.time ∧ a.outcome = .realized e.value
  attemptIdentity : ∀ a ∈ attempts, ∀ b ∈ attempts, a.id = b.id → a = b
  evaluationIdentity : ∀ a ∈ evaluations, ∀ b ∈ evaluations, a.id = b.id → a = b

def World.trueAt {M : Nix} {C : CI M} {S : Type} (W : World M C S) (now : Time) : Claim M C S → Prop
  | .realized w => ∃ e ∈ through W.realizations now, e.value = w
  | .offered s w => ∃ e ∈ through W.offers now, e.value = (s,w)
  | .inputObserved i => i ∈ W.inputs ∧ i.observed ≤ now
  | .evaluationFailed e => e ∈ W.evaluationFailures ∧ e.ended ≤ now
  | .attempted a => a ∈ W.attempts ∧ a.ended ≤ now
  | .evaluated e => e ∈ W.evaluations ∧ e.ended ≤ now
  | .accessible s a t => t ≤ now ∧ W.availability s a t
  | .observed i => ∃ e ∈ through W.observations now, e.value = i
  | .delivered s i => ∃ e ∈ through W.deliveries now, e.value = (s,i)

/-- Every accepted observation has a causal truth witness. The trust policy
must be justified externally; accepting a signature is not itself a proof. -/
def soundEvidence {M : Nix} {C : CI M} {Scope P : Type} (W : World M C Scope)
    (H : EvidenceHistory P (Claim M C Scope)) : Prop :=
  ∀ e ∈ H, W.trueAt e.time e.value.claim

/-- Instantiate primitive operations in the language of evidence demands.
The `acquire` operation is independent of realization; `publish` is a composed
goal, not a new kind of computation. Imported witnesses have to satisfy the
same local coherence relation as computed witnesses. -/
inductive Operation (M : Nix) (C : CI M) (Scope : Type) where
  | evaluate : InputObservation C → Operation M C Scope
  | execute : Interpretation M → M.Drv → M.Resolved → M.Env → Bundle M.Name (Artifact M) → Scope → Operation M C Scope
  | acquire : Scope → Scope → Artifact M → Operation M C Scope
  | importResult : Interpretation M → Witness M → Scope → Operation M C Scope
  | notify : Scope → Ident → Operation M C Scope
  | observe : Ident → Operation M C Scope
  | selectInput : Ident → Operation M C Scope

namespace Operation
variable {M : Nix} {C : CI M} {S : Type}

def requires (op : Operation M C S) (t : Time) : Demand (Claim M C S) Unit :=
  match op with
  | .evaluate input => Demand.fact (.inputObserved input)
  | .execute ρ d resolved _ i s => Demand.ofSupports fun _ => {fs |
    Coherent M ρ ∧ validInputs M ρ d i ∧ M.resolve d i = some resolved ∧
    ∀ n r a, M.inputs d n = some r → i n = some a →
      ∃ w ∈ (Goal.inputReady (C := C) ρ r a s t).supports (), w ⊆ fs}
  | .acquire src _ a => Goal.access src a t
  | .importResult ρ w src => Demand.restrict (Demand.fact (.offered src w)) (fun _ =>
      Coherent M ρ ∧ ρ.selected w.drv = some w)
  | .notify _ i => Demand.fact (.observed i)
  | .observe _ => Demand.pure ()
  | .selectInput _ => Demand.pure ()

/-- Each completion is attributed to its admission identity, context and times.
A failed transfer cannot establish successful realization or accessibility. -/
inductive Status where
  | success | failure | interrupted
  deriving DecidableEq

def completion (op : Operation M C S) (id : Ident) (start finish : Time)
    (status : Status) (fs : Finset (Claim M C S)) : Prop :=
  start ≤ finish ∧ match op with
  | .evaluate i =>
    if status = .success then
      ∃ e : Evaluation C, e.id = id ∧ e.started = start ∧ e.ended = finish ∧
        e.jobset = i.jobset ∧ e.configuration = i.configuration ∧ e.spec = i.spec ∧
        e.snapshot = i.snapshot ∧ e.context = i.context ∧ e.valid ∧ fs = {.evaluated e}
    else ∃ e : EvaluationFailure C, e.id = id ∧ e.input = i ∧ e.started = start ∧
      e.ended = finish ∧ fs = {.evaluationFailed e}
  | .execute ρ d resolved env i _ =>
    ∃ a : Attempt M, a.id = id ∧ a.drv = d ∧ a.resolved = resolved ∧ a.env = env ∧
      a.inputs = i ∧ a.started = start ∧ a.ended = finish ∧
      (match a.outcome with
      | .realized w => status = .success ∧
        (∃ σ, Extends ρ σ ∧ Coherent M σ ∧ σ.selected d = some w) ∧
        fs = {.attempted a,.realized w}
      | .failed _ | .limit _ => status = .failure ∧ fs = {.attempted a}
      | .infrastructure _ | .cancelled => status ≠ .success ∧ fs = {.attempted a}) ∧ a.valid
  | .acquire _ dst a => if status = .success then fs = {.accessible dst a finish} else fs = ∅
  | .importResult ρ w _ => if status = .success then
      Coherent M ρ ∧ ρ.selected w.drv = some w ∧ fs = {.realized w}
    else fs = ∅
  | .notify dst e => if status = .success then fs = {.delivered dst e} else fs = ∅
  | .observe e => if status = .success then fs = {.observed e} else fs = ∅
  | .selectInput trigger => if status = .success then
      ∃ i : InputObservation C, i.trigger = trigger ∧ i.observed = finish ∧ fs = {.inputObserved i}
    else fs = ∅

/-- A time-local optimistic planning abstraction. No claim that a possible
outcome will occur; time-varying feasibility is enforced by the causal game. -/
def effect (op : Operation M C S) (t : Time) : Effect (Claim M C S) where
  requires := requires op t
  possible := {fs | ∃ id finish status, completion op id t finish status fs}

end Operation

/-! ## 15. Observation, retention, and administrative intent.
Logical obligations and historically recorded conclusions have different
lifetimes. Derived work can be reconstructed without persisting a queue.
-/
structure Intent (F P : Type) where
  requests : Set (Request F P Unit)
  withdrawn : Set RequestId

def eraseRequest {F P A : Type} (r : Request F P A) : Request F P Unit where
  id := r.id
  owner := r.owner
  submitted := r.submitted
  positive t := Demand.map (fun _ => ()) (r.positive t)
  negative := r.negative
  deadline := r.deadline
  budget := r.budget

/-- Reuse a completed evaluation's semantic result without pretending the
observation itself already happened. -/
def evaluationIntent {M : Nix} {C : CI M} {Scope : Type} (i : InputObservation C) : Demand (Claim M C Scope) (Evaluation C) :=
  Demand.bind (Demand.fact (.inputObserved i)) fun _ =>
    Demand.restrict (Goal.evaluated (S := Scope) i.spec i.snapshot i.context) fun e =>
      e.jobset = i.jobset ∧ e.configuration = i.configuration ∧ i.observed ≤ e.started

def buildIntent {M : Nix} {C : CI M} {Scope : Type} (m : Membership C) : Demand (Claim M C Scope) (Witness M) :=
  Goal.inContext (fun ρ => Goal.build m ρ)

def adhocIntent {M : Nix} {C : CI M} {Scope : Type} (j : Job M C.Key C.Meta) : Demand (Claim M C Scope) (Witness M) :=
  Goal.inContext (fun ρ => Goal.job ρ j)

def retentionIntent {M : Nix} {C : CI M} {Scope : Type} (r : Retention M Scope) (t : Time) : Demand (Claim M C Scope) Unit :=
  if t ∈ r.interval then Goal.usable (C := C) r.interpretation r.scope r.root t else Demand.pure ()

def notificationIntent {M : Nix} {C : CI M} {Scope : Type} (scope : Scope) (e : Ident) : Demand (Claim M C Scope) Unit :=
  Demand.bind (Demand.fact (.observed e)) fun _ => Goal.delivery scope e

/-- Delivery is another observation; replay is set difference of occurrences,
not a promise that an external side effect executes exactly once. -/
def replay {E : Type} (events : History E) (acknowledged : Set Ident) : History E :=
  {e ∈ events | e.id ∉ acknowledged}

theorem replay_comp {E : Type} (events : History E) (A B : Set Ident) :
    replay (replay events A) B = replay events (A ∪ B) := by
  ext e; simp [replay,not_or,and_assoc]

/-- Recovery restores promised semantic observations; derived pending work is
recomputed from obligations, terminal observations and accepted evidence. -/
def preserves {A : Type} (required : History A) (before after : History A) : Prop :=
  before ∩ required ⊆ after

def outstandingRequests {F P A : Type} (R : Set (Request F P A)) (H : Completions A)
    (K : P → Set F) (t : Time) : Set (Request F P A) :=
  {r ∈ active R H t | ¬ (r.positive t).holds (K r.owner)}

/-! ## 16. Concrete admission and the top-level semantic contract.
A frame is a coherent observation at a decision boundary, not a data model
for any persistence mechanism. Completion history includes unsuccessful
attempts. Facts are accepted per consumer, not once for all consumers.
-/
structure Work (M : Nix) (C : CI M) (Scope Resource Kind P : Type) where
  allocation : Allocation (Operation M C Scope) Resource Kind
  principal : P
  reasons : Set RequestId

structure Frame (M : Nix) (C : CI M) (Scope Resource Kind P : Type) where
  time : Time
  evidence : EvidenceHistory P (Claim M C Scope)
  intent : Intent (Claim M C Scope) P
  completed : Completions Unit
  retention : Set (Retention M Scope)
  running : Finset (Work M C Scope Resource Kind P)
  lastStarted : Finset (Work M C Scope Resource Kind P)
  stopRequested : Set Ident
  used : Set Ident
  started : Ident → Option Time
  failed : RequestId → Finset Ident
  capacity : Resource → Amount Kind

structure Admission (M : Nix) (C : CI M) (Scope Resource Kind P : Type) where
  start : Finset (Work M C Scope Resource Kind P)
  stop : Finset Ident
  resolve : Completions Unit

structure DomainPolicy (M : Nix) (C : CI M) (Scope Resource Kind P : Type) where
  trust : Time → P → Occurrence (Evidence P (Claim M C Scope)) → Prop
  compatible : Operation M C Scope → Resource → Prop
  permits : P → Operation M C Scope → Prop
  additionalFeasibility : Frame M C Scope Resource Kind P → Finset (Work M C Scope Resource Kind P) → Prop
  speculation : Frame M C Scope Resource Kind P → Work M C Scope Resource Kind P → Prop
  -- Non-user work, e.g. a retention obligation or a standing evaluation trigger.
  standingWork : Frame M C Scope Resource Kind P → Work M C Scope Resource Kind P → Prop

namespace Frame
variable {M : Nix} {C : CI M} {S R K P : Type}

def known (policy : DomainPolicy M C S R K P) (x : Frame M C S R K P) (p : P) : Set (Claim M C S) :=
  accepted (policy.trust x.time) p x.evidence x.time

def pending (x : Frame M C S R K P) : Set (Request (Claim M C S) P Unit) :=
  {r ∈ active x.intent.requests x.completed x.time | r.id ∉ x.intent.withdrawn}

def ids (ws : Finset (Work M C S R K P)) : Set Ident := {i | ∃ w ∈ ws, w.allocation.id = i}

/-- Permission, currently sufficient prerequisites, capacity, independent
request identities, and attribution are all admission constraints.
Selecting optimal plans is a policy, not an execution precondition. -/
def admissible [DecidableEq R] [DecidableEq (Work M C S R K P)]
    [DecidableEq (Allocation (Operation M C S) R K)]
    (policy : DomainPolicy M C S R K P) (x : Frame M C S R K P)
    (a : Admission M C S R K P) : Prop :=
  (∀ w ∈ a.start, w.allocation.id ∉ x.used ∧ policy.compatible w.allocation.operation w.allocation.resource ∧
    policy.permits w.principal w.allocation.operation ∧
    (Operation.requires w.allocation.operation x.time).holds (x.known policy w.principal) ∧
    (policy.standingWork x w ∨ policy.speculation x w ∨
      (w.reasons.Nonempty ∧ ∀ i ∈ w.reasons, ∃ r ∈ x.pending, r.id = i))) ∧
  (∀ w ∈ a.start, ∀ v ∈ a.start, w.allocation.id = v.allocation.id → w = v) ∧
  (∀ i ∈ a.stop, i ∈ ids x.running) ∧
  capacityOK x.capacity ((x.running ∪ a.start).image Work.allocation) ∧
  policy.additionalFeasibility x (x.running ∪ a.start) ∧
  (∀ c ∈ a.resolve, c.time = x.time ∧ ∃ r ∈ x.intent.requests,
    r.id = c.value.request ∧ ¬terminalBy x.completed r.id x.time ∧
    admissibleResolution r (x.known policy r.owner) x.intent.withdrawn (x.failed r.id) x.time c.value.outcome) ∧
  uniqueResolution (x.completed ∪ a.resolve)

end Frame

structure Finished (M : Nix) (C : CI M) (S R K P : Type) where
  work : Work M C S R K P
  status : Operation.Status
  facts : Finset (Claim M C S)

/-- Legal environmental response to a decision. Unsolicited observations and
changes of external demand are allowed only by the supplied environment
contract. A completion cannot be attributed to a different attempt. -/
def frameStep {M : Nix} {C : CI M} {S R K P : Type}
    [DecidableEq (Work M C S R K P)]
    (W : World M C S) (x y : Frame M C S R K P) (a : Admission M C S R K P)
    (external : Frame M C S R K P → Frame M C S R K P → Prop)
    (finished : Finset (Finished M C S R K P)) : Prop :=
  x.time ≤ y.time ∧ external x y ∧
  (∀ w ∈ a.start, y.started w.allocation.id = some x.time) ∧
  (∀ i t, x.started i = some t → y.started i = some t) ∧
  (∀ f ∈ finished, f.work ∈ x.running ∪ a.start ∧
    ∃ t, y.started f.work.allocation.id = some t ∧
      Operation.completion f.work.allocation.operation f.work.allocation.id t y.time f.status f.facts ∧
      (∀ fact ∈ f.facts, W.trueAt y.time fact ∧
        ∃ e ∈ y.evidence, e.time = y.time ∧ e.value.claim = fact)) ∧
  (∀ f ∈ finished, ∀ g ∈ finished, f.work.allocation.id = g.work.allocation.id → f = g) ∧
  y.running = (x.running ∪ a.start).filter (fun w => ¬∃ f ∈ finished, f.work = w) ∧
  y.lastStarted = a.start ∧
  y.stopRequested = x.stopRequested ∪ (↑a.stop : Set Ident) ∧
  y.used = x.used ∪ Frame.ids a.start ∧
  x.evidence ⊆ y.evidence ∧ soundEvidence W y.evidence ∧
  (∀ e ∈ y.evidence, e.time ≤ y.time) ∧
  x.intent.requests ⊆ y.intent.requests ∧ x.intent.withdrawn ⊆ y.intent.withdrawn ∧
  (∀ r ∈ y.intent.requests, ∀ q ∈ y.intent.requests, r.id = q.id → r = q) ∧
  y.completed = x.completed ∪ a.resolve ∧
  uniqueResolution y.completed ∧
  (∀ i, y.failed i = x.failed i ∪ (finished.filter (fun f => f.status = .failure ∧ i ∈ f.work.reasons)).image
    (fun f => f.work.allocation.id))

/-- World history can grow, but cannot rewrite observations made before a
    decision boundary. Artifact accessibility may change in the future. -/
def World.advance {M : Nix} {C : CI M} {S : Type}
    (x y : World M C S) (t : Time) : Prop :=
  x.realizations ⊆ y.realizations ∧ x.offers ⊆ y.offers ∧
  x.inputs ⊆ y.inputs ∧ x.evaluationFailures ⊆ y.evaluationFailures ∧
  x.attempts ⊆ y.attempts ∧ x.evaluations ⊆ y.evaluations ∧
  x.observations ⊆ y.observations ∧ x.deliveries ⊆ y.deliveries ∧
  x.imported ⊆ y.imported ∧
  (∀ u < t, ∀ c, x.trueAt u c ↔ y.trueAt u c) ∧
  (∀ s a u, u ≤ t → (x.availability s a u ↔ y.availability s a u))

/-- A world is not an observation. In particular, an allocation strategy
    cannot inspect future availability or unreported outcomes. -/
abbrev State (M : Nix) (C : CI M) (S R K P : Type) :=
  World M C S × Frame M C S R K P

abbrev HydraPlay (M : Nix) (C : CI M) (S R K P : Type) :=
  Play (State M C S R K P) (Frame M C S R K P)

def initialFrame {M : Nix} {C : CI M} {S R K P : Type}
    (x : State M C S R K P) : Prop :=
  soundEvidence x.1 x.2.evidence ∧ uniqueResolution x.2.completed ∧
  (∀ e ∈ x.2.evidence, e.time ≤ x.2.time) ∧
  (∀ r ∈ x.2.intent.requests, ∀ q ∈ x.2.intent.requests, r.id = q.id → r = q) ∧
  x.2.running = ∅ ∧ x.2.lastStarted = ∅ ∧ x.2.stopRequested = ∅ ∧ x.2.used = ∅ ∧
  (∀ i, x.2.started i = none) ∧ (∀ i, x.2.failed i = ∅)

/-- The environment supplies legal continuations, not a preselected future.
    A nonblocking proof is a substantive environmental assumption. -/
def hydraGame {M : Nix} {C : CI M} {S R K P : Type}
    [DecidableEq R] [DecidableEq (Work M C S R K P)]
    [DecidableEq (Allocation (Operation M C S) R K)]
    (policy : DomainPolicy M C S R K P)
    (initial : Set (State M C S R K P))
    (external : State M C S R K P → State M C S R K P → Prop)
    (total : ∀ x a, Frame.admissible policy x.2 a → ∃ y f,
      x.1.advance y.1 x.2.time ∧ external x y ∧
      frameStep y.1 x.2 y.2 a (fun _ _ => True) f) :
    Game (State M C S R K P) (Frame M C S R K P) (Admission M C S R K P) where
  initial := {x ∈ initial | initialFrame x}
  observe := Prod.snd
  legal x := {a | Frame.admissible policy x.2 a}
  next x a := {y | x.1.advance y.1 x.2.time ∧ external x y ∧
    ∃ f, frameStep y.1 x.2 y.2 a (fun _ _ => True) f}
  nonblocking := by
    intro x a h
    obtain ⟨y,f,hw,he,hf⟩ := total x a h
    exact ⟨y,hw,he,f,hf⟩

/-- Liveness ranges over all submitted requests, not merely admitted work. -/
def fulfillsRequests {M : Nix} {C : CI M} {S R K P : Type}
    (p : HydraPlay M C S R K P) : Prop :=
  ∀ n r, r ∈ (p.state n).2.intent.requests → r.submitted ≤ (p.state n).2.time →
    ∃ m ≥ n, terminalBy (p.state m).2.completed r.id (p.state m).2.time

def timeDiverges {M : Nix} {C : CI M} {S R K P : Type}
    (p : HydraPlay M C S R K P) : Prop :=
  ∀ t : Time, ∃ n, t ≤ (p.state n).2.time

/-- Inspect the actual environmental interval, not only observations of it. -/
def preservesRetention {M : Nix} {C : CI M} {S R K P : Type}
    (p : HydraPlay M C S R K P) : Prop :=
  ∀ n r, r ∈ (p.state n).2.retention → ∀ t ∈ r.interval,
    (p.state n).2.time ≤ t → t < (p.state (n+1)).2.time →
      usable (p.state (n+1)).1.availability r.interpretation r.scope r.root t

/-- Newly admitted work must also retain its inputs, even if it completes
    before the next observation. The environment can refine consumption times. -/
def preservesExecutionInputs {M : Nix} {C : CI M} {S R K P : Type}
    [DecidableEq (Work M C S R K P)] (p : HydraPlay M C S R K P) : Prop :=
  ∀ n w, w ∈ (p.state n).2.running ∪ (p.state (n+1)).2.lastStarted →
    match w.allocation.operation with
    | .execute ρ _ _ _ i s => ∀ name a, i name = some a →
      ∀ t ∈ Set.Ico (p.state n).2.time (p.state (n+1)).2.time,
        usable (p.state (n+1)).1.availability ρ s a t
    | _ => True

/-- A configured Hydra denotes causal strategies meeting every contract for
    every legal environment, not an optimal allocation chosen with hindsight. -/
def robust {E S O A : Type} (games : E → Game S O A)
    (objective : E → Objective S O) : Policy O A :=
  {σ | ∀ e, σ ∈ guarantee (games e) (objective e)}

def meaning {E M' O A : Type} (games : E → Game M' O A)
    (environment safety progress : E → Objective M' O) : Policy O A :=
  robust games (fun e p => safety e p ∧ (environment e p → progress e p))

def hydraObjective {M : Nix} {C : CI M} {S R K P : Type}
    [DecidableEq (Work M C S R K P)]
    (assumptions : Objective (State M C S R K P) (Frame M C S R K P)) :
    Objective (State M C S R K P) (Frame M C S R K P) :=
  fun p => preservesRetention p ∧ preservesExecutionInputs p ∧
    (assumptions p → timeDiverges p ∧ fulfillsRequests p)

/-! ## 17. Additional compositional laws and semantic interfaces.

These extend the model rather than prescribing additional services.
-/

theorem guarantee_mono {S O A : Type} (G : Game S O A) (p q : Objective S O)
    (h : ∀ r, p r → q r) : guarantee G p ⊆ guarantee G q := by
  intro σ hσ
  exact ⟨hσ.1, fun r hr => h r (hσ.2 r hr)⟩

theorem guaranteed_play {S O A : Type} (G : Game S O A) (p : Objective S O)
    (σ : Strategy O A) (h : σ ∈ guarantee G p) (s : S) (hs : s ∈ G.initial) :
    ∃ r, legalPlay G σ r ∧ p r := by
  exact ⟨aPlay G σ h.1 s hs, aPlay_legal G σ h.1 s hs,
    h.2 _ (aPlay_legal G σ h.1 s hs)⟩

theorem robust_and {E S O A : Type} (g : E → Game S O A) (p q : E → Objective S O) :
    robust g (fun e r => p e r ∧ q e r) = robust g p ∩ robust g q := by
  ext σ
  change (∀ e, σ ∈ guarantee (g e) (fun r => p e r ∧ q e r)) ↔
    (∀ e, σ ∈ guarantee (g e) (p e)) ∧ (∀ e, σ ∈ guarantee (g e) (q e))
  constructor
  · intro h
    exact ⟨fun e => (guarantee_mono (g e) _ _ (fun _ hr => hr.1)) (h e),
      fun e => (guarantee_mono (g e) _ _ (fun _ hr => hr.2)) (h e)⟩
  · rintro ⟨hp,hq⟩ e
    rw [guarantee_and]
    exact ⟨hp e,hq e⟩

/-- A choice of inputs is a relation, rather than a Cartesian enumeration
    that discards correlations between named alternatives. -/
abbrev Selection (X A : Type) := X → Set A

namespace Selection
variable {X A B : Type}

def alternative (p q : Selection X A) : Selection X A := fun x => p x ∪ q x

def pair (p : Selection X A) (q : Selection X B) : Selection X (A × B) :=
  fun x => {ab | ab.1 ∈ p x ∧ ab.2 ∈ q x}

def restrict (p : Selection X A) (test : A → Prop) : Selection X A :=
  fun x => {a ∈ p x | test a}

theorem pair_alt (p : Selection X A) (q r : Selection X B) :
    pair p (alternative q r) = alternative (pair p q) (pair p r) := by
  funext x
  ext ab
  change (ab.1 ∈ p x ∧ (ab.2 ∈ q x ∨ ab.2 ∈ r x)) ↔
    (ab.1 ∈ p x ∧ ab.2 ∈ q x) ∨ (ab.1 ∈ p x ∧ ab.2 ∈ r x)
  exact and_or_left

end Selection

/-- Interpret discovery pointwise. Unknown is not a negative observation. -/
def discovered {M : Nix} {C : CI M} (e : Evaluation C) : Set (C.Key × Job M C.Key C.Meta) :=
  {kj | e.result kj.1 = .present kj.2}

def absentJobs {M : Nix} {C : CI M} (e : Evaluation C) : Set C.Key :=
  {k | e.result k = .absent}

theorem unknown_not_absent {M : Nix} {C : CI M} (e : Evaluation C) (k : C.Key)
    (h : e.result k = .unknown) : k ∉ absentJobs e := by
  simp [absentJobs,h]

/-- A standing job policy produces a family of semantic obligations. It does
    not itself execute jobs. A distinct administrative policy may group or
    share their request identities. -/
def standingGoals {M : Nix} {C : CI M} {W S : Type}
    (j : Standing C W) (e : Evaluation C) :
    Set (Demand (Claim M C S) (Witness M)) :=
  {d | ∃ kj ∈ discovered e, j.wanted kj.1 kj.2 ∧ d = Goal.inContext (fun ρ => Goal.job ρ kj.2)}

/-- External integrations are observations transformed into delivery demands.
    Different destinations may share the same domain occurrence. -/
def subscription {E S : Type} (filter : E → Prop) (destinations : E → Set S)
    (events : History E) : Set (S × Ident) :=
  {si | ∃ e ∈ events, filter e.value ∧ si.1 ∈ destinations e.value ∧ si.2 = e.id}

theorem subscription_union {E S : Type} (filter : E → Prop) (destinations : E → Set S)
    (H J : History E) : subscription filter destinations (H ∪ J) =
      subscription filter destinations H ∪ subscription filter destinations J := by
  ext si
  constructor
  · rintro ⟨e,he,hf,hd,hi⟩
    exact he.elim (fun h => Or.inl ⟨e,h,hf,hd,hi⟩) (fun h => Or.inr ⟨e,h,hf,hd,hi⟩)
  · rintro (⟨e,he,hf,hd,hi⟩ | ⟨e,he,hf,hd,hi⟩)
    · exact ⟨e,Or.inl he,hf,hd,hi⟩
    · exact ⟨e,Or.inr he,hf,hd,hi⟩

/-- Observation refinement: a consumer cannot distinguish two contexts
    with the same value under its view. -/
def observationalEq {X A : Type} (q : View X A) (x y : X) : Prop := q x = q y

theorem observation_map {X A B : Type} (q : View X A) (f : A → B) {x y : X}
    (h : observationalEq q x y) : observationalEq (f ∘ q) x y := congrArg f h

/-! ## 18. Mathlib interfaces: closure and Scott continuity.
The domain-specific constructions inhabit existing mathematical structures.
-/

def deductionOperator {F : Type} (R : Set (Rule F)) : ClosureOperator (Set F) :=
  ClosureOperator.ofPred (deductiveClosure R) (closed R)
    (deduction_extensive R) (deduction_closed R) (fun h hc => deduction_least h hc)

def referenceClosureOperator {A : Type} (refs : A → Set A) : ClosureOperator (Set A) :=
  ClosureOperator.mk' (closure refs)
    (fun _ _ h _ hb => by
      obtain ⟨a,ha,hab⟩ := hb
      exact ⟨a,h ha,hab⟩)
    (closure_extensive refs) (fun S => le_of_eq (closure_idem refs S))

namespace Demand
variable {F A : Type}

def toOrderHom (d : Demand F A) : Set F →o Set A := ⟨d.run,d.mono⟩

/-- A finite set contained in the union of a nonempty directed family is
contained in one member of that family. This is compactness of finite sets. -/
theorem finite_cover {D : Set (Set F)} (hne : D.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) D) (w : Finset F)
    (hw : (↑w : Set F) ⊆ ⋃₀ D) : ∃ K ∈ D, (↑w : Set F) ⊆ K := by
  classical
  induction w using Finset.induction_on with
  | empty =>
    obtain ⟨K,hK⟩ := hne
    exact ⟨K,hK,by simp⟩
  | @insert f w hf ih =>
    obtain ⟨K,hK,hKw⟩ := ih (fun x hx => hw (Finset.mem_insert_of_mem hx))
    obtain ⟨L,hL,hfL⟩ := Set.mem_sUnion.mp (hw (Finset.mem_insert_self f w))
    obtain ⟨U,hU,hKU,hLU⟩ := hdir K hK L hL
    refine ⟨U,hU,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · subst x; exact hLU hfL
    · exact hKU (hKw h)

/-- Positive evidence demands preserve directed limits of knowledge. -/
theorem scottContinuous (d : Demand F A) : UpperScottContinuous d.run := by
  apply UpperScottContinuous.of_map_sSup
  intro D hne hdir
  change d.run (⋃₀ D) = ⋃₀ (d.run '' D)
  ext a
  constructor
  · intro ha
    obtain ⟨w,hw,hwa⟩ := d.finite ha
    obtain ⟨K,hK,hKw⟩ := finite_cover hne hdir w hw
    exact Set.mem_sUnion.mpr ⟨d.run K,⟨K,hK,rfl⟩,d.mono hKw hwa⟩
  · intro ha
    obtain ⟨L,⟨K,hK,rfl⟩,ha⟩ := Set.mem_sUnion.mp ha
    exact d.mono (fun f hf => Set.mem_sUnion.mpr ⟨K,hK,hf⟩) ha

/-- Conversely, Scott continuity on powersets supplies finite evidence
    witnesses. This is the standard mathematical abstraction underlying Demand. -/
def ofScottContinuous (f : Set F → Set A) (h : UpperScottContinuous f) : Demand F A where
  run := f
  mono := h.monotone
  finite := by
    classical
    intro K a ha
    let D : Set (Set F) := {L | ∃ w : Finset F, L = ↑w ∧ L ⊆ K}
    have hne : D.Nonempty := ⟨∅, ∅, by simp, by simp⟩
    have hd : DirectedOn (· ≤ ·) D := by
      intro U hU V hV
      obtain ⟨u,rfl,hu⟩ := hU
      obtain ⟨v,rfl,hv⟩ := hV
      refine ⟨↑(u ∪ v), ⟨u ∪ v,rfl,?_⟩, ?_, ?_⟩
      · intro x hx
        exact (Finset.mem_union.mp hx).elim (fun hx => hu hx) (fun hx => hv hx)
      · intro x hx; exact Finset.mem_union.mpr (Or.inl hx)
      · intro x hx; exact Finset.mem_union.mpr (Or.inr hx)
    have hsup : ⋃₀ D = K := by
      ext x
      constructor
      · intro hx
        obtain ⟨L,⟨_,_,hL⟩,hxL⟩ := Set.mem_sUnion.mp hx
        exact hL hxL
      · intro hx
        apply Set.mem_sUnion.mpr
        refine ⟨↑({x} : Finset F), ⟨{x},rfl,?_⟩, by simp⟩
        intro y hy
        have hy' : y = x := Finset.mem_singleton.mp hy
        simpa [hy'] using hx
    have heq := h.map_sSup hne hd
    change f (⋃₀ D) = ⋃₀ (f '' D) at heq
    rw [hsup] at heq
    rw [heq] at ha
    obtain ⟨L,⟨U,hU,rfl⟩,haU⟩ := Set.mem_sUnion.mp ha
    obtain ⟨w,rfl,hw⟩ := hU
    exact ⟨w,hw,haU⟩

/-- An equivalence of meanings, not merely an embedding. -/
def scottEquiv : Demand F A ≃ {f : Set F → Set A // UpperScottContinuous f} where
  toFun d := ⟨d.run, d.scottContinuous⟩
  invFun f := ofScottContinuous f.val f.property
  left_inv d := by apply ext; intro K; rfl
  right_inv f := by apply Subtype.ext; rfl

end Demand

end
end HydraV2
