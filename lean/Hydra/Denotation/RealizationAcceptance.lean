module

public import Hydra.Denotation.AdmissibleRealization

/-!
# Accepting a realization

The caller chooses the identity of the resolved input, what provenance
to retain about an attempt or import, and the criteria at the time of
the query. A single observation can bundle several supporting records.
The result of interest here is the selected artifacts. A caller asking
for provenance as part of its answer can still distinguish observations.
-/

namespace Hydra.Realization.Acceptance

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
  constructor
  · rintro ⟨_, ⟨e, ⟨present, ok⟩, rfl⟩, supplies⟩
    exact ⟨e, present, ok, supplies⟩
  · rintro ⟨e, present, ok, supplies⟩
    exact ⟨_, ⟨e, ⟨present, ok⟩, rfl⟩, supplies⟩

private theorem unique {e : Record} {left right : names → Artifact}
    (a : Supplies root asDerivation chain e left) (b : Supplies root asDerivation chain e right) :
    left = right := by
  obtain ⟨_, path, first⟩ := a
  obtain ⟨_, path', second⟩ := b
  cases Option.some.inj (path.symm.trans path')
  exact funext fun name => Option.some.inj ((first name).symm.trans (second name))

/-- One newly accepted observation adds exactly its joint answer to
the query. Other accepted observations can justify other answers. -/
public theorem results_insert {e : Record} {answer : names → Artifact}
    (ok : Accepts policy input root e) (supplies : Supplies root asDerivation chain e answer)
    (facts : Set Record) :
    admissibleResults (allowed policy input root) asDerivation root chain names (insert e facts) =
      insert answer (admissibleResults (allowed policy input root) asDerivation root chain names facts) := by
  ext result
  rw [answer_iff, Set.mem_insert_iff, answer_iff]
  constructor
  · rintro ⟨item, (rfl | member), accepted, observed⟩
    · exact .inl (unique root asDerivation chain observed supplies)
    · exact .inr ⟨item, member, accepted, observed⟩
  · rintro (rfl | ⟨item, member, accepted, observed⟩)
    · exact ⟨e, Set.mem_insert _ _, ok, supplies⟩
    · exact ⟨item, Set.mem_insert_of_mem _ member, accepted, observed⟩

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

/-- A stale trusted observation and a fresh untrusted observation show
the same output at the requested input. A third observation is current
and trusted but concerns another input. Even their union cannot justify
the answer. A current trusted observation for the right input can. -/
public theorem same_address_insufficient :
    let report := fun (source trusted : Bool) (time : Nat) =>
      (⟨source, (), fun _ => some (fun _ => some "out"), (trusted, time)⟩ :
        Evidence Bool Unit Unit String (Bool × Nat))
    let p : Policy (Evidence Bool Unit Unit String (Bool × Nat)) :=
      ⟨fun e => e.interpretation.output () () = some "out",
        fun e => e.provenance.1 = true, fun e => e.provenance.2 = 1⟩
    let stale := report true true 0
    let untrusted := report true false 1
    let other := report false true 1
    let good := report true true 1
    let facts : Set _ := {stale, untrusted, other}
    let answers := admissibleResults (allowed p true ()) (fun _ => none) () [] Set.univ
    stale.interpretation = untrusted.interpretation ∧
      untrusted.interpretation = good.interpretation ∧
      p.valid stale ∧ p.trusted stale ∧ p.valid untrusted ∧ p.fresh untrusted ∧
      p.trusted other ∧ p.fresh other ∧
      answers facts = ∅ ∧ (fun _ => "out") ∈ answers (insert good facts) := by
  intro report p stale untrusted other good facts answers
  have valid (source trusted : Bool) (time : Nat) : p.valid (report source trusted time) := by
    exact (Interpretation.output_eq _ _ _).trans rfl
  refine ⟨rfl, rfl, valid _ _ _, rfl, valid _ _ _, rfl, rfl, rfl, ?_, ?_⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro answer member
    obtain ⟨e, member, inputOk, _⟩ := (answer_iff ..).mp member
    simp only [facts, Set.mem_insert_iff, Set.mem_singleton_iff] at member
    rcases member with rfl | rfl | rfl <;>
      simp [Accepts, stale, untrusted, other, report, p] at inputOk
  · exact (answer_iff ..).mpr ⟨good, Set.mem_insert _ _, ⟨rfl, rfl, valid _ _ _, rfl, rfl⟩,
      (), Interpretation.resolveChain_nil .., fun _ => valid _ _ _⟩

end Hydra.Realization.Acceptance
