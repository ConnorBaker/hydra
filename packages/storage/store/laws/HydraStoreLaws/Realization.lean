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

/-- An answer to a smaller selection is the restriction of a
larger answer exactly when some admitted interpretation supplies the smaller
answer and has defined outputs for all the larger selection's names. -/
public theorem mem_restrict_admissibleResults_iff
    (allowed : Demand Fact (Interpretation Derivation Name Artifact)) (asDerivation : Artifact → Option Derivation)
    (root : Derivation) (chain : List Name) (facts : Set Fact) {smaller larger : Set Name}
    (included : smaller ⊆ larger) (answer : smaller → Artifact) :
    answer ∈ (fun (full : larger → Artifact) (name : smaller) => full ⟨name, included name.2⟩) ''
      admissibleResults allowed asDerivation root chain larger facts ↔
      ∃ interpretation ∈ allowed facts, ∃ terminal,
        interpretation.resolveChain asDerivation root chain = some terminal ∧
          (∀ name : smaller, interpretation.output terminal name = some (answer name)) ∧
          ∀ name ∈ larger, (interpretation.output terminal name).isSome :=
  ⟨fun ⟨_, ⟨i, ok, t, res, sup⟩, eq⟩ => eq ▸ ⟨i, ok, t, res, fun n => sup ⟨n, included n.2⟩,
      fun n sel => Option.isSome_iff_exists.mpr ⟨_, sup ⟨n, sel⟩⟩⟩,
   fun ⟨i, ok, t, res, sup, defd⟩ => ⟨fun n => (i.output t n).get (defd n n.2),
      ⟨i, ok, t, res, fun _ => (Option.some_get _).symm⟩,
      funext fun n => Option.some.inj ((Option.some_get (defd n (included n.2))).trans (sup n))⟩⟩

/-- Reducing the name selection preserves each joint answer's admissibility
under the same interpretation policy, facts, and generated chain. -/
public theorem restrict_admissibleResults
    (allowed : Demand Fact (Interpretation Derivation Name Artifact)) (asDerivation : Artifact → Option Derivation)
    (root : Derivation) (chain : List Name) (facts : Set Fact) {smaller larger : Set Name}
    (included : smaller ⊆ larger) :
    (fun (full : larger → Artifact) (name : smaller) => full ⟨name, included name.2⟩) ''
      admissibleResults allowed asDerivation root chain larger facts ⊆
      admissibleResults allowed asDerivation root chain smaller facts := fun _ h =>
  let ⟨i, ok, t, res, sup, _⟩ := (mem_restrict_admissibleResults_iff ..).mp h; ⟨i, ok, t, res, sup⟩

/-- Each observed row may have its own admitted interpretation. For more
than one row, require that any two admitted interpretations have an admitted
upper bound on this selection. Recover one answer in the observed order.
An individual requested output needs no such policy restriction. -/
public theorem joint_of_directed_outputs
    (catalog : Set (Interpretation Derivation Name Artifact)) (drv : Derivation)
    (names : List Name) (roots : List Artifact) (nonempty : names ≠ [])
    (each : List.Forall₂ (fun n a => ∃ i ∈ catalog, i.output drv n = some a) names roots)
    (combine : names.tail ≠ [] → DirectedOn
      (fun i j => Interpretation.selectedGraph drv {n | n ∈ names} i ⊆
        Interpretation.selectedGraph drv {n | n ∈ names} j) catalog) :
    ∃ i ∈ catalog, ∃ answer : {n // n ∈ names} → Artifact,
      (∀ n, i.output drv n.val = some (answer n)) ∧ roots = names.attach.map answer := by
  classical
  have seed : catalog.Nonempty := by cases each with | nil => contradiction | cons h _ => exact ⟨h.choose, h.choose_spec.1⟩
  have joint : ∃ i ∈ catalog, List.Forall₂ (fun n a => i.output drv n = some a) names roots := by
    by_cases one : names.tail = []
    · cases each with
      | nil => contradiction
      | cons h tail => obtain ⟨i, ok, val⟩ := h; cases tail <;> first | exact ⟨i, ok, .cons val .nil⟩ | contradiction
    · obtain ⟨i, ok, covers⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion seed (combine one)
        (s := (names.zip roots).toFinset) (f := Interpretation.selectedGraph drv {n | n ∈ names}) fun ⟨n, a⟩ m => by
          have p := List.mem_toFinset.mp m; obtain ⟨i, ok, val⟩ := List.forall₂_zip each p
          exact Set.mem_iUnion₂.mpr ⟨i, ok, by
            change n ∈ names; rw [← List.map_fst_zip each.length_eq.le]; exact List.mem_map.mpr ⟨_, p, rfl⟩, val⟩
      exact ⟨i, ok, List.forall₂_iff_zip.mpr ⟨each.length_eq, fun h => (covers (List.mem_toFinset.mpr h)).2⟩⟩
  obtain ⟨i, ok, witness⟩ := joint
  have defined (n : {n // n ∈ names}) : ∃ a, i.output drv n.val = some a := by
    obtain ⟨n, found⟩ := n; rw [← List.map_fst_zip each.length_eq.le] at found
    obtain ⟨⟨_, a⟩, m, rfl⟩ := List.mem_map.mp found; exact ⟨a, List.forall₂_zip witness m⟩
  choose answer output using defined
  have attached : List.Forall₂ (fun n a => i.output drv n.val = some a) names.attach roots :=
    (List.forall₂_map_left_iff (R := fun n a => i.output drv n = some a)).mp (by simpa using witness)
  refine ⟨i, ok, answer, output, List.ext_getElem (by simp [each.length_eq]) fun j hj hi => ?_⟩
  rw [List.getElem_map]; exact Option.some.inj ((attached.get (by simpa using hi) hj).symm.trans (output _))

/-- A family of partial observations has a common extension exactly when
every two reports agree where both supply an output. Extension alone places
no acceptance requirements on the combined interpretation. -/
public theorem Interpretation.exists_extension_iff_agree {Index : Type*}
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

/-- Usability of an admissible answer's artifacts in one destination
observation is equivalent to publication under a witness for that answer. -/
public theorem admissibleResults_usable_iff {Destination Observation : Type*}
    (allowed : Demand Fact (Interpretation Derivation Name Artifact)) (asDerivation : Artifact → Option Derivation)
    (root : Derivation) (chain : List Name) (facts : Set Fact) {names : Set Name} (answer : names → Artifact)
    (refersTo : Artifact → Artifact → Prop) (available : Destination → Observation → Set Artifact)
    (destination : Destination) (observation : Observation) :
    (answer ∈ admissibleResults allowed asDerivation root chain names facts ∧
      Availability.usable refersTo (available destination observation) (Set.range answer)) ↔
      ∃ interpretation ∈ allowed facts, ∃ terminal,
        interpretation.resolveChain asDerivation root chain = some terminal ∧
          (∀ name : names, interpretation.output terminal name = some (answer name)) ∧
          Publication.published interpretation refersTo available terminal names destination observation := by
  have pub (i : Interpretation Derivation Name Artifact) (t : Derivation)
      (sup : ∀ name : names, i.output t name = some (answer name)) :
      Publication.published i refersTo available t names destination observation ↔
        Availability.usable refersTo (available destination observation) (Set.range answer) := by
    rw [Publication.published_iff, show {a | ∃ n ∈ names, i.output t n = some a} = Set.range answer from Set.ext fun a =>
      ⟨fun ⟨n, hn, sel⟩ => ⟨⟨n, hn⟩, Option.some.inj ((sup ⟨n, hn⟩).symm.trans sel)⟩,
       fun ⟨n, hn⟩ => ⟨n, n.2, hn ▸ sup n⟩⟩]
    exact and_iff_right fun n hn => Option.isSome_iff_exists.mpr ⟨_, sup ⟨n, hn⟩⟩
  exact ⟨fun ⟨⟨i, ok, t, res, sup⟩, u⟩ => ⟨i, ok, t, res, sup, (pub i t sup).mpr u⟩,
    fun ⟨i, ok, t, res, sup, p⟩ => ⟨⟨i, ok, t, res, sup⟩, (pub i t sup).mp p⟩⟩

variable {Id Key Provenance JobName Job Diagnostic Answer : Type*}

/-- Forgetting attribution yields exactly the answers of a direct request
using the same job resolution, selection, and acceptance policy. This law
requires a positive report for the cited job. -/
public theorem image_citedResults_of_present
    (evaluation : Evaluation.Result Id Key Provenance JobName Job Diagnostic)
    (name : JobName) (realize : Job → Demand Fact Answer) (facts : Set Fact) {job : Job}
    (present : evaluation.discovery.lookup name = .present job) :
    (fun attributed => attributed.2.2) '' citedResults evaluation name realize facts = realize job facts := by
  have reported := (Evaluation.Discovery.lookup_present_iff evaluation.discovery name job).mp present
  ext answer
  exact ⟨fun ⟨_, ⟨_, _, other, bound, realized⟩, eq⟩ =>
      eq ▸ (Except.ok.inj (Option.some.inj (bound.symm.trans reported))) ▸ realized,
    fun realized => ⟨(evaluation.source, name, answer), ⟨rfl, rfl, job, reported, realized⟩, rfl⟩⟩

/-- A citation with no successful membership at the requested name yields
no CI realization answers. -/
public theorem citedResults_eq_empty_of_no_member
    (evaluation : Evaluation.Result Id Key Provenance JobName Job Diagnostic)
    (name : JobName) (realize : Job → Demand Fact Answer) (facts : Set Fact)
    (noMembership : ∀ job, evaluation.discovery.lookup name ≠ .present job) :
    citedResults evaluation name realize facts = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, job, reported, _⟩ =>
    noMembership job ((Evaluation.Discovery.lookup_present_iff evaluation.discovery name job).mpr reported)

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
public theorem results_insert {e : Record} {answer : names → Artifact}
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
  have valid (source trusted : Bool) (time : Nat) : p.valid (report source trusted time) :=
    (Interpretation.output_eq _ _ _).trans rfl
  refine ⟨rfl, rfl, valid _ _ _, rfl, valid _ _ _, rfl, rfl, rfl, Set.eq_empty_iff_forall_notMem.mpr fun _ h => ?_,
    (answer_iff ..).mpr ⟨good, Set.mem_insert _ _, ⟨rfl, rfl, valid _ _ _, rfl, rfl⟩,
      (), Interpretation.resolveChain_nil .., fun _ => valid _ _ _⟩⟩
  obtain ⟨e, mem, ok, _⟩ := (answer_iff ..).mp h
  simp only [facts, Set.mem_insert_iff, Set.mem_singleton_iff] at mem
  rcases mem with rfl | rfl | rfl <;> simp [Accepts, stale, untrusted, other, report, p] at ok

end Acceptance

end Hydra.Realization
