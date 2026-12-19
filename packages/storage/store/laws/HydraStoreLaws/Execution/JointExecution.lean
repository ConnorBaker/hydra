module

public import HydraFoundation.Demand
public import HydraStoreApi.Publication
public import HydraCompletionApi.Reservation
import all HydraCompletionApi.Reservation
import Mathlib.Data.Set.Lattice.Indexed

/-! A finite plan acts on changing evidence. The intermediate state includes
the same ordered bundles for both fragments. The bundle type and demand
must retain and check the witness identities needed by the caller. -/

namespace Hydra.Joint
open SetRel

variable {C D B Fact Answer : Type*}

/-- Current context and the ordered history of whole result bundles. -/
public abbrev Frame (C B : Type*) := C × List B

/-- A partial, possibly nondeterministic operation. -/
public structure Effect (C B : Type*) where
  /-- Required in the actual input frame at use. -/
  requires : Frame C B → Prop
  /-- Possible paired changes to context and returned bundle. -/
  outcomes : Frame C B → Set (C × Option B)

/-- One outcome supplies both the next context and the optional new bundle. -/
public def step (e : Effect C B) : SetRel (Frame C B) (Frame C B) :=
  {p | e.requires p.1 ∧ ∃ b, (p.2.1, b) ∈ e.outcomes p.1 ∧ p.2.2 = p.1.2 ++ b.toList}

/-- Execute an ordered plan. Parallel execution needs a compatible order. -/
public def run : List (Effect C B) → SetRel (Frame C B) (Frame C B)
  | [] => SetRel.id
  | e :: tail => step e ○ run tail

/-- The demand admits the actual history and answer together at one final
observation. Historical success alone need not imply present usability. -/
public def Possible (observe : C → Set Fact) (demand : Demand Fact (List B × Answer))
    (initial : Frame C B) (plan : List (Effect C B)) (answer : Answer) : Prop :=
  ∃ final, (initial, final) ∈ run plan ∧ (final.2, answer) ∈ demand (observe final.1)

/-- The cut shares the complete intermediate frame, including the outcomes. -/
public theorem run_append (p q : List (Effect C B)) : run (p ++ q) = run p ○ run q := by
  induction p with
  | nil => simp [run]
  | cons e p ih => simp only [List.cons_append, run, ih, SetRel.comp_assoc]

/-- Every successful execution includes its input bundles unchanged in order. -/
public theorem history_prefix {p : List (Effect C B)} {a z : Frame C B}
    (executed : (a,z) ∈ run p) : a.2 <+: z.2 := by
  induction p generalizing a with
  | nil =>
    have h := SetRel.mem_id.mp executed
    rw [h]
  | cons e p ih =>
    obtain ⟨m, ⟨_, b, _, added⟩, rest⟩ := SetRel.mem_comp.mp executed
    exact List.IsPrefix.trans ⟨_, added.symm⟩ (ih rest)

/-- An effect anywhere in a plan needs its own prerequisites at that cut. -/
public theorem at_use {p q : List (Effect C B)} {e : Effect C B} {a z : Frame C B} :
    (a,z) ∈ run (p ++ e :: q) ↔
      ∃ m next b, (a,m) ∈ run p ∧ e.requires m ∧ (next,b) ∈ e.outcomes m ∧
        ((next, m.2 ++ b.toList),z) ∈ run q := by
  rw [run_append, SetRel.mem_comp, run]
  constructor
  · rintro ⟨m, prior, continuation⟩
    obtain ⟨⟨c, bs⟩, ⟨allowed, b, possible, eq⟩, suffix⟩ := SetRel.mem_comp.mp continuation
    change bs = m.2 ++ b.toList at eq
    subst bs
    exact ⟨m, c, b, prior, allowed, possible, suffix⟩
  · rintro ⟨m, c, b, prior, allowed, possible, suffix⟩
    exact ⟨m, prior, SetRel.mem_comp.mpr ⟨_, ⟨allowed, b, possible, rfl⟩, suffix⟩⟩

/-- A representation can hide implementation state, preserving all returned
bundles and their order. This is partial correctness. -/
public def Refines (view : C → D) (implementation : List (Effect C B))
    (specification : List (Effect D B)) : Prop :=
  ∀ ⦃a z⦄, (a,z) ∈ run implementation →
    ((view a.1, a.2), (view z.1, z.2)) ∈ run specification

/-- Separate simulations compose across a single concrete cut. -/
public theorem Refines.append {view : C → D} {p q : List (Effect C B)}
    {u v : List (Effect D B)} (left : Refines view p u) (right : Refines view q v) :
    Refines view (p ++ q) (u ++ v) := by
  intro a z h
  rw [run_append, SetRel.mem_comp] at h ⊢
  obtain ⟨m, before, after⟩ := h
  exact ⟨_, left before, right after⟩

/-- The same answer is justified when the observer reads represented evidence. -/
public theorem Refines.possible {view : C → D} {p : List (Effect C B)} {u : List (Effect D B)}
    {observe : D → Set Fact} {demand : Demand Fact (List B × Answer)}
    {initial : Frame C B} {answer : Answer} (refines : Refines view p u)
    (possible : Possible (observe ∘ view) demand initial p answer) :
    Possible observe demand (view initial.1, initial.2) u answer := by
  obtain ⟨final, executed, witnessed⟩ := possible
  exact ⟨_, refines executed, witnessed⟩

/-- Deterministic change with a prerequisite and an optional emission. -/
public def guarded (ready : Frame C B → Prop) (change : C → C) (emit : Option B) :
    Effect C B := ⟨ready, fun a => {(change a.1, emit)}⟩

/-- Exact success condition for one deterministic effect followed by a plan. -/
public theorem guarded_cons {ready : Frame C B → Prop} {change : C → C} {emit : Option B}
    {p : List (Effect C B)} {a z : Frame C B} :
    (a,z) ∈ run (guarded ready change emit :: p) ↔
      ready a ∧ ((change a.1, a.2 ++ emit.toList), z) ∈ run p := by
  simpa [run, SetRel.mem_id, guarded] using
    (at_use (p := []) (e := guarded ready change emit) (q := p) (a := a) (z := z))

section Accumulation
variable {E : Type*} (test : E → Set Fact → Prop) (facts : E → Set Fact) (emit : E → Option B)

/-- An effect that only contributes fixed evidence and an optional bundle. -/
public def contribute (e : E) : Effect (Set Fact) B :=
  guarded (fun a => test e a.1) (· ∪ facts e) (emit e)

/-- Test each prerequisite on the evidence accumulated strictly before it. -/
public def Ready (seed : Set Fact) : List E → Prop
  | [] => True
  | e :: es => test e seed ∧ Ready (seed ∪ facts e) es

/-- Without revocation, consumption or context-dependent outcomes,
executability is exactly prefix readiness. The final facts are the union
and all result bundles remain in order. -/
public theorem accumulation_iff (es : List E) (seed : Set Fact) (bs : List B)
    (z : Frame (Set Fact) B) :
    ((seed,bs),z) ∈ run (es.map (contribute test facts emit)) ↔
      Ready test facts seed es ∧
      (seed ∪ ⋃ e ∈ es, facts e, bs ++ es.flatMap (fun e => (emit e).toList)) = z := by
  induction es generalizing seed bs with
  | nil => simp [run, SetRel.mem_id, Ready]
  | cons e es ih =>
    simp only [List.map_cons, contribute, guarded_cons, Ready]
    simp [ih, Set.union_assoc, and_assoc]

/-- Adding evidence to the seed preserves possible answers if each test
and the final demand are monotone for a fixed history of outcomes. -/
public theorem accumulation_mono (tests : ∀ e, Monotone (test e))
    {demand : Demand Fact (List B × Answer)} (monotone : Monotone demand)
    {small big : Set Fact} (more : small ⊆ big) (es : List E) (bs : List B) (answer : Answer)
    (possible : Possible id demand (small, bs) (es.map (contribute test facts emit)) answer) :
    Possible id demand (big, bs) (es.map (contribute test facts emit)) answer := by
  obtain ⟨z, runSmall, accepted⟩ := possible
  obtain ⟨ready, rfl⟩ := (accumulation_iff test facts emit es small bs z).mp runSmall
  have lift : ∀ (xs : List E) {s t : Set Fact}, s ⊆ t →
      Ready test facts s xs → Ready test facts t xs := by
    intro xs
    induction xs with
    | nil => simp [Ready]
    | cons e tail ih =>
      intro s t larger h
      exact ⟨tests e larger h.1, ih (Set.union_subset_union_left _ larger) h.2⟩
  refine ⟨_, (accumulation_iff test facts emit es big bs _).mpr ⟨lift es more ready, rfl⟩, ?_⟩
  exact monotone (Set.union_subset_union_left _ more) accepted

end Accumulation

namespace LastSlot

/-- Two distinct job roots both reference the dependency represented by none. -/
public abbrev Artifact := Option Bool
/-- A job and its returned root stay paired. -/
public abbrev Bundle := Bool × Artifact
/-- The live holds and destination observation at this cut. -/
public abbrev State := Reservation.State Bool (Set Artifact)

/-- Every root needs the common dependency. -/
public def refers (parent child : Artifact) : Prop := parent.isSome ∧ child = none

/-- The initially usable dependency is also the required build input. -/
public def initial : Frame State Bundle := (⟨∅, {none}⟩, [])

/-- For a one-shot job, reject identity reuse and check the input now under the
unit-charge, one-slot admission rule. -/
public def start (job : Bool) : Effect State Bundle :=
  guarded (fun a => job ∉ a.2.map Prod.fst ∧ none ∈ a.1.context ∧
    a.1.admissible (fun _ (_ : Unit) => (1 : Nat)) (fun _ _ _ => 1) (fun _ _ => True) (fun _ _ => True)
      (⟨(), [job]⟩ : Reservation.Proposal Bool Unit))
    (fun s => {s with held := s.held ∪ {job}}) none

/-- Return and install the exact job root while keeping capacity charged. -/
public def publish (job : Bool) : Effect State Bundle :=
  guarded (fun a => job ∈ a.1.held ∧ none ∈ a.1.context)
    (fun s => {s with context := insert (some job) s.context}) (some (job, some job))

/-- A matching receipt and separate quiescence evidence allow release.
The example assumes a truthful quiescence observation for this job. -/
public def settle (job quiet : Bool) : Effect State Bundle :=
  guarded (fun a => job ∈ a.1.held ∧ (job, some job) ∈ a.2 ∧ quiet)
    (fun s => {s with held := s.held.erase job}) none

/-- One complete job with a positive quiescence observation. -/
public def job (j : Bool) := [start j, publish j, settle j true]

/-- Return both actual job roots only if they are jointly usable. -/
public def publication : Demand Artifact (List Bundle × (Artifact × Artifact)) :=
  fun live => {p | p.1 = [(false, p.2.1), (true, p.2.2)] ∧
    Availability.usable refers live {p.2.1, p.2.2}}

/-- Lose the common dependency without losing the historical receipts. -/
public def lose : Effect State Bundle :=
  guarded (fun _ => True) (fun s => {s with context := s.context \ {none}}) none

/-- Restore that dependency. -/
public def restore : Effect State Bundle :=
  guarded (fun _ => True) (fun s => {s with context := insert none s.context}) none

/-- The same last slot can be reused after evidence permits release. -/
public theorem sequential :
    Possible Reservation.State.context publication initial (job false ++ job true)
      (some false, some true) := by
  have fits := Capacity.shared_last_slot_counterexample
  refine ⟨(⟨∅, {some true, some false, none}⟩,
    [(false, some false), (true, some true)]), ?_, rfl, ?_⟩
  · simp only [job, List.cons_append, List.nil_append, start, publish, settle, guarded_cons]
    simp [initial, run, SetRel.mem_id, Reservation.State.admissible, fits.1, fits.2.1]
  · apply (Availability.usable_iff_exists_closed_subset _ _ _).mpr
    refine ⟨{some true, some false, none}, ?_, Set.Subset.rfl, ?_⟩
    · simp [Set.insert_subset_iff]
    · intro parent child _ ref
      simp [ref.2]


/-- Even after the first receipt, the second cannot take a still-counted
slot. A negative quiescence check cannot help. -/
public theorem overlap_rejected (z : Frame State Bundle) :
    (initial,z) ∉ run [start false, start true] ∧
    (initial,z) ∉ run [start false, publish false, start true] ∧
    (initial,z) ∉ run [start false, publish false, settle false false, start true] := by
  have over := Capacity.shared_last_slot_counterexample.2.2
  simp only [Finset.singleton_union] at over
  simp only [start, publish, settle, guarded_cons]
  simp [initial, Reservation.State.admissible, over]

/-- A later restoration cannot satisfy the input check at the second start. -/
public theorem restored_too_late (z : Frame State Bundle) :
    (initial,z) ∉ run (job false ++ [lose, start true, restore]) := by
  simp only [job, List.cons_append, List.nil_append, start, publish, settle, lose,
    restore, guarded_cons]
  simp [initial]

/-- The cut after losing the dependency is reachable with receipts and roots. -/
public theorem loss_history :
    ∃ z, (initial,z) ∈ run (job false ++ job true ++ [lose]) ∧
      z.2 = [(false, some false), (true, some true)] ∧ none ∉ z.1.context ∧
      {some false, some true} ⊆ z.1.context := by
  obtain ⟨z, executed, receipts, roots⟩ := sequential
  refine ⟨(⟨z.1.held, z.1.context \ {none}⟩, z.2), ?_, receipts, by simp, ?_⟩
  · rw [run_append, SetRel.mem_comp]
    refine ⟨z, executed, ?_⟩
    simp only [lose, guarded_cons]
    exact ⟨trivial, SetRel.mem_id.mpr (by simp)⟩
  · rw [Availability.usable_iff] at roots
    intro root member
    refine ⟨roots ((Availability.mem_referenceClosure _ _ _).mpr ⟨root, member, .refl⟩), ?_⟩
    simp at member
    rcases member with rfl | rfl <;> simp

/-- Removing only the dependency leaves both roots and receipts but prevents
any jointly published answer at that observation. -/
public theorem loss_rejected (answer : Artifact × Artifact) :
    ¬ Possible Reservation.State.context publication initial
      (job false ++ job true ++ [lose]) answer := by
  rintro ⟨z, executed, observed⟩
  simp only [job, List.cons_append, List.nil_append, start, publish, settle, lose, guarded_cons] at executed
  simp only [run, SetRel.mem_id] at executed
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := executed
  rcases answer with ⟨x, y⟩
  obtain ⟨pairs, usable⟩ := observed
  simp [initial] at pairs
  obtain ⟨rfl, rfl⟩ := pairs
  rw [Availability.usable_iff] at usable
  have missing := usable ((Availability.mem_referenceClosure refers {some false, some true} none).mpr
    ⟨some false, by simp, .single ⟨rfl, rfl⟩⟩)
  simp at missing

end LastSlot

/-- Projecting away emitted witnesses invents a splice. Two fragments work
at the same context but disagree on which correlated pair was returned. -/
public theorem incompatible_cut :
    let first : Effect Unit (Bool × Bool) :=
      guarded (fun _ => True) id (some (false, false))
    let second : Effect Unit (Bool × Bool) :=
      guarded (fun a => (true, true) ∈ a.2) id none
    ((((), []), ((), [(false,false)])) ∈ run [first]) ∧
      ((((), [(true,true)]), ((), [(true,true)])) ∈ run [second]) ∧
      ∀ z, (((), []),z) ∉ run ([first] ++ [second]) := by
  intro first second
  simp only [List.cons_append, List.nil_append, first, second, guarded_cons]
  simp [run, SetRel.mem_id]

end Hydra.Joint
