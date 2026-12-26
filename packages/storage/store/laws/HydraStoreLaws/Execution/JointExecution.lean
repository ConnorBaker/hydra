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

/-- An effect anywhere in a plan needs its own prerequisites at that cut. -/
private theorem at_use {p q : List (Effect C B)} {e : Effect C B} {a z : Frame C B} :
    (a,z) ∈ run (p ++ e :: q) ↔
      ∃ m next b, (a,m) ∈ run p ∧ e.requires m ∧ (next,b) ∈ e.outcomes m ∧
        ((next, m.2 ++ b.toList),z) ∈ run q := by
  rw [run_append, SetRel.mem_comp, run]
  refine ⟨fun ⟨m, prior, cont⟩ => ?_, fun ⟨m, c, b, prior, allowed, possible, suffix⟩ =>
    ⟨m, prior, SetRel.mem_comp.mpr ⟨_, ⟨allowed, b, possible, rfl⟩, suffix⟩⟩⟩
  obtain ⟨⟨c, bs⟩, ⟨allowed, b, possible, eq⟩, suffix⟩ := SetRel.mem_comp.mp cont
  change bs = m.2 ++ b.toList at eq; subst bs; exact ⟨m, c, b, prior, allowed, possible, suffix⟩

/-- A representation can hide implementation state, preserving all returned
bundles and their order. This is partial correctness. -/
public def Refines (view : C → D) (implementation : List (Effect C B))
    (specification : List (Effect D B)) : Prop :=
  ∀ ⦃a z⦄, (a,z) ∈ run implementation → ((view a.1, a.2), (view z.1, z.2)) ∈ run specification

/-- The same answer is justified when the observer reads represented evidence. -/
public theorem Refines.possible {view : C → D} {p : List (Effect C B)} {u : List (Effect D B)}
    {observe : D → Set Fact} {demand : Demand Fact (List B × Answer)} {initial : Frame C B}
    {answer : Answer} (refines : Refines view p u)
    (possible : Possible (observe ∘ view) demand initial p answer) :
    Possible observe demand (view initial.1, initial.2) u answer :=
  let ⟨_, executed, witnessed⟩ := possible; ⟨_, refines executed, witnessed⟩

/-- Deterministic change with a prerequisite and an optional emission. -/
public def guarded (ready : Frame C B → Prop) (change : C → C) (emit : Option B) : Effect C B :=
  ⟨ready, fun a => {(change a.1, emit)}⟩

/-- Exact success condition for one deterministic effect followed by a plan. -/
private theorem guarded_cons {ready : Frame C B → Prop} {change : C → C} {emit : Option B}
    {p : List (Effect C B)} {a z : Frame C B} :
    (a,z) ∈ run (guarded ready change emit :: p) ↔
      ready a ∧ ((change a.1, a.2 ++ emit.toList), z) ∈ run p := by
  simpa [run, SetRel.mem_id, guarded] using
    (at_use (p := []) (e := guarded ready change emit) (q := p) (a := a) (z := z))

section Accumulation
variable {E : Type*} (test : E → Set Fact → Prop) (facts : E → Set Fact) (emit : E → Option B)

/-- An effect that only contributes fixed evidence and an optional bundle. -/
public def contribute (e : E) : Effect (Set Fact) B := guarded (fun a => test e a.1) (· ∪ facts e) (emit e)

/-- Test each prerequisite on the evidence accumulated strictly before it. -/
public def Ready (seed : Set Fact) : List E → Prop
  | [] => True
  | e :: es => test e seed ∧ Ready (seed ∪ facts e) es

/-- Without revocation, consumption or context-dependent outcomes,
executability is exactly prefix readiness. The final facts are the union
and all result bundles remain in order. -/
public theorem accumulation_iff (es : List E) (seed : Set Fact) (bs : List B) (z : Frame (Set Fact) B) :
    ((seed,bs),z) ∈ run (es.map (contribute test facts emit)) ↔
      Ready test facts seed es ∧
      (seed ∪ ⋃ e ∈ es, facts e, bs ++ es.flatMap (fun e => (emit e).toList)) = z := by
  induction es generalizing seed bs with
  | nil => simp [run, SetRel.mem_id, Ready]
  | cons e es ih => simp only [List.map_cons, contribute, guarded_cons, Ready]; simp [ih, Set.union_assoc, and_assoc]

end Accumulation

end Hydra.Joint
