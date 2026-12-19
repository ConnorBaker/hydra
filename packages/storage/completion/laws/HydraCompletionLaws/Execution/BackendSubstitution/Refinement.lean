module

public import HydraCompletionLaws.Execution.CompletionContext
public import HydraAuthorityLaws.Execution.Service
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
import all HydraCompletionApi.Completion
import all HydraCompletionLaws.Execution.Persistence
import all HydraAuthorityLaws.Execution.BackendSubstitution

/-! Local proof obligations for backend refinement. A joint label can
include a caller, a call identifier and a request or reply. Only the
outer option hides a step. -/

namespace Hydra.BackendSubstitution.Refinement

open Cslib

section Serial

variable {A B Call Arg Reply Result : Type}

/-- Accumulate the answers in call order and retain the final state. -/
@[expose] public def execute (step : A → Call → Reply × A) (x : A) (cs : List Call) :=
  (cs.mapM (m := StateM A) (fun c s => step s c)).run x

private theorem execute_cons (step : A → Call → Reply × A) (x : A) (c : Call) (cs : List Call) :
    execute step x (c :: cs) =
      ((step x c).1 :: (execute step (step x c).2 cs).1, (execute step (step x c).2 cs).2) := by
  unfold execute
  rw [List.mapM_cons]
  rfl

/-- The commuting square for one call is necessary and sufficient for
interpreting every reply and the final state on all finite input lists.
The reverse implication tests singleton lists at every starting state. -/
public theorem execute_iff (step : A → Call → Reply × A) (spec : B → Arg → Result × B)
    (state : A → B) (arg : Call → Arg) (reply : Reply → Result) :
    (∀ x c, (step x c).map reply state = spec (state x) (arg c)) ↔
    ∀ x cs, (execute step x cs).map (List.map reply) state =
      execute spec (state x) (cs.map arg) := by
  constructor
  · intro square x cs
    induction cs generalizing x with
    | nil => simp [execute, List.mapM_nil]; rfl
    | cons c cs ih =>
      rw [List.map_cons, execute_cons, execute_cons, ← square, Prod.map_snd, ← ih]
      rfl
  · intro allCalls x c
    have h := allCalls x [c]
    simp only [List.map_cons, List.map_nil, execute_cons] at h
    have pair := congrArg Prod.snd h
    exact Prod.ext (List.cons.inj (congrArg Prod.fst h)).1 pair

end Serial

variable {A B Event Input Public : Type*}
  {impl : LTS A (Option Event)} {spec : LTS B (Option Event)} {R : A → B → Prop}

/-- A local choice of matching successor for each covered step from
related states. The relation may be many-to-many. A private commit must
take a permitted private transition too. Stutter requires such a loop. -/
public structure Match (impl : LTS A (Option Event)) (spec : LTS B (Option Event))
    (R : A → B → Prop) where
  /-- Choose the matching state using the current related pair and this step. -/
  advance : ∀ {x y}, R x y → ∀ e x', impl.Tr x e x' → {y' // spec.Tr y e y' ∧ R x' y'}

/-- Forget the choice of successor to use CSLib finite trace simulation. -/
public theorem Match.simulation (m : Match impl spec R) : impl.IsSimulation spec R := by
  intro x y r e t h
  exact ⟨_, (m.advance r e t h).property⟩

/-- The implementation and contract start at the very same input.
A contract history includes its initial input, unabridged trace and endpoint. -/
@[expose] public def admitted (spec : LTS B (Option Event)) (initial : Input → B) :
    Set (Input × List (Option Event) × B) :=
  {h | spec.MTr (initial h.1) h.2.1 h.2.2}

/-- Preserve the original trace before publishing the joint observation.
One admitted history explains every cut and every projection of a cut. -/
public theorem Match.joint (m : Match impl spec R) (initial : Input → B)
    (u : Input) {x t : A} (start : R x (initial u)) {labels : List (Option Event)}
    (run : impl.MTr x labels t) (publish : Event → Option Public) :
    let visible := (labels.filterMap id).filterMap publish
    ∃ h ∈ admitted spec initial, h.1 = u ∧ h.2.1 = labels ∧ R t h.2.2 ∧
      ∀ p, p <+: visible →
        (↑((h.2.1.filterMap id).filterMap publish) : Stream'.Seq Public).take p.length = p := by
  intro visible
  obtain ⟨z, tr, rel⟩ := m.simulation.sim_trace start labels t run
  refine ⟨(u, labels, z), tr, rfl, rfl, rel, ?_⟩
  have take (n : Nat) (xs : List Public) : (xs : Stream'.Seq Public).take n = xs.take n := by
    induction n generalizing xs with
    | zero => rfl
    | succ n ih => cases xs <;> simp [Stream'.Seq.take, ih]
  intro p hp
  rw [take]
  exact (List.prefix_iff_eq_take.mp hp).symm

/-- A service contract for any family can publish a joint view of the
shared labels. Instantiate the service denotation with the permitted runs. -/
public theorem Match.service (m : Match impl spec R) (initial : Input → B)
    (u : Input) {x : A} (start : R x (initial u))
    {Family : Type*} {View : Family → Type*} (publish : ∀ f, Event → Option (View f)) :
    Service.Refines (admitted spec initial) Prod.fst
      (fun f h => (h.2.1.filterMap id).filterMap (publish f)) u
      (fun f => List.filterMap (publish f) '' observations impl x) := by
  rintro f _ ⟨trace, ⟨t, observed⟩, rfl⟩
  obtain ⟨labels, rfl, run⟩ := (observes_iff_erases _ _ _ _).mp observed
  obtain ⟨h, legal, same, _, _, cuts⟩ := m.joint initial u start run (publish f)
  exact (Service.mem_prefixes_iff _ _ _ _ _).mpr ⟨h, legal, same, cuts⟩

/-- A single coherent infinite explanation, built from the current pair
of states and each next transition. It may be forever private. -/
public theorem Match.omega (m : Match impl spec R) {xs : ωSequence A}
    {labels : ωSequence (Option Event)} {y : B} (start : R (xs 0) y)
    (run : impl.OmegaExecution xs labels) :
    ∃ ys, ys 0 = y ∧ spec.OmegaExecution ys labels ∧ ∀ i, R (xs i) (ys i) := by
  let path : ∀ i, {b // R (xs i) b} := Nat.rec ⟨y, start⟩ fun i b =>
    let next := m.advance b.property (labels i) (xs (i+1)) (run i)
    ⟨next.val, next.property.2⟩
  exact ⟨⟨fun i => (path i).val⟩, rfl, fun i =>
    (m.advance (path i).property (labels i) (xs (i+1)) (run i)).property.1, fun i => (path i).property⟩

/-- Progress of one outstanding obligation. The rank is measured on
contract states. An opportunity concerns this obligation, not arbitrary
traffic. Only a delivered matching answer can end the obligation. -/
public structure Response (impl : LTS A (Option Event)) (spec : LTS B (Option Event))
    (R : A → B → Prop) (pending : B → Prop) (rank : B → Nat)
    (opportunity : A → Option Event → A → Prop) (answer : Event → Prop) : Prop where
  /-- A pending obligation prevents implementation deadlock. -/
  enabled : ∀ {x y}, R x y → pending y → ¬ impl.IsTerminal x
  /-- A miss preserves the watch and must spend rank at an opportunity. -/
  miss : ∀ {x y e t z}, R x y → pending y → impl.Tr x e t → spec.Tr y e z → R t z →
    (¬ ∃ a, e = some a ∧ answer a) →
      pending z ∧ rank z ≤ rank y ∧ (opportunity x e t → rank z < rank y)

/-- A finite maximal run cannot stop before delivering the answer. -/
public theorem Match.terminal (m : Match impl spec R)
    {pending rank opportunity answer} (progress : Response impl spec R pending rank opportunity answer)
    {x t : A} {y : B} {labels : List (Option Event)} (start : R x y) (waiting : pending y)
    (run : impl.MTr x labels t) (stopped : impl.IsTerminal t) :
    ∃ a, some a ∈ labels ∧ answer a := by
  induction run generalizing y with
  | refl => exact (progress.enabled start waiting stopped).elim
  | @stepL x e t es z first rest ih =>
    by_cases hit : ∃ a, e = some a ∧ answer a
    · obtain ⟨a, rfl, yes⟩ := hit
      exact ⟨a, List.mem_cons_self, yes⟩
    obtain ⟨b, move, rel⟩ := m.advance start e t first
    obtain ⟨a, member, yes⟩ :=
      ih rel (progress.miss start waiting first move rel hit).1 stopped
    exact ⟨a, List.mem_cons_of_mem _ member, yes⟩

/-- On an infinite run require recurring concrete service opportunities
if no answer arrives. A miss cannot increase the rank, and at such an
opportunity it must decrease. No bound on the intervening steps is needed. -/
public theorem Match.recurring (m : Match impl spec R)
    {pending rank opportunity answer} (progress : Response impl spec R pending rank opportunity answer)
    {xs : ωSequence A} {labels : ωSequence (Option Event)} {y : B}
    (start : R (xs 0) y) (waiting : pending y) (run : impl.OmegaExecution xs labels)
    (fair : (∀ i, ¬ ∃ a, labels i = some a ∧ answer a) →
      ∀ n, ∃ i ≥ n, opportunity (xs i) (labels i) (xs (i+1))) :
    ∃ i a, labels i = some a ∧ answer a := by
  classical
  obtain ⟨ys, rfl, steps, related⟩ := m.omega start run
  by_contra absent
  have misses : ∀ i, ¬ ∃ a, labels i = some a ∧ answer a := fun i h => absent ⟨i, h⟩
  have held (i : Nat) : pending (ys i) := by
    induction i with
    | zero => exact waiting
    | succ i ih => exact (progress.miss (related i) ih (run i) (steps i) (related _) (misses i)).1
  have bound := fun i => (progress.miss (related i) (held i) (run i) (steps i) (related _) (misses i)).2
  have anti : Antitone (fun i => rank (ys i)) := antitone_nat_of_succ_le fun i => (bound i).1
  have existsRank : ∃ r, ∃ i, rank (ys i) = r := ⟨_, 0, rfl⟩
  obtain ⟨n, least⟩ := Nat.find_spec existsRank
  obtain ⟨i, later, chance⟩ := fair misses n
  exact Nat.find_min existsRank (((bound i).2 chance).trans_le ((anti later).trans_eq least))
    ⟨i+1, rfl⟩

open CompletionContext Completion Persistence

private theorem writes_step (rows : List (Key × Observation)) (call : Call) :
    (writes.apply rows call).map id latest = step (latest rows) call := by
  obtain ⟨reply, next⟩ := writes_correct Set.univ rows call (Set.mem_univ _)
  exact Prod.ext reply (funext fun q => next (Set.mem_univ q))

/-- The newest-first representation interprets whole serial executions
including conflicting resolutions and reads of absent keys. -/
public theorem writes_execute (rows : List (Key × Observation)) (cs : List Call) :
    (execute writes.apply rows cs).map id latest = execute step (latest rows) cs := by
  simpa using (execute_iff writes.apply step latest id id).mp writes_step rows cs

/-- The chosen abstract successor is the view of the actual successor.
Even when no reply arrives, a committed update survives into the next call. -/
public def writes_match (loss : Bool) :
    Match (attempts writes Set.univ loss) (attempts direct Set.univ true)
      (fun rows h => latest rows = h) where
  advance := by
    intro rows h same e next tr
    refine ⟨latest next, ?_, rfl⟩
    subst h
    cases e with
    | none => exact tr
    | some event =>
      obtain ⟨c, result⟩ := event
      obtain ⟨owned, cases⟩ := tr
      refine ⟨owned, ?_⟩
      rcases cases with ⟨lost, rfl⟩ | ⟨sent, rfl⟩
      · exact .inl ⟨lost, rfl⟩
      · have eq := writes_step rows c
        refine .inr ⟨?_, ?_⟩
        · exact sent.imp (fun h => h.trans (congrArg some (congrArg Prod.fst eq)))
            (fun h => ⟨rfl, h.2⟩)
        · exact congrArg Prod.snd eq

/-- Three identical poststates cannot reveal whether a refusal was
delivered, a reply went missing or only a private step occurred. -/
public theorem same_state (h : History) (k : Key) (unknown : h.read k = .unknown) :
    let m := attempts direct Set.univ true
    m.Tr h (some (.resolve k .succeeded, some (.resolved .unknown))) h ∧
      m.Tr h (some (.resolve k .succeeded, none)) h ∧ m.Tr h none h := by
  intro m
  refine ⟨⟨Set.mem_univ _, .inr ⟨.inl ?_, ?_⟩⟩, ⟨Set.mem_univ _, .inl ⟨rfl, rfl⟩⟩, ?_⟩
  · simp [direct, step, History.resolve, unknown]
  · simp [direct, step, History.resolve, unknown]
  · exact fun _ _ => rfl

/-- An infinite sequence of visible retries can miss every opportunity.
A successful transition stays enabled and no decision is reached. -/
public theorem retries_without_service (h : History) (k : Key) (pending : h.read k = .pending) :
    let states : ωSequence History := ⟨fun _ => h⟩
    let labels : ωSequence (Option (Call × Option Reply)) := ⟨fun _ => some (.resolve k .succeeded, none)⟩
    let m := attempts direct Set.univ true
    m.OmegaExecution states labels ∧ ∀ i, (states i).read k = .pending ∧
      labels i = some (.resolve k .succeeded, none) ∧
      ∃ y, m.Tr (states i) (some (.resolve k .succeeded, some (.resolved .committed))) y := by
  intro states labels m
  refine ⟨fun _ => ⟨Set.mem_univ _, .inl ⟨rfl, rfl⟩⟩, fun _ =>
    ⟨pending, rfl, _, Set.mem_univ _, .inr ⟨.inl ?_, rfl⟩⟩⟩
  change _ = some (step h (.resolve k .succeeded)).1
  simp [step, History.resolve, pending]

/-- Terminal reflection is needed only to conclude maximality on the
contract side. Joint finite observations alone require a prefix. -/
public theorem Match.maximal (m : Match impl spec R) {x t : A} {y : B}
    (start : R x y) {labels : List (Option Event)} (run : impl.MTr x labels t)
    (stopped : impl.IsTerminal t)
    (reflect : ∀ a b, R a b → impl.IsTerminal a → spec.IsTerminal b) :
    ∃ z, spec.MTr y labels z ∧ R t z ∧ spec.IsTerminal z := by
  obtain ⟨z, tr, rel⟩ := m.simulation.sim_trace start labels t run
  exact ⟨z, tr, rel, reflect t z rel stopped⟩

/-- A hidden commit can enable a previously impossible observation.
Replacing every private transition with a self-loop cannot simulate it. -/
public theorem hidden_commit {x t v : A} {y : B} {e : Event}
    (commit : impl.Tr x none t) (read : impl.Tr t (some e) v)
    (idle : ∀ z, spec.Tr y none z → z = y)
    (impossible : ∀ z, ¬ spec.Tr y (some e) z)
    (start : R x y) : ¬ Nonempty (Match impl spec R) := by
  rintro ⟨m⟩
  obtain ⟨z, move, rel⟩ := m.advance start none t commit
  cases idle z move
  exact impossible _ (m.advance rel (some e) v read).property.1

/-- A scheduled turn performs one unit of preparation or answers once
preparation is complete. A private step leaves the remaining work alone. -/
@[expose] public def countdown : LTS Nat (Option Bool) where
  Tr x e t := (e = none ∧ t = x) ∨ (e = some (decide (x = 0)) ∧ t = x - 1)

/-- Fairness demands scheduled turns irrespective of which answer they
produce. From positive debt even the first scheduled turn cannot answer. -/
public theorem countdown_response {xs : ωSequence Nat} {labels : ωSequence (Option Bool)}
    (run : countdown.OmegaExecution xs labels)
    (scheduled : ∀ n, ∃ i ≥ n, (labels i).isSome) :
    ∃ i, labels i = some true := by
  let m : Match countdown countdown Eq :=
    ⟨fun eq _ t tr => ⟨t, eq ▸ tr, rfl⟩⟩
  have rule : Response countdown countdown Eq (fun _ => True) id
      (fun _ label _ => label.isSome) (· = true) := by
    constructor
    · intro x y _ _ stop
      exact stop (some (decide (x = 0))) (x - 1) (.inr ⟨rfl, rfl⟩)
    · rintro x y label t z rfl _ tr _ rfl miss
      rcases tr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨trivial, le_rfl, by simp⟩
      · have positive : x ≠ 0 := by
          intro zero
          exact miss ⟨true, by simp [zero], rfl⟩
        exact ⟨trivial, Nat.sub_le _ _, fun _ => Nat.sub_lt (Nat.pos_of_ne_zero positive) (by decide)⟩
  obtain ⟨i, _, seen, rfl⟩ := m.recurring rule rfl trivial run (fun _ => scheduled)
  exact ⟨i, seen⟩

/-- The same machine may idle forever, even at zero debt. Omitting all
implementation transitions would instead permit finite deadlock there. -/
public theorem countdown_idle :
    let stopped : LTS Unit (Option Bool) := ⟨fun _ _ _ => False⟩
    countdown.OmegaExecution ⟨fun _ => 0⟩ ⟨fun _ => none⟩ ∧
      Nonempty (Match stopped countdown (fun _ _ => True)) ∧
      stopped.IsTerminal () ∧ ¬ countdown.IsTerminal 0 := by
  exact ⟨fun _ => .inl ⟨rfl, rfl⟩,
    ⟨⟨fun _ _ _ h => False.elim h⟩⟩, fun _ _ h => h,
    fun stop => stop (some true) 0 (.inr ⟨rfl, rfl⟩)⟩

end Hydra.BackendSubstitution.Refinement
