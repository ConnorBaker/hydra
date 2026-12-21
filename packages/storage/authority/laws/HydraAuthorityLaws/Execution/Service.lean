module

public import HydraAuthority.DispatchDiscovery
public import HydraAuthorityLaws.Execution.ConcurrentGrants
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraSemantics.BackendContract
public import Mathlib.Data.Seq.Basic
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraSemantics.BackendContract

/-!
# Service denotation, backend contracts, and dispatch discovery

A policy admits whole service histories, seen by a family as ordered (possibly
infinite) streams whose finite prefixes fix the input history. Coupled backend
contracts cannot be checked one caller at a time, and dispatch discovery tracks
pending authority assignments across grant replay.
-/

namespace Hydra.Service

open Stream'

variable {History Input Event : Type*}

/-- All joint streams visible to a family on input history `u`. -/
@[expose] public def denotation (admitted : Set History) (inputs : History → Input)
    (view : History → Stream'.Seq Event) (u : Input) : Set (Stream'.Seq Event) :=
  view '' {h | h ∈ admitted ∧ inputs h = u}

/-- Finite observations of the permitted streams, including the last
observation of a stream that terminates. -/
@[expose] public def prefixes (streams : Set (Stream'.Seq Event)) : Set (List Event) :=
  {t | ∃ s ∈ streams, s.take t.length = t}

variable {Family : Type*} {Public : Family → Type*}

/-- A family can observe several callers together. Different finite
observations may be justified by different histories. -/
@[expose] public def Refines (admitted : Set History) (inputs : History → Input)
    (view : ∀ c, History → Stream'.Seq (Public c)) (u : Input)
    (traces : ∀ c, Set (List (Public c))) : Prop :=
  ∀ c, traces c ⊆ prefixes (denotation admitted inputs (view c) u)

private theorem take_take (s : Stream'.Seq Event) {m n : Nat} (le : m ≤ n) :
    (s.take n).take m = s.take m := by
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_take, Stream'.Seq.getElem?_take]
  split <;> [simp [Nat.lt_of_lt_of_le ‹_› le]; simp]

/-- One permitted history explains the entire trace and all its cuts.
Any further projection of a cut therefore uses the same history. -/
public theorem mem_prefixes_iff (admitted : Set History) (inputs : History → Input)
    (view : History → Stream'.Seq Event) (u : Input) (t : List Event) :
    t ∈ prefixes (denotation admitted inputs view u) ↔
      ∃ h ∈ admitted, inputs h = u ∧ ∀ p, p <+: t → (view h).take p.length = p := by
  refine ⟨fun ⟨_, ⟨h, ⟨legal, same⟩, rfl⟩, matchTrace⟩ => ⟨h, legal, same, fun p shorter => ?_⟩,
    fun ⟨h, legal, same, cuts⟩ => ⟨view h, ⟨h, ⟨legal, same⟩, rfl⟩, cuts t (List.prefix_refl _)⟩⟩
  rw [← take_take (view h) shorter.length_le, matchTrace]; exact (List.prefix_iff_eq_take.mp shorter).symm

/-- Every finite prefix of the infinite stream of unit values is allowed by a history
that terminates. All admitted histories are finite, with no common witness. -/
public theorem finite_prefixes_without_stream :
    let history (n : Nat) : Stream'.Seq Unit := List.replicate n ()
    let persistent : Stream'.Seq Unit := .ofStream (fun _ => ())
    (∀ n, persistent.take n ∈ prefixes (Set.range history)) ∧ persistent ∉ Set.range history := by
  intro history persistent
  have takeFinite (j n : Nat) : (history j).take n = List.replicate (min n j) () := by
    induction n generalizing j with
    | zero => simp [Stream'.Seq.take]
    | succ n ih => cases j <;> simp [history, Stream'.Seq.take, ih, Nat.succ_min_succ, List.replicate_succ]
  have takeForever (n : Nat) : persistent.take n = List.replicate n () := by
    induction n with
    | zero => rfl
    | succ n ih => change () :: persistent.take n = List.replicate (n + 1) (); simp [ih, List.replicate_succ]
  refine ⟨fun n => ⟨history n, ⟨n, rfl⟩, by simp [takeFinite, takeForever]⟩, fun ⟨j, equal⟩ => ?_⟩
  have lengths := congrArg (fun s : Stream'.Seq Unit => (s.take (j + 1)).length) equal
  simp [takeFinite, takeForever] at lengths

open Cslib BackendSubstitution

/-- Solve the joint public refinement condition for a shared backend.
Every client trace synchronizing with a backend prefix must be explained
by one permitted history of this input through every public cut. -/
public theorem refines_connect_iff {Backend Interface : Type*} {State Local : Family → Type*}
    (admitted : Set History) (inputs : History → Input)
    (view : ∀ c, History → Stream'.Seq (Public c)) (u : Input)
    (client : ∀ c, LTS (State c) (Option (Interface ⊕ Local c))) (start : ∀ c, State c)
    (publish : ∀ c, Interface ⊕ Local c → Option (Public c))
    (backend : LTS Backend (Option Interface)) (initial : Backend) :
    Refines admitted inputs view u (fun c =>
      List.filterMap (publish c) '' observations (connect (client c) backend) (start c, initial)) ↔
    observations backend initial ⊆ ⋂ c, {t | ∀ events ∈ observations (client c) (start c),
      events.filterMap Sum.getLeft? <+: t →
        ∃ h ∈ admitted, inputs h = u ∧ ∀ p, p <+: events.filterMap (publish c) →
          (view c h).take p.length = p} := by
  unfold Refines
  rw [connect_safe_iff client start publish (fun c => prefixes (denotation admitted inputs (view c) u))]
  simp only [contract, mem_prefixes_iff]

open ConcurrentGrants

/-- An interval contains calls, a hidden order of effects and observations
of the resulting state. The public prefixes are exactly the announcements
jointly admitted by the concurrent grant model at that cut. -/
public theorem grant_prefixes {Model Call : Type*} {Reply : Type}
    (step : Model → Call → Reply × Model) (initial : Model)
    (reports : Model → Set Event) (calls : List (Invocation Call Reply)) :
    let admitted := {h : List (Invocation Call Reply) × List (Invocation Call Reply) × List Event |
      Schedule h.1 h.2.1 ∧ Agrees step initial h.2.1 ∧
      ∀ e ∈ h.2.2, e ∈ reports (h.2.1.foldl (fun s i => (step s i.call).2) initial)}
    prefixes (denotation admitted Prod.fst (fun h => h.2.2) calls) =
      {t | Admits step initial calls (fun s => ∀ e ∈ t, e ∈ reports s)} := by
  intro admitted
  have take_list (n : Nat) (xs : List Event) : (xs : Stream'.Seq Event).take n = xs.take n := by
    induction n generalizing xs with
    | zero => simp
    | succ n ih => cases xs <;> simp [Stream'.Seq.take, ih]
  ext t
  refine ⟨?_, fun ⟨order, valid, agree, seen⟩ => ⟨t, ⟨(calls, order, t), ⟨⟨valid, agree, seen⟩, rfl⟩, rfl⟩,
    (take_list _ t).trans List.take_length⟩⟩
  rintro ⟨_, ⟨⟨input, order, announcements⟩, ⟨⟨valid, agree, seen⟩, rfl⟩, rfl⟩, taken⟩
  have shorter : t <+: announcements := List.prefix_iff_eq_take.mpr (taken.symm.trans (take_list _ announcements))
  exact ⟨order, valid, agree, fun e member => seen e (shorter.subset member)⟩

end Hydra.Service

namespace Hydra.BackendSubstitution

open Cslib ConcurrentGrants ConcurrentGrants.LastSlot

/-- The backend can announce any sequence of held allocations at one cut
after two unanswered calls. Each caller sees announcements of its own
allocation. A joint auditor can witness the impossible pair of charges. -/
public theorem separate_charge_checks :
    let client : LTS Unit (Option (Bool ⊕ Empty)) := ⟨fun _ _ _ => True⟩
    let backend : LTS Unit (Option Bool) := ⟨fun _ _ _ => True⟩
    let legal := {charges : List Bool |
      Admits step initial unanswered (fun s => ∀ b ∈ charges, b ∈ s.reservation.held)}
    let own := fun b (e : Bool ⊕ Empty) => e.getLeft?.filter (· == b)
    (∀ b, observations backend () ⊆ contract client () (own b) legal) ∧
      ¬ observations backend () ⊆ contract client () Sum.getLeft? legal := by
  intro client backend legal own
  obtain ⟨_, alone, both⟩ := separate_observations_not_joint
  refine ⟨fun b _ _ events _ _ => ?_, fun safe => ?_⟩
  · obtain ⟨order, valid, agreed, held⟩ := alone b
    refine ⟨order, valid, agreed, fun a member => ?_⟩
    obtain ⟨e, _, selected⟩ := List.mem_filterMap.mp member
    rcases e with x | x
    · simp only [own, Sum.getLeft?, Option.filter_some] at selected
      split at selected <;> simp_all
    · exact x.elim
  · have seen : [false, true] ∈ observations backend () :=
      ⟨(), .stepL (.single (s' := ()) trivial) (.stepL (.single trivial) (.refl _ _))⟩
    have reads : [Sum.inl false, Sum.inl true] ∈ observations client () :=
      ⟨(), .stepL (.single (s' := ()) trivial) (.stepL (.single trivial) (.refl _ _))⟩
    obtain ⟨order, valid, agreed, held⟩ := safe seen _ reads (List.prefix_refl _)
    exact both ⟨order, valid, agreed, fun b => held b (by cases b <;> simp)⟩

end Hydra.BackendSubstitution

namespace Hydra.Completion.DispatchDiscovery

open GrantRecovery (Receipt Request State)

variable {OperationId Claimant Descriptor : Type*}

/-- In any reachable state, every pending assignment can be discovered. An
unassigned reservation and a terminal generation have no pending assignment. -/
public theorem mem_eligibleKeys_iff_authority
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {state : State OperationId Claimant Descriptor}
    (history : Relation.ReflTransGen State.Step State.empty state) (key : Key) :
    key ∈ eligibleKeys state ↔ ∃ assignment, state.authority key = .pending (some assignment) := by
  rw [mem_eligibleKeys_iff]
  refine ⟨fun ⟨d, f⟩ => ⟨d.assignment, state.pending_dispatch_authority key f⟩, fun ⟨a, p⟩ => ?_⟩
  obtain ⟨_, _, _, found⟩ := State.pending_dispatch_of_steps history key a p; exact ⟨_, found⟩

/-- Recovering a recorded receipt preserves the discovery observation, including
when a successful receipt belongs to an older assignment. -/
public theorem observes_replay_iff
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (scope : Set Key) (keys : List Key) (state : State OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) (receipt : Receipt)
    (recorded : state.records (key, operation) = some ⟨request, receipt⟩) :
    Observes scope (state.grant key operation request).2 keys ↔ Observes scope state keys := by
  rw [State.replay state key operation request receipt recorded]

end Hydra.Completion.DispatchDiscovery
