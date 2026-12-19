module

public import HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraCompletionApi.AuthorizedCompletion
import all HydraAuthority.WorkerExecution
import all HydraCompletionApi.Capacity

/-! Settlement of a started attempt along one interleaved authority history.
A quiescence confirmation is a trusted event at the execution boundary. -/

namespace Hydra.ExecutionAuthority

open Completion WorkerExecution

variable {Context Principal Worker Work Resource : Type*}
    (p : Policy Context Principal Worker Work Resource)

private theorem first_exit {α : Type*} (P : α → Prop) {s t : α} {xs : List α}
    (last : (s :: xs).getLast? = some t) (start : P s) (stop : ¬ P t) :
    ∃ pre u v post, s :: xs = pre ++ u :: v :: post ∧ P u ∧ ¬ P v ∧
      (v :: post).getLast? = some t := by
  induction xs generalizing s with
  | nil =>
    have : s = t := by simpa using last
    exact (stop (this ▸ start)).elim
  | cons x xs ih =>
    have rest : (x :: xs).getLast? = some t := by simpa using last
    by_cases next : P x
    · obtain ⟨pre, u, v, post, eq, hu, hv, final⟩ := ih rest next
      exact ⟨s :: pre, u, v, post, congrArg (s :: ·) eq, hu, hv, final⟩
    · exact ⟨[], s, x, xs, rfl, start, next, rest⟩

private theorem changes {s t : State Context} {a : Attempt}
    (step : Step p s t) (held : a ∈ s.reservation.held) (changed : t.phase a ≠ s.phase a) :
    ∃ e, t = s.advance a e ∧ (s.phase a).advance e ≠ s.phase a := by
  cases step with
  | reserve | change | resolve => exact (changed rfl).elim
  | grant b _ _ admitted =>
    have ne : a ≠ b := fun eq => ((Admissible.iff p _ b).mp admitted).1 (eq ▸ held)
    exact (changed (by simp [State.install, ne])).elim
  | worker b e _ _ =>
    by_cases same : a = b
    · subst b
      exact ⟨e, rfl, by simpa [State.advance] using changed⟩
    · exact (changed (by simp [State.advance, same])).elim

private theorem absent_step {s t : State Context} (step : Step p s t) (a : Attempt)
    (issued : a.2 < epoch (s.authority a.1)) (gone : a ∉ s.reservation.held) :
    a ∉ t.reservation.held := by
  cases step with
  | reserve | resolve | change => exact gone
  | worker =>
    simp only [State.advance]
    split <;> simp [gone]
  | grant b _ assign _ =>
    have ne : a ≠ b := by
      rintro rfl
      unfold Authorized.State.assign at assign
      split at assign
      · next current entry =>
        split at assign
        · have eq := Option.some.inj assign
          exact (Nat.ne_of_lt issued) (by simpa [epoch, entry, Authorized.Entry.assignment] using eq.symm)
        · contradiction
      · contradiction
    simpa [State.install, ne] using gone

private theorem settled_after {s t : State Context} (path : Relation.ReflTransGen (Step p) s t)
    (a : Attempt) (issued : a.2 < epoch (s.authority a.1)) (gone : a ∉ s.reservation.held) :
    a ∉ t.reservation.held := by
  suffices a.2 < epoch (t.authority a.1) ∧ a ∉ t.reservation.held from this.2
  induction path with
  | refl => exact ⟨issued, gone⟩
  | tail _ step ih => exact ⟨lt_of_lt_of_le ih.1 (step_epoch p step _), absent_step p step a ih.1 ih.2⟩

/-- Every finite interleaving that loses a live attempt's hold contains
a confirmation for that attempt and a later settlement. The two cuts may
be adjacent. The intervening states belong to the original trace. -/
public theorem release_after_start {s t : State Context} {xs : List (State Context)}
    (steps : List.IsChain (Step p) (s :: xs)) (last : (s :: xs).getLast? = some t)
    (safe : Safe p s) (a : Attempt) (live : (s.phase a).live) (gone : a ∉ t.reservation.held) :
    ∃ pre u us mid v post,
      s :: xs = pre ++ u :: u.advance a .confirmQuiescence :: us ∧ (u.phase a).live ∧
      u.advance a .confirmQuiescence :: us = mid ++ v :: v.advance a .settle :: post ∧
      v.phase a = .quiescent := by
  have covered := List.IsChain.induction (Safe p) _ steps
    (fun _ _ step => safe_history p (.single step)) (fun _ => safe)
  have settled : t.phase a = .settled := by
    have ht := List.mem_of_getLast? last
    exact Classical.byContradiction (fun ne => gone (((covered t ht).2 a).mpr ne))
  obtain ⟨pre, u, q, us, first, active, quiet, ending⟩ :=
    first_exit (fun z : State Context => (z.phase a).live) last live (by simp [settled, Phase.live])
  rw [first] at steps covered
  obtain ⟨_, change, rest⟩ := List.isChain_append_cons_cons.mp steps
  have held := ((covered u (by simp)).2 a).mpr (Phase.outstanding_holds (.inl active))
  obtain ⟨e, rfl, _⟩ := changes p change held (fun same => quiet (same.symm ▸ active))
  have event : e = .confirmQuiescence := by
    cases old : u.phase a <;> cases e <;>
      simp [State.advance, old, Phase.live, Phase.advance, Phase.start] at active quiet ⊢
  subst e
  have ready : (u.advance a .confirmQuiescence).phase a = .quiescent := by
    cases old : u.phase a <;> simp [State.advance, old, Phase.live, Phase.advance] at active ⊢
  obtain ⟨mid, v, z, post, second, quiescent, changed, _⟩ :=
    first_exit (fun w : State Context => w.phase a = .quiescent) ending ready (by simp [settled])
  rw [second] at rest covered
  have member := ((covered v (by simp)).2 a).mpr (by simp [Phase.holds, quiescent])
  obtain ⟨e, rfl, effect⟩ := changes p (List.isChain_append_cons_cons.mp rest).2.1 member
    (fun same => changed (same.trans quiescent))
  have event : e = .settle := by
    cases e <;> simp [quiescent, Phase.advance, Phase.start] at effect ⊢
  subst e
  exact ⟨pre, u, us, mid, v, post, first, active, second, quiescent⟩

/-- Once issued and released, even a superseded attempt remains uncharged
through every later history under the same authority. -/
public theorem no_regrant {s t u : State Context} (a : Attempt)
    (issued : (s.authority a.1).assignment = some a.2)
    (before : Relation.ReflTransGen (Step p) s t) (gone : a ∉ t.reservation.held)
    (after : Relation.ReflTransGen (Step p) t u) : a ∉ u.reservation.held := by
  apply settled_after p after a _ gone
  clear gone after
  induction before with
  | refl => simp [epoch, issued]
  | tail _ step ih => exact lt_of_lt_of_le ih (step_epoch p step _)

/-- For a live attempt with a recorded assignment, its charge is absent at
the end exactly when this trace confirms and then settles that identity. -/
public theorem released_iff {s t : State Context} {xs : List (State Context)}
    (steps : List.IsChain (Step p) (s :: xs)) (last : (s :: xs).getLast? = some t)
    (safe : Safe p s) (a : Attempt) (live : (s.phase a).live)
    (issued : (s.authority a.1).assignment = some a.2) :
    a ∉ t.reservation.held ↔
    ∃ pre u us mid v post,
      s :: xs = pre ++ u :: u.advance a .confirmQuiescence :: us ∧ (u.phase a).live ∧
      u.advance a .confirmQuiescence :: us = mid ++ v :: v.advance a .settle :: post ∧
      v.phase a = .quiescent := by
  constructor
  · exact release_after_start p steps last safe a live
  rintro ⟨pre, u, us, mid, v, post, first, _, second, quiet⟩
  have reached := List.IsChain.induction (Relation.ReflTransGen (Step p) s) _ steps
    (fun _ _ step path => path.tail step) (fun _ => .refl)
  rw [first, second] at reached steps last
  have suffix := (List.isChain_cons_append_cons_cons.mp steps.right_of_append).2.2
  have final : t ∈ v.advance a .settle :: post := by
    apply List.mem_of_getLast?
    simpa [List.getLast?_append, List.getLast?_cons] using last
  have path := List.IsChain.induction (Relation.ReflTransGen (Step p) (v.advance a .settle)) _ suffix
    (fun _ _ step path => path.tail step) (fun _ => .refl)
  exact no_regrant p a issued (reached _ (by simp)) (by simp [State.advance, quiet, Phase.advance])
    (path t final)

/-- Capacity accounting alone allows an inconsistent starting snapshot.
The worker is active but the authority has no record of the assignment.
After settlement the same identity can then start again. -/
public theorem missing_assignment :
    ∃ (policy : Policy Unit Unit Unit Unit Unit) (a : Attempt) (s t u : State Unit),
      Safe policy s ∧ s.phase a = .active ∧ s.authority a.1 = .pending none ∧
      Relation.ReflTransGen (Step policy) s t ∧ a ∉ t.reservation.held ∧
      Relation.ReflTransGen (Step policy) t u ∧ u.phase a = .active ∧
      a ∈ u.reservation.held := by
  let k : Key := ⟨0, 0⟩
  let a : Attempt := (k, 0)
  let policy : Policy Unit Unit Unit Unit Unit :=
    ⟨fun _ => ((), ()), fun _ => (), fun _ _ _ => True, fun _ _ _ => True,
      fun _ _ _ => True, fun _ _ => 1, fun _ _ => 1⟩
  let s : State Unit := ⟨⟨{a}, ()⟩, Function.update Authorized.State.empty k (.pending none),
    Function.update (fun _ => .settled) a .active⟩
  let stopped := s.advance a .confirmQuiescence
  let t := stopped.advance a .settle
  have safe : Safe policy s := by
    constructor
    · intro r
      simp [s, policy, Capacity.load]
    · intro b
      by_cases h : b = a <;> simp [s, h, Phase.holds]
  have fresh : Admissible policy t a := by
    rw [Admissible.iff]
    simp [t, stopped, s, State.advance, Phase.advance, policy]
    intro r
    simp [Capacity.load]
  obtain ⟨grant, issue, start, active, _⟩ := first_lifetime policy t k
    (by simp [t, stopped, s, State.advance]) fresh trivial
  have early : Relation.ReflTransGen (Step policy) s t :=
    .tail (.single (.worker s a .confirmQuiescence (by simp [s]) trivial))
      (.worker stopped a .settle (by simp [stopped, s, State.advance, Phase.advance]) trivial)
  have late := (Relation.ReflTransGen.single grant).tail issue |>.tail start
  refine ⟨policy, a, s, t, _, safe, by simp [s], by simp [s, a], early,
    ((Admissible.iff policy t a).mp fresh).1, late, active, ?_⟩
  apply ((safe_history policy (early.trans late) safe).2 a).mpr
  rw [show _ = (Phase.active) from active]
  exact fun h => nomatch h

/-- Losing one charged assignment in a single step fixes the whole update
and the decrease on each resource. The assignments visible to held-filtered
dispatch stay the same exactly when the released attempt is no longer
pending and current. An adapter must justify one such step on its
protected history, including the binding of charges to this attempt. -/
public theorem release_effect {s t : State Context} (step : Step p s t) (a : Attempt)
    (held : a ∈ s.reservation.held) (released : a ∉ t.reservation.held)
    (safe : Safe p s) :
    t = s.advance a .settle ∧
    (∀ r, Capacity.load p.charge t.reservation.held r + p.charge a r =
      Capacity.load p.charge s.reservation.held r) ∧
    ((∀ b : Attempt, (t.authority b.1 = .pending (some b.2) ∧ b ∈ t.reservation.held) ↔
      (s.authority b.1 = .pending (some b.2) ∧ b ∈ s.reservation.held)) ↔
      s.authority a.1 ≠ .pending (some a.2)) := by
  have ready := release_requires_quiescence p step a held released safe
  have changed : t.phase a ≠ s.phase a := by
    intro same
    exact released (((safe_history p (.single step) safe).2 a).mpr
      (same.symm ▸ (safe.2 a).mp held))
  obtain ⟨e, rfl, different⟩ := changes p step held changed
  have settled : e = .settle := by
    cases e <;> simp [ready, Phase.advance, Phase.start] at different ⊢
  subst e
  refine ⟨rfl, ?_, ?_⟩
  · intro r
    simp only [State.advance, ready, Phase.advance, ite_true, Capacity.load]
    exact Finset.sum_erase_add _ _ held
  · constructor
    · intro same current
      exact released ((same a).mpr ⟨current, held⟩).2
    · intro stale b
      by_cases equal : b = a
      · subst b
        simp [State.advance, stale]
      · simp [State.advance, ready, Phase.advance, equal]

/-- The quiescent phase permits settlement even for the current pending
winner. Such a release hides the assignment from held-filtered dispatch
without changing the request authority. -/
public theorem current_release_hides_dispatch :
    ∃ (p : Policy Unit Unit Unit Unit Unit) (s t : State Unit) (a : Attempt),
      Safe p s ∧ Step p s t ∧ s.phase a = .quiescent ∧
      s.authority a.1 = .pending (some a.2) ∧ a ∈ s.reservation.held ∧
      t.authority = s.authority ∧ a ∉ t.reservation.held := by
  let k : Key := ⟨0, 0⟩
  let a : Attempt := (k, 0)
  let p : Policy Unit Unit Unit Unit Unit :=
    ⟨fun _ => ((), ()), fun _ => (), fun _ _ _ => True, fun _ _ _ => True,
      fun _ _ _ => True, fun _ _ => 1, fun _ _ => 1⟩
  let s : State Unit := ⟨⟨{a}, ()⟩, Function.update Authorized.State.empty k (.pending (some 0)),
    Function.update (fun _ => .settled) a .quiescent⟩
  refine ⟨p, s, s.advance a .settle, a, ⟨?_, ?_⟩,
    .worker s a .settle (by simp [s]) trivial, by simp [s], by simp [s, a], by simp [s], rfl, ?_⟩
  · intro r
    simp [s, p, Capacity.load]
  · intro b
    by_cases h : b = a <;> simp [s, h, Phase.holds]
  · simp [s, State.advance, Phase.advance]

end Hydra.ExecutionAuthority
