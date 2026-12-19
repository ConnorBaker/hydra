module

public import HydraWorkerSession.Protocol.WorkerControl
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
import Mathlib.Order.Filter.AtTopBot.Basic
import all HydraWorkerSession.Protocol.WorkerControl
import all HydraAuthority.WorkerExecution

/-! Progress of one consumed grant across supervisor replacements.
Service is measured at the authority. An attempted client call need not
reach it with a matching attachment. -/

namespace Hydra.Protocol.WorkerControl.Managed

open Cslib Filter

variable {A O : Type} {binding : Binding A O} {required : Set O}
    {closed : Quiescence A O → Prop}
    {states : ωSequence (State A O)} {labels : ωSequence (Label A O)}

/-- If consumption persisted forever, attached confirmation service would
recur and eventually no attached confirmation could report unavailable.
If retained evidence waited forever, settlement would recur while attached.
Neither premise requires service after settlement. -/
@[expose] public def Served (states : ωSequence (State A O)) (labels : ωSequence (Label A O)) : Prop :=
  ((∀ i, (states i).retained = .consumed) →
    (∃ᶠ i in atTop, (states i).attached = true ∧
      (labels i = .recordQuiet ∨ ∃ b, labels i = .confirmation b)) ∧
    (∀ᶠ i in atTop, (states i).attached = true → labels i ≠ .confirmation false)) ∧
  (∀ e, (∀ᶠ i in atTop, (states i).retained = .quiescent e) →
    ∃ᶠ i in atTop, (states i).attached = true ∧ ∃ r, labels i = .settlement r)

private theorem wait_quiet (run : (session binding required closed).OmegaExecution states labels)
    (never : ∀ i, labels i ≠ .settlement (.settled true))
    {i : Nat} {e} (ready : (states i).retained = .quiescent e) :
    ∀ n ≥ i, (states n).retained = .quiescent e := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ready
  | succ n _ prev =>
    have step : Step binding required closed (states n) (labels n) (states (n+1)) := run n
    have miss := never n
    generalize states n = x at step prev
    generalize labels n = l at step miss
    generalize states (n+1) = y at step ⊢
    cases step <;> first | exact prev | contradiction

private theorem occurs (run : (session binding required closed).OmegaExecution states labels)
    (start : states 0 = .initial) (service : Served states labels) :
    ∃ i, labels i = .settlement (.settled true) := by
  by_contra! never
  have noQuiet (i : Nat) (e) : (states i).retained ≠ .quiescent e := by
    intro ready
    have tail := eventually_atTop.mpr ⟨i, wait_quiet run never ready⟩
    obtain ⟨n, ⟨attached, r, label⟩, retained⟩ :=
      ((service.2 e tail).and_eventually tail).exists
    have step : Step binding required closed (states n) (labels n) (states (n+1)) := run n
    have miss := never n
    rw [label] at step miss
    generalize states n = x at step attached retained
    generalize states (n+1) = y at step
    cases step <;> contradiction
  have pending (i : Nat) : (states i).retained = .consumed := by
    induction i with
    | zero => rw [start]; rfl
    | succ n ih =>
      have step : Step binding required closed (states n) (labels n) (states (n+1)) := run n
      have notYet := noQuiet (n+1)
      generalize states n = x at step ih
      generalize states (n+1) = y at step notYet ⊢
      generalize labels n = l at step
      cases step <;> first | exact ih | exact (notYet _ rfl).elim | cases ih
  obtain ⟨visits, available⟩ := service.1 pending
  obtain ⟨n, ⟨attached, query⟩, good⟩ := (visits.and_eventually available).exists
  have step : Step binding required closed (states n) (labels n) (states (n+1)) := run n
  have before := pending n
  have after := pending (n+1)
  have refuse := good attached
  generalize states n = x at step before
  generalize states (n+1) = y at step after
  rcases query with q | ⟨b,q⟩
  · rw [q] at step
    cases step
    cases after
  · rw [q] at step refuse
    cases step with
    | confirmUnavailable => contradiction
    | confirmed _ _ recorded => rw [before] at recorded; cases recorded

private theorem settled_tail (run : (session binding required closed).OmegaExecution states labels)
    {i : Nat} {e} (done : (states i).retained = .settled e) :
    ∀ n ≥ i, (states n).retained = .settled e ∧ labels n ≠ .settlement (.settled true) := by
  intro n hn
  have stays : (states n).retained = .settled e := by
    induction n, hn using Nat.le_induction with
    | base => exact done
    | succ n _ prev =>
      have step : Step binding required closed (states n) (labels n) (states (n+1)) := run n
      generalize states n = x at step prev
      generalize states (n+1) = y at step ⊢
      generalize labels n = l at step
      cases step <;> first | exact prev | cases prev
  refine ⟨stays, fun again => ?_⟩
  have step : Step binding required closed (states n) (labels n) (states (n+1)) := run n
  rw [again] at step
  generalize states n = x at step stays
  generalize states (n+1) = y at step
  cases step
  cases stays

/-- The unique fresh release retains the same exact evidence at every
later cut. Physical interpretation and complete coverage are separate. -/
public theorem Served.settles (service : Served states labels)
    (run : (session binding required closed).OmegaExecution states labels)
    (start : states 0 = .initial) :
    ∃ i e, (∀ n, labels n = .settlement (.settled true) ↔ n = i) ∧
      e.Exact binding required (closed e) ∧
      ∀ n > i, (states n).retained = .settled e := by
  obtain ⟨i, hit⟩ := occurs run start service
  have effect (n : Nat) (h : labels n = .settlement (.settled true)) :
      ∃ e, (states (n+1)).retained = .settled e := by
    have step : Step binding required closed (states n) (labels n) (states (n+1)) := run n
    rw [h] at step
    generalize states (n+1) = y at step ⊢
    generalize states n = x at step
    cases step
    exact ⟨_,rfl⟩
  obtain ⟨e, done⟩ := effect i hit
  have trace := run.extract_mTr (Nat.zero_le (i+1))
  rw [start] at trace
  obtain ⟨q, eq, exact⟩ := settlement_requires_exact_evidence trace (by rw [done]; exact fun h => h rfl)
  rw [done] at eq
  have same : e = q := Option.some.inj eq
  subst q
  refine ⟨i, e, ?_, exact, fun n later => (settled_tail run done n later).1⟩
  intro n
  refine ⟨fun release => ?_, fun eq => eq.symm ▸ hit⟩
  obtain ⟨_, prev⟩ := effect n release
  exact le_antisymm (le_of_not_gt fun h => (settled_tail run done n h).2 release)
    (le_of_not_gt fun h => (settled_tail run prev i h).2 hit)

/-- The service conditions characterize eventual settlement on this session.
A deployment must justify them separately from the phase transition rules. -/
public theorem served_iff (run : (session binding required closed).OmegaExecution states labels)
    (start : states 0 = .initial) :
    Served states labels ↔ ∃ e, ∀ᶠ i in atTop, (states i).retained = .settled e := by
  constructor
  · intro service
    obtain ⟨i, e, _, _, tail⟩ := service.settles run start
    exact ⟨e, (eventually_gt_atTop i).mono tail⟩
  · rintro ⟨_, done⟩
    constructor
    · intro consumed
      obtain ⟨n, settled⟩ := done.exists
      cases (consumed n).symm.trans settled
    · intro other quiet
      obtain ⟨_, settled, waited⟩ := (done.and quiet).exists
      cases settled.symm.trans waited

/-- Closure alone does not suffice. Every settlement attempt below finds
a detached supervisor, even with recurring exact binds and confirmations. -/
public theorem missed_attachment (e : Quiescence A O)
    (valid : e.Exact binding required (closed e)) :
    ∃ (xs : ωSequence (State A O)) (ls : ωSequence (Label A O)),
      xs 0 = .initial ∧ (session binding required closed).OmegaExecution xs ls ∧
      (∃ᶠ i in atTop, ls i = .binding binding true) ∧
      (∃ᶠ i in atTop, ls i = .confirmation true) ∧
      (∃ᶠ i in atTop, ls i = .settlement .unknown) ∧
      ∀ i ≥ 2, (xs i).retained = .quiescent e := by
  let xs : ωSequence (State A O) := ⟨fun
    | 0 => .initial
    | 1 => ⟨.consumed, true⟩
    | n+2 => ⟨.quiescent e, decide (n % 4 < 2)⟩⟩
  let ls : ωSequence (Label A O) := ⟨fun
    | 0 => .binding binding true
    | 1 => .recordQuiet
    | n+2 => match n % 4 with
      | 0 => .confirmation true
      | 1 => .loseAttachment
      | 2 => .settlement .unknown
      | _ => .binding binding true⟩
  refine ⟨xs, ls, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_|_|n)
    · exact Step.attached _
    · exact Step.recordQuiet _ valid
    · change Step binding required closed
        ⟨.quiescent e, decide (n % 4 < 2)⟩ _ ⟨.quiescent e, decide ((n+1) % 4 < 2)⟩
      have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases h with h|h|h|h <;> simp [ls, Nat.add_mod n 1 4, h]
      · exact .confirmed _ rfl rfl
      · exact .detached _
      · exact .unknown _
      · exact .attached _
  · exact frequently_atTop.mpr fun n => ⟨4*n+3+2, by omega, by simp [ls, Nat.add_mod]⟩
  · exact frequently_atTop.mpr fun n => ⟨4*n+2, by omega, by simp [ls]⟩
  · exact frequently_atTop.mpr fun n => ⟨4*n+2+2, by omega, by simp [ls, Nat.add_mod]⟩
  · intro i h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    rfl

end Hydra.Protocol.WorkerControl.Managed
