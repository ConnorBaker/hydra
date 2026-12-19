module

public import HydraSystemLaws.Queue.NamedRealizationConsumer.Dispatch
public import HydraSystemLaws.Queue.DurableQueue.HeldService
import HydraFoundationProof.WP
import all HydraSystemLaws.Queue.NamedRealizationConsumer.Dispatch
import all HydraSystemLaws.Queue.DurableQueue.HeldService
import all HydraRegistryLaws.JobsetRunRegistry.Recovery

/-! Reconcile an issued realization that keeps returning a pending
observation. A winning marker and a scheduled task are separate events. -/

namespace Hydra.Controller.NamedRealizationConsumer.Dispatch

open Cslib Filter HeldService Hydra.Completion ResourceReservedSQLite WorkerDispatch

local notation "State" => GrantRecovery.State UInt64 UInt64 String
local notation "Path" => Relation.ReflTransGen GrantRecovery.State.Step

variable {K S L : Type} {scan : Scan K} {row : RecordedGrant}
    {clients : Std.HashMap UInt64 ScopedTransport} {connect : Route → ScopedTransport}
    {ts : LTS S L} {states : ωSequence S} {labels : ωSequence L}

/-- One winning realization revision with the exact row. Other consumers,
failed comparisons and controller restarts do not advance this clock. -/
public def Offered (scan : Scan K) (row : RecordedGrant) (clock : S → Nat)
    (states : ωSequence S) (i : Nat) : Prop :=
  clock (states (i+1)) = clock (states i) + 1 ∧ realizationHit scan row (clock (states i))

/-- Revisit the exact receipt arbitrarily late on the global execution,
even with arbitrarily many intervening stutters. The finite tuple set and
the saved cursor may differ between successful windows. -/
public theorem recurring [LinearOrder K] (auth : scan.Authentic row)
    (clock : S → Nat) (run : Maximal ts states labels)
    (enabled : ∀ i, Reached ts states labels i → ¬ ts.IsTerminal (states i))
    (step : ∀ i, Reached ts states labels (i+1) →
      clock (states (i+1)) = clock (states i) ∨ clock (states (i+1)) = clock (states i) + 1)
    (fair : ts.OmegaExecution states labels →
      ∃ᶠ i in atTop, clock (states (i+1)) = clock (states i) + 1)
    (windows : ts.OmegaExecution states labels →
      ∃ᶠ j in atTop, ∃ cut, scan.Wins row j cut) :
    ∃ᶠ i in atTop, Reached ts states labels (i+1) ∧ Offered scan row clock states i := by
  apply frequently_atTop.mpr
  intro n
  let w : Watch S := ⟨clock, fun _ => True, fun j => clock (states 0) + n ≤ j⟩
  have active : w.Fair (realizationHit scan row) ts states labels :=
    ⟨trivial, fun i r _ => enabled i r, fun i r _ => step i r,
      fun _ _ _ _ => trivial, fun infinite _ => fair infinite⟩
  obtain ⟨i, reached, _, advance, late, found⟩ := active.visit run fun infinite _ => by
    obtain ⟨j, bound, cut, win⟩ := frequently_atTop.mp (windows infinite) (clock (states 0) + n)
    obtain ⟨d, le, read, mem⟩ := win.exact_row auth
    refine ⟨j, Nat.le_trans (Nat.le_add_right _ _) bound, _, ⟨bound, ?_⟩, d, le, read, mem⟩
    exact fun _ _ prev _ => Nat.le.step prev
  have speed (k : Nat) (hk : k ≤ i) : clock (states k) ≤ clock (states 0) + k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := step k (fun j lt => reached j (by omega))
      have := ih (by omega)
      omega
  exact ⟨i, Nat.le_of_add_le_add_left (late.trans (speed i le_rfl)), reached, advance, found⟩

/-- A return from the configured Start transport, including an error.
The client sees that same response and state. Every transport failure
stops the poll there, even after a hidden effect. -/
public def Ready.Attempt {sample : State} (v : Ready scan clients row sample)
    (connect : Route → ScopedTransport) : Prop :=
  v.Dispatched connect ∧
  ∃ answer t, (v.tr.send v.id.scope (handle row) .start).toIO v.sendAt = .ok answer t ∧
    (v.client.send (handle row) .start).toIO v.startAt = .ok answer t ∧
    ∀ cause, answer = .error cause → ∀ release,
      v.task release v.entryAt = .error (IO.userError "unconfirmed realization worker command") t

/-- A prepared task has a concrete Start result without assuming a
successful acknowledgement, an active snapshot or any completion. -/
public theorem Ready.attempt {sample : State} (v : Ready scan clients row sample)
    (sent : v.Dispatched connect) : v.Attempt connect := by
  refine ⟨sent, ?_⟩
  obtain ⟨route, _, _, via, _, _, same, _, _, _, done⟩ := sent
  rw [← via] at same done
  let result := v.tr.send v.id.scope (handle row) .start v.sendAt
  refine ⟨result.val, result.state, Hydra.WP.BaseIO.toIO_eq_ok.mpr rfl,
    same.trans (Hydra.WP.BaseIO.toIO_eq_ok.mpr rfl), ?_⟩
  intro cause failed release
  exact (done release).1 cause result.state (by rw [← failed]; exact Hydra.WP.BaseIO.toIO_eq_ok.mpr rfl)

/-- A continuously pending grant has recurrent exact Start attempts.
Task fairness is conditional on recurrent offers. Eventual readiness
concerns only calls preceding Start. The receipt and dispatch reads
agree with the page's history sample. -/
public theorem Issued.repeated [LinearOrder K] {before after : State} (won : Issued row before after)
    (opened : scan.config.clients connect = .ok clients)
    (history : Nat → State) (initial : history 0 = after)
    (order : ∀ j, Path (history j) (history (j+1)))
    (preserved : ∀ j, (history j).pendingDispatch row.call.key = some (handle row).dispatch →
      (history (j+1)).pendingDispatch row.call.key = some (handle row).dispatch)
    (faithful : ∀ j, ∀ g ∈ scan.rows j, (history j).records (g.call.key, g.call.operation) =
      some ⟨g.call.request, .granted g.assignment⟩)
    (clock : S → Nat) (run : Maximal ts states labels)
    (enabled : ∀ i, Reached ts states labels i → ¬ ts.IsTerminal (states i))
    (step : ∀ i, Reached ts states labels (i+1) →
      clock (states (i+1)) = clock (states i) ∨ clock (states (i+1)) = clock (states i) + 1)
    (fair : ts.OmegaExecution states labels →
      ∃ᶠ i in atTop, clock (states (i+1)) = clock (states i) + 1)
    (windows : ts.OmegaExecution states labels →
      ∃ᶠ j in atTop, ∃ cut, scan.Wins row j cut)
    (scheduled : Nat → Prop)
    (tasks : (∃ᶠ i in atTop, Reached ts states labels (i+1) ∧ Offered scan row clock states i) →
      ∃ᶠ i in atTop, Reached ts states labels (i+1) ∧ Offered scan row clock states i ∧ scheduled i)
    (id : Identity)
    (visits : ∀ i, Ready scan clients row (history (clock (states i))) → Prop)
    (ready : ∀ᶠ i in atTop, Reached ts states labels (i+1) → Offered scan row clock states i →
      scheduled i → ∃ v, visits i v ∧ v.id = id) :
    ∃ᶠ i in atTop, Reached ts states labels (i+1) ∧ Offered scan row clock states i ∧ scheduled i ∧
      ∃ v, visits i v ∧ v.id = id ∧ v.Attempt connect := by
  have pinned (j : Nat) : Path after (history j) ∧
      (history j).pendingDispatch row.call.key = some (handle row).dispatch := by
    induction j with
    | zero => rw [initial]; exact ⟨.refl, won.recover.1⟩
    | succ j ih => exact ⟨ih.1.trans (order j), preserved j ih.2⟩
  have auth : scan.Authentic row :=
    ⟨history, (won.recover.2 _ (pinned 0).1).1, order, faithful⟩
  have often := tasks (recurring auth clock run enabled step fair windows)
  apply (often.and_eventually ready).mono
  rintro i ⟨⟨reached, offered, started⟩, willing⟩
  obtain ⟨v, seen, same⟩ := willing reached offered started
  obtain ⟨path, current⟩ := pinned (clock (states i))
  exact ⟨reached, offered, started, v, seen, same, v.attempt (won.dispatch path opened current v)⟩

/-- A scheduler which restarts every batch at the bottom can complete
arbitrarily many first pages and miss the same second row throughout.
Keeping the first anchor suffices on each of these ordered snapshots. -/
public theorem reset_starves (n : Nat) :
    let held := [1, 2, n+3]
    held.Pairwise (· < ·) ∧ 2 ∈ held ∧
    JobsetRunRegistry.Recovery.page id 0 1 held = [1] ∧
    JobsetRunRegistry.Recovery.page id 1 1 held = [2] := by
  simp [JobsetRunRegistry.Recovery.page, JobsetRunRegistry.Recovery.pending]

end Hydra.Controller.NamedRealizationConsumer.Dispatch
