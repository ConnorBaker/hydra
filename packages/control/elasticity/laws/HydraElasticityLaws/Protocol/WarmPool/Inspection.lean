module

public import HydraElasticity.WarmPool.Inspection
public import HydraElasticityLaws.WarmPool.Pressure.Verified
public import HydraElasticitySession.Protocol.WarmPool
import all HydraElasticity.WarmPool.Inspection
import all HydraElasticityLaws.WarmPool.Pressure.Verified
import all HydraElasticity.WarmPool
import HydraFoundationProof.WP
public import HydraElasticityLaws.Protocol.WarmPool

/-! Interpret an inspection row against the actual reads. Its ledger
input is supplied separately. Neither the projection nor agreement
on the instance confers permission to launch. -/

namespace Hydra.Protocol.WarmPool.Inspection

open Hydra.Controller.WarmPool
open Hydra.Controller.WarmPool.Inspection
open Hydra.Controller.Planning
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {read : UInt64 → IO View} {worker : Worker} {d : Demand} {v : View}
  {s t : Token} {yes : Bool}

/-- A closed gate cannot match absent readiness. Both observations
must name the same executor, with one desired replica. -/
public theorem matched_iff :
    matched d v = true ↔ v.desired = true ∧ ∃ i, d.admitted = some i ∧ v.serving = some i := by
  simp only [matched, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨⟨i, admitted⟩, same⟩, desired⟩
    exact ⟨desired, i, admitted, same.symm.trans admitted⟩
  · rintro ⟨desired, i, admitted, serving⟩
    exact ⟨⟨⟨i, admitted⟩, admitted.trans serving.symm⟩, desired⟩

section
set_option experimental.vcgen true

private theorem pure_run {α : Type} (a : α) (u : Token) :
    (pure a : IO α) u = .ok a u :=
  Triple.ok_of (Triple.pure a fun _ hu => ⟨rfl, hu⟩)

private theorem observed :
    observe read worker d s = match read worker.claimant s with
      | .ok view u => EST.Out.ok (some (view, matched d view)) u
      | .error _ u => EST.Out.ok none u := by
  cases h : read worker.claimant s with
  | ok view u =>
    apply Triple.ok_of
    unfold observe
    vcgen
    all_goals (rename_i h'; rw [h] at h'; cases h')
    all_goals rfl
  | error err u =>
    apply Triple.ok_of
    unfold observe
    vcgen
    all_goals (rename_i h'; rw [h] at h'; cases h')
    rfl

end

/-- A missing view represents a failed provider read, with its actual
output state retained. -/
public theorem unavailable_iff :
    observe read worker d s = .ok none t ↔ ∃ error, read worker.claimant s = .error error t := by
  rw [observed]
  cases read worker.claimant s <;> simp

/-- Recover the exact provider query, its answer and the comparison with
the supplied demand. -/
public theorem observed_iff :
    observe read worker d s = .ok (some (v, yes)) t ↔
      read worker.claimant s = .ok v t ∧ yes = matched d v := by
  rw [observed]
  cases read worker.claimant s <;> simp
  grind

/-- The complete projected conversation with this provider has the two
labels selected by the actual observation. The independent ledger batch
is an input to the comparison, outside this conversation. -/
public theorem provider_trace (ok : observe read worker d s = .ok (some (v, yes)) t) :
    read worker.claimant s = .ok v t ∧ yes = matched d v ∧
    ∀ (store : Store) (events : List Label),
      let messages := [Message.inspect worker.claimant, Message.inspected v]
      (∃ final, network.MTr ⟨endpoint messages, store⟩ events final ∧
        ∀ role, final.net role = .nil) ↔ events = messages.map Message.label := by
  obtain ⟨called, compared⟩ := observed_iff.mp ok
  refine ⟨called, compared, ?_⟩
  intro store events messages
  constructor
  · rintro ⟨_, run, done⟩
    exact completed_trace run done
  · rintro rfl
    exact trace messages store

/-- Under identical demand and view inputs, agreement plus an effective
warm floor or charge characterizes the running branch. The controller
finishes at the provider read, without a new write. -/
public theorem running_iff {ledger : Ledger} {provider : Provider}
    {clock : IO Nat} {grace now : Nat} {since : Option Idle} {a b c z : Token}
    (inspected : observe read worker d s = .ok (some (v, yes)) t)
    (demand : ledger.observe worker.claimant a = .ok d b)
    (tick : clock b = .ok now c)
    (view : provider.observe worker.claimant c = .ok v z) :
    reconcile ledger provider grace clock worker since a = .ok (none, .running) z ↔
      (worker.baseline = true ∨ d.charged = true) ∧ yes = true := by
  obtain ⟨_, rfl⟩ := observed_iff.mp inspected
  rw [matched_iff]
  constructor
  · intro ok
    obtain ⟨_, _, _, _, _, _, i, seen, time, checked, needed, desired, admitted, serving⟩ := running ok
    cases demand.symm.trans seen
    cases tick.symm.trans time
    cases view.symm.trans checked
    exact ⟨needed, desired, i, admitted, serving⟩
  · rintro ⟨needed, desired, i, admitted, serving⟩
    unfold reconcile
    refine (EIO.bind_of_ok _ demand).trans ?_
    refine (EIO.bind_of_ok _ tick).trans ?_
    refine (EIO.bind_of_ok _ view).trans ?_
    simp only [Bool.or_eq_true_iff.mpr needed, ↓reduceIte, Demand.openForLaunch, View.ready,
      desired, admitted, serving, beq_self_eq_true]
    exact pure_run ..

/-- Mixing observations can report agreement even when neither of the
two simultaneous samples agrees. -/
public theorem separate_cuts (i : Agent.WorkerInstance) :
    let openGate : Demand := ⟨true, some i, 1⟩
    let closedGate : Demand := ⟨false, none, 1⟩
    let waiting : View := ⟨"1", true, none⟩
    let ready : View := ⟨"2", true, some i⟩
    matched openGate waiting = false ∧ matched closedGate ready = false ∧
      matched openGate ready = true := by
  simp [matched]

variable {rule : Pressure.Rule} {source : Demand} {pair : Baseline.Pair}
  {cut value : Nat}

private theorem candidate_iff :
    pressure rule worker source pair cut = some (value, true) ↔
      (Pressure.evaluate rule worker source pair cut 0).2 = some value := by
  cases eq : Pressure.evaluate rule worker source pair cut 0 with
  | mk mark signal =>
    cases signal with
    | none =>
      cases r : Pressure.rate pair <;> by_cases h : 0 < mark <;> simp [pressure, eq, r, h, guard]
    | some rate =>
      have seen : (Pressure.evaluate rule worker source pair cut 0).2 = some rate :=
        congrArg Prod.snd eq
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, read, _⟩ := (Pressure.accepted_iff ..).mp seen
      rcases Pressure.consumed rule worker source pair cut 0 with skip | advanced
      · rw [skip] at seen; contradiction
      · have pos := advanced.1
        rw [eq] at pos
        change 0 < mark at pos
        simp [pressure, eq, read, pos, guard]

/-- For identical source, pair and cut, the live pressure predicate adds
a strict watermark test to inspection's positive candidate. The caller
must separately enforce the live controller's startup check. -/
public theorem signal_iff (seen : Nat) :
    (Pressure.evaluate rule worker source pair cut seen).2 = some value ↔
      pressure rule worker source pair cut = some (value, true) ∧ seen < pair.last.clockUsec := by
  rw [candidate_iff]
  constructor
  · intro live
    obtain ⟨_, _, _, _, _, _, newer, _⟩ := (Pressure.accepted_iff ..).mp live
    exact ⟨(Pressure.replay live).1, newer⟩
  · rintro ⟨candidate, newer⟩
    obtain ⟨a, b, c, d, e, f, _, rest⟩ := (Pressure.accepted_iff ..).mp candidate
    exact (Pressure.accepted_iff ..).mpr ⟨a, b, c, d, e, f, newer, rest⟩

end Hydra.Protocol.WarmPool.Inspection
