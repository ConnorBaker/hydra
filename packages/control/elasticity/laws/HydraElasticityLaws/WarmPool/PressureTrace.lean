module

public import HydraElasticity.WarmPool.Pressure.Observe
public import HydraFoundationProof.WP
public import HydraElasticityLaws.WarmPool.Pressure.Verified
public import HydraElasticitySession.Protocol.WarmPool
import all HydraElasticity.WarmPool.Pressure.Observe
import all HydraElasticity.WarmPool
public import HydraElasticityLaws.Protocol.WarmPool

/-! A pressure observation can support an early activation of a standby.
The standby still needs its own provider observations and gate opening. -/

namespace Hydra.Controller.WarmPool

open Pressure Hydra.Protocol.WarmPool Hydra.WP Std.WP

variable {worker : Worker} {ledger : Ledger} {provider : Provider} {graceMs : Nat}
  {clock : IO Nat} {since idle : Option Idle} {s u t : World}
  {input : IO (Option Planning.Baseline.Pair)} {rule : Rule} {started : Option Nat} {seen mark value : Nat}

section
set_option experimental.vcgen true

private theorem caught {action : IO (Nat × Option Nat)}
    (ok : (tryCatch action fun _ => pure (seen, none)) s = .ok (mark, some value) t) :
    action s = .ok (mark, some value) t := by
  apply Triple.of_ok ok
  vcgen
  all_goals subst_vars
  · rename_i hEq
    cases hEq
    assumption
  · rename_i h
    cases h

end

private theorem read_pressure
    (ok : checkPressure ledger input rule worker started seen s = .ok (mark, some value) t) :
    ∃ start pair source cut a b, started = some start ∧
      input s = .ok (some pair) a ∧ start < pair.lastAtMs ∧
      ledger.observe rule.source a = .ok source b ∧ utcMs b = .ok (some cut) t ∧
      evaluate rule worker source pair cut seen = (mark, some value) := by
  simp only [checkPressure] at ok
  have result := caught ok
  obtain ⟨res, _, hAcq, hGet⟩ := EIO.bind_ok result
  cases res with
  | none =>
    dsimp only [Function.comp_def, Option.getD] at hGet
    cases (EIO.pure_ok hGet).1
  | some val =>
    dsimp only [Function.comp_def, Option.getD] at hGet
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok hGet
    simp only [OptionT.run_bind, OptionT.run_pure, OptionT.run_lift,
      apply_ite OptionT.run, guard, failure, Alternative.failure, OptionT.fail] at hAcq
    simp only [Option.elimM, OptionT.mk, OptionT.run, pure_bind, bind_assoc] at hAcq
    cases started with
    | none =>
      simp only [Option.elim_none] at hAcq
      cases (EIO.pure_ok hAcq).1
    | some start =>
      simp only [Option.elim_some] at hAcq
      obtain ⟨pairOpt, a, acquired, hAcq⟩ := EIO.bind_ok hAcq
      cases pairOpt with
      | none =>
        simp only [Option.elim_none] at hAcq
        cases (EIO.pure_ok hAcq).1
      | some pair =>
        simp only [Option.elim_some] at hAcq
        split at hAcq
        · rename_i later
          simp only [pure_bind, Option.elim_some] at hAcq
          obtain ⟨source, b, read, hAcq⟩ := EIO.bind_ok hAcq
          obtain ⟨cutOpt, _, utc, hAcq⟩ := EIO.bind_ok hAcq
          cases cutOpt with
          | none =>
            simp only [Option.elim_none] at hAcq
            cases (EIO.pure_ok hAcq).1
          | some cut =>
            simp only [Option.elim_some] at hAcq
            obtain ⟨eq, rfl⟩ := EIO.pure_ok hAcq
            exact ⟨start, pair, source, cut, a, b, rfl, acquired, later, read, utc,
              Option.some.inj eq⟩
        · simp only [Option.elim_none, pure_bind] at hAcq
          cases (EIO.pure_ok hAcq).1

/-- The reader supplied a post-start meter pair, observed the configured source
and took its UTC cut, in that order. -/
public def Sampled (ledger : Ledger) (input : IO (Option Planning.Baseline.Pair))
    (rule : Rule) (start : Nat) (pair : Planning.Baseline.Pair)
    (source : Demand) (cut : Nat) (s t : World) : Prop :=
  ∃ a b, input s = .ok (some pair) a ∧ start < pair.lastAtMs ∧
    ledger.observe rule.source a = .ok source b ∧ utcMs b = .ok (some cut) t

/-- For a worker outside the warm floor with no charge of its own, activation
after the command's pressure check requires accepted evidence from a distinct
source. Provider writes, readiness and gate reopening concern the standby. -/
public theorem prewarmed_trace {demand : Demand} {signal : Option Nat} {before : World}
    (sample : checkPressure ledger input rule worker started seen before = .ok (mark, signal) s)
    (standby : worker.baseline = false)
    (observed : ledger.observe worker.claimant s = .ok demand u)
    (uncharged : demand.charged = false)
    (ok : reconcile ledger provider graceMs clock (effective worker signal) since s =
      .ok (idle, .activated) t) :
    ∃ start pair source cut cpu now view fresh c v p q,
      started = some start ∧ signal = some cpu ∧
      Sampled ledger input rule start pair source cut before s ∧
      Accepted rule worker source pair cut seen cpu ∧ clock u = .ok now c ∧
      provider.observe worker.claimant c = .ok view v ∧
      provider.set worker.claimant view.version true v = .ok () p ∧
      provider.observe worker.claimant p = .ok fresh q ∧
      fresh.desired = true ∧ fresh.ready = true ∧ fresh.version ≠ view.version ∧
      ∃ i, fresh.serving = some i ∧ ledger.reopen worker.claimant i q = .ok () t ∧
      ∀ store : Store, ∃ final,
        let messages := activation worker demand view fresh i
        network.MTr ⟨endpoint messages, store⟩ (messages.map Message.label) final ∧
          ∀ role, final.net role = .nil := by
  obtain ⟨_, now, view, fresh, _, c, v, p, q, read, tick, inspect, needed, rest⟩ := activated_trace ok
  cases observed.symm.trans read
  cases signal with
  | none => simp [effective, standby, uncharged] at needed
  | some cpu =>
    obtain ⟨start, pair, source, cut, a, b, startup, file, later, demandRead, utc, result⟩ :=
      read_pressure sample
    exact ⟨start, pair, source, cut, cpu, now, view, fresh, c, v, p, q, startup, rfl,
      ⟨a, b, file, later, demandRead, utc⟩, (accepted_iff ..).mp (congrArg Prod.snd result),
      tick, inspect, rest⟩

/-- A closed standby receives a warm signal and the provider accepts the
write. Both reads say ready at the same version, so the controller still
reports warming. -/
public theorem stale_ready (claimant : UInt64) (value : Nat) (s : World) :
    let ledger : Ledger := ⟨fun _ => pure ⟨false, none, 0⟩, fun _ _ => pure false,
      fun _ _ => throw (IO.userError "unexpected reopening")⟩
    let provider : Provider := ⟨fun _ => pure ⟨"v1", true, some ⟨"same", by decide⟩⟩, fun _ _ _ => pure ()⟩
    reconcile ledger provider 1 (pure 0) (effective ⟨claimant, false⟩ (some value)) none s =
      .ok (none, .warming) s := by
  dsimp only
  unfold reconcile activate
  rw [EIO.bind_of_ok _ (EIO.pure_eq ..), EIO.bind_of_ok _ (EIO.pure_eq ..),
    EIO.bind_of_ok _ (EIO.pure_eq ..)]
  simp [effective, View.ready]
  exact EIO.pure_eq ..

end Hydra.Controller.WarmPool
