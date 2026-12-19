module

public import HydraElasticity.WarmPool.Pressure.Observe
import HydraFoundationProof.WP
public import HydraElasticityLaws.WarmPool.Pressure.Verified
public import HydraElasticitySession.Protocol.WarmPool
import all HydraElasticity.WarmPool.Pressure.Observe
import all HydraElasticity.WarmPool
public import HydraElasticityLaws.Protocol.WarmPool

/-! A pressure observation can support an early activation of a standby.
The standby still needs its own provider observations and gate opening. -/

namespace Hydra.Controller.WarmPool

open Pressure Hydra.Protocol.WarmPool Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {worker : Worker} {ledger : Ledger} {provider : Provider} {graceMs : Nat}
  {clock : IO Nat} {since idle : Option Idle} {s u t : Token}
  {input : IO (Option Planning.Baseline.Pair)} {rule : Rule} {started : Option Nat} {seen mark value : Nat}

section
set_option experimental.vcgen true

private theorem eioBindOk {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {u v : Token} (ok : (x >>= f) u = .ok b v) :
    ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
  apply Triple.of_ok ok
  vcgen
  subst_vars
  rename_i a w hx _ _ hf
  exact ⟨a, w, hx, hf⟩

private theorem eioPureEq {ε α : Type} {a b : α} {u v : Token}
    (ok : (pure a : EIO ε α) u = .ok b v) : a = b ∧ u = v :=
  Triple.of_ok ok (Triple.pure a fun _ hu ha ht => ⟨ha, hu.symm.trans ht⟩)

private theorem pure_run {α : Type} (a : α) (u : Token) :
    (pure a : IO α) u = .ok a u :=
  Triple.ok_of (Triple.pure a fun _ hu => ⟨rfl, hu⟩)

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
  obtain ⟨res, _, hAcq, hGet⟩ := eioBindOk result
  cases res with
  | none =>
    dsimp only [Function.comp_def, Option.getD] at hGet
    cases (eioPureEq hGet).1
  | some val =>
    dsimp only [Function.comp_def, Option.getD] at hGet
    obtain ⟨rfl, rfl⟩ := eioPureEq hGet
    simp only [OptionT.run_bind, OptionT.run_pure, OptionT.run_lift,
      apply_ite OptionT.run, guard, failure, Alternative.failure, OptionT.fail] at hAcq
    simp only [Option.elimM, OptionT.mk, OptionT.run, pure_bind, bind_assoc] at hAcq
    cases started with
    | none =>
      simp only [Option.elim_none] at hAcq
      cases (eioPureEq hAcq).1
    | some start =>
      simp only [Option.elim_some] at hAcq
      obtain ⟨pairOpt, a, acquired, hAcq⟩ := eioBindOk hAcq
      cases pairOpt with
      | none =>
        simp only [Option.elim_none] at hAcq
        cases (eioPureEq hAcq).1
      | some pair =>
        simp only [Option.elim_some] at hAcq
        split at hAcq
        · rename_i later
          simp only [pure_bind, Option.elim_some] at hAcq
          obtain ⟨source, b, read, hAcq⟩ := eioBindOk hAcq
          obtain ⟨cutOpt, _, utc, hAcq⟩ := eioBindOk hAcq
          cases cutOpt with
          | none =>
            simp only [Option.elim_none] at hAcq
            cases (eioPureEq hAcq).1
          | some cut =>
            simp only [Option.elim_some] at hAcq
            obtain ⟨eq, rfl⟩ := eioPureEq hAcq
            exact ⟨start, pair, source, cut, a, b, rfl, acquired, later, read, utc,
              Option.some.inj eq⟩
        · simp only [Option.elim_none, pure_bind] at hAcq
          cases (eioPureEq hAcq).1

/-- The reader supplied a post-start meter pair, observed the configured source
and took its UTC cut, in that order. -/
public def Sampled (ledger : Ledger) (input : IO (Option Planning.Baseline.Pair))
    (rule : Rule) (start : Nat) (pair : Planning.Baseline.Pair)
    (source : Demand) (cut : Nat) (s t : Token) : Prop :=
  ∃ a b, input s = .ok (some pair) a ∧ start < pair.lastAtMs ∧
    ledger.observe rule.source a = .ok source b ∧ utcMs b = .ok (some cut) t

/-- For a worker outside the warm floor with no charge of its own, activation
after the command's pressure check requires accepted evidence from a distinct
source. Provider writes, readiness and gate reopening concern the standby. -/
public theorem prewarmed_trace {demand : Demand} {signal : Option Nat} {before : Token}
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
public theorem stale_ready (claimant : UInt64) (value : Nat) (s : Token) :
    let ledger : Ledger := ⟨fun _ => pure ⟨false, none, 0⟩, fun _ _ => pure false,
      fun _ _ => throw (IO.userError "unexpected reopening")⟩
    let provider : Provider := ⟨fun _ => pure ⟨"v1", true, some ⟨"same", by decide⟩⟩, fun _ _ _ => pure ()⟩
    reconcile ledger provider 1 (pure 0) (effective ⟨claimant, false⟩ (some value)) none s =
      .ok (none, .warming) s := by
  dsimp only
  unfold reconcile activate
  rw [EIO.bind_of_ok _ (pure_run ..), EIO.bind_of_ok _ (pure_run ..),
    EIO.bind_of_ok _ (pure_run ..)]
  simp [effective, View.ready]
  exact pure_run ..

end Hydra.Controller.WarmPool
