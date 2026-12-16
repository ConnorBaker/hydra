module

public import HydraElasticity.WarmPool.Pressure.Observe
public import HydraElasticityLaws.WarmPool.Pressure.Verified
public import HydraElasticity.Protocol.WarmPool
import all HydraElasticity.WarmPool.Pressure.Observe
import all HydraElasticity.WarmPool
import all Init.System.IO
import all Init.System.ST

/-! A pressure observation can support an early activation of a standby.
The standby still needs its own provider observations and gate opening. -/

namespace Hydra.Controller.WarmPool

open Pressure Hydra.Protocol.WarmPool

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {worker : Worker} {ledger : Ledger} {provider : Provider} {graceMs : Nat}
  {clock : IO Nat} {since idle : Option Idle} {s u t : Token}
  {input : IO (Option Planning.Baseline.Pair)} {rule : Rule} {started : Option Nat} {seen mark value : Nat}

private theorem caught {action : IO (Nat × Option Nat)}
    (ok : (tryCatch action fun _ => pure (seen, none)) s = .ok (mark, some value) t) :
    action s = .ok (mark, some value) t := by
  have reduce : (tryCatch action fun _ => pure (seen, none)) s =
      match action s with
      | .ok x u => EST.Out.ok x u
      | .error _ u => EST.Out.ok (seen, none) u := by
    change EST.tryCatch action _ s = _
    unfold EST.tryCatch
    cases action s <;> rfl
  rw [reduce] at ok
  cases h : action s <;> rw [h] at ok
  · exact ok
  · cases ok

private theorem read_pressure
    (ok : checkPressure ledger input rule worker started seen s = .ok (mark, some value) t) :
    ∃ start pair source cut a b, started = some start ∧
      input s = .ok (some pair) a ∧ start < pair.lastAtMs ∧
      ledger.observe rule.source a = .ok source b ∧ utcMs b = .ok (some cut) t ∧
      evaluate rule worker source pair cut seen = (mark, some value) := by
  cases started with
  | none => cases ok
  | some start =>
    simp only [checkPressure] at ok
    have result := caught ok
    obtain ⟨pair, a, acquired, more⟩ := EST.bind_ok.mp result
    cases pair with
    | none => cases more
    | some pair =>
      dsimp only at more
      split at more
      · rename_i later
        obtain ⟨source, b, read, next⟩ := EST.bind_ok.mp more
        obtain ⟨cut, finish, utc, done⟩ := EST.bind_ok.mp next
        cases cut with
        | none => cases done
        | some cut =>
          change EST.Out.ok (evaluate rule worker source pair cut seen) finish = _ at done
          obtain ⟨eq, rfl⟩ := EST.Out.ok.inj done
          exact ⟨start, pair, source, cut, a, b, rfl, acquired, later, read, utc, eq⟩
      · cases more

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
  rfl

end Hydra.Controller.WarmPool
