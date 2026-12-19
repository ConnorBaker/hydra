module

public import HydraElasticityFilesLaws.Elasticity.Planning.Baseline.Relay.Publication
public import HydraElasticityLaws.WarmPool.PressureTrace
import all HydraElasticityLaws.WarmPool.PressureTrace
public import HydraElasticityFiles.WarmPool.Pressure
import all HydraElasticity.WarmPool.Pressure.Observe
import HydraFoundationProof.WP

/-! Connect publication to standby pressure. The two IO executions have
separate tokens. File agreement alone does not establish their order. -/

namespace Hydra.Controller.Planning.Baseline.Relay

open Hydra.Controller.WarmPool
open Hydra.WP Std.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {ledger : Ledger} {rule : Pressure.Rule} {worker : Worker}
  {path : System.FilePath} {started : Option Nat} {seen mark cpu : Nat} {u v : Token}

private theorem pure_run {α : Type} (a : α) (s : Token) :
    (pure a : IO α) s = .ok a s := by
  apply Triple.ok_of
  vcgen

/-- File coherence for this poll and this reader cut. The reader can fail.
Any successful observation must give the same pair, possibly from another write.
A later replacement between these operations can invalidate this premise. -/
public def Visible (path : System.FilePath) (pair : Pair) (u : Token) : Prop :=
  ∀ other w, Pressure.readFile path u = .ok (some other) w → other = pair

private theorem successful {α : Type} {action : IO α} {handle : IO.Error → IO α}
    {x : α} (ok : action u = .ok x v) :
    (tryCatch action handle) u = .ok x v := by
  apply Triple.ok_of
  vcgen
  · rename_i h; rw [ok] at h; cases h; rfl
  · rename_i h; rw [ok] at h; cases h; rfl
  · rename_i _ _ _ h _ _ _; rw [ok] at h; cases h
  · rename_i _ _ _ h _ _ _; rw [ok] at h; cases h
  · rename_i _ _ _ h _ _ _; rw [ok] at h; cases h

private theorem use_sample {start : Nat} {pair : Pair} {source : Demand} {cut : Nat}
    (sample : Sampled ledger (Pressure.readFile path) rule start pair source cut u v) :
    checkPressure ledger (Pressure.readFile path) rule worker (some start) seen u =
      .ok (Pressure.evaluate rule worker source pair cut seen) v := by
  obtain ⟨a, b, file, later, observed, time⟩ := sample
  simp only [checkPressure]
  apply successful
  have hRun : (do
      let start ← OptionT.mk (pure (some start))
      let pair ← OptionT.mk (Pressure.readFile path)
      guard (pair.lastAtMs > start)
      let source ← OptionT.lift (ledger.observe rule.source)
      let cut ← OptionT.mk utcMs
      pure (Pressure.evaluate rule worker source pair cut seen)).run u =
      .ok (some (Pressure.evaluate rule worker source pair cut seen)) v := by
    simp only [OptionT.run_bind, OptionT.run_pure, OptionT.run_mk, OptionT.run_lift,
      guard, failure, Alternative.failure, OptionT.fail, Option.elimM,
      apply_ite OptionT.run, pure_bind, Option.elim_some]
    rw [EIO.bind_of_ok _ file]
    simp only [gt_iff_lt, later, ↓reduceIte, pure_bind, Option.elim_some]
    rw [EIO.bind_of_ok _ (by rw [EIO.bind_of_ok _ observed]; exact pure_run _ b)]
    simp only [Option.elim_some]
    rw [EIO.bind_of_ok _ time]
    simp only [Option.elim_some]
    exact pure_run _ v
  rw [map_eq_pure_bind, EIO.bind_of_ok _ hRun]
  exact pure_run _ v

private theorem marked {source : Demand} {pair : Pair} {cut : Nat}
    (yes : (Pressure.evaluate rule worker source pair cut seen).2 = some cpu) :
    (Pressure.evaluate rule worker source pair cut seen).1 = pair.last.clockUsec := by
  rcases Pressure.consumed rule worker source pair cut seen with skipped | advanced
  · rw [skipped] at yes
    contradiction
  · exact advanced.2

/-- Under agreement on the decoded pair, a successful publication contributes
a positive pressure signal exactly when the command reads it after startup,
observes the source charge and passes the rule at its own cut. The reader
uses the relay destination. The relay and command apply their own policies.
The elapsed endpoint becomes the mark even if a later provider operation fails. -/
public theorem published_pressure_iff {config : Config} {read : IO (Option Pair)}
    {pair : Pair} {s t : Token}
    (poll : relayOnce config read s = .ok (some pair) t)
    (same : path = config.meter.sample)
    (visible : Visible config.meter.sample pair u) :
    checkPressure ledger (Pressure.readFile path) rule worker started seen u = .ok (mark, some cpu) v ↔
      ∃ a b start source cut,
        read a = .ok (some pair) b ∧ Published config pair s a b t ∧
        started = some start ∧ Sampled ledger (Pressure.readFile path) rule start pair source cut u v ∧
        Pressure.Accepted rule worker source pair cut seen cpu ∧ mark = pair.last.clockUsec := by
  constructor
  · intro ok
    obtain ⟨a, b, read, published⟩ := publication poll
    obtain ⟨start, actual, source, cut, c, d, startup, file, after, demand, time, result⟩ :=
      read_pressure ok
    rw [← same] at visible
    obtain rfl := visible actual c file
    have yes := congrArg Prod.snd result
    exact ⟨a, b, start, source, cut, read, published, startup,
      ⟨c, d, file, after, demand, time⟩, (Pressure.accepted_iff ..).mp yes,
      (congrArg Prod.fst result).symm.trans (marked yes)⟩
  · rintro ⟨_, _, start, source, cut, _, _, rfl, sampled, accepted, rfl⟩
    have yes := (Pressure.accepted_iff ..).mpr accepted
    rw [use_sample sampled]
    exact congrArg (fun x => EST.Out.ok x v) (Prod.ext (marked yes) yes)

/-- Given file agreement, an activated standby with no charge or baseline
has a positive pressure witness for the same pair as a successful poll. -/
public theorem published_activation {config : Config} {read : IO (Option Pair)}
    {pair : Pair} {s t w x : Token} {signal : Option Nat} {demand : Demand}
    {provider : Provider} {graceMs : Nat} {clock : IO Nat} {since idle : Option Idle}
    (poll : relayOnce config read s = .ok (some pair) t)
    (same : path = config.meter.sample)
    (visible : Visible config.meter.sample pair u)
    (sample : checkPressure ledger (Pressure.readFile path) rule worker started seen u = .ok (mark, signal) v)
    (outside : worker.baseline = false)
    (observed : ledger.observe worker.claimant v = .ok demand w)
    (uncharged : demand.charged = false)
    (activated : reconcile ledger provider graceMs clock (Pressure.effective worker signal) since v =
      .ok (idle, .activated) x) :
    ∃ a b start source cut value,
      read a = .ok (some pair) b ∧ Published config pair s a b t ∧
      started = some start ∧ Sampled ledger (Pressure.readFile path) rule start pair source cut u v ∧
      signal = some value ∧ Pressure.Accepted rule worker source pair cut seen value ∧
      mark = pair.last.clockUsec := by
  obtain ⟨_, _, _, _, value, _, _, _, _, _, _, _, _, yes, _⟩ :=
    prewarmed_trace sample outside observed uncharged activated
  subst signal
  obtain ⟨a, b, start, source, cut, polled, published, startup, file, accepted, advanced⟩ :=
    (published_pressure_iff poll same visible).mp sample
  exact ⟨a, b, start, source, cut, value, polled, published, startup, file, rfl, accepted, advanced⟩

end Hydra.Controller.Planning.Baseline.Relay
