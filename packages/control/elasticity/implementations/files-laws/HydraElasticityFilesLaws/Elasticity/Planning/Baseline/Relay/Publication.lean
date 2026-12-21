module

public import HydraElasticityFiles.Planning.Baseline.Relay
public import HydraPlanning.Planning.Baseline.Json
public import HydraElasticityLaws.WarmPool.Pressure
public import HydraElasticityFiles.WarmPool.Pressure
public import HydraFoundationProof.WP
import all HydraElasticityFiles.Planning.Baseline.Relay
import all HydraElasticityLaws.WarmPool.Pressure
import all HydraElasticity.WarmPool.Pressure.Observe
import HydraFoundation.Hex
import Std.Time

/-! Recover a successful poll and file replacement from the actual IO
program, and connect publication to standby pressure. Clock order and
file visibility remain separate obligations. -/

namespace Hydra.Controller.Planning.Baseline.Relay

open Hydra.WP Std.WP

set_option experimental.vcgen true

variable {s t : World} {config : Config} {read : IO (Option Pair)} {pair : Pair}

/-- The relay took a UTC cut and passed the monotonic deadline test
and the publication policy at that cut. -/
public def Checked (policy : Policy) (previous : Option Pair) (pair : Pair)
    (deadline : Nat) (s t : World) : Prop :=
  ∃ stamp cut tick u,
    Std.Time.Timestamp.now s = .ok stamp u ∧ stamp.toMillisecondsSinceUnixEpoch.val = .ofNat cut ∧
    (liftM IO.monoMsNow : IO Nat) u = .ok tick t ∧ tick < deadline ∧ accepts policy previous pair cut

private theorem checked {policy : Policy} {previous : Option Pair} {deadline : Nat}
    (ok : timely policy previous pair deadline s = .ok true t) :
    Checked policy previous pair deadline s t := by
  apply Triple.of_ok ok; unfold timely; vcgen
  cases ‹_›
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨_, _, _, _, ‹_›, ‹_›, by rw [EIO.lift_BaseIO_eq, ‹IO.monoMsNow _ = _›], ‹_›⟩

/-- A successful staging of this pair's bytes followed by a second check
and rename. Both checks use the original predecessor and deadline. -/
public def Published (config : Config) (pair : Pair) (s c d t : World) : Prop :=
  let policy := config.meter
  let bytes := pair.encode.compress.toUTF8
  bytes.size ≤ 65536 ∧
  ∃ previous start parent nonce path a b e f g h i,
    IO.ofExcept config.validate s = .ok () a ∧
    retained policy a = .ok previous b ∧
    (liftM IO.monoMsNow : IO Nat) b = .ok start c ∧
    Checked policy.toPolicy previous pair (start + config.timeoutMs) d e ∧
    policy.sample.parent = some parent ∧ IO.getRandomBytes 16 e = .ok nonce f ∧
    path = parent / (".hydra-" ++ Hydra.Hex.encode nonce) ∧
    stage path bytes f = .ok () g ∧
    Checked policy.toPolicy previous pair (start + config.timeoutMs) g h ∧
    IO.FS.rename path policy.sample h = .ok () i ∧
    (discard (liftM (IO.FS.removeFile path).toBaseIO : IO _) : IO Unit) i = .ok () t

/-- A successful relay result came from this poll, passed both checks
and reached the configured publication point. -/
public theorem publication (ok : relayOnce config read s = .ok (some pair) t) :
    ∃ a b, read a = .ok (some pair) b ∧ Published config pair s a b t := by
  apply Triple.of_ok ok; unfold relayOnce replace; vcgen
  all_goals try grind
  all_goals
    simp only [Option.some.injEq, Except.ok.injEq] at *
    subst_vars
    refine ⟨_, _, ‹_›, Nat.le_of_not_gt ‹_›, _, _, _, _, _, _, _, _, _, _, _, _,
      by rw [IO.ofExcept_eq, ‹config.validate = _›]; exact EIO.pure_eq () s, ‹_›,
      by rw [EIO.lift_BaseIO_eq, ‹IO.monoMsNow _ = _›], checked ‹_›, ‹_›, ‹_›, rfl, ‹_›,
      checked ‹_›, ‹_›, by rw [EIO.discard_ok_iff, EIO.lift_BaseIO_eq, EIO.toBaseIO_eq]; first
        | exact ⟨.ok (), by rw [‹IO.FS.removeFile _ _ = .ok _ _›]⟩
        | exact ⟨.error ‹IO.Error›, by rw [‹IO.FS.removeFile _ _ = .error _ _›]⟩⟩

/-- Concrete publication implies two applications of the replay and age
checks to one retained predecessor. No ordering of the two UTC stamps is
assumed. This also gives the size bound and the actual rename. -/
public theorem Published.checks {a b : World} (published : Published config pair s a b t) :
    pair.encode.compress.toUTF8.size ≤ 65536 ∧
    ∃ previous receipt final path u v,
      accepts config.meter.toPolicy previous pair receipt ∧ accepts config.meter.toPolicy previous pair final ∧
      IO.FS.rename path config.meter.sample u = .ok () v := by
  obtain ⟨size, previous, _, _, _, path, _, _, _, _, _, u, v, _, _, _,
    ⟨_, receipt, _, _, _, _, _, _, accepted⟩, _, _, _, _,
    ⟨_, final, _, _, _, _, _, _, checked⟩, rename, _⟩ := published
  exact ⟨size, previous, receipt, final, path, u, v, accepted, checked, rename⟩

open Hydra.Controller.WarmPool

variable {ledger : Ledger} {rule : Pressure.Rule} {worker : Worker}
  {path : System.FilePath} {started : Option Nat} {seen mark cpu : Nat} {u v : World}

/-- File coherence for this poll and this reader cut. The reader can fail.
Any successful observation must give the same pair, possibly from another write.
A later replacement between these operations can invalidate this premise. -/
public def Visible (path : System.FilePath) (pair : Pair) (u : World) : Prop :=
  ∀ other w, Pressure.readFile path u = .ok (some other) w → other = pair

private theorem successful {α : Type} {action : IO α} {handle : IO.Error → IO α}
    {x : α} (ok : action u = .ok x v) :
    (tryCatch action handle) u = .ok x v := by
  apply Triple.ok_of; vcgen <;>
    first | (rename_i h; rw [ok] at h; cases h; rfl) | (rename_i _ _ _ h _ _ _; rw [ok] at h; cases h)

private theorem use_sample {start : Nat} {pair : Pair} {source : Demand} {cut : Nat}
    (sample : Sampled ledger (Pressure.readFile path) rule start pair source cut u v) :
    checkPressure ledger (Pressure.readFile path) rule worker (some start) seen u =
      .ok (Pressure.evaluate rule worker source pair cut seen) v := by
  obtain ⟨a, b, file, later, observed, time⟩ := sample
  simp only [checkPressure]; apply successful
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
    rw [EIO.bind_of_ok _ (by rw [EIO.bind_of_ok _ observed]; exact EIO.pure_eq _ b)]
    simp only [Option.elim_some]
    rw [EIO.bind_of_ok _ time]
    exact EIO.pure_eq _ v
  rw [map_eq_pure_bind, EIO.bind_of_ok _ hRun]
  exact EIO.pure_eq _ v

private theorem marked {source : Demand} {pair : Pair} {cut : Nat}
    (yes : (Pressure.evaluate rule worker source pair cut seen).2 = some cpu) :
    (Pressure.evaluate rule worker source pair cut seen).1 = pair.last.clockUsec := by
  rcases Pressure.consumed rule worker source pair cut seen with skipped | advanced
  · simp [skipped] at yes
  · exact advanced.2

/-- Under agreement on the decoded pair, a successful publication contributes
a positive pressure signal exactly when the command reads it after startup,
observes the source charge and passes the rule at its own cut. The reader
uses the relay destination. The relay and command apply their own policies.
The elapsed endpoint becomes the mark even if a later provider operation fails. -/
public theorem published_pressure_iff {config : Config} {read : IO (Option Pair)}
    {pair : Pair} {s t : World}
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
    obtain rfl := (same ▸ visible) actual c file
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
    {pair : Pair} {s t w x : World} {signal : Option Nat} {demand : Demand}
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
