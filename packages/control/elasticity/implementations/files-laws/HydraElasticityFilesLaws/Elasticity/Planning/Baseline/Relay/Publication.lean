module

public import HydraElasticityFiles.Planning.Baseline.Relay
public import HydraPlanning.Planning.Baseline.Json
import all HydraElasticityFiles.Planning.Baseline.Relay
import HydraFoundationProof.WP
import HydraFoundation.Hex
import Std.Time

/-! Recover a successful poll and file replacement from the actual IO
program. Clock order and file visibility remain separate obligations. -/

namespace Hydra.Controller.Planning.Baseline.Relay

open Hydra.WP Std.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {s t : Token} {config : Config} {read : IO (Option Pair)} {pair : Pair}

private theorem eioBindOk {α β : Type} {x : IO α} {f : α → IO β} {b : β} {s t : Token}
    (h : (x >>= f) s = .ok b t) : ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  vcgen
  rename_i a u hx _ _ hf hb ht
  subst hb ht
  exact ⟨a, u, hx, hf⟩

private theorem eioPureEq {α : Type} {a b : α} {s t : Token}
    (h : (pure a : IO α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  vcgen
  · assumption
  · assumption

private theorem finally_ok {α : Type} {x : IO α} {cleanup : IO Unit} {a : α}
    (ok : tryFinally x cleanup s = .ok a t) : ∃ u, x s = .ok a u ∧ cleanup u = .ok () t := by
  apply Triple.of_ok ok
  vcgen
  rename_i u hx _ _ hc ha ht
  subst ha ht
  exact ⟨u, hx, hc⟩

private theorem reader {result : Except IO.Error (Option Pair)}
    (ok : (liftM read.toBaseIO : IO (Except IO.Error (Option Pair))) s = .ok result t)
    (h : result = .ok (some pair)) : read s = .ok (some pair) t := by
  subst h
  apply Triple.of_ok ok
  vcgen
  · rename_i r u hread heq ht
    cases heq
    subst ht
    exact hread
  · rename_i e u _ heq _
    cases heq

/-- The relay took a UTC cut and passed the monotonic deadline test
and the publication policy at that cut. -/
public def Checked (policy : Policy) (previous : Option Pair) (pair : Pair)
    (deadline : Nat) (s t : Token) : Prop :=
  ∃ stamp cut tick u,
    Std.Time.Timestamp.now s = .ok stamp u ∧ stamp.toMillisecondsSinceUnixEpoch.val = .ofNat cut ∧
    (liftM IO.monoMsNow : IO Nat) u = .ok tick t ∧ tick < deadline ∧ accepts policy previous pair cut

private theorem checked {policy : Policy} {previous : Option Pair} {deadline : Nat}
    (ok : timely policy previous pair deadline s = .ok true t) :
    Checked policy previous pair deadline s t := by
  unfold timely at ok
  obtain ⟨stamp, u, time, rest⟩ := eioBindOk ok
  cases pos : stamp.toMillisecondsSinceUnixEpoch.val with
  | ofNat cut =>
    rw [pos] at rest
    obtain ⟨tick, v, mono, done⟩ := eioBindOk rest
    obtain ⟨accepted, rfl⟩ := eioPureEq done
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact ⟨stamp, cut, tick, u, time, pos, mono, accepted⟩
  | negSucc => rw [pos] at rest; cases (eioPureEq rest).1

/-- A successful staging of this pair's bytes followed by a second check
and rename. Both checks use the original predecessor and deadline. -/
public def Published (config : Config) (pair : Pair) (s c d t : Token) : Prop :=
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
  unfold relayOnce at ok
  obtain ⟨_, a, validate, rest⟩ := eioBindOk ok
  obtain ⟨previous, b, prior, rest⟩ := eioBindOk rest
  obtain ⟨start, c, mono, rest⟩ := eioBindOk rest
  obtain ⟨result, d, poll, rest⟩ := eioBindOk rest
  dsimp only at rest
  split at rest
  · have got := reader poll rfl
    obtain ⟨pass, e, first, rest⟩ := eioBindOk rest
    split at rest
    · rename_i good
      subst pass
      split at rest
      · cases (eioPureEq rest).1
      rename_i size
      cases parent : config.meter.sample.parent with
      | some dir =>
        rw [parent] at rest
        obtain ⟨nonce, f, bytes, rest⟩ := eioBindOk rest
        obtain ⟨_, g, staged, rest⟩ := eioBindOk rest
        obtain ⟨_, committed, cleanup⟩ := finally_ok rest
        unfold replace at committed
        obtain ⟨pass, h, second, rest⟩ := eioBindOk committed
        split at rest
        · subst pass
          obtain ⟨_, i, renamed, done⟩ := eioBindOk rest
          obtain ⟨eqPair, rfl⟩ := eioPureEq done
          cases eqPair
          exact ⟨c, d, got, Nat.le_of_not_gt size,
            previous, start, dir, nonce, _, a, b, e, f, g, h, _, validate, prior, mono,
            checked first, parent, bytes, rfl, staged, checked second, renamed, cleanup⟩
        · cases (eioPureEq rest).1
      | none => rw [parent] at rest; apply Triple.of_ok rest; vcgen
    · cases (eioPureEq rest).1
  · cases (eioPureEq rest).1

/-- Concrete publication implies two applications of the replay and age
checks to one retained predecessor. No ordering of the two UTC stamps is
assumed. This also gives the size bound and the actual rename. -/
public theorem Published.checks {a b : Token} (published : Published config pair s a b t) :
    pair.encode.compress.toUTF8.size ≤ 65536 ∧
    ∃ previous receipt final path u v,
      accepts config.meter.toPolicy previous pair receipt ∧ accepts config.meter.toPolicy previous pair final ∧
      IO.FS.rename path config.meter.sample u = .ok () v := by
  obtain ⟨size, previous, _, _, _, path, _, _, _, _, _, u, v, _, _, _, first, _, _, _, _,
    second, rename, _⟩ := published
  obtain ⟨_, receipt, _, _, _, _, _, _, accepted⟩ := first
  obtain ⟨_, final, _, _, _, _, _, _, checked⟩ := second
  exact ⟨size, previous, receipt, final, path, u, v, accepted, checked, rename⟩

end Hydra.Controller.Planning.Baseline.Relay
