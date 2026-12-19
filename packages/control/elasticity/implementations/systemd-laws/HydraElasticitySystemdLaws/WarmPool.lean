module

public import HydraElasticitySystemd.WarmPool
public import HydraElasticity.WarmPool
public import HydraElasticity.WarmPool.Lifecycle
import all HydraElasticity.WarmPool.Lifecycle
public import HydraWorkerRecovery.WorkerInstance
public import Lean.Data.Json
import all HydraElasticitySystemd.WarmPool
import HydraFoundationProof.WP
import all Init.System.IO -- Unfolds `IO.FS.withFile` internals in `withLock`.

namespace Hydra.Controller.WarmPool.Systemd

open Hydra.Agent (WorkerInstance)

open Lifecycle

open Lean (Json FromJson ToJson fromJson? toJson)

open Hydra.WP Std.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {c : Config} {s t : Token} {α : Type} {result : α}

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

private theorem finally_ok {x : IO α} {cleanup : IO Unit}
    (ok : tryFinally x cleanup s = .ok result t) :
    ∃ u, x s = .ok result u ∧ cleanup u = .ok () t := by
  apply Triple.of_ok ok
  vcgen
  rename_i u hx _ _ hc ha ht
  subst ha ht
  exact ⟨u, hx, hc⟩

/-- The initial file check precedes opening the permanent lock. -/
public def LockChecked (c : Config) (s t : Token) : Prop :=
  regular (System.FilePath.mk (c.journal.toString ++ ".lock")) s = .ok true t

private theorem locked {x : IO α} (ok : withLock c x s = .ok result t) :
    ∃ h a b d e,
      LockChecked c s a ∧
      IO.FS.Handle.mk (System.FilePath.mk (c.journal.toString ++ ".lock")) .append a = .ok h b ∧
      h.tryLock true b = .ok true d ∧ x d = .ok result e ∧ h.unlock e = .ok () t := by
  unfold withLock IO.FS.withFile at ok
  obtain ⟨valid, _, regularFile, checked⟩ := eioBindOk ok
  split at checked
  · rename_i configured
    have validFile := (Bool.and_eq_true_iff.mp configured).2
    subst valid
    obtain ⟨h, b, opened, body⟩ := eioBindOk checked
    obtain ⟨yes, d, locked, rest⟩ := eioBindOk body
    cases yes
    · apply Triple.of_ok rest; vcgen
    obtain ⟨e, run, unlock⟩ := finally_ok rest
    exact ⟨h, _, b, d, e, regularFile, opened, locked, run, unlock⟩
  · apply Triple.of_ok checked; vcgen

/-- The observed version is compared and confirmed before any caller IO.
The owner changes while the worker lifetime and revision stay fixed. -/
public def Comparison (c : Config) (expected : String) (v : Version)
    (s t : Token) : Prop :=
  ∃ prior a b d, readStable c s = .ok (v, prior) a ∧
    decode expected a = .ok v b ∧ confirm c v b = .ok () d ∧
    save c (.stable {v with owner := v.owner + 1} none) d = .ok () t

/-- The decision token is consumed exactly once within this turn.
A no-effect callback still has to confirm the observed lifetime. -/
public def Applied (c : Config) (v : Version) (effect : Option Bool) (s t : Token) : Prop :=
  match effect with
  | none => confirm c v s = .ok () t
  | some desired => applyLocked c v none ⟨v, desired⟩ (fun _ => pure ()) s = .ok () t

/-- A successful turn connects the exact callback and its effect under
the same lock. Lock integrity and exclusive manager custody are external. -/
public theorem turn_ok {expected : String} {choose : Version → IO (Option Bool × α)}
    (ok : turn c expected choose s = .ok result t) :
    ∃ h a b d v u effect w e,
      LockChecked c s a ∧
      IO.FS.Handle.mk (System.FilePath.mk (c.journal.toString ++ ".lock")) .append a = .ok h b ∧
      h.tryLock true b = .ok true d ∧ Comparison c expected v d u ∧
      choose {v with owner := v.owner + 1} u = .ok (effect, result) w ∧
      Applied c {v with owner := v.owner + 1} effect w e ∧ h.unlock e = .ok () t := by
  unfold turn at ok
  obtain ⟨h, a, b, d, e, checkedFile, opened, enter, body, unlock⟩ := locked ok
  obtain ⟨⟨v, prior⟩, p, observed, step⟩ := eioBindOk body
  obtain ⟨request, q, decoded, cmp⟩ := eioBindOk step
  by_cases same : v = request
  · subst request
    simp only [replace, ↓reduceIte] at cmp
    obtain ⟨_, r, current, checked⟩ := eioBindOk cmp
    obtain ⟨_, u, saved, ready⟩ := eioBindOk checked
    obtain ⟨⟨effect, answer⟩, w, callback, act⟩ := eioBindOk ready
    refine ⟨h, a, b, d, v, u, effect, w, e, checkedFile, opened, enter,
      ⟨prior, p, q, r, observed, decoded, current, saved⟩, ?_⟩
    cases effect <;> obtain ⟨_, _, applied, endState⟩ := eioBindOk act <;>
      obtain ⟨eqA, rfl⟩ := eioPureEq endState <;> cases eqA <;> exact ⟨callback, applied, unlock⟩
  · simp only [replace, same, ↓reduceIte] at cmp; apply Triple.of_ok cmp; vcgen

/-- The synchronous manager command lies between a recorded pending
request and the observation of absence. Only then is the receipt saved. -/
public def Stopped (c : Config) (v : Version) (s t : Token) : Prop :=
  let r : Request := ⟨v, false⟩
  let after := {v with revision := v.revision + 1, actor := none}
  ∃ a b output d e, confirm c v s = .ok () a ∧
    save c (.pending r) a = .ok () b ∧
    IO.Process.run {cmd := c.systemctl.toString, args := #["stop", c.unit]} none b = .ok output d ∧
    current c d = .ok none e ∧ acknowledge r none = some (.stable after (some r)) ∧
    save c (.stable after (some r)) e = .ok () t

/-- Specialize only to a live version and an actual Stop decision. A
pending record alone cannot establish command delivery or completion. -/
public theorem Applied.stopped {v : Version} {live : WorkerInstance}
    (applied : Applied c v (some false) s t) (present : v.actor = some live) :
    Stopped c v s t := by
  simp only [Applied, applyLocked, beginWrite, ↓reduceIte, present, Option.isSome_some,
    Bool.false_eq_true, ne_eq, not_false_eq_true, bne_iff_ne] at applied
  obtain ⟨_, _, pureOk, step⟩ := eioBindOk applied
  obtain ⟨_, rfl⟩ := eioPureEq pureOk
  obtain ⟨_, a, same, next⟩ := eioBindOk step
  obtain ⟨_, b, saved, manager⟩ := eioBindOk next
  obtain ⟨_, d', call, observe⟩ := eioBindOk manager
  obtain ⟨output, d, ran, done⟩ := eioBindOk call
  obtain ⟨_, rfl⟩ := eioPureEq done
  obtain ⟨actor, e, current, ack⟩ := eioBindOk observe
  cases actor with
  | none => exact ⟨a, b, output, d, e, same, saved, ran, current, rfl, ack⟩
  | some actor =>
    simp [acknowledge] at ack
    apply Triple.of_ok ack; vcgen

/-- The protected comparison pins the configured claimant as well as
the entire observed version. -/
public theorem Comparison.version {expected v}
    (h : Comparison c expected v s t) : encode v = expected ∧
    v.installation = (toJson (c.installation, c.unit)).compress ∧ v.claimant = c.claimant := by
  obtain ⟨prior, a, _, _, read, parsed, _⟩ := h
  constructor
  · unfold decode at parsed
    obtain ⟨_, _, _, parsing⟩ := eioBindOk parsed
    obtain ⟨_, _, _, canonical⟩ := eioBindOk parsing
    have okEq : (encode v == expected) = true := by
      apply Triple.of_ok canonical
      vcgen
      rename_i _ hEq _
      subst hEq
      assumption
    exact eq_of_beq okEq
  unfold readStable at read
  obtain ⟨b, _, _, file⟩ := eioBindOk read
  cases b
  · apply Triple.of_ok file; vcgen
  obtain ⟨_, _, _, raw⟩ := eioBindOk file
  obtain ⟨_, _, _, row⟩ := eioBindOk raw
  have okCheck : (v.installation == c.identity && v.claimant == c.claimant) = true := by
    apply Triple.of_ok row
    vcgen
    · rename_i hEq _; cases hEq; assumption
    · rename_i hEq _; cases hEq; assumption
  obtain ⟨identity, who⟩ := Bool.and_eq_true_iff.mp okCheck
  exact ⟨eq_of_beq identity, eq_of_beq who⟩

end Hydra.Controller.WarmPool.Systemd
