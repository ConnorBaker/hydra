module

public import HydraElasticitySystemd.WarmPool
public import HydraElasticity.WarmPool
public import HydraElasticity.WarmPool.Lifecycle
import all HydraElasticity.WarmPool.Lifecycle
public import HydraWorkerRecovery.WorkerInstance
public import Lean.Data.Json
import all HydraElasticitySystemd.WarmPool
public import HydraFoundationProof.WP

namespace Hydra.Controller.WarmPool.Systemd

open Hydra.Agent (WorkerInstance)
open Hydra.Semantics.FencedCell
open Lifecycle
open Lean (Json FromJson ToJson fromJson? toJson)
open Hydra.WP Std.WP

set_option experimental.vcgen true

variable {c : Config} {s t : World} {α : Type} {result : α}

/-- The initial file check precedes opening the permanent lock. -/
public def LockChecked (c : Config) (s t : World) : Prop :=
  regular (System.FilePath.mk (c.journal.toString ++ ".lock")) s = .ok true t

/-- The observed version is compared and confirmed before any caller IO.
The owner changes while the worker lifetime and revision stay fixed. -/
public def Comparison (c : Config) (expected : String) (v : Version)
    (s t : World) : Prop :=
  ∃ prior a b d, readStable c s = .ok (v, prior) a ∧
    decode expected a = .ok v b ∧ confirm c v b = .ok () d ∧
    save c (.stable {v with owner := v.owner + 1} none) d = .ok () t

/-- The decision token is consumed exactly once within this turn.
A no-effect callback still has to confirm the observed lifetime. -/
public def Applied (c : Config) (v : Version) (effect : Option Bool) (s t : World) : Prop :=
  match effect with
  | none => confirm c v s = .ok () t
  | some desired => applyLocked c v none ⟨v, desired⟩ (fun _ => pure ()) s = .ok () t

/-- The synchronous manager command lies between a recorded pending
request and the observation of absence. Only then is the receipt saved. -/
public def Stopped (c : Config) (v : Version) (s t : World) : Prop :=
  let r : Request := ⟨v, false⟩
  let after : Version := {v with revision := v.revision + 1, value := {v.value with actor := none}}
  ∃ a b output d e, confirm c v s = .ok () a ∧
    save c (.pending r.before r) a = .ok () b ∧
    IO.Process.run {cmd := c.systemctl.toString, args := #["stop", c.unit]} none b = .ok output d ∧
    current c d = .ok none e ∧ acknowledge r none = some (.stable after (some r)) ∧
    save c (.stable after (some r)) e = .ok () t

/-- The protected comparison pins the configured claimant as well as
the entire observed version. -/
public theorem Comparison.version {expected v}
    (h : Comparison c expected v s t) : encode v = expected ∧
    v.value.installation = (toJson (c.installation, c.unit)).compress ∧
    v.value.claimant = c.claimant := by
  obtain ⟨_, a, _, _, read, parsed, _⟩ := h
  refine ⟨eq_of_beq (by
    unfold decode at parsed
    obtain ⟨_, _, _, parsing⟩ := EIO.bind_ok parsed
    obtain ⟨_, _, _, canonical⟩ := EIO.bind_ok parsing
    apply Triple.of_ok canonical; vcgen; rename_i _ hEq _; subst hEq; assumption), ?_⟩
  unfold readStable at read
  obtain ⟨_ | _, _, _, file⟩ := EIO.bind_ok read; · apply Triple.of_ok file; vcgen
  obtain ⟨_, _, _, raw⟩ := EIO.bind_ok file
  obtain ⟨_, _, _, row⟩ := EIO.bind_ok raw
  have okCheck : (v.value.installation == c.identity && v.value.claimant == c.claimant) = true := by
    apply Triple.of_ok row; vcgen <;> (rename_i hEq _; cases hEq; assumption)
  have ⟨id, who⟩ := Bool.and_eq_true_iff.mp okCheck
  exact ⟨eq_of_beq id, eq_of_beq who⟩

end Hydra.Controller.WarmPool.Systemd
