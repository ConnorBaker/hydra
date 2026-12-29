module

public import HydraElasticitySession.Protocol.WarmPool
public import HydraElasticity.WarmPool.Fleet
public import HydraFoundationProof.WP
public import HydraElasticityLaws.Protocol.WarmPool
import all HydraElasticitySession.Protocol.WarmPool
import all HydraElasticity.WarmPool.Fleet

/-! Balance, preservation, disjointness, and protocol interleaving laws for
warm-pool fleet lanes. -/

namespace Hydra.Protocol.WarmPool.Fleet

open Cslib Cslib.StatefulProcesses Hydra.Sessions

variable {Lane : Type} [DecidableEq Lane]

/-- One tagged rendezvous advances just that lane's projected roles. -/
@[expose] public def parallel (Lane : Type) :
    LTS (Lane → Cfg Role (Transcript.sig Role Message) Empty Empty) (Lane × Cfg.TrLabel.{0} Role Empty) where
  Tr x event y := Cfg.lts.Tr (x event.1) event.2 (y event.1) ∧
    ∀ j, j ≠ event.1 → y j = x j

/-- Start one network per lane on its ordered transcript. -/
@[expose] public def initial (messages : Lane → List Message)
    (stores : Lane → (Transcript.sig Role Message).Store) (i : Lane) :
    Cfg Role (Transcript.sig Role Message) Empty Empty := ⟨spec.endpoint (messages i), stores i⟩

open Hydra.Controller.WarmPool Hydra.WP Std.WP
open Hydra.Controller.WarmPool.Fleet (State turn)

section
set_option experimental.vcgen true

/-- A turn retains its target and the consumed pressure watermark,
including on an uncertain reconciliation. Expose the exact invocation
to which the activation and contraction traces apply. -/
public theorem turn_result {ledger : Ledger} {grace : Nat}
    {check : Pressure.Rule → Worker → Nat → IO (Nat × Option Nat)}
    {state next : State} {hint : Option Nat} {result : Except IO.Error Action} {s t : World}
    (ok : turn ledger grace check state s = .ok (next, hint, result) t) :
    let worker := state.descriptor.worker
    let pressure := match state.descriptor.link with
      | some rule => check rule worker state.seen
      | none => pure (state.seen, none)
    let call := reconcile ledger state.descriptor.provider grace IO.monoMsNow
      (Pressure.effective worker hint) state.idle
    next.descriptor = state.descriptor ∧ ∃ u,
      (pressure s = .ok (next.seen, hint) u ∨
        (∃ error, pressure s = .error error u) ∧ next.seen = state.seen ∧ hint = none) ∧
      match result with
      | .ok action => call u = .ok (next.idle, action) t
      | .error error => next.idle = none ∧ call u = .error error t := by
  unfold turn at ok
  dsimp only at ok ⊢
  let pressure := match state.descriptor.link with
    | some rule => check rule state.descriptor.worker state.seen
    | none => pure (state.seen, none)
  obtain ⟨⟨seen, signal⟩, u, read, rest⟩ := EIO.bind_ok ok
  have observed : pressure s = .ok (seen, signal) u ∨
      (∃ error, pressure s = .error error u) ∧ seen = state.seen ∧ signal = none := by
    apply Triple.of_ok read
    vcgen
    all_goals subst_vars
    all_goals cases ‹_ = (_, _)›
    · exact .inl (by simp [pressure, ‹_ = some _›, ‹_ = EST.Out.ok _ _›])
    · exact .inr ⟨⟨_, by simp [pressure, ‹_ = some _›]; exact ‹_ = EST.Out.error _ _›⟩, rfl, rfl⟩
    · exact .inl (by simp [pressure, ‹_ = none›, EIO.pure_eq])
  dsimp only at rest
  change id _
  apply Triple.of_ok rest
  vcgen
  all_goals subst_vars
  all_goals cases ‹_ = (_, _, _)›
  · exact ⟨rfl, u, observed, ‹reconcile _ _ _ _ _ _ _ = EST.Out.ok _ _›⟩
  · exact ⟨rfl, u, observed, rfl, ‹reconcile _ _ _ _ _ _ _ = EST.Out.error _ _›⟩

end

end Hydra.Protocol.WarmPool.Fleet
