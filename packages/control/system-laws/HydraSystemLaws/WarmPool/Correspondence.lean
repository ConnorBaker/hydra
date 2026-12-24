module

public import HydraElasticityLaws.WarmPool.Contraction
public import HydraElasticityLaws.HostCapacity
public import HydraElasticityKubernetesLaws.WarmPool.Readiness
public import HydraElasticitySystemdLaws.WarmPool
public import HydraElasticityFilesLaws.Elasticity.Planning.Baseline.Relay.Publication
public import HydraElasticityPostgresLaws.Elasticity.WarmPool.Postgres.Supervisor
public import HydraElasticitySchedulerPostgresLaws.WarmPool.PostgresHostGroup

/-!
# Warm-pool correspondence

Compose warm-pool contraction fences, Kubernetes rebind/readmission checks,
fixed-host systemd comparisons, elastic host-capacity intent superseding,
multi-host PostgreSQL group safety, managed supervisor settlement/proposal
effects, and baseline relay publication proofs.
-/

namespace Hydra.Controller.WarmPool.Correspondence

open Hydra.Agent (WorkerInstance)
open Hydra.Controller.HostCapacity (State)
open Hydra.Controller.SchedulerPostgresHost.Group
  (decideMemberAction)
open Hydra.Controller.WarmPool.Contraction
  (Closing GateMove Separated SlotMove quiet separated_iff)
open Hydra.Controller.WarmPool.History (Gate NoABA)
open Hydra.WorkerExecution (Phase)
open Hydra.WP (World)

/-- Under a non-reusing version history and guarded gate moves, a closed idle
gate remains closed with no outstanding phase until the conditional zero
commit, and any closing turn observed at `version read = view.version` (hence
`view.version = version commit`) is fenced against every later comparison. -/
public theorem contraction_fences_delayed_zero
    {I : Type} {gate : Gate} {version : Nat → String}
    {read close commit first later : Nat}
    {phase : I → Nat → Option Phase} {held : I → Nat → Bool}
    (ordered : read ≤ close) (last : close ≤ commit)
    (closed : (gate close).observation = false)
    (idle : ∀ a, held a close = false)
    (matched : version read = version commit)
    (unique : NoABA version)
    (writers : ∀ i < commit, GateMove gate version close i)
    (empty : ∀ a, phase a 0 = none ∧ held a 0 = false)
    (moves : ∀ a i, i < commit →
      SlotMove (gate i).observation (phase a i) (held a i) (phase a (i + 1)) (held a (i + 1)))
    {ledger : Ledger} {provider : Provider} {worker : Worker} {grace : Nat}
    {clock : IO Nat} {since : Option Idle} {s w : World} {d : Demand} {view : View}
    (turn : Closing ledger provider grace clock worker since s w d view)
    (inspected : version read = view.version)
    (leFirst : read ≤ first) (leLater : first ≤ later)
    (changed : version first ≠ version later) :
    view.version = version commit ∧
    (∀ i, close ≤ i → i ≤ commit → (gate i).observation = false ∧
      ∀ a p, phase a i = some p → ¬ p.outstanding) ∧
    (reconcile ledger provider grace clock worker since s =
      (provider.set worker.claimant view.version false >>= fun _ =>
        pure (none, Action.scaledDown) : IO _) w ∧
     ∀ c ≥ later, view.version ≠ version c) :=
  ⟨inspected.symm.trans matched,
   quiet ordered last closed idle matched unique writers empty moves,
   turn.fenced inspected leFirst ((separated_iff version).mpr unique first later leLater changed)⟩

end Hydra.Controller.WarmPool.Correspondence
