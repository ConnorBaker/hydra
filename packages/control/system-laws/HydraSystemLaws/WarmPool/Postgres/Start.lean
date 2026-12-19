module

public import HydraWorker.WorkerDispatch.Grant
public import HydraElasticityPostgresLaws.Elasticity.WarmPool.Postgres.Completion
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.CompletionRecovery
public import HydraWorkerLaws.WorkerDispatch.Grant
import all HydraElasticityPostgresLaws.Elasticity.WarmPool.Postgres.Supervisor

namespace Hydra.Controller.WarmPool.Postgres.Managed

open Hydra.Agent Hydra.Agent.ExecutionAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority (Route)
open Hydra.Controller.WorkerDispatch
open Hydra.Controller.WorkerDispatch.Client.Completion

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Output" => Store.Realization.Bundle
local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult

variable {route : Route} {opened : ScopedPool route} {actor : WorkerInstance}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    {supervisor : Supervisor route Output} {pool : Pool}
    {check release : DispatchHandle → IO Bool}
    {l : Listener} {call : Call} {a c s t : Token}

/-- A paired Start accepted by the installed supervisor, despite the
lost response. The exact handle identifies a current dispatch, a checked
launch, the occurrence acquired by this actor and the work handed off.
An independent permission read identifies that occurrence only under
the retained-history premise. -/
public theorem Effects.interrupted_start {why captured} {h : DispatchHandle}
    (effects : Effects opened actor boundary supervisor pool release)
    (installed : l.worker = supervisor.worker.withLaunchCheck check)
    (live : route.scope.isEmpty = false)
    (seen : MonitoredStart l call h route.scope why captured a c s t) :
    StartCuts call h route.scope why captured a c ∧
    ∃ u x y z p q, ∃ assigned : h.dispatch.claimant = route.claimant,
      Permitted l route.scope h s u ∧
      pool.store.dispatch h.key x = .ok (some h.dispatch) y ∧
      check h y = .ok true z ∧
      opened.admission.claim actor ⟨h, assigned⟩ (boundary.identity h) p = .ok .acquired q ∧
      (supervisor.worker.withLaunchCheck check).Handoff h u p q t ∧
      ∀ replacement, opened.Retains actor h replacement →
        ∀ journal permission m n, replacement.journal.managed = some journal →
        journal.read h.key h.dispatch m = .ok (some permission) n →
        permission.identity = boundary.identity h := by
  obtain ⟨cuts, u, allowed, started⟩ := seen.started live
  rw [installed] at started
  obtain ⟨_, x, y, z, dispatched, preflight⟩ := effects.freshDispatch started
  obtain ⟨p, q, assigned, acquired, posted⟩ := effects.started check h u t started
  refine ⟨cuts, u, x, y, z, p, q, assigned, allowed, dispatched, preflight, acquired, posted, ?_⟩
  intro replacement retained journal permission m n
  exact retained assigned _ p q journal permission m n acquired

/-- Recover the original proposal on each side of the masked Start.
A retained winning receipt preserves the whole grant. The protected
permission read additionally needs continuity of the admission history. -/
public theorem Effects.recovered_start {why captured} {grant : Grant}
    {controller replacement : Pool} {proposal} {r d : Token}
    (effects : Effects opened actor boundary supervisor pool release)
    (installed : l.worker = supervisor.worker.withLaunchCheck check)
    (live : route.scope.isEmpty = false)
    (first : recover controller.store proposal r = .ok (.granted grant) a)
    (seen : MonitoredStart l call grant.handle route.scope why captured a c s t)
    (winning : replacement.store.lookupGrantReceipt proposal.key proposal.operation proposal.request c =
      .ok (some (.recorded (.granted grant.handle.dispatch.assignment))) d)
    (retained : opened.Retains actor grant.handle replacement) :
    StartCuts call grant.handle route.scope why captured a c ∧
    recover replacement.store proposal c = .ok (.granted grant) d ∧
    ∀ journal permission n, replacement.journal.managed = some journal →
      journal.read grant.handle.key grant.handle.dispatch d = .ok (some permission) n →
      permission.identity = boundary.identity grant.handle := by
  obtain ⟨cuts, _, _, _, _, _, _, _, _, _, _, _, _, same⟩ :=
    effects.interrupted_start installed live seen
  obtain ⟨assignment, _, exactHandle⟩ := (recover_iff _ _ _).mp first
  rw [exactHandle] at winning
  exact ⟨cuts, (recover_iff _ _ _).mpr ⟨assignment, winning, exactHandle⟩,
    fun journal permission n => same replacement retained journal permission d n⟩

end Hydra.Controller.WarmPool.Postgres.Managed
