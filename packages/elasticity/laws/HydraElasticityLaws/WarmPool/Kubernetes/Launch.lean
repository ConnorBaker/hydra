module

public import HydraElasticity.WarmPool.Kubernetes.Readiness
public import HydraWorkerLaws.Protocol.NamedAuthority
import all Init.System.IO
import all Init.System.ST

/-! Pair a successful activation with one subsequent direct Start.
The named authority identifies the claim cut. The caller must establish
that the gate still enforces this opening at that cut. -/

namespace Hydra.Controller.WarmPool.Kubernetes

open Hydra.Agent (WorkerInstance)
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority Hydra.Protocol.NamedAuthority

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- At this claim invocation, plain acquisition is ruled out and
any fresh acquisition requires the retained worker instance. -/
public def Enforces (direct : Agent.Recovery.DirectJournal) (h : DispatchHandle)
    (retained : WorkerInstance) (s t : Token) : Prop :=
  direct.journal.claim h.key h.dispatch s ≠ .ok .acquired t ∧
  ∀ presented, direct.claimAt presented h.key h.dispatch s = .ok .acquired t →
    presented = retained

/-- The observed Pod and the actual journal claim for a fresh Start.
Pair only the matching service exchange. If the gate still enforces
the activation at that claim, the worker used exactly that Pod UID.
The gate may have changed before the handoff. -/
public theorem activated_start {config : Config} {target : Target}
    {ledger : Ledger} {p : Provider} {grace : Nat} {clock : IO Nat}
    {worker : Worker} {since idle : Option Idle} {a b c d s t : Token}
    {route : Route} {observe : IO (String × Option String)}
    {store : Completion.ReservedStore} {direct : Agent.Recovery.DirectJournal}
    {executor : Agent.ExecutionAuthority.Worker UInt64 UInt64 String Output}
    {submitted : Route} {call : Call} {source : ClaimSource} {h : DispatchHandle}
    (created : provider config route.history route.scope target a = .ok p b)
    (key : target.claimant = route.claimant)
    (activated : reconcile ledger p grace clock worker since c = .ok (idle, .activated) d)
    (uses : UsesJournal executor submitted call source)
    (started : executor.start h s = .ok .started t)
    (paired : ∀ u v, Delivered call u v (submitted, source.command h) (.claim .acquired) →
      ∃ x y, Delivered (serve route observe store direct) x y
        (submitted, source.command h) (.claim .acquired)) :
    submitted = route ∧ direct.scope = route.scope ∧ h.dispatch.claimant = worker.claimant ∧
    ∃ i deployment revision list fresh m n u v x z y,
      Reads config target deployment list revision m n ∧
      decode config route.history route.scope target deployment revision (some list) = .ok fresh ∧
      Eligible config target list i ∧ fresh.serving = some i ∧
      ledger.reopen worker.claimant i n = .ok () d ∧
      executor.Handoff h s u v t ∧
      Delivered call u v (submitted, source.command h) (.claim .acquired) ∧
      observe x = .ok (route.history, some route.scope) z ∧
      (match source with
       | .direct => direct.journal.claim h.key h.dispatch
       | .bound j => direct.claimAt j h.key h.dispatch) z = .ok .acquired y ∧
      (Enforces direct h i z y → source = .bound i ∧
        direct.claimAt i h.key h.dispatch z = .ok .acquired y) := by
  obtain ⟨same, _, _, _, _, i, _, _, _, _, _, _, _, _, _, _, _, _, _, reads, decoded,
    _, _, eligible, serving, reopened, _⟩ := activated_pod created activated
  obtain ⟨u, v, reply, handoff⟩ := start_claim uses started
  obtain ⟨x, y, service⟩ := paired u v reply
  obtain ⟨address, scope, claimant, z, checked, acquired⟩ := served_claim source service
  refine ⟨address, scope, claimant.trans (key.symm.trans same), _, _, _, _, _, _, _, _, _, _, _, _,
    reads, decoded, eligible, serving, reopened, handoff, reply, checked, acquired, ?_⟩
  intro gate
  cases source with
  | direct => exact (gate.1 acquired).elim
  | bound j =>
    have eq := gate.2 j acquired
    cases eq
    exact ⟨rfl, acquired⟩

end Hydra.Controller.WarmPool.Kubernetes
