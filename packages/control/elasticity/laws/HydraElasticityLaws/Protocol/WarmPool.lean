module

public import HydraElasticitySession.Protocol.WarmPool
public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraElasticityLaws.WarmPool.Verified
public import HydraSessions.EndpointSteps
import all HydraElasticitySession.Protocol.WarmPool

namespace Hydra.Protocol.WarmPool

open Cslib Cslib.StatefulProcesses EndpointSteps

open Hydra.Controller.WarmPool

variable {messages : List Message} {m : Message} {store : Store}

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {ledger : Ledger} {provider : Provider} {graceMs : Nat} {clock : IO Nat}
    {worker : Worker} {since idle : Option Idle} {s t : Token}

/-- Omitting the guard admits literal communication of a write after a
refused close. Those same observations exclude a successful contraction
at every output state of this invocation. -/
public theorem refused_close {demand : Demand} {view : View} {now : Nat} {u c v w : Token}
    (observed : ledger.observe worker.claimant s = .ok demand u) (sampled : clock u = .ok now c)
    (inspected : provider.observe worker.claimant c = .ok view v)
    (refused : ledger.closeIdle worker.claimant demand.generation v = .ok false w) :
    let messages := contraction worker demand view false
    (∀ store : Store, ∃ final, network.MTr ⟨endpoint messages, store⟩
      (messages.map Message.label) final ∧ ∀ role, final.net role = .nil) ∧
    ∀ idle t, reconcile ledger provider graceMs clock worker since s ≠ .ok (idle, .scaledDown) t := by
  refine ⟨trace _, ?_⟩
  intro idle t ok
  obtain ⟨_, _, _, _, _, _, _, read, time, current, closed, _⟩ := scaledDown ok
  cases observed.symm.trans read
  cases sampled.symm.trans time
  cases inspected.symm.trans current
  cases refused.symm.trans closed

/-- A successful request for zero replicas selects a transcript. The clock
read is local. The observed grant generation guards the close, and the
observed provider version guards the subsequent write for this claimant.
The acknowledgment says nothing about actual replica termination. -/
public theorem scaledDown_trace
    (ok : reconcile ledger provider graceMs clock worker since s = .ok (idle, .scaledDown) t) :
    ∃ demand now view u c v w,
      ledger.observe worker.claimant s = .ok demand u ∧ clock u = .ok now c ∧
      provider.observe worker.claimant c = .ok view v ∧
      ledger.closeIdle worker.claimant demand.generation v = .ok true w ∧
      provider.set worker.claimant view.version false w = .ok () t ∧
      ∀ store : Store, ∃ final,
        let messages := contraction worker demand view true
        network.MTr ⟨endpoint messages, store⟩ (messages.map Message.label) final ∧
          ∀ role, final.net role = .nil := by
  obtain ⟨demand, now, view, u, c, v, w, observed, sampled, inspected, closed, written⟩ := scaledDown ok
  exact ⟨demand, now, view, u, c, v, w, observed, sampled, inspected, closed, written,
    trace (contraction worker demand view true)⟩

/-- Successful activation selects a transcript with a second provider
observation. Reopening uses the instance in that fresh observation. -/
public theorem activated_trace
    (ok : reconcile ledger provider graceMs clock worker since s = .ok (idle, .activated) t) :
    ∃ demand now view fresh u c v p q,
      ledger.observe worker.claimant s = .ok demand u ∧ clock u = .ok now c ∧
      provider.observe worker.claimant c = .ok view v ∧
      (worker.baseline = true ∨ demand.charged = true) ∧
      provider.set worker.claimant view.version true v = .ok () p ∧
      provider.observe worker.claimant p = .ok fresh q ∧
      fresh.desired = true ∧ fresh.ready = true ∧ fresh.version ≠ view.version ∧
      ∃ i, fresh.serving = some i ∧ ledger.reopen worker.claimant i q = .ok () t ∧
      ∀ store : Store, ∃ final,
        let messages := activation worker demand view fresh i
        network.MTr ⟨endpoint messages, store⟩ (messages.map Message.label) final ∧
          ∀ role, final.net role = .nil := by
  obtain ⟨d, n, x, y, u, c, v, p, q, read, tick, inspect, needed, write, next, desired,
    ready, changed, i, serving, reopened⟩ := activated ok
  exact ⟨d, n, x, y, u, c, v, p, q, read, tick, inspect, needed, write, next, desired,
    ready, changed, i, serving, reopened, trace (activation worker d x y i)⟩

end Hydra.Protocol.WarmPool
