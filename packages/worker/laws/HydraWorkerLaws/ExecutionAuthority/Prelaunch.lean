module

public import HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorkerLaws.ExecutionAuthority.Launch
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST
import all Std.Sync.Mutex

/-! The optional prelaunch check runs between two locked reads.
A later claim can still be refused. -/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.Agent.Control (DispatchHandle)
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Output Decision : Type} {worker : Worker UInt64 UInt64 String Output Decision}
  {h : DispatchHandle} {check : DispatchHandle → IO Bool} {s a b c u v t : Token}

/-- Verification and the first cache read found this exact handle pending.
The execution authority then reported the same current dispatch. -/
public def Probed (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (s a b : Token) : Prop :=
  ∃ z, worker.verify s = .ok () z ∧
    (worker.entries.atomically (do
      return (findExact (← get) h).any fun (_, row) => row.phase == .pending) : IO Bool)
        z = .ok true a ∧
    (worker.execution h).dispatch h.key a = .ok (some h.dispatch) b

/-- A second locked read found the exact entry pending at the claim boundary. -/
public def Rechecked (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (c u : Token) : Prop :=
  ∃ rows i row,
    (worker.entries.ref.get : BaseIO _) (worker.entries.mutex.lock c).state = ⟨rows, u⟩ ∧
    findExact rows h = some (i, row) ∧ row.phase = .pending

/-- Every posted start with a configured check passed that check on this
handle, after a current observation and before the second locked read. -/
public theorem Handoff.checked
    (posted : (worker.withLaunchCheck check).Handoff h s u v t) :
    ∃ a b c, worker.Probed h s a b ∧ check h b = .ok true c ∧ worker.Rechecked h c u := by
  obtain ⟨rows, i, row, _, _, ⟨z, c, verified, ready, cached⟩, exact, pending, _⟩ := posted
  simp only [checkFreshLaunch, withLaunchCheck] at ready
  obtain ⟨first, a, initial, rest⟩ := EST.bind_ok.mp ready
  split at rest
  · subst first
    obtain ⟨d, b, current, rest⟩ := EST.bind_ok.mp rest
    split at rest
    · subst d
      exact ⟨a, b, c, ⟨z, verified, initial, current⟩, rest, rows, i, row, cached, exact, pending⟩
    · cases rest
  · cases rest

/-- After the current observation, an error in the callback propagates
from Start before the worker can try its fresh claim. -/
public theorem Probed.failed {error : IO.Error}
    (probe : worker.Probed h s a b) (bad : check h b = .error error t) :
    (worker.withLaunchCheck check).start h s = .error error t := by
  obtain ⟨z, verified, initial, current⟩ := probe
  unfold start
  apply EST.bind_error.mpr
  refine .inr ⟨(), z, verified, EST.bind_error.mpr (.inl ?_)⟩
  simp only [checkFreshLaunch, withLaunchCheck]
  apply EST.bind_error.mpr
  refine .inr ⟨true, a, initial, ?_⟩
  apply EST.bind_error.mpr
  exact .inr ⟨some h.dispatch, b, current, by simpa using bad⟩

end Hydra.Agent.ExecutionAuthority.Worker
