module

public import HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorkerLaws.ExecutionAuthority.Launch
import HydraFoundationProof.WP
import HydraFoundationProof.Mutex

/-! The optional prelaunch check runs between two locked reads.
A later claim can still be refused. -/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP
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
    ((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock c).state = ⟨rows, u⟩ ∧
    findExact rows h = some (i, row) ∧ row.phase = .pending

/-- Every posted start with a configured check passed that check on this
handle, after a current observation and before the second locked read. -/
public theorem Handoff.checked
    (posted : (worker.withLaunchCheck check).Handoff h s u v t) :
    ∃ a b c, worker.Probed h s a b ∧ check h b = .ok true c ∧ worker.Rechecked h c u := by
  obtain ⟨rows, i, row, _, _, ⟨z, c, verified, ready, cached⟩, exact, pending, _⟩ := posted
  simp only [checkFreshLaunch, withLaunchCheck] at ready
  obtain ⟨first, a, initial, rest⟩ := eio_bind_ok ready
  split at rest
  · subst first
    obtain ⟨d, b, current, rest⟩ := eio_bind_ok rest
    split at rest
    · subst d
      exact ⟨a, b, c, ⟨z, verified, initial, current⟩, rest, rows, i, row, cached, exact, pending⟩
    · cases (eio_pure_ok rest).1
  · cases (eio_pure_ok rest).1

/-- After the current observation, an error in the callback propagates
from Start before the worker can try its fresh claim. -/
public theorem Probed.failed {error : IO.Error}
    (probe : worker.Probed h s a b) (bad : check h b = .error error t) :
    (worker.withLaunchCheck check).start h s = .error error t := by
  obtain ⟨z, verified, initial, current⟩ := probe
  have hver : (worker.withLaunchCheck check).verify = worker.verify := rfl
  rw [← hver] at verified
  unfold start
  rw [EIO.bind_of_ok _ verified]
  dsimp only [checkFreshLaunch, withLaunchCheck]
  refine EIO.bind_of_error _ ?_
  rw [EIO.bind_of_ok _ initial]
  simp only [↓reduceIte]
  rw [EIO.bind_of_ok _ current]
  simp only [↓reduceIte]
  simpa using bad

end Hydra.Agent.ExecutionAuthority.Worker
