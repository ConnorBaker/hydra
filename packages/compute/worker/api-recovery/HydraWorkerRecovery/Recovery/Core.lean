module

public import HydraCompletionApi.LaunchRecovery
public import HydraWorkerRecovery.WorkerInstance

/-! Direct launch permission tied to the current worker lifetime. -/

namespace Hydra.Agent.Recovery

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)

-- A private structure constructor alone allows the constructor tactic
-- to supply an arbitrary journal, including a managed retirement method.
public opaque directRepresentation :
    Σ carrier : Type, (String × Journal UInt64 UInt64 String ×
      (WorkerInstance → Key → Dispatch UInt64 UInt64 String → IO Claim)) ≃ carrier :=
  ⟨_, Equiv.refl _⟩

/-- Direct worker operations that exclude managed claims inside the
authority's launch and retirement transactions. -/
@[expose] public def DirectJournal := directRepresentation.1

/-- Retained reservation scope checked by the direct journal. -/
@[expose] public def DirectJournal.scope (direct : DirectJournal) : String :=
  (directRepresentation.2.symm direct).1

/-- Project the ordinary launch methods without managed execution rights. -/
@[expose] public def DirectJournal.journal (direct : DirectJournal) : Journal UInt64 UInt64 String :=
  (directRepresentation.2.symm direct).2.1

/-- Present the worker lifetime at the same cut as permission consumption.
An ordinary direct journal refuses this operation. -/
@[expose] public def DirectJournal.claimAt (direct : DirectJournal) (instanceId : WorkerInstance)
    (key : Key) (dispatch : Dispatch UInt64 UInt64 String) : IO Claim :=
  (directRepresentation.2.symm direct).2.2 instanceId key dispatch

end Hydra.Agent.Recovery
