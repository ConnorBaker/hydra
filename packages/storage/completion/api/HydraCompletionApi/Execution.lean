module

public import HydraCompletionApi.Store

namespace Hydra.Completion

/-- The operations a runner uses after assignment, parameterized over the
effect monad `m`. The backend determines which current dispatches are
available to run. A report can race with a change in authority, so committing
a decision requires a guarded operation. -/
public structure ExecutionM (m : Type → Type) (OperationId Claimant Descriptor : Type)
    (Decision : Type := Outcome) where
  /-- Observe the current dispatch available to this runner, if any. -/
  dispatch : Key → m (Option (GrantRecovery.Dispatch OperationId Claimant Descriptor))
  /-- Propose or replay a decision under the recorded claimant and assignment.
  An effect failure can leave the decision uncertain. -/
  resolve : Key → Claimant → Authorized.Assignment → Decision → m Authorized.ResolveResult

/-- IO-specialized runner execution interface. -/
public abbrev Execution (OperationId Claimant Descriptor : Type) (Decision : Type := Outcome) :=
  ExecutionM IO OperationId Claimant Descriptor Decision

/-- Use dispatch and guarded resolution without changing the decision type. -/
public def RecoverableStore.execution
    (store : RecoverableStore OperationId Claimant Descriptor Decision) :
    Execution OperationId Claimant Descriptor Decision :=
  ⟨store.dispatch, store.resolve⟩

end Hydra.Completion
