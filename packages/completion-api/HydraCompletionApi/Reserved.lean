module

public import HydraCompletionApi.ReservedGrant
public import HydraCompletionApi.Execution

namespace Hydra.Completion

/-- The history to which a reservation handle is bound. A reopened handle
can share this identity only while it serves the same protected history.
Verifying the handle alone cannot authorize a later effect. -/
public structure LedgerLineage where
  /-- The reservation namespace in this authority. -/
  domain : String
  /-- The stable identity of this instance of that namespace. -/
  identity : String
  /-- Refuse an observation if the handle now reaches another history. -/
  verify : IO Unit

/-- Completion and dispatch in one configured pool in which each accepted
grant holds one slot. The calling protocol authenticates claimants and
settlement of physical attempts. Each fresh grant has one implicit allocation
identity given by its generation and operation. The allocation remains held
through takeover or a completion decision until that exact attempt settles. -/
public structure ReservedStore (OperationId : Type := UInt64) (Claimant : Type := UInt64)
    (Descriptor : Type := String) (Decision : Type := Outcome) (Read : Type := Observation) where
  /-- Establish a logical generation, without acquiring capacity. -/
  reserve : Key → IO Unit
  /-- Replay historical decisions before consulting the quota. A capacity
  refusal leaves the operation fresh. A comparison that runs has a durable
  receipt. A successful comparison installs its hold and dispatch together. -/
  grant : Key → OperationId → GrantRecovery.Request Claimant Descriptor → IO ReservedGrant.Result
  /-- Observe an original grant receipt in this authority's committed history.
  Check the claimant and the exact original request without making a grant
  comparison or acquiring a hold. `none` means no record was visible during
  the read. An outstanding submission may still record a receipt later. -/
  lookupGrantReceipt : Key → OperationId → GrantRecovery.Request Claimant Descriptor →
    IO (Option GrantRecovery.Result)
  /-- Observe a pending dispatch while its exact assignment holds a slot. -/
  dispatch : Key → IO (Option (GrantRecovery.Dispatch OperationId Claimant Descriptor))
  /-- Observe each pending generation whose current assignment holds a slot,
  once per key, from one committed snapshot. -/
  discover : IO (Array Key)
  /-- Observe the committed assignment and completion entry for a generation.
  The assignment stays visible after settlement so a planner can supply the
  expected stamp when proposing a successor. The grant checks it again. -/
  authority : Key → IO Authorized.Entry
  /-- Propose or replay a terminal decision through the current authority. -/
  resolve : Key → Claimant → Authorized.Assignment → Decision → IO Authorized.ResolveResult
  /-- Read committed completion publicly. -/
  read : Key → IO Read
  /-- Settle one physical attempt. Return whether a held slot was released.
  An exact repeat leaves the pool unchanged. -/
  release : Key → Authorized.Assignment → IO Bool
  /-- Read all held slots from one committed snapshot, including assignments
  that have been replaced or whose generation has resolved. -/
  held : IO (Array (Key × Authorized.Assignment))
  /-- Optional stable handle identity shared with the launch journal. When
  present the adapter rechecks it in each operation's own transaction. -/
  lineage : Option LedgerLineage := none

/-- Run the held-filtered dispatch and guarded resolution through the common
execution interface. Physical settlement remains a separate operation. -/
public def ReservedStore.execution (store : ReservedStore OperationId Claimant Descriptor Decision Read) :
    Execution OperationId Claimant Descriptor Decision :=
  ⟨store.dispatch, store.resolve⟩

end Hydra.Completion
