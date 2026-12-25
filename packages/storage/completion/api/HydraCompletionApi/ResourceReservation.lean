module

public import HydraCompletionApi.Reserved

/-! A named-capacity authority binds each grant to its exact demand and work.
The current capacity observation informs planning. Every fresh grant still
checks all dimensions at its committing authority. -/

namespace Hydra.Completion.ResourceReservation

/-- A limit on one named resource in this scope. -/
public structure Limit where
  /-- The stable resource identifier. -/
  name : String
  /-- The maximum simultaneous charge. -/
  maximum : Nat
  deriving DecidableEq

/-- An allocation's demand in one named resource. -/
public structure Charge where
  /-- The resource that receives this demand. -/
  name : String
  /-- The exact nonnegative number of units requested. -/
  units : Nat
  deriving DecidableEq

/-- The named capacity and currently charged load in an authority observation. -/
public structure Load where
  /-- The resource observed by the writer. -/
  name : String
  /-- Its configured capacity. -/
  limit : Nat
  /-- The combined charge from all its unsettled allocations. -/
  held : Nat
  deriving DecidableEq, Repr

/-- The exact work and named resource demands bound by one grant operation. -/
public structure Binding where
  /-- The original work descriptor consumed by the dispatch adapter. -/
  work : String
  /-- The resource demand, independent of the supplied row order. -/
  demand : Array Charge
  deriving DecidableEq

/-- One authority for a shared set of named capacities, parameterized over the
effect monad `m` and the five type parameters of `ReservedStoreM`. -/
public structure StoreM (m : Type → Type) (OperationId : Type := UInt64)
    (Claimant : Type := UInt64) (Descriptor : Type := String)
    (Decision : Type := Outcome) (Read : Type := Observation) where
  /-- Exact grant, dispatch, and settlement operations. Grant descriptors
  bind the work and demand. Each fresh grant checks all limits at commit. -/
  authority : ReservedStoreM m OperationId Claimant Descriptor Decision Read
  /-- Every configured resource and its charged load from one committed read. -/
  capacity : m (Array Load)
  /-- Observe the generation's winning assignment and original work only
  while the supplied exact grant is still charged. This single snapshot
  includes a winner that has already resolved or settled. A missing result
  conveys no evidence of replacement or permission to act. -/
  winnerWhileHeld : Key → GrantRecovery.Dispatch OperationId Claimant Descriptor →
    m (Option (GrantRecovery.Dispatch OperationId Claimant Descriptor))

/-- IO-specialized named-capacity store over any `ReservedStore` decision/read pair. -/
public abbrev StoreWith (OperationId : Type := UInt64) (Claimant : Type := UInt64)
    (Descriptor : Type := String) (Decision : Type := Outcome) (Read : Type := Observation) :=
  StoreM IO OperationId Claimant Descriptor Decision Read

/-- Default status-only named-capacity store. -/
public abbrev Store := StoreWith

/-- Named-capacity store retaining exact success evidence references. -/
public abbrev EvidenceStore (OperationId : Type := UInt64) (Claimant : Type := UInt64)
    (Descriptor : Type := String) (Reference : Type := ByteArray) :=
  StoreWith OperationId Claimant Descriptor (Evidenced.Decision Reference)
    (Evidenced.Observation Reference)

end Hydra.Completion.ResourceReservation
