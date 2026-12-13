module

public import HydraCompletionApi.Reserved
public import Lean.Data.Json

/-! A named-capacity authority binds each grant to its exact demand and work.
The current capacity observation informs planning. Every fresh grant still
checks all dimensions at its committing authority. -/

namespace Hydra.Completion.ResourceReservation

open Lean (Json FromJson ToJson fromJson? toJson)

/-- A limit on one named resource in this scope. -/
public structure Limit where
  /-- The stable resource identifier. -/
  name : String
  /-- The maximum simultaneous charge. -/
  maximum : Nat
  deriving DecidableEq, FromJson, ToJson

/-- An allocation's demand in one named resource. -/
public structure Charge where
  /-- The resource that receives this demand. -/
  name : String
  /-- The exact nonnegative number of units requested. -/
  units : Nat
  deriving DecidableEq, FromJson, ToJson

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
  deriving DecidableEq, FromJson, ToJson

/-- Encode a deterministic proposal descriptor for the existing exact
grant and caller-journal ports. Names are unique within one demand. -/
public def Binding.encode (binding : Binding) : Except String String := do
  unless binding.demand.all (fun charge => !charge.name.trimAscii.isEmpty) &&
      (binding.demand.toList.map (·.name)).eraseDups.length == binding.demand.size do
    throw "resource demand requires distinct nonblank names"
  let ordered := binding.demand.qsort (fun left right => left.name < right.name)
  return (toJson { binding with demand := ordered }).compress

/-- Recover work and demand from an exact recorded proposal descriptor. -/
public def Binding.decode (encoded : String) : Except String Binding := do
  let binding : Binding ← Json.parse encoded >>= fromJson?
  unless (← binding.encode) == encoded do throw "noncanonical resource reservation binding"
  return binding

/-- One authority for a shared set of named capacities. -/
public structure Store where
  /-- Exact grant, dispatch, and settlement operations. Grant descriptors
  use `Binding.encode`. Each fresh grant checks all declared limits at commit. -/
  authority : ReservedStore
  /-- Every configured resource and its charged load from one committed read. -/
  capacity : IO (Array Load)
  /-- Observe the generation's winning assignment and original work only
  while the supplied exact grant is still charged. This single snapshot
  includes a winner that has already resolved or settled. A missing result
  conveys no evidence of replacement or permission to act. -/
  winnerWhileHeld : Key → GrantRecovery.Dispatch UInt64 UInt64 String →
    IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String))

end Hydra.Completion.ResourceReservation
