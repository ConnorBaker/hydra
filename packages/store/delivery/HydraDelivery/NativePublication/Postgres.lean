module

public import HydraDelivery.NativePublication
public import HydraCompletion.Postgres.Evidence
import all HydraDelivery.NativePublication
import all HydraCompletion.Postgres.Publication

/-! Bridge verified native publications to the pinned PostgreSQL pool.
Only this trusted adapter issues checkpoint inputs for its journal. -/

namespace Hydra.Controller.NativePublication.Postgres

open Hydra.Completion
open Hydra.Completion.Postgres.Evidence (Pool)
open Hydra.Completion.Postgres.Publication (Target)

private def target (destination : Destination) (result : Completed) : IO Target := do
  let some lineage := ((box Success).get result).lineage
    | throw (IO.userError "native publication requires a pinned completion ledger")
  return ⟨lineage, result.handle.key, result.handle.dispatch, result.receipt.encode, destination.binding⟩

/-- Bind this pool to a single destination policy. The operator must give
each ledger its own authority namespace in any shared root directory.
Historical success and a committed link do not imply a live GC root. -/
public def openJournal (pool : Pool) (destination : Destination) : IO Journal := do
  let lineage ← pool.openPublication (Hydra.Completion.Postgres.Publication.authorize destination.binding)
  let read := fun result => do
    pool.readPublication (Hydra.Completion.Postgres.Publication.authorize (← target destination result))
  -- Only the private journal callback receives a verified reference.
  let commit := fun result reference => do
    pool.commitPublication (Hydra.Completion.Postgres.Publication.authorize ⟨← target destination result, reference⟩)
  return Journal.openAdapter lineage read commit (some destination.binding)

end Hydra.Controller.NativePublication.Postgres
