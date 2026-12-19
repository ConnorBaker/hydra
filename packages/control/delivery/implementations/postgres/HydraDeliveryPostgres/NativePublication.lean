module

public import HydraDeliveryNix.NativePublication
public import HydraCompletionPostgres.Evidence
import HydraCompletionPostgres.Publication

/-! Bridge verified native publications to the pinned PostgreSQL
`PublicationAuthority` capability. Callers holding only `Pool` or
`ManagedPool` cannot open, read or commit publications here. -/

namespace Hydra.Controller.NativePublication.Postgres

open Hydra.Completion
open Hydra.Completion.Postgres.Evidence (PublicationAuthority)
open Hydra.Completion.Postgres.Publication (Target)

private def target (destination : Destination) (result : Completed) : IO Target := do
  let some lineage := result.lineage
    | throw (IO.userError "native publication requires a pinned completion ledger")
  return ⟨lineage, result.handle.key, result.handle.dispatch, result.receipt.encode, destination.binding⟩

/-- Bind this publication capability to a single destination policy. The operator
must give each ledger its own authority namespace in any shared root directory.
Historical success and a committed link do not imply a live GC root. -/
public def openJournal (authority : PublicationAuthority) (destination : Destination) : IO Journal := do
  let lineage ← authority.openPublication destination.binding
  let read := fun result => do
    authority.readPublication (← target destination result)
  -- Only the private journal callback receives a verified reference.
  let commit := fun result reference => do
    authority.commitPublication ⟨← target destination result, reference⟩
  return Journal.openAdapter lineage read commit (some destination.binding)

end Hydra.Controller.NativePublication.Postgres
