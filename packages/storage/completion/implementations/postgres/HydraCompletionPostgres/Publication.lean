module

public import HydraCompletionApi.Reserved

/-! Inputs to the publication checkpoint. The trusted delivery adapter
opts into the private constructor to connect its verified retention path.
Ordinary imports can inspect an authorization but cannot issue one or
change a read into a commit. No database handle crosses this boundary. -/

namespace Hydra.Completion.Postgres.Publication

/-- The exact original success and its intended receiving policy. -/
public structure Target where
  /-- Protected history observed by the completion reader. -/
  lineage : LedgerLineage
  /-- Generation that resolved. -/
  key : Key
  /-- Original winning proposal and assignment. -/
  dispatch : GrantRecovery.Dispatch UInt64 UInt64 String
  /-- Canonical terminal success bytes. -/
  result : ByteArray
  /-- Deployment-selected receiving policy. -/
  destination : String

/-- The retained reference verified for this one target. -/
public structure Link where
  /-- Success and receiving policy checked before preparing retention. -/
  target : Target
  /-- Canonical reference returned after checking the prepared root. -/
  reference : ByteArray

private opaque representation (α : Type) : Σ carrier : Type, α ≃ carrier := ⟨α, Equiv.refl _⟩

/-- Permission to submit exactly this kind of checkpoint input. -/
public def Authorization (α : Type) := (representation α).1

private def authorize {α : Type} (value : α) : Authorization α := (representation α).2 value

/-- Inspect the fixed input without granting permission for another. -/
public def Authorization.input {α : Type} (authorization : Authorization α) : α :=
  (representation α).2.symm authorization

end Hydra.Completion.Postgres.Publication
