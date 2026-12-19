module

public import HydraCompletionApi.Reserved

/-! Inputs to the native publication checkpoint. Verification of a
retained reference belongs to the delivery adapter, while binding and
committing checkpoints require a `Hydra.Completion.Postgres.Evidence.PublicationAuthority`.
No database handle crosses this boundary. -/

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

end Hydra.Completion.Postgres.Publication
