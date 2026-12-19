module

public import HydraDeliveryPostgres.NamedDelivery.Journal.Read
public import HydraStore.NamedReceipt.Handoff

/-! Explicit local handoff after a shared confirmation. A caller with independent
release consent supplies both protected stores. A journal reader alone cannot
retire a worker root. -/

namespace Hydra.Controller.NamedDelivery.Postgres.Journal

open Lean Store Store.Retention Store.NamedReceipt

/-- Pin the exact issue, the operation whose lifetime the caller controls and
the receiving reference accepted for this handoff. -/
public structure ReleasePin where
  /-- Original protected issuance, compared by its journal encoding. -/
  issue : Issuance.Stored
  /-- Independently authorized source operation. -/
  source : Handle
  /-- Accepted first receiving reference. -/
  reference : String

/-- Reopen the pinned history and verify the current receiver locally.
Keep only its shared per-key lock across source retirement. All releasers
must cooperate. The caller covers every holder of this source and preserves
both registry identities. Retrying can complete an interrupted release. -/
public def releaseSource (j : Journal) (scope : Scope) (pin : ReleasePin)
    (receiver : Registry) (authority : ReleaseAuthority) : IO Unit := do
  let some state ← j.load scope | throw (IO.userError "missing publication reservation")
  let some first := state.first | throw (IO.userError "pending publication")
  let order := state.event.order
  let .ok claim := order.check | throw (IO.userError "invalid publication order")
  unless (toJson state.event).compress == (toJson pin.issue).compress &&
      claim.source == pin.source && receiver.directory.toString == order.directory &&
      receiver.destination == claim.destination && claim.source.directory != order.directory do
    throw (IO.userError "wrong publication handoff")
  let .ok reference := order.checkReport first | throw (IO.userError "invalid publication report")
  unless reference == pin.reference do throw (IO.userError "wrong publication reference")
  let result ← Handoff.recheck claim receiver first
  receiver.withUse claim.key result.retained do
    unless ← authority.release pin.source do throw (IO.userError "unknown publication source")

end Hydra.Controller.NamedDelivery.Postgres.Journal
