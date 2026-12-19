module

public import HydraStoreApi.NamedReceipt.Handoff

namespace Hydra.Store.NamedReceipt.Receiver

/-- Validate the returned closure and canonical reference using the
expected remote directory. The caller authenticates the peer separately. -/
public def checkReport (claim : Claim) (directory : String) (json : Lean.Json) :
    Except String String := do
  return (← Handoff.checkBound claim directory claim.destination json).reference

end Hydra.Store.NamedReceipt.Receiver
