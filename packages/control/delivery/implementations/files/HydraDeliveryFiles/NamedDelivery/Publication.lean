module

public import HydraDelivery.NamedDelivery.Publication
import HydraDeliveryFiles.NamedDelivery.Files

namespace Hydra.Controller.NamedDelivery.Publication

open Lean Store

/-- Read the protected first event at an independently provisioned path.
Use one immutable file per occurrence and receiver, with no writable aliases.
Opening a callback and authenticating its peer are deployment operations. -/
public def fromFile (path : System.FilePath) (call : Call) : Reader :=
  reader (fun _ => do
    if ← Command.regular path then return some (← Command.readExact path)
    return none) call

end Hydra.Controller.NamedDelivery.Publication
