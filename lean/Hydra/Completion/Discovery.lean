module

public import Hydra.Denotation.DispatchDiscovery
public import Init.System.IO

namespace Hydra.Completion

/-- Discover currently granted work in the scope configured for this handle.
The observation can be repeated after losing every delivery hint. -/
public structure DispatchDiscovery where
  /-- Return each eligible generation once, in any order, at one committed
  state during the read. The result's list must satisfy `DispatchDiscovery.Observes`
  for the configured scope at that state. Propagate a failed read through
  `IO`. A subsequent lookup can find a replacement dispatch or find that the
  generation has since become ineligible. -/
  observe : IO (Array Key)

end Hydra.Completion
