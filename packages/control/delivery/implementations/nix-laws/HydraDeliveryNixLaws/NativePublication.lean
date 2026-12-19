module

public import HydraDeliveryNix.NativePublication
import all HydraDeliveryNix.NativePublication

namespace Hydra.Controller.NativePublication

open Hydra.Store

/-- The observation checked the exact root path, NAR hash and size. -/
public theorem Current.exactRoot {destination : Destination} {result : Completed}
    (current : Current destination result) :
    current.retained.observation.roots = #[result.receipt.result.artifact] :=
  ((box (Checked destination result)).get current).exactRoot

/-- For a version 2 worker receipt the live observation has the committed
closure digest. Identifying tables requires collision freedom on this pair. -/
public theorem Current.closure_digest {destination : Destination} {result : Completed}
    (current : Current destination result) {digest : String}
    (recorded : result.receipt.closureSha256? = some digest) :
    digest = PublicationEvidence.closureSha256 current.retained.observation.table := by
  have matched := ((box (Checked destination result)).get current).exactClosure
  rw [recorded, Option.all_some, beq_iff_eq] at matched
  exact matched

end Hydra.Controller.NativePublication
