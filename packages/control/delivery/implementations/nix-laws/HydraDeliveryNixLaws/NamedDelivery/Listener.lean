module

public import HydraDeliveryLaws.Protocol.NamedDelivery
public import HydraDeliveryFiles.NamedDelivery.Command
public import HydraDeliveryFilesLaws.NamedDelivery.Command
public import HydraDeliveryNix.Store.NamedReceipt.Receiver
public import HydraDeliveryNix.NamedDelivery.Publication.Managed
public import HydraDeliveryNix.NativePublication
public import HydraFoundationProof.WP
import all HydraDelivery.NamedDelivery
import all HydraDeliveryFiles.NamedDelivery.Command
import all HydraDeliveryNix.Store.NamedReceipt.Receiver
import all HydraDeliveryNix.NamedDelivery.Publication.Managed
import all HydraDeliveryNix.NativePublication
import all HydraStoreNixLaws.NamedReceipt

namespace Hydra.Controller.NamedDelivery.Publication.Managed

/-- The authorized root includes path, NAR hash and NAR size. -/
public theorem permits_iff {expected order} :
    permits expected order ↔ ∃ claim, order.check = .ok claim ∧ claim.root = expected := by
  unfold permits; cases order.check <;> simp [Except.toOption, Option.any]

end Hydra.Controller.NamedDelivery.Publication.Managed

namespace Hydra.Controller.NativePublication

open Hydra.Store

/-- The observation checked the exact root path, NAR hash and size. -/
public theorem Current.exactRoot {destination : Destination} {result : Completed}
    (current : Current destination result) :
    current.retained.observation.roots = #[result.receipt.result.artifact] :=
  ((box (Checked destination result)).unwrap current).exactRoot

end Hydra.Controller.NativePublication
