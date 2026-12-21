module

public import HydraDeliveryFiles.NamedDelivery.Command
public import HydraDeliveryFiles.NamedDelivery.Acknowledgement
public import HydraDeliveryFiles.NamedDelivery.Files
import all HydraDeliveryFiles.NamedDelivery.Acknowledgement
public import HydraFoundationProof.WP
import all HydraDeliveryFiles.NamedDelivery.Command

namespace Hydra.Controller.NamedDelivery.Command

open Lean Store
open Hydra.WP Std.WP

/-- Checking a valid saved confirmation skips all three callbacks. -/
public theorem retry_saved (order : Order) (call : Call) (stage : Publish)
    (commit : Json → IO Unit) {report : Json} {reference : String}
    (valid : order.checkReport report = .ok reference) :
    retry order (some report) call stage commit = pure .skipped := by
  simp only [retry, valid]

section
set_option experimental.vcgen true

end

end Hydra.Controller.NamedDelivery.Command
