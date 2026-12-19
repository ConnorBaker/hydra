module

public import HydraDeliveryFiles.NamedDelivery.Command
public import HydraDeliveryFiles.NamedDelivery.Acknowledgement
public import HydraDeliveryFiles.NamedDelivery.Files
import all HydraDeliveryFiles.NamedDelivery.Acknowledgement
import HydraFoundationProof.WP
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

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

/-- A pending entry can count as confirmed only after the delivery
session returned and the commit callback succeeded on its exact report. -/
public theorem retry_pending {order : Order} {call : Call} {stage : Publish}
    {commit : Json → IO Unit} {s t : Token} {result : Resolution}
    (ok : retry order none call stage commit s = .ok result t) :
    result = .confirmed ∧ ∃ report u,
      deliver order none call stage s = .ok report u ∧ commit report u = .ok () t := by
  apply Triple.of_ok ok
  simp only [retry]
  vcgen
  · subst_vars; rfl
  · subst_vars; rename_i u hdel _ _ hcom; exact ⟨report, u, hdel, hcom⟩

end

end Hydra.Controller.NamedDelivery.Command
