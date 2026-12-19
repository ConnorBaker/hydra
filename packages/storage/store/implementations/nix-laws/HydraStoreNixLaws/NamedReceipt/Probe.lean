module

public import HydraStore.NamedReceipt.Probe
public import HydraStoreApi.NamedReceipt.Report
import all HydraStore.Retention
import HydraFoundationProof.WP
import all HydraStore.NamedReceipt.Probe

namespace Hydra.Store.NamedReceipt.Receiver

open Retention
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- A successful probe requests staging only when no reference was
supplied. Every positive report encodes the actual result of observe,
using precisely the caller's reference when known. -/
public theorem probe_returns {claim : Claim} {registry : Registry} {known : Option String}
    {s t : ST.Internal.Void IO.RealWorld} {reply}
    (ok : probe claim registry known s = .ok reply t) :
    (reply = none ∧ known = none) ∨
      ∃ ref u result report, known.all (· == ref) = true ∧
        observe claim registry ref u = .ok result t ∧
        encode result.retained = .ok report ∧ reply = some report := by
  apply Triple.of_ok ok
  unfold probe
  vcgen
  all_goals grind

end

end Hydra.Store.NamedReceipt.Receiver
