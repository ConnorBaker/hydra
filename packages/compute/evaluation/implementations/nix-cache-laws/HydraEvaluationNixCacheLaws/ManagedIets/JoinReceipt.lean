module

public import HydraEvaluationNixCache.ManagedIets.JoinReceipt
public import HydraEvaluation.IetsJournal.Reader
public import HydraEvaluation.ManagedIets.Descriptor
public import HydraEvaluationApi.JournalAuthority
import HydraFoundationProof.WP
import all HydraEvaluationNixCache.ManagedIets.JoinReceipt

namespace Hydra.Evaluator.ManagedIets.JoinReceipt

open Lean (Json toJson)
open Hydra.WP

section
set_option experimental.vcgen true

/-- Every positive observation reads the canonical bytes from the address
validated for this claim. A missing file cannot justify confirmation. -/
public theorem Claim.confirmed_read {claim : Claim} {directory : System.FilePath}
    {s t : ST.Internal.Void IO.RealWorld}
    (accepted : claim.confirmed directory s = .ok true t) :
    ∃ file, claim.path directory = .ok file ∧ IO.FS.readFile file s = .ok claim.encode t := by
  apply Hydra.WP.Triple.of_ok accepted
  unfold confirmed read?
  vcgen
  all_goals grind

end

end Hydra.Evaluator.ManagedIets.JoinReceipt
