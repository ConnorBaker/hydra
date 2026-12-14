module

/-! One offered placement carries the original arguments for a future grant.
Decoding a retained offer makes no claim about current eligibility. -/

namespace Hydra.Controller.LiveAdmission

/-- One eligible worker and the original arguments its grant would carry. -/
public structure Placement (OperationId Claimant Descriptor : Type) where
  /-- The alternative's identity within this work item. -/
  id : String
  /-- The worker identity understood by the placement policy. -/
  worker : String
  /-- The operation identity within the logical request generation. Reuse
  this identity only with the exact same grant request. -/
  operation : OperationId
  /-- The principal that can execute a granted placement. -/
  claimant : Claimant
  /-- The immutable description of work for this placement. -/
  descriptor : Descriptor

end Hydra.Controller.LiveAdmission
