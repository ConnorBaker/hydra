module

public import HydraEvaluationNixCache.DerivationPublication.Repair
import all HydraEvaluationNixCache.DerivationPublication.Repair

namespace Hydra.Evaluator.DerivationPublication.Repair

/-- The same decoded fields cannot supply evidence for distinct authorities.
Two independent journals may still contain identical report bytes. -/
public theorem Valid.authority_unique {left right : JournalAuthority.Id} {data : Fields}
    (first : Valid left data) (second : Valid right data) : left = right :=
  Subtype.ext (first.1.symm.trans second.1)

end Hydra.Evaluator.DerivationPublication.Repair
