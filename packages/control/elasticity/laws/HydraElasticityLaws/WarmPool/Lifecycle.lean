module

public import HydraElasticity.WarmPool.Lifecycle
public import HydraSemantics.FencedCell
import all HydraElasticity.WarmPool.Lifecycle

/-! An actuator history for one installation. A written intent and its
acknowledgment are separate transitions. The manager can act during the
pending interval, when the record permits neither a handoff nor another
write. The model assumes the provider presents the retained state at each
comparison. -/

namespace Hydra.Controller.WarmPool.Lifecycle

open Hydra.Agent (WorkerInstance)
open Hydra.Semantics.FencedCell

/-- A replacement's acknowledged write retains its exact receipt. The old
owner's request is refused both before and after that acknowledgment. -/
public theorem stale_after_successor_write
    {before successor after : State} {expected : Version} {current prior : Request}
    {observed : Option WorkerInstance}
    (handoff : TwoPhaseCAS.replace before expected = some successor)
    (reserved : TwoPhaseCAS.beginWrite successor current.before current =
      some (.pending current.before current))
    (written : acknowledge current observed = some after)
    (old : prior.before.owner ≤ expected.owner) :
    TwoPhaseCAS.beginWrite (.pending current.before current) prior.before prior = none ∧
      TwoPhaseCAS.beginWrite after prior.before prior = none ∧
      TwoPhaseCAS.receipt after current =
        some { current.before with
          revision := current.before.revision + 1
          value := { current.before.value with actor := observed } } := by
  have acked : after = TwoPhaseCAS.commit current.before current
      { current.before.value with actor := observed } := by
    unfold acknowledge at written
    split at written <;> simp at written
    exact written.symm
  subst acked
  exact ⟨(TwoPhaseCAS.blocked current.before current prior prior.before expected).2.1,
    TwoPhaseCAS.stale_after_handoff handoff
      (.tail (.single (.reserve reserved)) (.commit _ _ _)) prior old,
    (TwoPhaseCAS.consumed current.before current
      { current.before.value with actor := observed } current).2⟩

end Hydra.Controller.WarmPool.Lifecycle
