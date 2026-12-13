module

public import HydraCompletionApi.Delivery
import all HydraCompletionApi.Delivery

/-!
# Recovery after an uncertain effect

Consider either interruption after the obligation commits and before its first
send, or interruption after an effect succeeds and before its acknowledgement
commits. The sender reconstructs the same pending obligation in both cases.
If each successful resend applies a fresh effect and the sender can only
observe its recovered queue, reconciling the obligation requires incompatible
actions in the two cases. A receiver can change these premises by making
resends idempotent or exposing recoverable evidence of the effect.
-/

namespace Hydra.Delivery

/-- A committed, unacknowledged occurrence remains pending. No replay policy using only the
reconstructed queue and occurrence identity can add exactly enough non-idempotent effects
when either zero or one effect could already have happened without an acknowledgement. -/
public theorem no_exactly_once_from_recovered_pending {Event : Type u} (journal : Journal Event)
    (event : Event) (unacknowledged : event ∉ journal.acknowledged) :
    let committed := journal.record {event}
    event ∈ committed.recover.pending ∧
      ¬ ∃ furtherEffects : Queue Event → Event → Nat,
        ∀ priorEffects ≤ 1, priorEffects + furtherEffects committed.recover event = 1 := by
  dsimp only
  constructor
  · exact ⟨Or.inr (Set.mem_singleton event), unacknowledged⟩
  · rintro ⟨furtherEffects, exactlyOnce⟩
    have beforeSend := exactlyOnce 0 (by decide)
    have afterEffect := exactlyOnce 1 (by decide)
    omega

end Hydra.Delivery
