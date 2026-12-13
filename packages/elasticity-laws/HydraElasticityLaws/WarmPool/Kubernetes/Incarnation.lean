module

public import HydraElasticityLaws.WarmPool.Incarnation
public import HydraElasticity.WarmPool.Kubernetes
import Std.Data.String.ToNat

/-! Marker turnover for the actual template update. The deployment UID
is fixed. Relating each observed patch or status-only change to this
transition table is a control-plane obligation. -/

namespace Hydra.Controller.WarmPool.Kubernetes

/-- The pre-update generation is recoverable from the activation label. -/
public theorem activation_injective : Function.Injective activationRevision := by
  intro a b eq
  unfold activationRevision at eq
  exact Nat.repr_injective ((String.append_right_inj _).mp eq)

/-- In an acknowledged zero-to-one write the marker expected from the
previous generation must pass inspection as an older generation. The
acknowledged generation therefore increased strictly. -/
public theorem acknowledged_advance {before after : Nat} {old ack : Option String}
    (inspected : ack = none ∨ ∃ g, g < after ∧ ack = some (activationRevision g))
    (matching : ack = nextActivation old false true (activationRevision before)) :
    before < after := by
  change ack = some (activationRevision before) at matching
  rcases inspected with absent | ⟨g, earlier, marker⟩
  · rw [absent] at matching
    contradiction
  · rw [activation_injective (Option.some.inj (matching.symm.trans marker))]
    exact earlier

/-- One pinned deployment begins unlabeled or marked by a prior generation.
The generation is monotone and strictly advances at each activation.
Only transitions from zero to one use a generation-derived revision.
Other writes and observations preserve the template marker. -/
public theorem activation_rotates (wanted : Nat → Bool) (generation : Nat → Nat)
    (tag : Nat → Option String) (last : Nat)
    (initial : tag 0 = none ∨ ∃ g, g < generation 0 ∧ tag 0 = some (activationRevision g))
    (ordered : Monotone generation)
    (advance : ∀ i, i < last → wanted i = false → wanted (i + 1) = true →
      generation i < generation (i + 1))
    (writes : ∀ i, i < last → tag (i + 1) =
      nextActivation (tag i) (wanted i) (wanted (i + 1)) (activationRevision (generation i))) :
    Incarnation.Rotates wanted tag last := by
  have previous : ∀ i, i ≤ last →
      tag i = none ∨ ∃ g, g < generation i ∧ tag i = some (activationRevision g) := by
    intro i
    induction i with
    | zero => exact fun _ => initial
    | succ i ih =>
      intro bound
      rw [writes i bound, nextActivation]
      split
      · rename_i raised
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at raised
        exact .inr ⟨_, advance i bound raised.2 raised.1, rfl⟩
      · rcases ih (by omega) with missing | ⟨g, prior, marker⟩
        · exact .inl missing
        · exact .inr ⟨g, prior.trans_le (ordered (Nat.le_succ i)), marker⟩
  intro i bound up
  rw [writes i bound, nextActivation, up]
  cases live : wanted i with
  | true => exact .inl ⟨rfl, rfl⟩
  | false =>
    right
    intro j earlier eq
    change some (activationRevision (generation i)) = tag j at eq
    rcases previous j (by omega) with missing | ⟨g, prior, marker⟩
    · rw [missing] at eq
      contradiction
    · have same := activation_injective (Option.some.inj (eq.trans marker))
      exact (Nat.ne_of_lt (prior.trans_le (ordered earlier))) same.symm

end Hydra.Controller.WarmPool.Kubernetes
