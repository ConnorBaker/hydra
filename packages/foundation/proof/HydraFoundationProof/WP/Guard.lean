module

public import HydraFoundationProof.WP

/-! Inversion of early refusal in a `do` block. Success both discharges
the test and recovers the rest of the action at the original IO cut. -/
namespace Hydra.WP

public theorem EIO.if_throw_ok {ε α : Type} {p : Prop} [Decidable p] {e : ε} {f : Unit → EIO ε α}
    {a s t} (ok : (if p then (throw e >>= f) else f ()) s = .ok a t) : ¬p ∧ f () s = .ok a t := by
  split at ok
  · exact (EIO.throw_bind_ok_absurd ok).elim
  · exact ⟨by assumption, ok⟩

public theorem EIO.unless_throw_ok {ε α : Type} {p : Prop} [Decidable p] {e : ε} {f : Unit → EIO ε α}
    {a s t} (ok : (if p then f () else (throw e >>= f)) s = .ok a t) : p ∧ f () s = .ok a t := by
  split at ok
  · exact ⟨by assumption, ok⟩
  · exact (EIO.throw_bind_ok_absurd ok).elim

end Hydra.WP
