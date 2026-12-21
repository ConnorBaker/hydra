module

public import HydraFoundationProof.WP

/-! Shared `EIO` operational bridge lemmas for `HydraWebGatewayLaws`. -/

namespace Hydra.Web.Jobsets.IOBridge

open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Invert `tryCatch x (fun _ => pure none)` returning `.ok (some a) t`. -/
public theorem tryCatch_ok_of_fallback_none {ε α : Type} {x : EIO ε (Option α)} {a : α}
    {s t : World} (h : tryCatch x (fun _ => pure none) s = .ok (some a) t) :
    x s = .ok (some a) t := by
  apply Triple.of_ok h; vcgen <;> grind

/-- Propagate a cleanup error out of `tryFinally` regardless of whether `x` succeeded or failed. -/
public theorem tryFinally_cleanup_err {ε α β : Type} {x : EIO ε α} {cleanup : EIO ε β}
    {s u v : World} {e : ε}
    (hx : (∃ a, x s = .ok a u) ∨ (∃ e', x s = .error e' u)) (hc : cleanup u = .error e v) :
    tryFinally x cleanup s = .error e v := by
  apply Triple.error_of; vcgen
  all_goals rcases hx with ⟨_, hx'⟩ | ⟨_, hx'⟩ <;> simp_all

/-- Characterization of `(do discard x; pure b) s = .ok b t` in `EIO`. -/
public theorem discard_pure_iff {ε α β : Type} {x : EIO ε α} {b : β} {s t : World} :
    ((do discard x; pure b) : EIO ε β) s = .ok b t ↔ ∃ a, x s = .ok a t := by
  rw [EIO.bind_ok_iff]
  exact ⟨fun ⟨_, _, hd, hp⟩ => EIO.discard_ok ((EIO.pure_ok hp).2 ▸ hd),
    fun ⟨a, hx⟩ => ⟨(), t, EIO.discard_ok_iff.mpr ⟨a, hx⟩, EIO.pure_eq _ _⟩⟩

/-- Characterization of `(do discard x; pure b) s = .error e t` in `EIO`. -/
public theorem discard_pure_error_iff {ε α β : Type} {x : EIO ε α} {b : β} {e : ε} {s t : World} :
    ((do discard x; pure b) : EIO ε β) s = .error e t ↔ x s = .error e t := by
  refine ⟨fun h => ?_, fun hx => EIO.bind_of_error _ (EIO.bind_of_error _ hx)⟩
  rcases EIO.bind_error h with h1 | ⟨_, _, _, hp⟩
  · exact (EIO.bind_error h1).elim id fun ⟨_, _, _, hp⟩ => (EIO.pure_error_absurd hp).elim
  · exact (EIO.pure_error_absurd hp).elim

end

/-- Commute a succeeding prefix out of `tryFinally (f >>= k) cleanup`. -/
public theorem tryFinally_bind_ok {ε α β γ : Type} {f : EIO ε α} {a : α} {s t : World}
    (k : α → EIO ε β) (cleanup : EIO ε γ) (h : f s = .ok a t) :
    tryFinally (f >>= k) cleanup s = tryFinally (k a) cleanup t := by
  have hb := EIO.bind_of_ok k h
  cases hk : k a t with
  | ok b u => cases hc : cleanup u with
    | ok _ v => exact (EIO.tryFinally_ok_of (hb.trans hk) hc).trans (EIO.tryFinally_ok_of hk hc).symm
    | error e v => exact (tryFinally_cleanup_err (.inl ⟨b, hb.trans hk⟩) hc).trans (tryFinally_cleanup_err (.inl ⟨b, hk⟩) hc).symm
  | error e u => cases hc : cleanup u with
    | ok _ v => exact (EIO.tryFinally_error_of (hb.trans hk) hc).trans (EIO.tryFinally_error_of hk hc).symm
    | error e' v => exact (tryFinally_cleanup_err (.inr ⟨e, hb.trans hk⟩) hc).trans (tryFinally_cleanup_err (.inr ⟨e, hk⟩) hc).symm

/-- Reduce `(x >>= f) s = .ok none t` in `EIO` when `none` maps to `pure none` and `some` never returns `none`. -/
public theorem option_bind_none_iff {ε α γ : Type} {x : EIO ε (Option α)}
    {f : Option α → EIO ε (Option γ)} {s t : World} (hnone : f none = pure none)
    (hsome : ∀ a u, f (some a) u = .ok none t → False) :
    (x >>= f) s = .ok none t ↔ x s = .ok none t := by
  rw [EIO.bind_ok_iff]
  constructor
  · rintro ⟨_ | a, _, hx, tail⟩
    · rw [hnone] at tail; cases (EIO.pure_ok tail).2; exact hx
    · exact (hsome a _ tail).elim
  · intro h; exact ⟨none, t, h, hnone ▸ EIO.pure_eq _ _⟩

end Hydra.Web.Jobsets.IOBridge
