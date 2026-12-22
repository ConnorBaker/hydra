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
private theorem tryFinally_cleanup_err {ε α β : Type} {x : EIO ε α} {cleanup : EIO ε β}
    {s u v : World} {e : ε}
    (hx : (∃ a, x s = .ok a u) ∨ (∃ e', x s = .error e' u)) (hc : cleanup u = .error e v) :
    tryFinally x cleanup s = .error e v := by
  apply Triple.error_of; vcgen
  all_goals rcases hx with ⟨_, hx'⟩ | ⟨_, hx'⟩ <;> simp_all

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

end Hydra.Web.Jobsets.IOBridge
