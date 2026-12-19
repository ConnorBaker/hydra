module

public import HydraAdmission.SweepWake
public import HydraFoundationProof.WP
import all HydraAdmission.SweepWake

namespace Hydra.Controller.SweepWake

open Hydra.WP Std.WP

variable {α : Type} [BEq α]

/-- A failed or missing observation on either side preserves the full delay. -/
public theorem unavailable (previous : Bool) (stamp : Option α) :
    skip previous none stamp = false ∧ skip previous stamp none = false := by
  cases previous <;> cases stamp <;> exact ⟨rfl,rfl⟩

section
set_option experimental.vcgen true

/-- For every input world the actual wait action returns exactly the
policy flag. On a miss its resulting world is that of the supplied delay. -/
public theorem pause_exact (delay : BaseIO Unit) (previous : Bool) (before after : Option α)
    (s : ST.Internal.Void IO.RealWorld) :
    pause delay previous before after s =
      ⟨skip previous before after, if skip previous before after then s else (delay s).state⟩ := by
  apply Triple.BaseIO_of
  unfold pause
  vcgen <;> grind

end

/-- Every finite trace keeps at least half its delays rounded down,
even if every observation spuriously signals new work. -/
public theorem bounded (previous : Bool) (samples : List (Option α × Option α)) :
    2 * skipped previous samples + previous.toNat ≤ samples.length + 1 := by
  induction samples generalizing previous with
  | nil => cases previous <;> simp [skipped, Bool.toNat]
  | cons s rest ih =>
    obtain ⟨before, after⟩ := s
    have tail := ih (skip previous before after)
    simp only [skipped, List.length_cons]
    cases previous
    · cases h : skip false before after <;> rw [h] at tail <;>
        simp [Bool.toNat] at tail ⊢ <;> omega
    · simp [skip, Bool.toNat] at tail ⊢; omega

end Hydra.Controller.SweepWake
