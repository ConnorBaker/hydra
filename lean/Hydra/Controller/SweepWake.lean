module

public import Init.System.ST
import all Init.System.ST

/-! Optional coalesced hints between serial polling passes. A hint can only
remove a delay. No requests, cursors or decisions travel through this interface. -/

namespace Hydra.Controller.SweepWake

variable {α : Type} [BEq α]

/-- Only samples the comparator distinguishes can skip a delay, and
the pass immediately following any shortcut must keep its delay. -/
@[expose] public def skip (previous : Bool) (before after : Option α) : Bool :=
  match previous, before, after with
  | false, some a, some b => a != b
  | _, _, _ => false

/-- A failed or missing observation on either side preserves the full delay. -/
public theorem unavailable (previous : Bool) (stamp : Option α) :
    skip previous none stamp = false ∧ skip previous stamp none = false := by
  cases previous <;> cases stamp <;> exact ⟨rfl,rfl⟩

/-- Return the next cooldown flag after applying a delay to this pass.
The result only affects the wait, never the contents of the next pass. -/
@[expose] public def pause (delay : BaseIO Unit) (previous : Bool)
    (before after : Option α) : BaseIO Bool := do
  let bypass := skip previous before after
  unless bypass do delay
  return bypass

/-- For every input world the actual wait action returns exactly the
policy flag. On a miss its resulting world is that of the supplied delay. -/
public theorem pause_exact (delay : BaseIO Unit) (previous : Bool) (before after : Option α)
    (s : ST.Internal.Void IO.RealWorld) :
    pause delay previous before after s =
      ⟨skip previous before after, if skip previous before after then s else (delay s).state⟩ := by
  unfold pause
  cases skip previous before after
  · change ST.bind delay (fun _ => ST.pure false) s = _
    unfold ST.bind
    cases delay s
    rfl
  · rfl

/-- Count omitted delays over the observed pass boundaries. -/
@[expose] public def skipped (previous : Bool) : List (Option α × Option α) → Nat
  | [] => 0
  | (before, after) :: rest =>
    let bypass := skip previous before after
    bypass.toNat + skipped bypass rest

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

/-- Use one instance per serial driver. Arm before observing the inventory.
At the normal wait boundary call wait once, including after a failed pass. -/
public structure Gate where
  /-- Remember the pass's first observation. -/
  arm : BaseIO Unit
  /-- Apply the supplied delay unless this pass consumed a hint. -/
  wait : BaseIO Unit → BaseIO Unit

/-- Ordinary polling, with no additional observations. -/
public def disabled : Gate := ⟨pure (), id⟩

/-- A bounded, observational callback is required. Failure means no hint.
A change after the last sample cannot interrupt an already started sleep.
An immediate repeat neither samples the source nor omits another delay. -/
public def watch (sample : IO α) : BaseIO Gate := do
  let read : BaseIO (Option α) := do return (← sample.toBaseIO).toOption
  let previous ← IO.mkRef false
  let baseline ← IO.mkRef (none : Option (Option α))
  let arm := do
    unless (← previous.get) || (← baseline.get).isSome do
      baseline.set (some (← read))
  let wait := fun (delay : BaseIO Unit) => do
    let before := (← baseline.swap none).join
    let after ← if before.isSome then read else pure none
    previous.set (← pause delay (← previous.get) before after)
  return ⟨arm, wait⟩

/-- Observe the modification stamp of a local registration file. A
coarse timestamp, unrelated writer or replacement can hide or invent hints.
Durable reads, validation and the ordinary polling cycle remain necessary. -/
public def file (path : System.FilePath) : BaseIO Gate :=
  watch (do return (← path.metadata).modified)

end Hydra.Controller.SweepWake
