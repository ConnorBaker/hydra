module

public import HydraStore.NamedReceipt.Report
import all HydraStore.Retention
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Decide whether one named receiver can request staging. Read the
tombstone, exact binding and managed root name under one registry lock.
An extant root always takes the observation path, even if unreadable. -/

namespace Hydra.Store.NamedReceipt.Receiver

open Retention

/-- A missing binding and a matching preparation without its root can
request staging. A malformed binding, stranded root or read failure cannot.
The caller must preserve the registry and check again before installation. -/
private def lookup (claim : Claim) (registry : Registry) : IO (Option String) := do
  requireKey claim.key
  unless registry.destination == claim.destination do
    throw (IO.userError "wrong destination for this receipt")
  registry.withLock do
    if ← released registry claim.key then
      throw (IO.userError "destination retention has been released")
    let evidence ← absentOr (registry.bindingPath claim.key).symlinkMetadata
    let root ← absentOr (registry.link claim.key 0).symlinkMetadata
    let some info := evidence | do
      if root.isSome then throw (IO.userError "managed root without binding")
      return none
    unless info.type == .file do throw (IO.userError "expected a regular retention binding")
    let some binding ← readBinding registry claim.key
      | throw (IO.userError "retention binding disappeared")
    unless binding.entries == rows claim.table && (← binding.roots) == #[claim.root] do
      throw (IO.userError "retention binding conflicts with the selected output")
    if root.isNone then return none
    let some reference := String.fromUTF8? binding.handle.reference
      | throw (IO.userError "invalid retention reference encoding")
    return some reference

/-- A known reference can only be observed. With no confirmation, only
an explicit staging decision returns none. -/
public def probe (claim : Claim) (registry : Registry) (known : Option String) :
    IO (Option Lean.Json) := do
  let resolve : IO (Option String) := match known with
    | some reference => pure (some reference)
    | none => lookup claim registry
  let some reference ← resolve | return none
  let result ← observe claim registry reference
  return some (← IO.ofExcept (encode result.retained))

/-- A successful probe requests staging only when no reference was
supplied. Every positive report encodes the actual result of observe,
using precisely the caller's reference when known. -/
public theorem probe_returns {claim : Claim} {registry : Registry} {known : Option String}
    {s t : ST.Internal.Void IO.RealWorld} {reply}
    (ok : probe claim registry known s = .ok reply t) :
    (reply = none ∧ known = none) ∨
      ∃ ref u result report, known.all (· == ref) = true ∧
        observe claim registry ref u = .ok result t ∧
        encode result.retained = .ok report ∧ reply = some report := by
  unfold probe at ok
  obtain ⟨expected, u, selected, ok⟩ := EST.bind_ok.mp ok
  have pinned : ∀ ref, known = some ref → expected = some ref := by
    rintro ref rfl
    cases selected
    rfl
  cases expected with
  | none =>
    cases ok
    left
    cases known with
    | none => exact ⟨rfl, rfl⟩
    | some ref => cases pinned ref rfl
  | some ref =>
    obtain ⟨result, _, observed, ok⟩ := EST.bind_ok.mp ok
    obtain ⟨report, _, encoded, ok⟩ := EST.bind_ok.mp ok
    unfold IO.ofExcept at encoded
    cases h : encode result.retained with
    | error => rw [h] at encoded; cases encoded
    | ok json =>
      rw [h] at encoded
      cases encoded
      cases ok
      refine Or.inr ⟨ref, u, result, _, ?_, observed, h, rfl⟩
      cases known with
      | none => rfl
      | some original =>
        have eq := Option.some.inj (pinned original rfl)
        simp [eq]

end Hydra.Store.NamedReceipt.Receiver
