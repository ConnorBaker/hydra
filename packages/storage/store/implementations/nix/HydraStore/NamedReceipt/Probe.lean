module

public import HydraStoreApi.NamedReceipt.Report
public import HydraStore.NamedReceipt
public import HydraStore.Retention
import all HydraStore.Retention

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

end Hydra.Store.NamedReceipt.Receiver
