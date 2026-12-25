module

/-! Monotonic deadline arithmetic, cancelable sleeps with optional clock
regression detection, and deadline-bounded polling loops. JSON-free. -/

namespace Hydra.Time

/-- Return milliseconds remaining until the absolute `IO.monoMsNow` `deadline`,
or throw `expired` if the deadline has already been reached. -/
public def remainingMs (deadline : Nat) (expired : IO.Error) : IO Nat := do
  let now ← IO.monoMsNow
  if now ≥ deadline then throw expired
  return deadline - now

/-- Sleep for up to `durationMs` in increments of `pollMs`, returning `true` if
the full duration elapsed or `false` if `checkCancel` returned `true`.

When `onClockRegression` is supplied and `IO.monoMsNow` moves backwards relative
to the previous observation, it is invoked with `(previous, current)`. -/
public def sleepCancelable (durationMs : Nat) (pollMs : Nat := 100)
    (checkCancel : IO Bool := IO.checkCanceled)
    (onClockRegression : Option (Nat → Nat → IO Unit) := none) : IO Bool := do
  let start ← IO.monoMsNow
  let deadline := start + durationMs
  let last ← IO.mkRef start
  let stepMs := max 1 pollMs
  repeat
    if ← checkCancel then return false
    let now ← IO.monoMsNow
    let prev ← last.get
    if now < prev then
      if let some handle := onClockRegression then
        handle prev now
    last.set now
    if now ≥ deadline then return true
    IO.sleep (min (deadline - now) stepMs).toUInt32
  return true

/-- Repeatedly invoke `step remainingMs` until it returns `some value`,
sleeping up to `pollMs` between attempts, and throwing `expired` once
`deadline` is reached (or `canceled` when `checkCancel` fires). -/
public def pollUntil {α : Type} (deadline : Nat) (pollMs : Nat)
    (step : Nat → IO (Option α)) (expired : IO.Error)
    (checkCancel : IO Bool := IO.checkCanceled)
    (canceled : IO.Error := IO.userError "polling canceled") : IO α := do
  let interval := max 1 pollMs
  repeat
    if ← checkCancel then throw canceled
    let rem ← remainingMs deadline expired
    if let some value ← step rem then
      return value
    let sleepFor := min (← remainingMs deadline expired) interval
    IO.sleep sleepFor.toUInt32
  throw expired

end Hydra.Time