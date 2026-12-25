module

/-! Monotonic deadline arithmetic, cancelable sleeps with optional clock
regression detection, and deadline-bounded polling loops. JSON-free. -/

namespace Hydra.Time

/-- Clamp a millisecond poll interval into `[1, 2147483647]` before converting to `UInt32`
so zero or huge values never busy-spin or wrap around. -/
@[expose] public def clampPollMs (ms : Nat) : UInt32 :=
  (max 1 (min ms 2147483647)).toUInt32

/-- Return milliseconds remaining until the absolute `IO.monoMsNow` `deadline`,
or throw `expired` if the deadline has already been reached. -/
public def remainingMs (deadline : Nat) (expired : IO.Error) : IO Nat := do
  let now ← IO.monoMsNow
  if now ≥ deadline then throw expired
  return deadline - now

/-- Sleep for up to `durationMs` in increments of `pollMs`, returning `true` if
the full duration elapsed or `false` if `checkCancel` returned `true`.

When `onClockRegression` is supplied and `IO.monoMsNow` moves backwards relative
to the highest observed timestamp, it is invoked with `(highWater, current)`.
The high-water mark never decreases, and an elapsed-step fallback ensures the
sleep still terminates after `durationMs` even if `onClockRegression` only logs. -/
public def sleepCancelable (durationMs : Nat) (pollMs : Nat := 100)
    (checkCancel : IO Bool := IO.checkCanceled)
    (onClockRegression : Option (Nat → Nat → IO Unit) := none) : IO Bool := do
  let start ← IO.monoMsNow
  let deadline := start + durationMs
  let last ← IO.mkRef start
  let elapsedFallback ← IO.mkRef 0
  let stepMs := max 1 pollMs
  repeat
    if ← checkCancel then return false
    let now ← IO.monoMsNow
    let prev ← last.get
    if now < prev then
      if let some handle := onClockRegression then
        handle prev now
    else
      last.set now
    let fallback ← elapsedFallback.get
    if now ≥ deadline || fallback ≥ durationMs then return true
    let rem := if now < deadline then deadline - now else 0
    let remFallback := durationMs - fallback
    let sleepNat := min (min rem remFallback) stepMs
    elapsedFallback.set (fallback + sleepNat)
    IO.sleep (clampPollMs sleepNat)
  return true

/-- Repeatedly invoke `step remainingMs` until it returns `some value`,
sleeping up to `pollMs` between attempts, and returning `none` once
`deadline` is reached (throwing `canceled` when `checkCancel` fires). -/
public def pollUntil? {α : Type} (deadline : Nat) (pollMs : Nat)
    (step : Nat → IO (Option α))
    (checkCancel : IO Bool := IO.checkCanceled)
    (canceled : IO.Error := IO.userError "polling canceled") : IO (Option α) := do
  let interval := max 1 pollMs
  repeat
    if ← checkCancel then throw canceled
    let now ← IO.monoMsNow
    if now ≥ deadline then return none
    if let some value ← step (deadline - now) then
      return some value
    let nowAfter ← IO.monoMsNow
    if nowAfter ≥ deadline then return none
    let sleepFor := min (deadline - nowAfter) interval
    IO.sleep (clampPollMs sleepFor)
  return none

/-- Repeatedly invoke `step remainingMs` until it returns `some value`,
sleeping up to `pollMs` between attempts, and throwing `expired` once
`deadline` is reached (or `canceled` when `checkCancel` fires). -/
public def pollUntil {α : Type} (deadline : Nat) (pollMs : Nat)
    (step : Nat → IO (Option α)) (expired : IO.Error)
    (checkCancel : IO Bool := IO.checkCanceled)
    (canceled : IO.Error := IO.userError "polling canceled") : IO α := do
  match ← pollUntil? deadline pollMs step checkCancel canceled with
  | some value => return value
  | none => throw expired

end Hydra.Time