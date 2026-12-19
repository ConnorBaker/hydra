module

public import HydraElasticity.WarmPool.Pressure
public import Batteries.Data.List.Basic

/-! Assign the enrolled roster to stable serial lanes once, before polling.
The provider and optional pressure link travel with their configured worker. -/

namespace Hydra.Controller.WarmPool.Fleet

/-- One configured worker and its private provider state. -/
public structure Descriptor where
  /-- Stable identity and warm floor. -/
  worker : Worker
  /-- Display name used in progress reports. -/
  name : String
  /-- Conditional writer for this worker. -/
  provider : Provider
  /-- Optional prewarming input for this worker. -/
  link : Option Pressure.Rule

/-- Per-worker state carried between successive turns. -/
public structure State where
  /-- Stable assignment for this process. -/
  descriptor : Descriptor
  /-- Idle evidence since the last uninterrupted interval began. -/
  idle : Option Idle := none
  /-- Elapsed end time of the last consumed pressure sample. -/
  seen : Nat := 0

private def widths (size count : Nat) : List Nat :=
  let extra := size % count
  List.replicate extra (size / count + 1) ++ List.replicate (count - extra) (size / count)

private def splitLengths : List Nat → List α → List (List α)
  | [], _ => []
  | n :: ns, xs =>
    let (head, tail) := xs.splitAt n
    head :: splitLengths ns tail

/-- Split the roster in order. Give one extra worker to each of the first
few lanes when the workers cannot be divided evenly. The caller requires
positive parallelism. A zero limit creates no lanes. -/
public def lanes (parallelism : Nat) (roster : Array Descriptor) : Array (Array State) :=
  if parallelism = 0 then #[] else
    let sizes := widths roster.size (min parallelism roster.size)
    let states := roster.toList.map fun d => ({ descriptor := d } : State)
    ((splitLengths sizes states).map List.toArray).toArray

/-- Reconcile one configured worker. A failed pressure check supplies no
signal or new watermark. Reconciliation errors discard idle evidence but
retain any watermark already returned by the check. -/
public def turn (ledger : Ledger) (graceMs : Nat)
    (check : Pressure.Rule → Worker → Nat → IO (Nat × Option Nat))
    (state : State) : IO (State × Option Nat × Except IO.Error Action) := do
  let worker := state.descriptor.worker
  let pressure := match state.descriptor.link with
    | some rule => check rule worker state.seen
    | none => pure (state.seen, none)
  let (seen, signal) ← try pressure catch _ => pure (state.seen, none)
  let effective := Pressure.effective worker signal
  match ← (reconcile ledger state.descriptor.provider graceMs IO.monoMsNow effective state.idle).toBaseIO with
  | .error error => return ({ state with idle := none, seen }, signal, .error error)
  | .ok (idle, action) => return ({ state with idle, seen }, signal, .ok action)

end Hydra.Controller.WarmPool.Fleet
