module

public import HydraNixExecution.NativeResult
public import HydraWorker.Control
public import HydraJobsetApi.Store.Realization.Activity.Types
import Std.Sync.Mutex

/-! A bounded, process-local observation of one direct worker's successful
realizations. Eviction or restart loses only optional diagnostics. -/

namespace Hydra.Agent.ActivityCache

open Hydra.Agent.Control Hydra.Store.Realization

/-- A trace witnessed by the same action that returned the selected output. -/
public structure Entry where
  handle : DispatchHandle
  evidence : Evidence
  rows : Array Activity

/-- Look up one exact dispatch and the checked result it produced. -/
public def find (entries : List Entry) (handle : DispatchHandle) (evidence : Evidence) :
    Option (Array Activity) :=
  (entries.find? fun e => decide (e.handle = handle ∧ e.evidence = evidence)).map (·.rows)

public structure Cache where
  private mk ::
  private limit : Nat
  private fits : Entry → Bool
  private state : Std.Mutex (List Entry)

public def openCache (limit : Nat) (fits : Entry → Bool) : IO Cache :=
  return ⟨limit, fits, ← Std.Mutex.new []⟩

public def Cache.snapshot (cache : Cache) : IO (List Entry) :=
  cache.state.atomically get

public def Cache.lookup (cache : Cache) (handle : DispatchHandle) (evidence : Evidence) :
    IO (Option (Array Activity)) := do
  return find (← cache.snapshot) handle evidence

/-- Exclude local receipt intervals from worker observations intended for
the activity protocol. Other unsupported metadata remains visible to validation. -/
public def protocolRows (rows : Array Activity) : Array Activity :=
  rows.map fun row => { row with observedElapsedMs := none }

/-- Retain the configured number of recent successful captures. Only a
single checked output can match the subsequent scoped read. -/
public def Cache.record (cache : Cache) (handle : DispatchHandle) (result : Bundle)
    (rows : Array Activity) : BaseIO Unit := do
  if cache.limit == 0 then return
  if let some evidence := NativeResult.evidenceOf result then
    let entry : Entry := ⟨handle, evidence, protocolRows rows⟩
    unless cache.fits entry do return
    cache.state.atomically do
      modify fun entries => entry :: entries.take (cache.limit - 1)

end Hydra.Agent.ActivityCache
