module

public import Std.Sync.Mutex

/-- Commit a pure, fallible transition to a reference. Run the same action
under `Mutex.atomically` for shared state. Unlike `modifyGet`, a refusal
performs no write, not even a write of the old state. -/
@[expose] public def Hydra.commitStep {σ δ ε α : Type} (toErr : δ → ε)
    (step : StateT σ (Except δ) α) :
    Std.AtomicT σ (EIO ε) α := fun cell => do
  match step.run (← cell.get) with
  | .error e => throw (toErr e)
  | .ok (reply, next) => cell.set next; return reply
