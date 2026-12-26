module

public import Std.Sync.Mutex

/-! Generic pure state-machine interpreters over `IO.Ref` and `Std.Mutex`.
Defining them in the runtime foundation core lets production services execute
the same pure transition functions verified in `HydraFoundationProof.PureStep`. -/

@[expose] public section

namespace Hydra

/-- Execute one pure state-machine transition against an `IO.Ref` in `EIO ε`. -/
def runPureStepEIO {State Cmd Err Reply ε : Type}
    (toErr : Err → ε)
    (step : State → Cmd → Except Err (Reply × State))
    (cell : IO.Ref State) (cmd : Cmd) : EIO ε Reply := do
  let st ← cell.get
  match step st cmd with
  | .error err => throw (toErr err)
  | .ok (reply, st') =>
    cell.set st'
    return reply

/-- Execute one pure state-machine transition against an `IO.Ref` in `IO`. -/
def runPureStep {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (cell : IO.Ref State) (cmd : Cmd) : IO Reply :=
  runPureStepEIO (fun err => IO.userError (toString err)) step cell cmd

/-- Execute one pure state-machine transition atomically under a `Std.Mutex` in `EIO ε`. -/
def mutexRunPureStepEIO {State Cmd Err Reply ε : Type}
    (toErr : Err → ε)
    (step : State → Cmd → Except Err (Reply × State))
    (m : Std.Mutex State) (cmd : Cmd) : EIO ε Reply :=
  m.atomically do
    let st ← get
    match step st cmd with
    | .error err => throw (toErr err)
    | .ok (reply, st') =>
      set st'
      return reply

/-- Execute one pure state-machine transition atomically under a `Std.Mutex` in `IO`. -/
def mutexRunPureStep {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (m : Std.Mutex State) (cmd : Cmd) : IO Reply :=
  mutexRunPureStepEIO (fun err => IO.userError (toString err)) step m cmd

end Hydra
