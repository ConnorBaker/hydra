import HydraDirect.Controller

open Hydra.Controller Hydra.Evaluator

private def waitUntil (ready : IO Bool) : IO Unit := do
  for _ in [:2000] do
    if ← ready then return
    IO.sleep 2
  throw (IO.userError "controller did not reach the expected phase")

private def await (t : Task α) : IO α := do
  waitUntil (IO.hasFinished t)
  IO.wait t

-- A deliberately misbehaving evaluator returns while its callback is running
-- and keeps the emitter for later. Test both normal and exceptional exits.
private def checkClose (fail : Bool) : IO Unit := do
  let escaped ← IO.Promise.new (α := String → IO Unit)
  let started ← IO.Promise.new (α := Unit)
  let observing ← IO.Promise.new (α := Unit)
  let release ← IO.Promise.new (α := Unit)
  let delivery ← IO.Promise.new (α := Task (Except IO.Error Unit))
  let reports ← IO.mkRef (#[] : Array String)
  let backend : Backend String Nat Unit Unit := {
    interpret := fun e => ([e], .ok 1)
    run := fun emit => do
      let task ← IO.asTask (prio := .dedicated) (emit "first")
      -- Both the observer and the worker must progress during evaluation.
      await observing.result!
      await started.result!
      delivery.resolve task
      escaped.resolve emit
      if fail then throw (IO.userError "backend failed") }
  let controller ← IO.asTask (prio := .dedicated) <|
    runWith backend (⟨1, "source", ()⟩ : Hydra.Evaluation.InputObservation Nat String Unit)
      (fun name _ => some name)
      (fun _ => do started.resolve (); return 42)
      (fun e => do
        reports.modify (·.push e)
        if e != "first" || (← reports.get).size > 1 then return
        observing.resolve ()
        IO.wait release.result!
        if fail then throw (IO.userError "observer failed"))
  try
    let emit ← await escaped.result!
    -- A duplicate never starts another observer. Its rejection witnesses
    -- sealing without racing a sleep against the controller.
    let barrier ← IO.asTask (prio := .dedicated) <| waitUntil do
      if ← IO.hasFinished controller then throw (IO.userError "returned before sealing")
      return !(← (emit "first").toBaseIO).isOk
    if let .error cause ← await barrier then throw cause
    if ← IO.hasFinished controller then throw (IO.userError "escaped a live observer")
    if (← (emit "late").toBaseIO).isOk then throw (IO.userError "accepted a late offer")
    release.resolve ()
    let .ok result ← await controller | throw (IO.userError "controller failed")
    let reported ← await (← await delivery.result!)
    unless result.evaluation.isOk == !fail && reported.isOk == !fail do
      throw (IO.userError "lost an exception")
    unless result.work.any (fun (name, answer) => name == ["first"] && answer.toOption == some 42) do
      throw (IO.userError "lost the streamed worker")
    if (← (emit "later").toBaseIO).isOk || (← reports.get) != #["first"] then
      throw (IO.userError "observed work after closure")
  finally
    release.resolve ()

def main : IO Unit := do
  checkClose false
  checkClose true
