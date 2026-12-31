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
      (fun e name answer => do
        unless name == [e] && decide (answer = .ok 1) do throw (IO.userError "wrong first binding")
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

-- An unresolved diagnostic observer must not prevent a later positive
-- selection. A subsequent conflict seals the invocation without losing the
-- accepted diagnostic, the job, or a worker still running at backend exit.
private def checkStreaming : IO Unit := do
  let observing ← IO.Promise.new (α := Unit)
  let started ← IO.Promise.new (α := Unit)
  let release ← IO.Promise.new (α := Unit)
  let finished ← IO.Promise.new (α := String → IO Unit)
  let reports ← IO.mkRef (#[] : Array String)
  let runs ← IO.mkRef 0
  let backend : Backend String Nat String Unit := {
    interpret := fun e => match e with
      | "diag" => (["d"], .error "unavailable")
      | "changed" => (["job"], .ok 8)
      | _ => (["job"], .ok 7)
    run := fun emit => do
      let pending ← IO.asTask (prio := .dedicated) (emit "diag")
      await observing.result!
      try
        emit "diag"
        emit "job"
        emit "job"
        emit "changed"
      finally
        release.resolve ()
        IO.ofExcept (← await pending)
        finished.resolve emit }
  let result ← runWith backend (⟨2, "source", ()⟩ : Hydra.Evaluation.InputObservation Nat String Unit)
    (fun name table => if name == ["job"] && table.reports.size == 2 then
        table.reports[name]?.bind Except.toOption else none)
    (fun job => do
      runs.modify (· + 1)
      started.resolve ()
      let emit ← await finished.result!
      -- A duplicate is inert until the invocation is sealed. The worker
      -- cannot finish before it observes rejection from the closed gate.
      waitUntil do
        let .error (.userError "evaluator reported after its invocation closed") ←
          (emit "job").toBaseIO | return false
        return true
      return job + 1)
    (fun event name answer => do
      let expected := backend.interpret event
      reports.modify (·.push (if (name, answer) = expected then event else "crossed binding"))
      if event == "diag" then
        observing.resolve ()
        await release.result!
      else await started.result!)
  let .error (.userError cause) := result.evaluation | throw (IO.userError "lost conflict")
  unless cause == s!"conflicting evaluator reports for {repr ["job"]}" &&
      (← reports.get) == #["diag", "job"] && (← runs.get) == 1 &&
      result.work.any (fun (job, answer) => job == 7 && answer.toOption == some 8) do
    throw (IO.userError "lost observation, conflict, or selected work")
  let some (.error "unavailable") := result.table.reports[["d"]]?
    | throw (IO.userError "lost diagnostic")
  let some (.ok 7) := result.table.reports[["job"]]?
    | throw (IO.userError "conflict changed accepted job")
  let .sealed () none := result.table.phase | throw (IO.userError "wrong terminal")

def main : IO Unit := do
  checkClose false
  checkClose true
  checkStreaming
