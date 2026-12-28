import HydraRegistryLaws.Execution.RealizationRegistration
import HydraQueueLaws.Registry.RemoteJobset
import HydraTestSupport.Assertions

/- Run with `lake env lean --run lean-tests/control/ReportMaterialization.lean`. -/

open Hydra.Completion (Key)
open Hydra.Controller.ReportMaterialization
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Evaluation (InputObservation)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt Reader)
open Hydra.Realization.Registration (Intent)
open Hydra.TestSupport (checkMsg)

private abbrev Evidence := String × String
private abbrev Selected := Intent Attempt (List String) String Evidence
private abbrev Model := Hydra.Realization.Registration.State Attempt (List String) String Evidence

private def attempt : Attempt := ⟨54, 2⟩
private def original : InputObservation UInt64 String String := ⟨97, "locked revision", "timer occurrence"⟩

private def manifest (source : InputObservation UInt64 String String) : String :=
  (Lean.toJson [toString source.id, source.effectiveInputs, source.provenance]).compress

private def rawReports : Array ByteArray := #[
  "{\"attrPath\":[\"ci\",\"first\"],\"drvPath\":\"first.drv\",\"outputs\":{\"out\":null,\"debug\":null}}".toUTF8,
  "{\"attrPath\":[\"ci\",\"second\"],\"drvPath\":\"second.drv\",\"outputs\":{\"out\":null}}".toUTF8,
  "{ \"outputs\": { \"debug\": null, \"out\": null }, \"drvPath\": \"first.drv\", \"attrPath\": [\"ci\",\"first\"] }".toUTF8
]

private abbrev check := checkMsg

private def checkReadBounds : IO Unit := do
  let cursor := Remote.Cursor.initial attempt ()
  let reader : Reader Unit Unit Unit := ⟨fun _ start _ => pure (.page ⟨attempt, (), start,
    #[⟨start, ()⟩], none⟩)⟩
  let .ok progress ← Remote.poll reader cursor 1
    | throw (IO.userError "the fixture could not advance to a positive ordinal")
  let poll := fun reply => Remote.poll ⟨fun _ _ _ => pure reply⟩ progress.cursor 1
  let checks : List (Journal.ReadResult Unit Unit Unit × Remote.Error) := [
    (.offsetAhead 0, .offsetAhead 0),
    (.offsetAhead 1, .invalidOffsetAhead 1 1),
    (.offsetAhead 2, .invalidOffsetAhead 1 2),
    (.expired 2, .expired 2),
    (.expired 1, .invalidExpired 1 1),
    (.expired 0, .invalidExpired 1 0)]
  for (reply, expected) in checks do
    let .error actual ← poll reply
      | throw (IO.userError s!"an unavailable reply returned progress: {repr reply}")
    check s!"expected {repr expected} for {repr reply}, got {repr actual}" (actual == expected)

private def checkContradictoryPage : IO Unit := do
  let reports := #[rawReports[0]!,
    r#"{"attrPath":["ci","first"],"error":"contradiction","fatal":false}"#.toUTF8,
    rawReports[1]!]
  let profile : Profiles.Profile := ⟨"fixture", "locked revision", #[], none⟩
  let source := profile.binding "/fixture/iets"
  let reader : Reader ByteArray ByteArray ByteArray := ⟨fun requested start limit => do
    if requested != attempt then return .unknown
    let rows := (reports.extract start (start + limit)).mapIdx fun index report => ⟨start + index, report⟩
    return .page ⟨attempt, source, start, rows,
      some ⟨reports.size, IetsJournal.encodeTerminal .completed⟩⟩⟩
  let endpoint := Hydra.Controller.RemoteJobset.Endpoint.configured profile "/fixture/iets"
    (fun _ => pure (.ok .existing : Except Unit Profiles.Admission)) reader
  let initial : Hydra.Controller.RemoteJobset.Checkpoint :=
    State.initial attempt ⟨97, profile.source, #[]⟩ (fun _ => source)
  for limit in [1, 3] do
    let model ← IO.mkRef (Hydra.Realization.Registration.State.empty 101 : Model)
    let committed ← IO.mkRef (#[] : Array (Selected × Key))
    let notified ← IO.mkRef (#[] : Array (Selected × Key))
    let registry : Registry Attempt (List String) String Evidence := {
      ensure := fun intent => do
        let prior ← model.get
        let (receipt, next) := prior.ensure 200 intent
        model.set next
        if let .registered key := receipt then
          if next.next > prior.next then committed.modify (·.push (intent, key))
        return receipt
      observe := committed.get
    }
    let consume := endpoint.consume initial registry limit { maxIdlePolls := 0, wait := pure () }
      (fun _ => #["out", "debug"]) (fun report selected => (report.job.drvPath, selected))
      (onReceipt := fun intent key => notified.modify (·.push (intent, key)))
    for _ in [:2] do
      notified.set #[]
      let (checkpoint, outcome) ← consume
      let .error (.materialization (.conflictingReport 1 ["ci", "first"])) := outcome
        | throw (IO.userError "contradiction must prevent successful report accounting")
      check "a rejected page advanced the checkpoint or accepted a producer seal"
        (checkpoint.cursor.next == (if limit == 1 then 1 else 0) && checkpoint.cursor.outcome.isNone)
      let original ← registry.observe
      check "dispatch did not observe each confirmed receipt in the accepted prefix"
        (decide ((← notified.get) = original))
      check "the contradictory or later report changed the original attribution or selection order"
        (original.map (fun (intent, _) => (intent.origin.attempt, intent.ordinal, intent.evidence)) ==
          #[(attempt, 0, ("first.drv", "out")), (attempt, 0, ("first.drv", "debug"))])
      check "replaying a contradictory page allocated another key" ((← model.get).next == 103)

private def checkOutputOrder : IO Unit := do
  let name := ["ci", "first"]
  let first : Iets.Report := ⟨name, .ok ⟨"first.drv", #[("out", some "result"), ("debug", none)]⟩⟩
  let reordered : Iets.Report := ⟨name, .ok ⟨"first.drv", #[("debug", none), ("out", some "result")]⟩⟩
  let changed : Iets.Report := ⟨name, .ok ⟨"first.drv", #[("debug", none), ("out", some "other")]⟩⟩
  let rows := #[(first, "original row"), (reordered, "reordered row"), (changed, "changed result path")]
  let source := manifest original
  let reader : Reader String (Iets.Report × String) IetsJournal.TerminalOutcome :=
    ⟨fun _ start limit => pure (.page ⟨attempt, source, start,
      (rows.extract start (start + limit)).mapIdx (fun index report => ⟨start + index, report⟩), none⟩)⟩
  let attempts ← IO.mkRef (#[] : Array Selected)
  let registry : Registry Attempt (List String) String Evidence := {
    ensure := fun intent => do
      attempts.modify (·.push intent)
      return .registered ⟨101, 0⟩
    observe := pure #[]
  }
  let apply := fun state limit => step reader registry state limit (fun _ => #["out"])
    (fun report _ => (report.job.drvPath, ",".intercalate (report.job.outputs.map Prod.fst).toList))
  let .ok progress ← apply (State.initial attempt original manifest) 2
    | throw (IO.userError "the same output mapping in a different order blocked materialization")
  check "reordering changed the first report or registered it twice"
    (progress.state.cursor.next == 2 && decide (progress.state.table.reports[name]? = some first.result) &&
      (← attempts.get).map (fun intent => (intent.ordinal, intent.evidence)) ==
        #[(0, ("first.drv", "out,debug"))])
  let .error (.conflictingReport 2 _) ← apply progress.state 1
    | throw (IO.userError "a different output path was accepted as a logical duplicate")

  let page : Journal.Page String (Iets.Report × String) IetsJournal.TerminalOutcome :=
    ⟨attempt, source, 0, #[⟨0, (first, "original row")⟩], none⟩
  let .ok overlap := progress.state.cursor.acceptPage page 1
    | throw (IO.userError "exact overlap was rejected")
  check "exact overlap emitted a fresh report" overlap.reports.isEmpty
  let changed := { page with reports := #[⟨0, (first, "changed original row")⟩] }
  let .error (.conflictingReport 0) := progress.state.cursor.acceptPage changed 1
    | throw (IO.userError "the cursor accepted changed retained contents at the same ordinal")

private def checkTypedProvider : IO Unit := do
  let event := Sum (List String × Nat) (String × Nat)
  let rows : Array (Journal.ReportAt event) := #[⟨0, .inl (["fixture"], 7)⟩, ⟨1, .inr ("fixture", 7)⟩]
  let reader : Reader Unit event Unit := ⟨fun _ start _ => pure (.page ⟨attempt, (), start, rows, none⟩)⟩
  let interpret : event → List String × Except Unit Nat
    | .inl (name, job) => (name, .ok job)
    | .inr (name, job) => ([name], .ok job)
  let registry : Registry Attempt (List String) Unit Nat := {
    ensure := fun _ => pure (.registered ⟨101, 0⟩)
    observe := pure #[]
  }
  let state := Core.State.initial attempt original (fun _ => ())
  let .ok progress ← Core.step .sequential reader interpret id registry state 2 (fun _ => #[()]) (fun report _ => report.job)
    | throw (IO.userError "the shared materializer rejected a typed report provider")
  check "equivalent typed events created distinct registrations"
    (progress.state.cursor.next == 2 && progress.registrations.map (fun (intent, _) =>
      (intent.ordinal, intent.evidence)) == #[(0, 7)])

-- A registration error can occur on either side of a commit. Stop before
-- a third selection and a contradictory row, then try allocation-free replay.
private def checkMissingReply (commit : Bool) : IO Unit := do
  let store ← IO.mkRef (Hydra.Realization.Registration.State.empty 3 :
    Hydra.Realization.Registration.State Attempt (List String) String Nat)
  let returned ← IO.mkRef (#[] : Array (String × Key))
  let calls ← IO.mkRef (#[] : Array String)
  let registry : Registry Attempt (List String) String Nat := {
    ensure := fun item => do
      let output := item.origin.selection
      calls.modify (·.push output)
      let (reply, next) := (← store.get).ensure 9 item
      if output != "debug" || commit then store.set next
      if output == "debug" then throw (IO.userError "missing reply")
      return reply
    observe := pure #[]
  }
  let reader : Reader Unit Nat Unit := ⟨fun a start _ =>
    pure (.page ⟨a, (), start, #[⟨0, 11⟩, ⟨1, 12⟩], none⟩)⟩
  let initial := Core.State.initial attempt original (fun _ => ())
  let interpret := fun n => ((["job"], .ok n) : List String × Except Unit Nat)
  let invoke := fun prior => Core.step .sequential reader interpret id registry prior 2
    (fun _ => #["out", "debug", "extra"]) (fun report _ => report.job)
    (fun item key => returned.modify (·.push (item.origin.selection, key)))
  let (saved, .error (.materialization (.registrationIO 0 (.userError "missing reply")))) ←
    Core.consume initial (fun prior => do return (← invoke prior).mapError Core.ReadError.materialization)
      { maxIdlePolls := 0, wait := pure () }
      (fun _ => throw (IO.userError "unexpected page notification"))
    | throw (IO.userError "the unanswered registration did not end this pass")
  check "the interrupted row advanced the cursor or processed the wrong requests"
    (saved.cursor.next == 0 && saved.table.reports.isEmpty && (← calls.get) == #["out", "debug"] &&
      (← returned.get) == #[("out", ⟨3, 0⟩)])
  let state ← store.get
  let retry := fun output => (state.ensure 0 ⟨⟨attempt, ["job"], output⟩, 0, 11⟩).1
  check "zero-limit replay did not distinguish retained bindings from unanswered calls"
    (retry "out" == .registered ⟨3, 0⟩ &&
      retry "debug" == (if commit then .registered ⟨4, 0⟩ else .exhausted))

-- Both strategies report the first conflict. A batch, even via the mapM
-- fallback, can already have registered a later intent without a callback.
private def checkRegistrationEffects (batch conflict : Bool) : IO Unit := do
  let prior : Selected := ⟨⟨attempt, ["a"], "out"⟩, 0, ("old", "out")⟩
  let initial : Model := Hydra.Realization.Registration.State.empty 1
  let store ← IO.mkRef (if conflict then (initial.ensure 10 prior).2 else initial)
  let receipts ← IO.mkRef (#[] : Array Nat)
  let registry : Registry Attempt (List String) String Evidence := {
    ensure := fun item => store.modifyGet (·.ensure 10 item)
    observe := pure #[]
  }
  let reader : Reader Unit String Unit := ⟨fun a start _ =>
    pure (.page ⟨a, (), start, #[⟨0, "a"⟩, ⟨1, "b"⟩], none⟩)⟩
  let interpret := fun name => (([name], .ok name) : List String × Except Unit String)
  let state := Core.State.initial attempt original (fun _ => ())
  let callback := fun (item : Selected) (_ : Key) => receipts.modify (·.push item.ordinal)
  let evidence := fun (r : Core.AcceptedReport UInt64 String String String) (output : String) => (r.job, output)
  let applyBatch := fun reg => Core.step .batch reader interpret id reg state 2 (fun _ => #["out"]) evidence callback
  let result ← if batch then applyBatch registry
  else Core.step .sequential reader interpret id registry state 2 (fun _ => #["out"]) evidence callback
  match conflict, result with
  | true, .error (.registrationConflict 0) => check "callback after conflict" (← receipts.get).isEmpty
  | false, .ok page => check "wrong registration order" (page.state.cursor.next == 2 && (← receipts.get) == #[0, 1])
  | _, _ => throw (IO.userError "unexpected registration result")
  let later := (← store.get).bindings ⟨attempt, ["b"], "out"⟩
  check "wrong committed suffix after registration" (later.isSome == (!conflict || batch))
  if batch && conflict then
    -- The fallback obtains all replies before inspecting the first one.
    let failed := {registry with ensure := fun item =>
      if item.ordinal == 1 then throw (IO.userError "lost suffix") else registry.ensure item}
    let .error (.registrationIO 0 (.userError "lost suffix")) ← applyBatch failed
      | throw (IO.userError "batch I/O failure did not supersede the conflict")
    check "batch callbacks preceded I/O failure" (← receipts.get).isEmpty

def main : IO Unit := do
  checkReadBounds
  checkContradictoryPage
  checkOutputOrder
  checkTypedProvider
  checkMissingReply false
  checkMissingReply true
  for batch in [false, true] do
    for conflict in [false, true] do checkRegistrationEffects batch conflict
  let cursors ← IO.mkRef (#[] : Array Nat)
  let rawReader : Reader String ByteArray ByteArray := ⟨fun requested start limit => do
    cursors.modify (·.push start)
    if requested != attempt then return .unknown
    if start > rawReports.size then return .offsetAhead rawReports.size
    let reports := (rawReports.extract start (start + limit)).mapIdx fun index report => ⟨start + index, report⟩
    let terminal := if start == rawReports.size then
      some ⟨rawReports.size, IetsJournal.encodeTerminal (.commandFailed 7 "late evaluator failure")⟩
    else none
    return .page ⟨attempt, manifest original, start, reports, terminal⟩⟩
  let reader := IetsJournal.unmanagedReader rawReader
  let model ← IO.mkRef (Hydra.Realization.Registration.State.empty 101 : Model)
  let acknowledged ← IO.mkRef (#[] : Array (Selected × Key))
  let notified ← IO.mkRef (#[] : Array (Selected × Key))
  let attempts ← IO.mkRef (#[] : Array Selected)
  let dropped ← IO.mkRef false
  let registry : Registry Attempt (List String) String Evidence := {
    ensure := fun intent => do
      attempts.modify (·.push intent)
      let prior ← model.get
      let (receipt, next) := prior.ensure 200 intent
      model.set next
      if let .registered key := receipt then
        if next.next > prior.next then acknowledged.modify (·.push (intent, key))
        if intent.ordinal == 1 && !(← dropped.get) then
          dropped.set true
          throw (IO.userError "reply lost after durable registration")
      return receipt
    observe := acknowledged.get
  }
  let initial := State.initial attempt original manifest
  let select := fun (report : AcceptedReport UInt64 String String) =>
    if report.job.outputs.any (fun output => output.1 == "debug") then #["out", "debug"] else #["out"]
  let evidence := fun (report : AcceptedReport UInt64 String String) (_ : String) =>
    (manifest report.source, report.job.drvPath)
  let apply := fun state => step reader registry state 3 select evidence
    (fun intent key => notified.modify (·.push (intent, key)))

  let .error (.registrationIO 1 (.userError "reply lost after durable registration")) ← apply initial
    | throw (IO.userError "lost registration reply unexpectedly returned a checkpoint")
  check "initial cursor or table advanced after the failed page"
    (initial.cursor.next == 0 && initial.table.reports.isEmpty)
  let committed ← registry.observe
  check "the failure fixture must commit all three selected intents" (committed.size == 3)
  check "an unconfirmed receipt was sent for dispatch or an earlier confirmed receipt was lost"
    (decide ((← notified.get) = committed.extract 0 2))

  notified.set #[]
  let .ok recovered ← apply initial | throw (IO.userError "replaying the unchanged page failed")
  check "replay did not notify every original committed registration" (decide ((← notified.get) = committed))
  check "retry did not return the same registered intents and keys"
    (decide (recovered.registrations = committed))
  check "each selected intent should be attempted once per application"
    (decide ((← attempts.get) = (committed ++ committed).map Prod.fst))
  check "retry allocated a new key" ((← model.get).next == 104)
  check "registration lost the attempt, original input, or canonical ordinal"
    (committed.all fun (intent, _) => intent.origin.attempt == attempt &&
      intent.evidence.1 == manifest original &&
      if intent.origin.name == ["ci", "first"] then intent.ordinal == 0 else intent.ordinal == 1)
  check "raw duplicate created another intent or blocked progress"
    (recovered.state.cursor.next == 3 && recovered.state.table.reports.size == 2)
  let .open := recovered.state.table.phase | throw (IO.userError "positive page prematurely closed evaluation")

  let .ok finished ← apply recovered.state | throw (IO.userError "reading the late outcome failed")
  let .sealed (.commandFailed 7 "late evaluator failure") none := finished.state.table.phase
    | throw (IO.userError "late evaluator failure was lost or produced coverage")
  check "late outcome erased accepted reports or emitted new intents"
    (finished.state.table.reports.size == 2 && finished.registrations.isEmpty)
  check "failed page or replay caused a skipped read" ((← cursors.get) == #[0, 0, 3])

  -- A lost page notification keeps the old nonzero checkpoint. Both
  -- callbacks may be repeated, even for repeated selections in one row.
  let .ok first ← step reader registry initial 1 select evidence
    | throw (IO.userError "could not reconstruct the first-row checkpoint")
  let batches ← IO.mkRef (#[] : Array Nat)
  notified.set #[]
  let consume := fun prior fail => Core.consume prior
    (fun state => do
      let result ← step reader registry state 2 (fun _ => #["out", "out"]) evidence
        (fun intent key => notified.modify (·.push (intent, key)))
      return result.mapError Core.ReadError.materialization)
    { maxIdlePolls := 0, wait := pure () }
    (fun page => do
      batches.modify (·.push page.state.cursor.next)
      if fail then throw (IO.userError "page notification interrupted"))
  let (retained, .error (.io (.userError "page notification interrupted"))) ← consume first.state true
    | throw (IO.userError "the final callback failure did not reach the caller")
  check "a throwing notification replaced the open checkpoint"
    (retained.cursor.next == 1 && retained.cursor.outcome.isNone && retained.table.reports.size == 1)
  let some pair := committed[2]? | throw (IO.userError "missing second-row registration")
  check "the interrupted page did not report both occurrences before notification"
    (decide ((← notified.get) = #[pair, pair]) && (← batches.get) == #[3] &&
      (← cursors.get) == #[0, 0, 3, 0, 1])

  -- Replay that same interruption with the original registry and with
  -- two empty replacements. An identical key can hide a new allocation.
  let originalStore ← model.get
  check "the interrupted replay allocated another key"
    (originalStore.next == 104 && decide ((← registry.observe) = committed))
  let request := pair.2.request.toNat
  for reset in [none, some (request + 1), some request] do
    model.set (match reset with | none => originalStore | some start => .empty start)
    acknowledged.set (if reset.isSome then #[] else committed)
    notified.set #[]
    batches.set #[]
    cursors.set #[]
    let before := (← model.get).next
    let (replayed, .ok (.commandFailed 7 "late evaluator failure")) ← consume retained false
      | throw (IO.userError "retry did not reach the counted terminal outcome")
    let expected := (pair.1, Key.mk (reset.getD request).toUInt64 0)
    check s!"retry from {reset} lost a selection, changed its citation or returned the wrong key"
      (decide ((← notified.get) = #[expected, expected]))
    check s!"retry from {reset} allocated the wrong number of keys"
      ((← model.get).next == before + (if reset.isSome then 1 else 0) &&
        decide ((← registry.observe) = if reset.isSome then #[expected] else committed))
    check "notification replay skipped the batch or notified the empty terminal page"
      ((← batches.get) == #[3] && replayed.cursor.next == 3 && (← cursors.get) == #[1, 3])
  IO.println "report materialization passed"
