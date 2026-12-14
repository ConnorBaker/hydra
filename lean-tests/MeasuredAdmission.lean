import HydraCompletion.ReservedSQLite
import HydraPlanning.Planning.Measured

open Hydra.Completion Hydra.Controller Hydra.Scheduler
open Hydra.Controller.Planning
open Hydra.Usage.PhaseRecording (Recording)

private def expect (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

-- None of these private grant fields occur in the hard planner snapshot.
private inductive Operation where | first | second | other deriving DecidableEq
private inductive Owner where | alice | bob deriving DecidableEq
private structure Work where
  profile : String
  source : String
  deriving DecidableEq

private abbrev Call := Hydra.GrantProposal.Call Operation Owner Work
private abbrev Batch := Planning.Offers Operation Owner Work
private abbrev Policy := Measured.Policy Operation Owner Work
private def first : Call := ⟨⟨1, 0⟩, .first, ⟨.alice, none, ⟨"job", "original"⟩⟩⟩
private def second : Call := ⟨first.key, .second, ⟨.bob, none, ⟨"job", "original"⟩⟩⟩

private def capture (other : Call := second) (base : Call := first) : IO Batch := do
  if h : other.key = base.key then
    IO.ofExcept (Planning.Offers.capture "1/0/0" #[⟨"slots", 1, 0⟩] #[
      ⟨base.key, .evaluation, #[⟨⟨"a", "A", #[1]⟩, base, rfl⟩, ⟨⟨"b", "B", #[1]⟩, other, h⟩]⟩])
  else throw (IO.userError "wrong fixture key")

private def history (worker : String) : Recording :=
  ⟨⟨⟨"run-" ++ worker, worker, "job", 9⟩, ⟨"producer", "past", worker⟩,
    #[⟨1000, some 600, none, none⟩], some .elapsed,
    some ⟨"groups", "job-" ++ worker, .resourceGroup, none⟩, .evaluation⟩,
    .launch, 0, .sampleLimit⟩

private def meter (w : String) : HeldLoad.Meter :=
  ⟨w, ⟨"groups", "pool-" ++ w, .resourceGroup, none⟩, "current-" ++ w, "clock-" ++ w⟩

private def sample (w : String) (cpu : Nat) : HeldLoad.Sample :=
  let m := meter w
  ⟨m, ⟨m.incarnation, 0, some 0, none, none⟩, ⟨m.incarnation, 1000, some cpu, none, none⟩⟩

private def load := #[sample "A" 500, sample "B" 0]

private def policy : Policy where
  clock := pure 11
  select := fun request alt call => do
    if call != (if alt.id == "a" then first else second) then return none
    let profile := (history alt.machine).profile
    return some ⟨request.id, alt.id, 0, ⟨alt.machine, "job", .evaluation,
      profile.citation, profile.execution, .launch, 1⟩⟩
  prepare := fun _ => do
    let workers := #["A", "B"]
    let bindings := workers.map fun w => (⟨meter w, 1000, 1000, 1000⟩ : HeldLoad.Binding)
    let budgets := workers.map fun w => (⟨w, .cpuMilli, 1000, ⟨.resourceGroup, none⟩⟩ : HeldLoad.Budget)
    -- Snapshot ID and offers must come from the current local capture.
    return (⟨"runs", ⟨"placeholder", 10, 10, 12, bindings⟩, 1000, 1, budgets, #[]⟩, workers.map history)
  fetch := fun tag => pure (tag, load)

private def check (label : String) (offers : Batch) (ledger : Option LedgerLineage)
    (provider : Policy) (effect : PhaseAdvice.Effect := .unavailable)
    (during : Option (IO Unit) := none)
    (coverage : Option (RecordingForecast.Coverage × Array RecordingForecast.Refusal) := none) :
    IO Unit := do
  let seen ← IO.mkRef (#[] : Array Snapshot)
  let outcomes ← IO.mkRef (#[] : Array (Option PhaseAdvice.Effect))
  let refusals ← IO.mkRef (#[] : Array RecordingForecast.Refusal)
  let planner := fun (snapshot : Snapshot) => do
    seen.modify (·.push snapshot)
    if (← seen.get).size == 2 then
      if let some act := during then act
    return snapshot.plan
  let compare := match coverage with
    | none => Measured.refine provider ledger "pool" planner
    | some (mode, _) => Measured.refineWithCoverage mode
        (fun reason => refusals.modify (·.push reason)) provider ledger "pool" planner
  let observe : Planning.Observer Operation Owner Work String :=
    fun row => outcomes.modify (·.push row.phaseAdvice)
  let .ok #[call] ← Planning.candidates offers planner (some observe) (some compare)
    | throw (IO.userError s!"{label}: expected one bound proposal")
  if let some (mode, reasons) := coverage then
    expect ((← refusals.get) == reasons) s!"{label}: wrong coverage refusal for {repr mode}"
  let some expected := offers.callFor "1/0" (if effect == .changed then "b" else "a")
    | throw (IO.userError "missing fixture binding")
  let plans ← seen.get
  let count := if effect == .unavailable && during.isNone then 1 else 2
  if let some phase := plans[1]? then
    let held := if effect == .preserved then 0 else 500
    expect (phase.resources.map (·.held) == #[0, held, 0] &&
      phase.requests == #[⟨"1/0", .evaluation, #[⟨"a", "A", #[1, 600, 0]⟩, ⟨"b", "B", #[1, 0, 600]⟩]⟩])
      s!"{label}: comparison changed the work or misattributed load"
  expect (plans[0]? == some offers.snapshot && plans.size == count &&
    (← outcomes.get) == #[some effect] && call == expected.val)
    s!"{label}: wrong planner calls, effect or exact grant proposal"

-- Equal elapsed time and CPU totals. A has room for 500 milli-threads in
-- both projected slots. A steady load fits, but a one-slot burst requires B.
private def checkPhases (offers : Batch) (ledger : LedgerLineage) : IO Unit := do
  for (burst, finish, effect) in [(false, 11, PhaseAdvice.Effect.preserved),
      (true, 11, .changed), (true, 12, .unavailable)] do
    let now ← IO.mkRef 10
    let provider := { policy with
      clock := now.get
      prepare := fun targets => do
        let (config, records) ← policy.prepare targets
        let records := records.map fun row =>
          let cpu := if burst && row.profile.citation.worker == "A" then 500 else 250
          { row with profile.points := #[⟨500, some cpu, none, none⟩, ⟨500, some (500 - cpu), none, none⟩] }
        return ({ config with slotUsec := 500, slots := 2 }, records) }
    let planner := fun (projected : Snapshot) => do
      -- At 12 ms the report expires while the planner is working.
      now.set finish
      return projected.plan
    let incumbent ← IO.ofExcept offers.snapshot.plan
    let answer ← Measured.refine provider ledger "pool" planner offers incumbent
    let expected := if effect == .changed then "B" else "A"
    expect ((← now.get) == finish && answer.result.2 == some effect &&
      answer.result.1.selected.map (·.alternative.machine) == #[expected])
      s!"phase comparison at {finish} ms with burst={burst} lost the load shape or deadline"

-- A exceeds its projected limit early, B only late. The early slot alone
-- favors B, but the full projection cannot place this request.
private inductive Gap where
  | none
  | history
  | live
  | allHistory
  deriving BEq, Repr

private def coveragePolicy (gap : Gap) : Policy :=
  { policy with
    prepare := fun targets => do
      let (config, records) ← policy.prepare targets
      let records := records.map fun row =>
        let a := row.profile.citation.worker == "A"
        let late := if a then some 200 else if gap == .history then none else some 500
        { row with profile.points :=
          #[⟨500, some (if a then 300 else 100), none, none⟩, ⟨500, late, none, none⟩] }
      let bindings := config.plan.bindings.map fun b =>
        if gap == .live && b.expected.worker == "B" then { b with persistUsec := 500 } else b
      -- An unrelated series has no readings and no offered destination.
      let budgets := config.budgets.push ⟨"C", .cpuMilli, 1000, ⟨.resourceGroup, none⟩⟩
      return ({ config with slots := 2, slotUsec := 500, budgets, plan.bindings := bindings },
        if gap == .allHistory then #[] else records)
    fetch := fun tag => pure (tag, #[sample "A" 500, sample "B" 100]) }

open RecordingForecast (Coverage Refusal) in
private def checkCoverage (offers : Batch) (ledger : LedgerLineage) : IO Unit := do
  let incumbent ← IO.ofExcept offers.snapshot.plan
  for gap in [Gap.none, .history, .live, .allHistory] do
    let provider := coveragePolicy gap
    for mode in [none, some Coverage.common, some Coverage.complete] do
      let widths ← IO.mkRef (#[] : Array Nat)
      let refusals ← IO.mkRef (#[] : Array Refusal)
      let planner := fun (projected : Snapshot) => do
        widths.modify (·.push projected.resources.size)
        return projected.plan
      let compare := match mode with
        | none => Measured.refine provider ledger "pool" planner
        | some choice => Measured.refineWithCoverage choice
            (fun reason => refusals.modify (·.push reason)) provider ledger "pool" planner
      let (plan, effect) := (← compare offers incumbent).result
      let strict := match mode with | some .complete => true | _ => false
      let expected : PhaseAdvice.Effect :=
        if gap == .none then .declined
        else if gap == .allHistory || strict then .unavailable
        else .changed
      let reasons : Array Refusal :=
        if mode.isNone || gap == .none then #[]
        else if gap == .allHistory then #[.noCommon]
        else if strict then #[.incomplete 4 2]
        else #[]
      -- The original hard dimension accompanies each retained worker slot.
      let columns := if expected == .unavailable then #[] else if gap == .none then #[5] else #[3]
      let machine := if expected == .changed then "B" else "A"
      expect ((← widths.get) == columns && (← refusals.get) == reasons &&
        effect == some expected && plan.selected.map (·.alternative.machine) == #[machine] &&
        (offers.snapshot.validate plan).isOk)
        s!"unexpected coverage decision for {repr gap}, strict={strict}, default={mode.isNone}"

-- The second controller sees the same hard offers. A fresh challenge can
-- still carry a broken interval or an intact pair for the previous meter.
open RecordingForecast (Coverage Refusal) in
private def checkReplacement (offers : Batch) (ledger : LedgerLineage) (old : Scope.Tag) : IO Unit := do
  let prior := { sample "B" 0 with first.cpuUsec := some 17, last.cpuUsec := some 17 }
  let replacement := "replacement-B"
  let current := { prior with
    meter.incarnation := replacement
    first.incarnation := replacement
    last.incarnation := replacement }
  let replaced : Policy := { policy with prepare := fun targets => do
    let (config, history) ← policy.prepare targets
    let bindings := config.plan.bindings.map fun b =>
      if b.expected.worker == "B" then { b with expected.incarnation := replacement } else b
    return ({ config with plan.bindings := bindings }, history) }
  for mode in [Coverage.common, .complete] do
    let run := fun (label : String) (reading : HeldLoad.Sample) (replay : Bool)
        (effect : PhaseAdvice.Effect) (reasons : Array Refusal) => do
      let fetched ← IO.mkRef false
      let provider := { replaced with fetch := fun tag => do
        fetched.set (tag.nonce != old.nonce && tag.domain == old.domain &&
          tag.ledger == old.ledger && tag.pool == old.pool)
        return (if replay then old else tag, #[sample "A" 500, reading]) }
      check label offers ledger provider effect (coverage := some (mode, reasons))
      expect (← fetched.get) s!"{label}: expected a fresh challenge on the same ledger and pool"
    let mixed := { current with first.incarnation := prior.meter.incarnation }
    run "old challenge" mixed true .unavailable #[]
    run "replacement between readings" mixed false .unavailable #[.noCommon]
    run "previous meter" prior false .unavailable #[.noCommon]
    run "previous meter label" { current with meter := prior.meter } false .unavailable #[.noCommon]
    run "relabeled old pair" { prior with meter := current.meter } false .unavailable #[.noCommon]
    run "changed final reading" { current with last := prior.last } false .unavailable #[.noCommon]
    run "missing counter" { current with last.cpuUsec := none } false .unavailable #[.noCommon]
    run "reset counter" { current with last.cpuUsec := some 16 } false .unavailable #[.noCommon]
    run "zero delta after replacement" current false .changed #[]

private def lineage (sqlite db : System.FilePath) : IO LedgerLineage := do
  let some id := (← ReservedSQLite.openStore sqlite db "pool" 1).lineage
    | throw (IO.userError "missing SQLite lineage")
  return id

private def fixture (sqlite dir : System.FilePath) : IO Unit := do
  let db := dir / "ledger.sqlite"
  let original ← lineage sqlite db
  let replica ← lineage sqlite db
  let other ← lineage sqlite (dir / "other.sqlite")
  expect (original.identity == replica.identity && original.identity != other.identity)
    "invalid ledger controls"
  let one ← capture
  let two ← capture
  checkPhases one original
  checkCoverage one original
  expect (one.snapshot == two.snapshot) "handoff changed the hard snapshot"
  let saved ← IO.mkRef (none : Option Scope.Tag)
  check "original" one original { policy with fetch := fun t => do
    saved.set (some t)
    return (t, load) } .changed
  let some old ← saved.get | throw (IO.userError "no observation")
  expect (old.domain == original.domain && old.ledger == original.identity &&
    old.pool == "pool" && old.nonce.size == 32) "incorrect observation scope"
  check "reply before handoff" two replica { policy with fetch := fun _ => pure (old, load) }
  check "fresh after handoff" two replica policy .changed
  checkReplacement two replica old
  let retry (p : Policy) := check "unavailable" two replica p
  for alter in [fun (t : Scope.Tag) => { t with ledger := other.identity },
      fun t => { t with pool := "different" }, fun t => { t with domain := "different" }] do
    retry { policy with fetch := fun t => pure (alter t, load) }
  retry { policy with fetch := fun t => pure (t, #[sample "A" 500]) }
  retry { policy with fetch := fun _ => throw (IO.userError "provider disappeared") }
  retry { policy with prepare := fun targets => do
    let (config, _) ← policy.prepare targets
    return (config, #[history "A"]) }
  let fetched ← IO.mkRef false
  retry { policy with
    select := fun request alt call => do
      let target ← policy.select request alt call
      return target.map fun t => if alt.id == "b" then { t with alternative := "other" } else t
    fetch := fun t => fetched.set true *> policy.fetch t }
  expect (!(← fetched.get)) "invalid alternative mapping reached the provider"
  let acquired ← IO.mkRef 11
  retry { policy with clock := acquired.modifyGet fun t => (t, 10) }
  check "missing lineage" two none policy
  check "idle" two replica { policy with fetch := fun t => pure (t, #[sample "A" 0, sample "B" 0]) } .preserved
  -- Only the call for B changes. A remains the hard winner.
  for alternate in [{ second with operation := .other },
      { second with request := { second.request with claimant := .alice } },
      { second with request := { second.request with expected := some 1 } },
      { second with request := { second.request with descriptor := ⟨"job", "new source"⟩ } }] do
    let changed ← capture alternate
    expect (changed.snapshot == one.snapshot) "changed binding was visible to the planner"
    check "unselected alternative changed" changed replica policy
  -- The fallback must recover the current A call, even under a reused ID.
  let current ← capture second { first with operation := .other }
  expect (current.snapshot == one.snapshot) "changed incumbent was visible to the planner"
  check "incumbent changed" current replica policy
  for after in [10, 12] do
    let now ← IO.mkRef 11
    check "clock rollback or expiry" two replica { policy with clock := now.get } .unavailable
      (some (now.set after))
  check "ledger disappeared" two replica policy .unavailable (some (IO.FS.rename db (dir / "offline.sqlite")))
  expect (!(← original.verify.toBaseIO).isOk) "old ledger handle remained valid"

private def checkDirect : IO Unit := do
  let original ← capture
  let preferB : Planning.OfferedRefinement Operation Owner Work := fun offers _ => do
    return .direct ⟨offers.snapshot.id, #[⟨"1/0", .evaluation, ⟨"b", "B", #[1]⟩⟩]⟩
  for call in [second, { second with operation := .other },
      { second with request := { second.request with descriptor := ⟨"job", "new source"⟩ } }] do
    let current ← capture call
    expect (current.snapshot == original.snapshot) "planner saw private fields"
    let count ← IO.mkRef 0
    let planner := fun (s : Snapshot) => do
      count.modify (· + 1)
      return s.plan
    let .ok #[selected] ← Planning.candidates current planner none (some preferB)
      | throw (IO.userError "direct comparison failed")
    expect (selected == call && (← count.get) == 1) "direct choice lost the current call or replanned"

def main (args : List String) : IO Unit := do
  checkDirect
  let [sqlite] := args | throw (IO.userError "expected SQLite executable")
  IO.FS.withTempDir (fixture sqlite)
