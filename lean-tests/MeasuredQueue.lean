import Hydra.Agent.LaunchDescriptor.NamedCapacity
import Hydra.Controller.RemoteEvaluationWork.NamedCapacity
import Hydra.Controller.DurableQueue
import Hydra.Controller.Planning.Measured
import Hydra.Controller.SQLiteGrantProposalJournal
import Hydra.Controller.SQLiteJobsetRunRegistry
import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Completion.ResourceReservedSQLite

/-! Exercise the inline planner through SQLite registration and charged
dispatch. The histories, clock and load samples are synthetic. The test
stops before worker execution and makes no claim about queue progress. -/

open Hydra.Completion Hydra.Controller Hydra.Scheduler
open Hydra.Controller.Planning
open Hydra.Usage.PhaseRecording (Recording)
open Lean (Json toJson)

private def expect (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def workers := #["A", "B"]

private def demand (w : String) : Array ResourceReservation.Charge :=
  #[⟨w, 1⟩, ⟨"shared", 1⟩]

private def operation (kind : Snapshot.Kind) (w : String) : UInt64 :=
  (if kind == .evaluation then 10 else 20) + (if w == "A" then 1 else 2)

private def work (kind : Snapshot.Kind) (w source : String) : Except String String := do
  match kind with
  | .evaluation =>
    let binding := ({ key := "job", source } : Hydra.Evaluator.Profiles.Profile).binding "/fixture/iets"
    return (← RemoteEvaluationWork.Descriptor.create ⟨1, 0⟩ w "job" binding
      ⟨Array.replicate 32 7⟩).encode
  | .realization =>
    Hydra.Agent.LaunchDescriptor.encode {
      profile := "build", derivationPath := "/nix/store/fixture.drv", outputName := "out" }

private def enrollment (kind : Snapshot.Kind) (source : String) : IO ByteArray := do
  let placements ← workers.mapM fun w => do
    let op := operation kind w
    let descriptor ← IO.ofExcept (work kind w source)
    return Json.mkObj [("id", toJson w), ("worker", toJson w), ("operation", toJson (toString op)),
      ("claimant", toJson (toString (op + 100))), ("descriptor", toJson descriptor),
      ("demand", toJson (demand w))]
  return (Json.mkObj [("placements", toJson placements)]).compress.toUTF8

private abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

private def expected (key : Key) (kind : Snapshot.Kind) (w source : String) : IO Call := do
  let op := operation kind w
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨← IO.ofExcept (work kind w source), demand w⟩)
  return ⟨key, op, ⟨op + 100, none, descriptor⟩⟩

-- Independent fixture histories for each work class and destination.
private def history (kind : Snapshot.Kind) (w : String) : Recording :=
  let job := if kind == .evaluation then "eval" else "build"
  let run := job ++ "-" ++ w
  let cpu := if (kind == .evaluation) == (w == "A") then 600 else 300
  ⟨⟨⟨run, w, job, 9⟩, ⟨"producer", "past", run⟩, #[⟨1000, some cpu, none, none⟩], some .elapsed,
    some ⟨"groups", run, .resourceGroup, none⟩,
    if kind == .evaluation then .evaluation else .realization⟩, .launch, 0, .sampleLimit⟩

private def meter (w : String) : HeldLoad.Meter :=
  ⟨w, ⟨"groups", "pool-" ++ w, .resourceGroup, none⟩, "current-" ++ w, "clock-" ++ w⟩

private def policy (evaluation build : Key) (onFetch : IO Unit) : Measured.Policy UInt64 UInt64 String where
  clock := pure 10
  select := fun request alt call => do
    let key := if request.kind == .evaluation then evaluation else build
    -- This trusted mapping only covers the original source and exact offer.
    unless call == (← expected key request.kind alt.machine "original") do return none
    let p := (history request.kind alt.machine).profile
    return some ⟨request.id, alt.id, 0, ⟨alt.machine, p.citation.key, p.kind,
      p.citation, p.execution, .launch, 1⟩⟩
  prepare := fun _ => do
    let bindings := workers.map fun w => (⟨meter w, 1000, 1000, 1000⟩ : HeldLoad.Binding)
    let budgets := workers.map fun w => (⟨w, .cpuMilli, 1000, ⟨.resourceGroup, none⟩⟩ : HeldLoad.Budget)
    let records := workers.map (history .evaluation) ++ workers.map (history .realization)
    return (⟨"runs", ⟨"ignored", 10, 10, 12, bindings⟩, 1000, 1, budgets, #[]⟩, records)
  fetch := fun tag => do
    onFetch
    let samples := workers.map fun w =>
      let m := meter w
      (⟨m, ⟨m.incarnation, 0, some 0, none, none⟩,
        ⟨m.incarnation, 1000, some 500, none, none⟩⟩ : HeldLoad.Sample)
    return (tag, samples)

private def checkGrant (store : ReservedStore) (call : Call) (kind : Snapshot.Kind) : IO Unit := do
  let some grant ← store.dispatch call.key | throw (IO.userError "missing grant")
  expect (grant.operation == call.operation && grant.claimant == call.request.claimant &&
    grant.descriptor == call.request.descriptor &&
    (← store.held).contains (call.key, grant.assignment)) "grant or charge diverged from selected offer"
  match kind with
  | .evaluation => discard <| IO.ofExcept (RemoteEvaluationWork.NamedCapacity.interpret grant.descriptor)
  | .realization => discard <| IO.ofExcept (Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret grant.descriptor)

private inductive Trial where | swap | stale | race | shared deriving DecidableEq, Repr

private def runTrial (sqlite : System.FilePath) (trial : Trial) : IO Unit := IO.FS.withTempDir fun dir => do
  let registrations := dir / "registrations.sqlite"
  let ledger := dir / "ledger.sqlite"
  let shared := if trial == .shared then 1 else 2
  let limits : Array ResourceReservation.Limit := #[⟨"A", 1⟩, ⟨"B", 1⟩, ⟨"shared", shared⟩]
  let config : DurableQueue.Config := {
    sqlite := some sqlite, registrations, ledger, pool := "pool",
    resourceLimits := some limits, evaluationScopes := #["jobs"] }
  let evaluator ← SQLiteJobsetRunRegistry.openRegistry sqlite registrations
  let jobs ← SQLiteRealizationRegistration.openRegistration sqlite registrations
    DurableQueue.firstRealization DurableQueue.lastRealization
  let source := if trial == .stale then "changed" else "original"
  let .accepted eval ← evaluator.ensure "jobs".toUTF8 "run".toUTF8 ByteArray.empty
    (← enrollment .evaluation source) | throw (IO.userError "evaluation enrollment")
  let evaluation : Key := ⟨eval.attempt.invocation, eval.attempt.number⟩
  expect (evaluation == ⟨1, 0⟩) "unexpected evaluation attempt"
  -- The queued realization comes from a different evaluation.
  let .registered build ← jobs.ensure
    ⟨⟨⟨55, 0⟩, ["ci", "job"], "out"⟩, 0, ← enrollment .realization "original"⟩
    | throw (IO.userError "realization enrollment")
  let store ← ResourceReservedSQLite.openStore sqlite ledger "pool" limits
  let authority := store.authority
  let rival : Key := ⟨100, 0⟩
  let fetched ← IO.mkRef false
  let onFetch : IO Unit := do
    fetched.set true
    if trial == .race then
      let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"rival", demand "B"⟩)
      authority.reserve rival
      let .grant (.recorded (.granted _)) ← authority.grant rival 90 ⟨90, none, descriptor⟩
        | throw (IO.userError "competing grant failed")
  let plans ← IO.mkRef (#[] : Array (Array String × Array String × Option PhaseAdvice.Effect))
  let live : DurableQueue.LiveComparison := fun lineage pool planner offers incumbent => do
    let advice ← Measured.refine (policy evaluation build onFetch) lineage pool planner offers incumbent
    let machines := fun (plan : Snapshot.Plan) => plan.selected.map (·.alternative.machine)
    let (chosen, effect) := advice.result
    plans.modify (·.push (machines incumbent, machines chosen, effect))
    return advice
  let .stopped ← DurableQueue.run config true (live := some live)
    | throw (IO.userError "queue cancelled")
  -- Inline first fit considers evaluation first. Both incumbent destinations
  -- need 600 + 500 milliCPU. The opposite placements need 300 + 500.
  let before := if trial == .shared then #["A"] else workers
  let after := if trial == .shared then #["B"] else if trial == .stale then workers else workers.reverse
  let effect : PhaseAdvice.Effect := if trial == .stale then .unavailable else .changed
  let seen ← plans.get
  expect (seen == #[(before, after, some effect)] && (← fetched.get) == (trial != .stale))
    s!"unexpected advice for {repr trial}: {repr seen}"
  if trial == .race then
    let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger "pool"
    let refused ← expected evaluation .evaluation "B" source
    expect ((← journal.pending) == #[refused]) "lost the exact refused evaluation proposal"
    expect ((← authority.dispatch rival).isSome && (← authority.dispatch evaluation).isNone)
      "advice bypassed the competing reservation on B"
  else
    checkGrant authority (← expected evaluation .evaluation after[0]! source) .evaluation
  if trial == .shared then
    expect (← authority.dispatch build).isNone "comparison expanded the incumbent work"
  else
    checkGrant authority (← expected build .realization after[1]! "original") .realization
  expect ((← store.capacity).map (fun r => (r.name, r.held)) ==
    #[("A", shared - 1), ("B", 1), ("shared", shared)]) "wrong named capacity charges"

def main (args : List String) : IO Unit := do
  let [sqlite] := args | throw (IO.userError "expected sqlite3")
  for trial in [Trial.swap, .stale, .race, .shared] do runTrial sqlite trial
