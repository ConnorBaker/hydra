import Hydra.Agent.ExecutionBoundary
import Hydra.Agent.ExecutionAuthority
import Hydra.Agent.LaunchDescriptor.NamedCapacity
import Hydra.Evaluator.SQLiteJournal
import Hydra.Controller.RemoteEvaluationWork.NamedCapacity
import Hydra.Controller.DurableQueue
import Hydra.Controller.Planning.Measured
import Hydra.Controller.SQLiteGrantProposalJournal
import Hydra.Controller.SQLiteJobsetRunRegistry
import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Completion.ResourceReservedSQLite

/-! Exercise the inline planner through SQLite registration and charged
settlement. Evaluation runs Iets without instantiation. Realization uses
a managed worker with a local Nix store on Linux and a synthetic callback
in the two-argument portable test.
The histories, clock and load samples are synthetic. -/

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

private def profile : Hydra.Evaluator.Profiles.Profile where
  key := "job"
  source := r#"{ job = derivation { name = "fixture"; builder = "/bin/false"; system = "x86_64-linux"; }; }"#
  evaluationArgs := #["--no-instantiate", "--workers", "1", "--expr"]

private structure Build where
  launch : Hydra.Agent.LaunchDescriptor.Expected
  execute : String → IO Unit

open Hydra.Agent Hydra.Store in
private def localBuild (dir bin : System.FilePath) (bash system : String) : IO Build := do
  expect (dir.isAbsolute && dir.toString.toList.all fun c => c.isAlphanum || "/_.-".contains c)
    "expected a private absolute directory with a simple name"
  let root := dir / "store"
  let uri := s!"local?store={root}&state={dir}/state&log={dir}/log"
  let client : Nix.Client := ⟨bin / "nix-store", uri⟩
  let expr := "derivation { name = \"measured-queue\"; system = " ++ (toJson system).compress ++
    "; builder = " ++ (toJson bash).compress ++
    r#"; args = [ "-c" "printf realized > \"$out\"" ]; }"#
  let run := fun (cmd : System.FilePath) (args : Array String) => do
    let result ← IO.Process.output { cmd := cmd.toString, args := #["--store", uri] ++ args }
    unless result.exitCode == 0 do throw (IO.userError result.stderr)
    return result.stdout.trimAscii.toString
  let drv ← run (bin / "nix-instantiate") #["--eval-store", uri, "--expr", expr]
  let output ← run client.executable #["--query", "--outputs", drv]
  expect (!(← (System.FilePath.mk output).pathExists)) "output existed before admission"
  let selection : ExecutionAuthority.NixSelection :=
    ⟨client, client, root, ⟨drv, #[("out", some output)]⟩, "out"⟩
  let launch : LaunchDescriptor.Expected :=
    ⟨"build", drv, "out", some output, some root.toString, some uri, some uri⟩
  let lookup := fun name => if name == launch.profile then some selection else none
  let wrong ← IO.ofExcept (LaunchDescriptor.encode { launch with outputName := "other" })
  expect (LaunchDescriptor.resolve lookup wrong).isNone "a different output resolved"
  return ⟨launch, fun inner => do
    let some selected := LaunchDescriptor.resolve lookup inner
      | throw (IO.userError "grant did not resolve to the selected derivation")
    let result ← Hydra.Agent.realize (bin / "nix") selected.target selected.storeDir selected.job selected.output
    expect (result.derivationPath == drv && result.outputs == #[("out", output)] &&
      (← IO.FS.readFile output) == "realized") "realized output changed"⟩

private structure Inputs where
  evaluation : ByteArray
  build : Build

private def work (kind : Snapshot.Kind) (w : String) (binding : Inputs) : Except String String := do
  match kind with
  | .evaluation =>
    return (← RemoteEvaluationWork.Descriptor.create ⟨1, 0⟩ w "job" binding.evaluation
      ⟨Array.replicate 32 7⟩).encode
  | .realization =>
    Hydra.Agent.LaunchDescriptor.encode binding.build.launch

private def enrollment (kind : Snapshot.Kind) (source : Inputs) : IO ByteArray := do
  let placements ← workers.mapM fun w => do
    let op := operation kind w
    let descriptor ← IO.ofExcept (work kind w source)
    return Json.mkObj [("id", toJson w), ("worker", toJson w), ("operation", toJson (toString op)),
      ("claimant", toJson (toString (op + 100))), ("descriptor", toJson descriptor),
      ("demand", toJson (demand w))]
  return (Json.mkObj [("placements", toJson placements)]).compress.toUTF8

private abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

private def expected (key : Key) (kind : Snapshot.Kind) (w : String) (source : Inputs) : IO Call := do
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

private def policy (evaluation build : Key) (original : Inputs) (onFetch : IO Unit) :
    Measured.Policy UInt64 UInt64 String where
  clock := pure 10
  select := fun request alt call => do
    let key := if request.kind == .evaluation then evaluation else build
    -- This trusted mapping only covers the original source and exact offer.
    unless call == (← expected key request.kind alt.machine original) do return none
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

open Hydra.Agent in
private def realize (job : Build) (sqlite ledger : System.FilePath)
    (store : ReservedStore) (call : Call) : IO Unit := do
  let some dispatch ← store.dispatch call.key | throw (IO.userError "missing realization")
  let handle : ExecutionAuthority.Handle UInt64 UInt64 String := ⟨call.key, dispatch⟩
  let journal ← Recovery.openNamedSQLite sqlite ledger store.lineage
  let launches ← IO.mkRef 0
  let quiet ← IO.mkRef false
  let boundary ← ExecutionBoundary.Boundary.openNew (ledger.withExtension "boundary")
  let direct := boundary.managed fun h => do
    launches.modify (· + 1)
    expect (h == handle && h.dispatch.descriptor == call.request.descriptor) "wrong realization"
    let (inner, _) ← IO.ofExcept (LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor)
    job.execute inner
  -- Withhold the join receipt until the second request. The isolated Nix
  -- client waits for the local builder, which runs only a shell builtin.
  let execution := { direct with quiesce := fun id h => do
      if ← quiet.get then direct.quiesce id h else pure none }
  let worker ← ExecutionAuthority.openManagedWorker store journal execution
  let .bound ← worker.bind handle | throw (IO.userError "realization binding")
  let .started ← worker.start handle | throw (IO.userError "realization start")
  let .existing ← worker.start handle | throw (IO.userError "duplicate realization start")
  for _ in [:1500] do
    if let some ⟨_, some _⟩ ← worker.observe handle then break
    IO.sleep 10
  let .proposed .succeeded (.ok .committed) ← worker.complete handle (fun reply => do
    IO.ofExcept reply
    return some .succeeded) | throw (IO.userError "realization completion")
  expect ((← launches.get) == 1 && (← worker.confirmQuiescence handle) == some .active)
    "completion fabricated quiescence or repeated execution"
  let .busy ← worker.settle handle | throw (IO.userError "released without a join")
  expect ((← store.held).contains (call.key, dispatch.assignment)) "completion lost the charge"
  quiet.set true
  let some .quiescent ← worker.confirmQuiescence handle | throw (IO.userError "missing join")
  let stale := { handle with dispatch := { dispatch with assignment := dispatch.assignment + 1 } }
  let .unknown ← worker.settle stale | throw (IO.userError "another assignment used the join")
  let .settled true ← worker.settle handle | throw (IO.userError "realization settlement")
  let .settled false ← worker.settle handle | throw (IO.userError "realization released twice")

open Hydra.Evaluator RemoteEvaluationWork in
private def evaluate (sqlite db : System.FilePath) (iets : String) (store : ResourceReservation.Store)
    (call : Call) : IO Unit := do
  let journal ← SQLiteJournal.openJournal sqlite db
  let captured ← IO.Promise.new (α := Option Journal.Attempt)
  let service ← Profiles.openService journal iets #[profile] fun attempt result => do
    if let .ok (.sealed 1 (.ok ())) := result then captured.resolve (some attempt)
  let endpoint : Endpoint Profiles.Refusal := .legacy {
    authority := "B", claimant := operation .evaluation "B" + 100
    start := fun request binding token => service.start request (some binding) (some token)
    reader := journal.reader }
  let .ok .admitted ← NamedCapacity.begin store endpoint call | throw (IO.userError "evaluation start")
  let .ok .existing ← NamedCapacity.begin store endpoint call | throw (IO.userError "evaluation replay")
  for _ in [:500] do
    if ← captured.isResolved then break
    IO.sleep 10
  unless ← captured.isResolved do throw (IO.userError "Iets did not seal one report")
  let some attempt ← IO.wait captured.result! | throw (IO.userError "missing capture")
  let .page page ← (IetsJournal.reader journal.reader).readPage attempt 0 1
    | throw (IO.userError "missing evaluation page")
  let #[row] := page.reports | throw (IO.userError "missing evaluation report")
  expect (row.report.1.name == ["job"] && row.report.1.result.isOk) "unexpected evaluation result"
  let .ok (.awaitingQuiescence evidence) ← NamedCapacity.settle store endpoint call (fun _ => pure false)
    | throw (IO.userError "evaluation released on seal alone")
  expect ((← store.authority.held) == #[(call.key, evidence.assignment)]) "lost evaluation hold"
  -- For this fixed expression, completion of the local capture supplies
  -- the fixture's join. It cannot attest to arbitrary producer descendants.
  let joined : Seal → IO Bool := fun (s : Seal) => pure (s.call == call && s.descriptor.attempt == attempt &&
    s.assignment == evidence.assignment && s.terminal.outcome == .completed && s.terminal.reportCount == 1)
  let .ok (.settled _ .committed true) ← NamedCapacity.settle store endpoint call joined
    | throw (IO.userError "evaluation settlement")
  let .ok (.settled _ .alreadyCommitted false) ← NamedCapacity.settle store endpoint call joined
    | throw (IO.userError "evaluation released twice")

private inductive Trial where | swap | stale | expired | race | shared deriving DecidableEq, Repr

private def runTrial (job : Build) (sqlite : System.FilePath) (iets : String) (trial : Trial) : IO Unit :=
    IO.FS.withTempDir fun dir => do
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
  let original : Inputs := ⟨profile.binding iets, job⟩
  let source := if trial == .stale then ⟨{ profile with source := "{}" }.binding iets, job⟩ else original
  let .accepted eval ← evaluator.ensure "jobs".toUTF8 "run".toUTF8 ByteArray.empty
    (← enrollment .evaluation source) | throw (IO.userError "evaluation enrollment")
  let evaluation : Key := ⟨eval.attempt.invocation, eval.attempt.number⟩
  expect (evaluation == ⟨1, 0⟩) "unexpected evaluation attempt"
  -- The queued realization comes from a different evaluation.
  let .registered build ← jobs.ensure
    ⟨⟨⟨55, 0⟩, ["ci", "job"], "out"⟩, 0, ← enrollment .realization original⟩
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
    let provider := policy evaluation build original onFetch
    let clock := if trial == .expired then pure 12 else provider.clock
    let advice ← Measured.refine { provider with clock } lineage pool planner offers incumbent
    let machines := fun (plan : Snapshot.Plan) => plan.selected.map (·.alternative.machine)
    let (chosen, effect) := advice.result
    plans.modify (·.push (machines incumbent, machines chosen, effect))
    return advice
  let .stopped ← DurableQueue.run config true (live := some live)
    | throw (IO.userError "queue cancelled")
  -- Inline first fit considers evaluation first. Both incumbent destinations
  -- need 600 + 500 milliCPU. The opposite placements need 300 + 500.
  let fallback := trial == .stale || trial == .expired
  let before := if trial == .shared then #["A"] else workers
  let after := if trial == .shared then #["B"] else if fallback then workers else workers.reverse
  let effect : PhaseAdvice.Effect := if fallback then .unavailable else .changed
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
    checkGrant authority (← expected build .realization after[1]! original) .realization
  expect ((← store.capacity).map (fun r => (r.name, r.held)) ==
    #[("A", shared - 1), ("B", 1), ("shared", shared)]) "wrong named capacity charges"

  if trial == .race then
    realize job sqlite ledger authority (← expected build .realization "A" original)
    let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger "pool"
    let blocked ← expected evaluation .evaluation "B" original
    -- A is free. Without telemetry a fresh first fit would use A. A retry
    -- must preserve the exact prepared call for B while its rival holds B.
    discard <| DurableQueue.run config true
    expect ((← journal.pending) == #[blocked] && (← authority.dispatch evaluation).isNone &&
      (← authority.held) == #[(rival, 0)]) "rerouted pending evaluation to A"
    let .committed ← authority.resolve rival 90 0 .succeeded | throw (IO.userError "rival decision")
    expect (← authority.release rival 0) "rival release"
    discard <| DurableQueue.run config true
    checkGrant authority blocked .evaluation
    expect ((← journal.pending).isEmpty && (← authority.held) == #[(evaluation, 0)])
      "re-admission left a pending or duplicate charge"
    evaluate sqlite (dir / "evaluation.sqlite") iets store blocked
    discard <| DurableQueue.run config true
    for key in [evaluation, build] do
      let .terminal .succeeded ← authority.read key | throw (IO.userError "lost terminal decision")
    expect ((← authority.held).isEmpty && (← store.capacity).all (·.held == 0) &&
      (← journal.pending).isEmpty) "settled work left capacity charged or was proposed again"

def main (args : List String) : IO Unit := do
  let sqlite :: iets :: options := args | throw (IO.userError "expected sqlite3 and iets")
  let job ← match options with
    | [] => pure ({ launch := { profile := "build", derivationPath := "/nix/store/fixture.drv",
                                 outputName := "out" }, execute := fun _ => pure () } : Build)
    | [bin, bash, system, dir] => localBuild dir bin bash system
    | _ => throw (IO.userError "expected NIX_BIN BASH SYSTEM PRIVATE_DIRECTORY")
  for trial in [Trial.swap, .stale, .expired, .race, .shared] do runTrial job sqlite iets trial
