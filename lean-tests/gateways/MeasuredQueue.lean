import HydraEvaluation.IetsInventoryProfile
import HydraPlacementHighs.Highs
import HydraWorkerRecoverySQLite.Recovery
import HydraMeteringLinux.SystemdTelemetry
import HydraWorkerFilesystem.ExecutionBoundary
import HydraNixExecution.ExecutionAuthority
import HydraNixExecution.LaunchDescriptor
import HydraWorker.LaunchDescriptor.NamedCapacity
import HydraEvaluationNixCache.Profiles
import HydraEvaluationSQLite.Journal
import HydraAdmission.RemoteEvaluationWork.NamedCapacity
import HydraQueueSQLite.DurableQueue
import HydraPlanning.Planning.Measured
import HydraAdmissionSQLite.GrantProposalJournal
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraCompletionSQLite.ResourceReserved
import HydraEvaluationNixCacheLaws.Profiles
import HydraMeteringLinuxLaws.SystemdTelemetry

/-! Exercise the inline planner through SQLite registration and charged
settlement. Evaluation runs Iets without instantiation. With the four
build arguments, the managed worker realizes an independent job in a
private Nix store. Omitting those arguments selects a synthetic callback.
The guest observes live CPU load for the initial evaluation placement.
Follow-up sweeps use hard capacity alone. Histories are synthetic.
The paired mode replays growing mixed batches with tied placements
and times local callbacks and child processes without telemetry. -/

open Hydra.Evaluator.IetsInventoryProfile (executionDecoder)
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
private def localBuild (dir bin : System.FilePath) (bash system : String)
    (trace : Option System.FilePath := none) : IO Build := do
  expect (dir.isAbsolute && dir.toString.toList.all fun c => c.isAlphanum || "/_.-".contains c)
    "expected a private absolute directory with a simple name"
  let root := dir / "store"
  let uri := s!"local?store={root}&state={dir}/state&log={dir}/log"
  let client : Nix.Client := ⟨bin / "nix-store", uri⟩
  let expr := "derivation { name = \"measured-queue\"; system = " ++ (toJson system).compress ++
    "; builder = " ++ (toJson bash).compress ++
    match trace with
    | some file => "; args = [ " ++ (toJson file.toString).compress ++ " ]; }"
    | none => r#"; args = [ "-c" "printf realized > \"$out\"" ]; }"#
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

private def work (kind : Snapshot.Kind) (w : String) (binding : Inputs)
    (invocation : UInt64) : Except String String := do
  match kind with
  | .evaluation =>
    return (← RemoteEvaluationWork.Descriptor.create ⟨invocation, 0⟩ w "job" binding.evaluation
      ⟨Array.replicate 32 7⟩).encode
  | .realization =>
    Hydra.Agent.LaunchDescriptor.encode binding.build.launch

private def enrollment (kind : Snapshot.Kind) (source : Inputs)
    (invocation : UInt64 := 1) : IO ByteArray := do
  let placements ← workers.mapM fun w => do
    let op := operation kind w
    let descriptor ← IO.ofExcept (work kind w source invocation)
    return Json.mkObj [("id", toJson w), ("worker", toJson w), ("operation", toJson (toString op)),
      ("claimant", toJson (toString (op + 100))), ("descriptor", toJson descriptor),
      ("demand", toJson (demand w))]
  return (Json.mkObj [("placements", toJson placements)]).compress.toUTF8

private abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

private def expected (key : Key) (kind : Snapshot.Kind) (w : String) (source : Inputs)
    (invocation : UInt64 := 1) : IO Call := do
  let op := operation kind w
  let inner ← IO.ofExcept (work kind w source invocation)
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨inner, demand w⟩)
  return ⟨key, op, ⟨op + 100, none, descriptor⟩⟩

-- Independent fixture histories for each work class and destination.
private def history (kind : Snapshot.Kind) (w : String) (charge : Option Nat := none) : Recording :=
  let job := if kind == .evaluation then "eval" else "build"
  let run := job ++ "-" ++ w
  let cpu := if (kind == .evaluation) == (w == "A") then 600 else 300
  ⟨⟨⟨run, w, job, 9⟩, ⟨"producer", "past", run⟩, #[⟨1000, some (charge.getD cpu), none, none⟩], some .elapsed,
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
    let records := workers.map (history .evaluation ·) ++ workers.map (history .realization ·)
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
    (store : ReservedStore) (call : Call) (boundaryPath : Option System.FilePath := none) : IO Unit := do
  let some dispatch ← store.dispatch call.key | throw (IO.userError "missing realization")
  let handle : ExecutionAuthority.Handle UInt64 UInt64 String := ⟨call.key, dispatch⟩
  let journal ← Recovery.openNamedSQLite sqlite ledger store.lineage
  let launches ← IO.mkRef 0
  let quiet ← IO.mkRef false
  let boundary ← ExecutionBoundary.Boundary.openNew (boundaryPath.getD (ledger.withExtension "boundary"))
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
private def evaluate (sqlite dir : System.FilePath) (iets worker : String) (store : ResourceReservation.Store)
    (call : Call) (whileHeld : IO Unit := pure ())
    (selectedProfile := profile) (sole := true) : IO Seal := do
  -- The selected worker is a logical endpoint with its own local journal.
  -- Iets runs here, outside both background services in the guest.
  let journal ← SQLiteJournal.openJournal sqlite (dir / s!"evaluation-{worker}.sqlite")
  let captured ← IO.Promise.new (α := Option Journal.Attempt)
  let service ← Profiles.openService journal iets #[selectedProfile] fun attempt result => do
    if let .ok (.sealed 1 (.ok ())) := result then captured.resolve (some attempt)
  let route : Legacy Profiles.Refusal := {
    authority := worker, claimant := operation .evaluation worker + 100
    start := fun request binding token => service.start request (some binding) (some token)
    reader := journal.reader }
  let other := if worker == "A" then "B" else "A"
  let .error .wrongEndpoint ← NamedCapacity.begin store (.legacy { route with authority := other }) call
    | throw (IO.userError "another journal authority accepted the grant")
  let endpoint := Endpoint.legacy route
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
  let .ok (.awaitingQuiescence evidence) ← NamedCapacity.settle executionDecoder store endpoint call (fun _ => pure false)
    | throw (IO.userError "evaluation released on seal alone")
  expect (evidence.call == call && evidence.descriptor.authority == worker &&
    evidence.descriptor.attempt == attempt && page.attempt == attempt &&
    page.source == evidence.descriptor.source && row.ordinal == 0) "wrong journal attribution"
  let held ← store.authority.held
  expect (held.contains (call.key, evidence.assignment) && (!sole || held.size == 1)) "lost evaluation hold"
  whileHeld
  -- For this fixed expression, completion of the local capture supplies
  -- the fixture's join. It cannot attest to arbitrary producer descendants.
  let joined : Seal → IO Bool := fun s => pure (s.call == call && s.descriptor == evidence.descriptor &&
    s.assignment == evidence.assignment && s.terminal.outcome == .completed && s.terminal.reportCount == 1)
  let .ok (.settled settled .committed true) ← NamedCapacity.settle executionDecoder store endpoint call joined
    | throw (IO.userError "evaluation settlement")
  let .ok (.settled _ .alreadyCommitted false) ← NamedCapacity.settle executionDecoder store endpoint call joined
    | throw (IO.userError "evaluation released twice")
  return settled

-- Only the guest's two disjoint background services count against its
-- fixture budgets. Neither service contains the observer or proposed job.
namespace Guest

open Hydra.Usage.SystemdTelemetry

private structure Witness where
  unit : String
  invocation : String
  group : String

private structure Fixture where
  manager : System.FilePath
  root : System.FilePath
  boot : String
  mode : String
  a : Witness
  b : Witness

private def clock : IO Nat := do
  return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat

private def Witness.meter (w : Witness) (worker boot : String) : HeldLoad.Meter :=
  ⟨worker, ⟨"linux-cgroup-v2", (w.group.drop 1).toString, .resourceGroup, some .charged⟩,
    w.invocation, boot⟩

private def pin (f : Fixture) (w : Witness) : IO Attachment := do
  let some meter ← attach f.manager f.root w.unit (some w.invocation)
    | throw (IO.userError s!"missing expected invocation for {w.unit}")
  expect ("/" ++ meter.cgroup.toString == w.group) "unexpected service group"
  return meter

-- Independently check the interval average against the actual projection.
private def cpu (s : HeldLoad.Sample) : IO Nat := do
  let some start := s.first.cpuUsec | throw (IO.userError "missing initial CPU")
  let some stop := s.last.cpuUsec | throw (IO.userError "missing final CPU")
  let elapsed := s.last.clockUsec - s.first.clockUsec
  expect (elapsed > 0 && start ≤ stop) "invalid CPU interval"
  let value := (1000 * (stop - start) + elapsed - 1) / elapsed
  IO.println s!"{s.meter.worker} {s.meter.incarnation} elapsed {elapsed} us CPU {start}..{stop} us = {value} milliCPU"
  return value

private def sample (f : Fixture) : IO (Array HeldLoad.Sample × Array (Option Nat)) := do
  let boot := (← IO.FS.readFile "/proc/sys/kernel/random/boot_id").trimAscii.toString
  expect (boot == f.boot && f.a.group != f.b.group && f.a.invocation != f.b.invocation)
    "wrong clock or aliased meters"
  let a ← pin f f.a
  let b ← pin f f.b
  for _ in [:5] do
    let some a₀ ← a.read | throw (IO.userError "missing first A reading")
    let some b₀ ← b.read | throw (IO.userError "missing first B reading")
    IO.sleep 350
    if f.mode == "restart-a" then
      let result ← IO.Process.output { cmd := f.manager.toString, args := #["restart", "--", f.a.unit] }
      expect (result.exitCode == 0) result.stderr
    let a₁ ← a.read
    let some b₁ ← b.read | throw (IO.userError "missing second B reading")
    let sb : HeldLoad.Sample := ⟨⟨"B", b.scope, b.invocation, boot⟩, b₀, b₁⟩
    let y ← cpu sb
    if f.mode == "restart-a" then
      let some fresh ← attach f.manager f.root f.a.unit | throw (IO.userError "missing replacement A")
      expect (y ≤ 100) "expected an idle B service after restarting A"
      expect (a₁.isNone && a.invocation != fresh.invocation && a.cgroup == fresh.cgroup && a₀.cpuUsec.isSome)
        "old attachment survived restart or lost the original group"
      IO.println s!"A restarted {a.invocation} -> {fresh.invocation}"
      return (#[sb], #[none, some y])
    let some last := a₁ | throw (IO.userError "missing second A reading")
    let sa : HeldLoad.Sample := ⟨⟨"A", a.scope, a.invocation, boot⟩, a₀, last⟩
    let x ← cpu sa
    let (busy, idle) := if f.mode == "busy-a" then (x, y) else (y, x)
    if 100 < busy && busy ≤ 2000 && idle ≤ 100 then
      return (#[sa, sb], #[some x, some y])
  throw (IO.userError "service CPU did not reach the expected busy/idle ranges")

private abbrev Provider := Measured.Policy UInt64 UInt64 String

private def compare (f : Fixture) (base : Provider) (onFetch : IO Unit) (observed : IO.Ref (Array (Option Nat)))
    (planner : DurableQueue.Planner) (seen : IO.Ref (Array Snapshot)) : IO (Provider × DurableQueue.Planner) := do
  let (samples, expectedHeld) ← sample f
  -- Take both readings before the common cut. The challenge correlates
  -- the retained response. It cannot establish counter continuity.
  let cut := (← IO.monoNanosNow) / 1000
  let now ← clock
  let bindings := #[f.a.meter "A" f.boot, f.b.meter "B" f.boot].map fun m =>
    (⟨m, cut, 5_000_000, 5_000_000⟩ : HeldLoad.Binding)
  let budgets := workers.map fun w => (⟨w, .cpuMilli, 2000, ⟨.resourceGroup, none⟩⟩ : HeldLoad.Budget)
  let config : HeldLoad.Config :=
    ⟨"guest", ⟨"ignored", now, now, now + 3000, bindings⟩, 1000, 1, budgets, #[]⟩
  expect (budgets.map (fun b => (HeldLoad.held config samples b)[0]!) == expectedHeld)
    "meter attribution or CPU conversion changed"
  -- The same synthetic one-slot recording costs 1900 on either worker.
  -- Keep citation age at one millisecond even with a real UTC cut.
  let provider : Provider := { base with
    clock
    select := fun req alt call => do
      let some t ← base.select req alt call | return none
      return some { t with selection.profile.recordedAtMs := now - 1 }
    prepare := fun _ => pure (config, workers.map fun w =>
      { (history .evaluation w (some 1900)) with profile.citation.recordedAtMs := now - 1 })
    fetch := fun tag => do
      onFetch
      observed.set expectedHeld
      return (tag, samples) }
  return (provider, fun snapshot => do
    seen.modify (·.push snapshot)
    planner snapshot)

private def check (held : Array (Option Nat)) (seen : Array Snapshot) : IO Unit := do
  if let #[some x, some y] := held then
    let #[snapshot] := seen | throw (IO.userError "missing measured comparison")
    let #[request] := snapshot.requests | throw (IO.userError "unexpected compared work")
    expect (snapshot.resources.map (·.held) == #[0, 0, 0, x, y] &&
      snapshot.resources.map (·.limit) == #[1, 1, 1, 2000, 2000] &&
      request.kind == .evaluation &&
      request.alternatives == #[⟨"A", "A", #[1, 0, 1, 1900, 0]⟩, ⟨"B", "B", #[0, 1, 1, 0, 1900]⟩])
      "wrong measured baseline or changed offers"
  else
    let #[none, some _] := held | throw (IO.userError "expected only A to be missing")
    expect seen.isEmpty "unsupported CPU was compared"

end Guest

private inductive Trial where | swap | stale | expired | race | shared deriving DecidableEq, Repr

private def runTrial (job : Build) (sqlite : System.FilePath) (iets : String) (trial : Trial)
    (guest : Option Guest.Fixture := none) : IO Unit :=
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
  let held ← IO.mkRef #[]
  let projected ← IO.mkRef #[]
  let live : DurableQueue.LiveComparison := fun lineage pool planner offers incumbent => do
    let provider := policy evaluation build original onFetch
    let (provider, planner) ← match guest with
      | some f => Guest.compare f provider onFetch held planner projected
      | none => pure (provider, planner)
    let clock := if trial == .expired then pure 12 else provider.clock
    let advice ← Measured.refine { provider with clock } lineage pool planner offers incumbent
    let machines := fun (plan : Snapshot.Plan) => plan.selected.map (·.alternative.machine)
    let (chosen, effect) := advice.result
    plans.modify (·.push (machines incumbent, machines chosen, effect))
    return advice
  let .stopped ← DurableQueue.run config true (live := some live)
    | throw (IO.userError "queue cancelled")
  -- Inline first fit considers evaluation first. In the deterministic trials
  -- the incumbent needs 600 + 500 milliCPU, the opposite placement 300 + 500.
  let mode := guest.map (·.mode)
  let fallback := trial == .stale || trial == .expired || mode == some "restart-a"
  let keep := fallback || mode == some "busy-b"
  let before := if trial == .shared then #["A"] else workers
  let after := if keep then before else if trial == .shared then #["B"] else workers.reverse
  let effect : PhaseAdvice.Effect := if fallback then .unavailable else if keep then .preserved else .changed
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
  let capacity ← store.capacity
  let (a, b) := if trial == .shared && keep then (1, 0) else (shared - 1, 1)
  expect (capacity.map (fun r => (r.name, r.held)) == #[("A", a), ("B", b), ("shared", shared)])
    "wrong named capacity charges"
  unless guest.isSome || trial == .race do return
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger "pool"
  let sweep : IO Unit := do
    let .stopped ← DurableQueue.run config true | throw (IO.userError "follow-up sweep cancelled")
  let finish : IO (Array Nat) := do
    sweep
    for key in [evaluation, build] do
      let .terminal .succeeded ← authority.read key | throw (IO.userError "lost terminal decision")
    let final := (← store.capacity).map (·.held)
    expect ((← authority.held).isEmpty && final == #[0, 0, 0] &&
      (← journal.pending).isEmpty) "settled work left capacity charged or was proposed again"
    return final
  if let some f := guest then
    Guest.check (← held.get) (← projected.get)
    let some grant ← authority.dispatch evaluation | throw (IO.userError "missing evaluation")
    let #[(_, #[worker], some outcome)] := seen | throw (IO.userError "missing guest plan")
    let label ← match outcome with
      | .unavailable => pure "unavailable"
      | .preserved => pure "preserved"
      | .changed => pure "changed"
      | .declined => throw (IO.userError "unexpected decline")
    -- A sealed evaluation still occupies the only shared slot. Later
    -- sweeps use plain first fit, without another telemetry comparison.
    let selected ← expected evaluation .evaluation worker source
    let settled ← evaluate sqlite dir iets worker store selected do
      sweep
      checkGrant authority selected .evaluation
      expect ((← authority.dispatch build).isNone && (← journal.pending).isEmpty &&
        (← store.capacity).map (·.held) == #[a, b, 1]) "waiting work bypassed the evaluation hold"
    let .terminal .succeeded ← authority.read evaluation | throw (IO.userError "evaluation still open")
    expect ((← authority.held).isEmpty && (← store.capacity).map (·.held) == #[0, 0, 0])
      "evaluation settlement did not release the whole reservation"
    sweep
    let waiting ← expected build .realization "A" original
    checkGrant authority waiting .realization
    let some next ← authority.dispatch build | throw (IO.userError "missing waiting realization")
    let charges := (← store.capacity).map (·.held)
    expect (charges == #[1, 0, 1] && (← authority.held) == #[(build, next.assignment)])
      "waiting realization did not acquire exactly A and the shared slot"
    realize job sqlite ledger authority waiting
    let final ← finish
    IO.println (Json.mkObj [("mode", toJson f.mode), ("held", toJson (← held.get)),
      ("worker", toJson worker), ("operation", toJson grant.operation.toNat),
      ("evaluationReports", toJson settled.terminal.reportCount),
      ("evaluationWorker", toJson settled.descriptor.authority),
      ("buildOperation", toJson next.operation.toNat), ("buildCharges", toJson charges),
      ("finalCharges", toJson final),
      ("effect", toJson label), ("charges", toJson (capacity.map (·.held)))]).compress

  if trial == .race then
    realize job sqlite ledger authority (← expected build .realization "A" original)
    let blocked ← expected evaluation .evaluation "B" original
    -- A is free. Without telemetry a fresh first fit would use A. A retry
    -- must preserve the exact prepared call for B while its rival holds B.
    sweep
    expect ((← journal.pending) == #[blocked] && (← authority.dispatch evaluation).isNone &&
      (← authority.held) == #[(rival, 0)]) "rerouted pending evaluation to A"
    let .committed ← authority.resolve rival 90 0 .succeeded | throw (IO.userError "rival decision")
    expect (← authority.release rival 0) "rival release"
    sweep
    checkGrant authority blocked .evaluation
    expect ((← journal.pending).isEmpty && (← authority.held) == #[(evaluation, 0)])
      "re-admission left a pending or duplicate charge"
    discard <| evaluate sqlite dir iets "B" store blocked
    discard finish

namespace Paired

private def batch (sqlite bin dir : System.FilePath) (iets builder system : String)
    (solver : Highs.Config) (pairs : Nat) (optimized : Bool) : IO Snapshot := do
  IO.FS.createDirAll (dir / "home")
  let registrations := dir / "registrations.sqlite"
  let ledger := dir / "ledger.sqlite"
  let evaluator ← SQLiteJobsetRunRegistry.openRegistry sqlite registrations
  let jobs ← SQLiteRealizationRegistration.openRegistration sqlite registrations
    DurableQueue.firstRealization DurableQueue.lastRealization
  let mut requests := #[]
  for i in [:pairs] do
    let path := dir / toString i
    IO.FS.createDirAll path
    let job ← localBuild path bin builder system (some (path / "build.json"))
    let p := { profile with source := profile.source.replace "fixture" s!"fixture-{i}" }
    let original : Inputs := ⟨p.binding iets, job⟩
    let invocation := (i + 1).toUInt64
    let .accepted eval ← evaluator.ensure "jobs".toUTF8 (toString i).toUTF8 ByteArray.empty
      (← enrollment .evaluation original invocation) | throw (IO.userError "evaluation enrollment")
    let evaluation : Key := ⟨eval.attempt.invocation, eval.attempt.number⟩
    expect (evaluation == ⟨invocation, 0⟩) "unexpected invocation"
    let .registered build ← jobs.ensure
      ⟨⟨⟨55 + invocation, 0⟩, ["ci", "job"], "out"⟩, 0, ← enrollment .realization original⟩
      | throw (IO.userError "realization enrollment")
    for (key, kind) in [(evaluation, Snapshot.Kind.evaluation), (build, .realization)] do
      requests := requests.push (key, kind, path, original, invocation, p)
  let limits : Array ResourceReservation.Limit :=
    #[⟨"A", pairs⟩, ⟨"B", pairs⟩, ⟨"shared", 2 * pairs⟩]
  let config : DurableQueue.Config := {
    sqlite := some sqlite, registrations, ledger, pool := "pool",
    resourceLimits := some limits, evaluationScopes := #["jobs"],
    remotePlanner := some { host := "localhost", port := 1 } }
  let trace ← IO.mkRef #[]
  -- Both policies use the same adapter seam. No network hop in either timing.
  let planner : DurableQueue.Planner := fun snapshot => do
    let start ← IO.monoNanosNow
    let plan ← if optimized then do
        let .ok (.candidate result .optimal) ← Highs.solve solver snapshot
          | throw (IO.userError "expected optimal plan")
        pure result.val
      else IO.ofExcept (← DurableQueue.planLocal none snapshot)
    let proposed ← IO.monoNanosNow
    IO.ofExcept (snapshot.validate plan)
    let checked ← IO.monoNanosNow
    trace.modify (·.push (snapshot, plan, proposed - start, checked - proposed))
    return .ok plan
  let ready ← IO.monoNanosNow
  let .stopped ← DurableQueue.run config true (some fun _ _ => pure fun _ => pure planner)
    | throw (IO.userError "queue cancelled")
  let #[(input, plan, plannerNs, replayNs)] ← trace.get | throw (IO.userError "expected one batch")
  let store ← ResourceReservedSQLite.openStore sqlite ledger "pool" limits
  let authority := store.authority
  let held ← authority.held
  expect (input.requests.size == 2 * pairs && plan.selected.size == requests.size &&
    held.size == requests.size && (← store.capacity).map (·.held) == #[pairs, pairs, 2 * pairs])
    "expected full plan and exact charges"
  -- Precheck all grants, then give each worker its selected subsequence.
  let actions ← requests.mapM fun (key, kind, path, original, invocation, p) => do
    let id := requestId key
    expect (input.requests.contains ⟨id, kind,
      #[⟨"A", "A", #[1, 0, 1]⟩, ⟨"B", "B", #[0, 1, 1]⟩]⟩ && held.contains (key, 0))
      "wrong offers or missing assignment"
    let some selected := plan.selected.find? (·.requestId == id) | throw (IO.userError "missing selection")
    let w := selected.alternative.machine
    let call ← expected key kind w original invocation
    checkGrant authority call kind
    let evaluation := kind == .evaluation
    let execute := do
      let before ← IO.monoNanosNow
      if evaluation then
        discard <| evaluate sqlite path iets w store call (selectedProfile := p) (sole := false)
      else
        realize original.build sqlite ledger authority call (some (path / "boundary"))
      let settled ← IO.monoNanosNow
      expect (!(← authority.held).contains (key, 0)) "settlement left a charge"
      return Json.mkObj [
        ("id", toJson id), ("worker", toJson w), ("operation", toJson call.operation),
        ("evaluation", toJson evaluation), ("pair", toJson (invocation.toNat - 1)),
        ("beforeNs", toJson before), ("settledNs", toJson settled)]
    return (w, execute)
  let tasks ← workers.mapM fun worker => IO.asTask (prio := .dedicated) do
    (actions.filter (·.1 == worker)).mapM (·.2)
  let results ← tasks.mapM fun task => do pure (← IO.wait task)
  let observations := (← results.mapM IO.ofExcept).flatten
  expect ((← authority.held).isEmpty && (← store.capacity).all (·.held == 0))
    "unexpected final charges"
  let result := Json.mkObj [("readyNs", toJson ready), ("plannerNs", toJson plannerNs),
    ("validationReplayNs", toJson replayNs), ("actions", toJson observations)]
  IO.FS.writeFile (dir / "trial.json") result.compress
  return input

private def run (sqlite bin root : System.FilePath) (iets builder system : String)
    (solver : Highs.Config) : IO Unit := do
  let dir := root / "current"
  for n in [1, 2, 4] do
    let trial := fun optimized => do
      let input ← batch sqlite bin dir iets builder system solver n optimized
      let policy := if optimized then "highs" else "first-fit"
      IO.FS.rename dir (root / s!"{n}-{policy}")
      pure input
    let first ← trial (n == 2)
    let second ← trial (n != 2)
    expect (first == second) "initial windows differ"

end Paired

def main (args : List String) : IO Unit := do
  if let ["--paired", sqlite, iets, bin, builder, system, root, solver, timeout] := args then
    return ← Paired.run sqlite bin root iets builder system ⟨solver, timeout, 5000⟩
  let synthetic : Build := {
    launch := { profile := "build", derivationPath := "/nix/store/fixture.drv", outputName := "out" }
    execute := fun _ => pure () }
  let prepare := fun (options : List String) => match options with
    | [] => pure synthetic
    | [bin, bash, system, dir] => localBuild dir bin bash system
    | _ => throw (IO.userError "expected NIX_BIN BASH SYSTEM PRIVATE_DIRECTORY")
  if let "--live" :: sqlite :: iets :: rest := args then
    let manager :: root :: boot :: mode :: a :: ai :: ag :: b :: bi :: bg :: options := rest
      | throw (IO.userError "expected systemctl, cgroup mount, boot, mode and two service witnesses")
    expect (["busy-a", "busy-b", "restart-a"].contains mode) "unknown CPU trial"
    return ← runTrial (← prepare options) sqlite iets .shared
      (some ⟨manager, root, boot, mode, ⟨a, ai, ag⟩, ⟨b, bi, bg⟩⟩)
  let sqlite :: iets :: options := args | throw (IO.userError "expected sqlite3 and iets")
  let job ← prepare options
  for trial in [Trial.swap, .stale, .expired, .race, .shared] do runTrial job sqlite iets trial
