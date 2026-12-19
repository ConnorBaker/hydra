import HydraQueue.ReportMaterialization
import HydraEvaluationNixCache.IetsBackend
import HydraEvaluationNixCache.NixEvalJobs

/-! Compare finite observations of closed, immutable jobsets. These runs
exercise evaluation only. Neither producer writes derivations to the store. -/

open Lean Hydra.Evaluator Hydra.Controller.ReportMaterialization

private abbrev Reports :=
  Ingestion.ReportTable (String × String) (Array String) String (String × Iets.Job) Iets.Diagnostic Unit

private abbrev Producer :=
  Backend (Iets.Report × String) Iets.Job Iets.Diagnostic (Except Iets.RunError Unit)

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private structure Timing where
  records : Nat := 0
  firstReport : Option (List String × Bool × Nat) := none
  firstKnownOut : Option (List String × Nat) := none
  selectedDevNs : Option Nat := none
  elapsedNs : Nat := 0
  localSealNs : Nat := 0

-- Fields 16 and 17 of Linux proc_pid_stat. The command can contain spaces
-- and closing parentheses. Count only waited children, excluding this driver.
private structure ChildTicks where
  user : Nat
  system : Nat
  deriving ToJson, DecidableEq

private def childTicks (stat : String) : Option ChildTicks := do
  let _ :: suffixes := stat.splitOn ") " | none
  let fields := (← suffixes.getLast?).splitOn " "
  return ⟨← (← fields[13]?).toNat?, ← (← fields[14]?).toNat?⟩

private def readTicks : IO (Option ChildTicks) := do
  let .ok stat ← (IO.FS.readFile "/proc/self/stat").toBaseIO | return none
  return childTicks stat

private def delta (before after : Option ChildTicks) : Option ChildTicks := do
  let a ← before
  let b ← after
  guard (a.user ≤ b.user && a.system ≤ b.system)
  return ⟨b.user - a.user, b.system - a.system⟩

private structure Run where
  table : Reports
  timing : Timing
  waitedChildTicks : Option ChildTicks

private def known (job : Iets.Job) (output : String) : Bool :=
  !job.drvPath.isEmpty && job.outputs.any fun (name, path) =>
    name == output && path.any (!·.isEmpty)

-- A usable report here supports a selection with a known output path.
-- No realization, existence check or certified discovery coverage is implied.
private def Timing.accept (t : Timing) (name : List String) (job : Iets.Job) (ns : Nat) : Timing :=
  { t with
    firstKnownOut := if t.firstKnownOut.isNone && known job "out" then some (name, ns)
      else t.firstKnownOut
    selectedDevNs := if name == ["early.job"] && known job "dev" then some ns
      else t.selectedDevNs }

private def Timing.insert (t : Timing) (name : List String)
    (answer : Except Iets.Diagnostic (String × Iets.Job)) (ns : Nat) : Timing :=
  let t := { t with firstReport := t.firstReport.or (some (name, answer.isOk, ns)) }
  match answer with
  | .ok ("x86_64-linux", job) => t.accept name job ns
  | _ => t

private def collect (exe snapshot : String) (args : Array String) (producer : Producer) : IO Run := do
  let reports ← IO.mkRef (Ingestion.ReportTable.initial ⟨(exe, snapshot), args, exe⟩ : Reports)
  let timing ← IO.mkRef ({} : Timing)
  -- One serial producer, no other child waits between these readings.
  -- Detached work and descendants the producer did not reap can escape.
  let before ← readTicks
  -- Include process startup, delivery, ingestion and callback backpressure.
  let start ← IO.monoNanosNow
  let outcome ← producer.run fun event => do
    let (name, result) := producer.interpret event
    let json ← IO.ofExcept (Json.parse event.2)
    let answer ← match result with
      | .ok job => do
        let system ← IO.ofExcept (json.getObjValAs? String "system")
        pure (.ok (system, observeJob job))
      | .error diagnostic => pure (.error diagnostic)
    let (disposition, next) := (← reports.get).offer name answer
    check (disposition == .inserted || disposition == .duplicate) s!"conflict at {name} from {exe}"
    reports.set next
    timing.modify fun t => { t with records := t.records + 1 }
    if disposition == .inserted then
      let ns := (← IO.monoNanosNow) - start
      timing.modify (·.insert name answer ns)
  let elapsedNs := (← IO.monoNanosNow) - start
  match outcome with
  | .ok () =>
    reports.modify (·.finish ())
    let localSealNs := (← IO.monoNanosNow) - start
    let after ← readTicks
    return ⟨← reports.get, { ← timing.get with elapsedNs, localSealNs }, delta before after⟩
  | .error (.commandFailed code stderr) => throw (IO.userError s!"{exe} exited {code}\n{stderr}")
  | .error (.invalidReport line message) => throw (IO.userError s!"{exe} line {line} {message}")
  | .error (.callbackFailed e) | .error (.prelaunchRejected e) | .error (.processFailed e) => throw e

private def requireJob (table : Reports) (name : List String) : IO Iets.Job := do
  match table.reports[name]? with
  | none => throw (IO.userError s!"{table.source.id} has unknown result for {name}")
  | some (.error d) => throw (IO.userError s!"{table.source.id} failed at {name}\n{d.message}")
  | some (.ok (system, job)) =>
    check (system == "x86_64-linux") s!"unexpected system {system} for {name}"
    return job

private def diagnostic (table : Reports) : IO String := do
  let some (.error d) := table.reports[["broken"]]?
    | throw (IO.userError s!"{table.source.id} did not report the expected diagnostic")
  check (!d.fatal && (d.message.splitOn "\n").any (·.trimAscii == "error: comparison failure".toSlice))
    s!"unexpected diagnostic from {table.source.id}\n{d.message}"
  return d.message

private def selected (job : Iets.Job) : IO String := do
  let some (_, some path) := job.outputs.find? (·.1 == "dev")
    | throw (IO.userError "missing known dev output")
  return path

private def sample (run : Run) (provider : String) (pass position : Nat) : IO Json := do
  let t := run.timing
  let some (name, success, reportedNs) := t.firstReport
    | throw (IO.userError s!"no inserted report from {provider}")
  let some (firstName, firstNs) := t.firstKnownOut
    | throw (IO.userError s!"no usable out report from {provider}")
  let some selectedNs := t.selectedDevNs
    | throw (IO.userError s!"no usable early.job dev report from {provider}")
  check (reportedNs ≤ firstNs && firstNs ≤ selectedNs && selectedNs ≤ t.elapsedNs &&
    t.elapsedNs ≤ t.localSealNs) "invalid observation order"
  let hz := (← IO.getEnv "HYDRA_COMPARE_CLK_TCK").bind String.toNat? |>.filter (· > 0)
  let ticks := hz.bind fun _ => run.waitedChildTicks
  let unavailable := if hz.isNone then some "missing clock tick rate"
    else if ticks.isNone then some "missing or decreasing waited-child counters" else none
  let executable := run.table.source.id.1
  let command := if provider == "iets" then #[executable, "eval-jobs"] else #[executable]
  return Json.mkObj [
    ("args", toJson run.table.source.effectiveInputs),
    ("argv", toJson (command ++ run.table.source.effectiveInputs)),
    ("kind", "evaluator-sample"), ("provider", provider), ("executable", executable),
    ("snapshot", run.table.source.id.2), ("pass", toJson pass), ("position", toJson position),
    ("schedule", "serial ABBA per snapshot"), ("cacheWarmth", Json.null),
    ("IETS_CACHE", toJson (← IO.getEnv "IETS_CACHE")),
    ("firstReportName", toJson name), ("firstReportIsJob", toJson success), ("firstReportNs", toJson reportedNs),
    ("uniqueReports", toJson run.table.reports.size), ("duplicates", toJson (t.records - run.table.reports.size)),
    ("records", toJson t.records), ("firstName", toJson firstName),
    ("firstKnownOutNs", toJson firstNs), ("selectedDevNs", toJson selectedNs),
    ("elapsedNs", toJson t.elapsedNs), ("localSealNs", toJson t.localSealNs),
    ("cpuSource", "/proc/self/stat cutime,cstime"), ("ticksPerSecond", toJson hz),
    ("waitedChildTicks", toJson ticks), ("cpuUnavailable", toJson unavailable)]

private def comparePair (left right : Reports) (pass : Nat) : IO Unit := do
  for name in [["common"], ["early.job"], ["early", "job"], ["floating"]] do
    let a ← requireJob left name
    let b ← requireJob right name
    check (a = b)
      s!"binding mismatch at {name} on pass {pass} for {left.source.id.2}\n{a.drvPath} {a.outputs}\n{b.drvPath} {b.outputs}"
    check (!a.drvPath.isEmpty) s!"missing derivation at {name}"
    if name != ["floating"] then
      check (a.outputs.all fun (_, path) => path.any (!·.isEmpty)) s!"unexpected unresolved path at {name}"
    if name != ["early.job"] then
      check (a.outputs.map Prod.fst == #["out"]) s!"unexpected output names at {name}"
    if pass == 1 then IO.println s!"{(toJson name).compress} x86_64-linux {a.drvPath} {a.outputs}"
  let a ← diagnostic left
  let b ← diagnostic right
  if a != b then
    IO.println s!"diagnostic text differs\n{left.source.id.1}\n{a}\n{right.source.id.1}\n{b}"
  for table in [left, right] do
    check (table.reports.size == 5) s!"unexpected additional name from {table.source.id}"
    check ((← requireJob table ["floating"]).outputs == #[("out", none)])
      "unresolved output changed"
    let early ← requireJob table ["early.job"]
    check (early.outputs.map Prod.fst == #["dev", "out"]) "unexpected early outputs"
    let reversed := { early with outputs := early.outputs.reverse }
    check (observeJob reversed = early && (← selected reversed) == (← selected early))
      "output enumeration order affected selection"
  let text := if a == b then "same" else "different"
  IO.println s!"pass {pass} four bindings agree, diagnostic name, severity and cause agree, text {text}"

private def compareRevision (iets nej snapshot : String) : IO (Reports × Array Json) := do
  -- Match worker and memory settings. The evaluators differ in how they
  -- enforce their memory limits. Reverse order on the second pass.
  let args := #["--workers", "1", "--max-memory-size", "1024", "--no-instantiate", snapshot]
  let runIets := collect iets snapshot args (Iets.backend iets args)
  let runNej := collect nej snapshot args (NixEvalJobs.backend nej args)
  IO.println s!"input {args} coverage uncertified"
  let iets1 ← runIets
  let nej1 ← runNej
  comparePair iets1.table nej1.table 1
  let nej2 ← runNej
  let iets2 ← runIets
  comparePair iets2.table nej2.table 2
  for name in [["common"], ["early.job"], ["early", "job"], ["floating"]] do
    check ((← requireJob iets1.table name) = (← requireJob iets2.table name))
      s!"binding changed on repeat at {name} for {snapshot}"
  return (iets1.table, #[← sample iets1 "iets" 1 1, ← sample nej1 "nix-eval-jobs" 1 2,
    ← sample nej2 "nix-eval-jobs" 2 1, ← sample iets2 "iets" 2 2])

def main (args : List String) : IO Unit := do
  let measured := childTicks "42 (worker) name) R 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15"
  check (measured == some ⟨13, 14⟩ && (childTicks "42 (worker) R 1").isNone &&
    delta measured measured == some ⟨0, 0⟩ && (delta none measured).isNone &&
    (delta measured (some ⟨12, 20⟩)).isNone && (delta measured (some ⟨20, 13⟩)).isNone)
    "invalid waited-child accounting"
  let [iets, nej, first, second] := args
    | throw (IO.userError "expected IETS NIX_EVAL_JOBS SNAPSHOT_A SNAPSHOT_B")
  check (first != second && iets != nej) "expected distinct snapshots and producers"
  let (a, samplesA) ← compareRevision iets nej first
  let (b, samplesB) ← compareRevision iets nej second
  for name in [["common"], ["early", "job"], ["floating"]] do
    check ((← requireJob a name) = (← requireJob b name)) s!"unexpected change at {name}"
  let old ← requireJob a ["early.job"]
  let new ← requireJob b ["early.job"]
  check (old.drvPath != new.drvPath && (← selected old) != (← selected new))
    "changed revision did not change both selected derivation and output"
  -- Exercise the timing selection independently of producer order and speed.
  let t := ({} : Timing).insert ["broken"] (.error ⟨"comparison failure", false⟩) 0
  let t := t.insert ["floating"] (.ok ("x86_64-linux", ← requireJob a ["floating"])) 1
  let t := t.insert ["early", "job"] (.ok ("x86_64-linux", old)) 2
  check (t.firstKnownOut == some (["early", "job"], 2) && t.selectedDevNs.isNone)
    "unresolved path or segmented sibling triggered the wrong milestone"
  let t := t.insert ["early.job"] (.ok ("x86_64-linux", old)) 3
  check (t.firstReport == some (["broken"], false, 0) &&
    t.firstKnownOut == some (["early", "job"], 2) && t.selectedDevNs == some 3)
    "selected report failed to preserve the first usable observation"
  -- A later revision can legitimately differ. Within one invocation the
  -- same two facts would conflict, and the first remains authoritative.
  let fresh : Reports := .initial a.source
  let (_, accepted) := fresh.offer ["early.job"] (.ok ("x86_64-linux", old))
  let (disposition, retained) := accepted.offer ["early.job"] (.ok ("x86_64-linux", new))
  check (disposition == .conflict && (← requireJob retained ["early.job"]) = old)
    "changed binding replaced accepted work"
  let calls ← IO.mkRef 0
  let result ← (NixEvalJobs.backend nej b.source.effectiveInputs).run fun _ => do
    calls.modify (· + 1)
    throw (IO.userError "stop delivery")
  let .error (.callbackFailed _) := result | throw (IO.userError "consumer failure lost")
  check ((← calls.get) == 1) "continued delivery after callback failure"
  -- Keep volatile measurements out of the deterministic Nix output. Only
  -- compare costs once both pairs and the cross-revision checks have passed.
  IO.println "Across revisions only early.job changes its derivation and selected dev path."
  (← IO.getStdout).flush
  for row in samplesA ++ samplesB do IO.eprintln row.compress
