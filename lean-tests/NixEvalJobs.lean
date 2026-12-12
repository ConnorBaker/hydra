import Hydra.Controller.ReportMaterialization
import Hydra.Evaluator.NixEvalJobs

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
  firstKnownOut : Option (List String × Nat) := none
  selectedDevNs : Option Nat := none
  elapsedNs : Nat := 0

private structure Run where
  table : Reports
  timing : Timing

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

private def collect (exe snapshot : String) (args : Array String) (producer : Producer) : IO Run := do
  let reports ← IO.mkRef (Ingestion.ReportTable.initial ⟨(exe, snapshot), args, exe⟩ : Reports)
  let timing ← IO.mkRef ({} : Timing)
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
      if let .ok ("x86_64-linux", job) := answer then
        let ns := (← IO.monoNanosNow) - start
        timing.modify (·.accept name job ns)
  let elapsedNs := (← IO.monoNanosNow) - start
  match outcome with
  | .ok () => return ⟨(← reports.get).finish (), { ← timing.get with elapsedNs }⟩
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
  let some (firstName, firstNs) := t.firstKnownOut
    | throw (IO.userError s!"no usable out report from {provider}")
  let some selectedNs := t.selectedDevNs
    | throw (IO.userError s!"no usable early.job dev report from {provider}")
  check (firstNs ≤ selectedNs && selectedNs ≤ t.elapsedNs) "invalid observation order"
  return Json.mkObj [
    ("args", toJson run.table.source.effectiveInputs),
    ("kind", "evaluator-sample"), ("provider", provider), ("executable", run.table.source.id.1),
    ("snapshot", run.table.source.id.2), ("pass", toJson pass), ("position", toJson position),
    ("records", toJson t.records), ("firstName", toJson firstName),
    ("firstKnownOutNs", toJson firstNs), ("selectedDevNs", toJson selectedNs),
    ("elapsedNs", toJson t.elapsedNs)]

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
  let t := ({} : Timing).accept ["floating"] (← requireJob a ["floating"]) 1
  let t := t.accept ["early", "job"] old 2
  check (t.firstKnownOut == some (["early", "job"], 2) && t.selectedDevNs.isNone)
    "unresolved path or segmented sibling triggered the wrong milestone"
  let t := t.accept ["early.job"] old 3
  check (t.firstKnownOut == some (["early", "job"], 2) && t.selectedDevNs == some 3)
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
