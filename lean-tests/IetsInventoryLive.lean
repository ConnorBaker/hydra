import HydraEvaluation.IetsInventoryLive
import HydraEvaluationSQLite.Journal

open Hydra.Evaluator
open Hydra.Evaluator.IetsInventoryJournal
open Hydra.Evaluator.ShardPlanner (Geometry geometry)

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def expression := r#"
  let d = derivation { name = "live-inventory"; system = "x86_64-linux"; builder = "/bin/sh"; };
  in {
    good = d;
    nested = { a = d; b = d; "literal.π" = 9; inaccessible = throw "unexamined descendant"; };
    blocked = { recurseForDerivations = throw "cannot decide traversal"; hidden = d; };
    broken = throw "inaccessible subtree";
  }
  "#

private def options : Array String := #["--workers", "2", "--force-recurse", "--no-instantiate",
  "--pure-eval", "--option", "allow-import-from-derivation", "false", "--max-jobs", "0"]

private def trustedContext := "pinned Iets collector, pure fixture, no IFD".toUTF8

private abbrev JournalStore := Journal.Store ByteArray ByteArray ByteArray

private def prepare (executable : System.FilePath) (partition : Geometry) (chunk : Fin partition.count)
    (number : UInt64) (args : Array String := options) (context : ByteArray := trustedContext) :
    Except String (IetsInventoryLive.Launch partition) :=
  IetsInventoryLive.prepare "live collector fixture" ⟨912, number⟩ chunk executable (.expression expression) context args

private def route {partition : Geometry} (launch : IetsInventoryLive.Launch partition)
    (store : JournalStore) : Resolve := fun requested =>
  pure (if requested == launch.invocation.producer then some store.reader else none)

private def recordLaunch {partition : Geometry} (store : JournalStore)
    (launch : IetsInventoryLive.Launch partition) (watch : List String) :
    IO (Sealed partition × Option (Nat × ByteArray)) := do
  let observed ← IO.mkRef (#[] : Array ByteArray)
  let early ← IO.mkRef (none : Option (Nat × ByteArray))
  let recording : JournalStore := { store with append := fun attempt ordinal bytes => do
    check (ordinal == (← observed.get).size) "collector changed physical delivery order"
    let receipt ← store.append attempt ordinal bytes
    check (receipt == .appended) "a fresh collector row was not committed"
    let .page page ← store.reader.readPage attempt ordinal 1
      | throw (IO.userError "the committed live row could not be read")
    let #[row] := page.reports | throw (IO.userError "a live receipt supplied the wrong page")
    check (page.terminal.isNone && row.ordinal == ordinal && row.report == bytes)
      "the committed row differed from the live bytes or acquired a premature terminal marker"
    if let .ok (.report ⟨name, .ok _⟩) := decode launch.invocation row.report then
      if name == watch then early.set (some (ordinal, row.report))
    observed.modify (·.push bytes)
    return receipt }
  let .ok (.sealed count (.ok ())) ← Iets.withProcesses fun processes =>
      IetsInventoryLive.capture recording launch 128 (some processes)
    | throw (IO.userError "the pinned mixed collector did not seal")
  let original ← observed.get
  let sealed ← IO.ofExcept ((← replay launch.invocation (route launch store) 1 128).mapError reprStr)
  check (count == original.size && count == sealed.terminal.reportCount &&
    (sealed.rows.map (·.raw)) == original) "replay reordered or modified a mixed collector row"
  check (original.all fun row => row[row.size - 1]? == some 10) "capture lost a JSONL terminator"
  return (sealed, ← early.get)

private def runPartition (executable : System.FilePath) (store : JournalStore) (partition : Geometry)
    (chunk : Fin partition.count) (number : UInt64) (force : Bool := true) : IO Unit := do
  let args := if force then options else options.filter (· != "--force-recurse")
  let launch ← IO.ofExcept (prepare executable partition chunk number args)
  let (sealed, early) ← recordLaunch store launch ["good"]
  let projected ← IO.ofExcept (sealed.project.mapError reprStr)
  if partition.count == 1 then
    let some (ordinal, raw) := early | throw (IO.userError "no pre-seal positive")
    let some good := projected.reportAt ["good"] | throw (IO.userError "lost early positive")
    check (good.ordinal == ordinal && good.raw == raw && (sealed.cover [["good"], ["absent"]]).isSome)
      "a diagnostic displaced a committed job or unrelated omission"
    let hidden := ["blocked", "hidden"]
    let diagnostic := if force then ["blocked", "recurseForDerivations"] else ["blocked"]
    let some (.error cause) := projected.answer diagnostic | throw (IO.userError "lost traversal diagnostic")
    check (!cause.fatal && cause.message.contains "cannot decide traversal" && (sealed.cover [diagnostic]).isNone)
      "the traversal diagnostic decided membership"
    check ((projected.omission hidden).isNone && (sealed.cover [["good"], hidden]).isSome == force)
      "a successful exit concealed the missing traversal"
    check ((sealed.requireJobs [⟨["good"], []⟩, ⟨hidden, []⟩]).isSome == force)
      "a successful terminal or equal derivation path substituted for the required hidden job"
    if force then
      let some (.ok job) := projected.answer hidden | throw (IO.userError "forced traversal missed a real job")
      let some (.ok sibling) := projected.answer ["good"] | throw (IO.userError "missing sibling")
      check (job.drvPath == sibling.drvPath) "forced traversal returned a different job"
    else
      check ((projected.answer hidden).isNone) "a blocked descendant acquired a report"
  let target := ["nested", "missing", "job"]
  if force then
    check ((projected.omission target).isSome == (partition.owner target == chunk))
      "the live inventory certified an omission in the wrong partition"
    check ((projected.reportAt ["nested", "a"]).isSome == (partition.owner ["nested", "a"] == chunk))
      "the live inventory moved or lost a committed positive"
  check ((projected.omission ["broken", "unknown"]).isNone) "a live diagnostic supplied structural coverage"
  if partition.count == 1 && force then
    check (sealed.rows.any fun row => match row.event with
      | .inventory frame => frame.children.contains "literal.π"
      | _ => false) "the live collector lost the Unicode branch child"
    check ((projected.reportAt ["broken"]).isSome && (projected.reportAt ["good"]).isSome)
      "the mixed collector did not retain both a positive and diagnostic"
  let closed ← Iets.withProcesses pure
  let .ok .existing ← IetsInventoryLive.capture store launch 128 (some closed)
    | throw (IO.userError "resuming the exact journal attempted to spawn again")
  let changed ← IO.ofExcept (prepare executable partition chunk number args "other context".toUTF8)
  let .error .beginConflict ← IetsInventoryLive.capture store changed 128 (some closed)
    | throw (IO.userError "the existing attempt accepted a different command binding")
  let otherAuthority ← IO.ofExcept (IetsInventoryLive.prepare "different journal authority" ⟨912, number⟩ chunk
    executable (.expression expression) trustedContext args)
  let .error .beginConflict ← IetsInventoryLive.capture store otherAuthority 128 (some closed)
    | throw (IO.userError "the existing attempt accepted a different journal authority")

-- Two aggregates with literal top-level member names. Inventory mode
-- suppresses Iets' own rewriting, so use stock Nix to read the relation.
private def aggregate (member : String) := r#"
  let d = derivation { name = "aggregate"; outputs = [ "out" ]; system = "x86_64-linux"; builder = "/bin/sh"; };
      agg = name: d // { _hydraAggregate = true; constituents = [ name ]; };
  in { top = agg "mid"; mid = agg "# ++ (Lean.toJson member).compress ++ "; leaf = d; }"

private structure Declared where
  name : String
  members : List String
  drv : String
  output : String
  deriving Lean.FromJson

private def declarations (stock expression : String) : IO (List Declared) := do
  let inspect := r#"
    jobs:
    let literal = s: builtins.isString s && builtins.match "[a-z]+" s != null;
        read = name:
          let j = jobs.${name};
              members = if j._hydraAggregate or false then j.constituents
                        else assert !(j ? constituents); [];
          in assert literal name && j.type == "derivation" && j.outputs == ["out"];
             assert builtins.all literal members;
             { inherit name members; drv = j.drvPath; output = j.outPath; };
    in map read (builtins.attrNames jobs)
  "#
  let raw ← IO.Process.run { cmd := stock, args := #["--eval", "--strict", "--json",
    "--pure-eval", "--option", "allow-import-from-derivation", "false", "--expr",
    "(" ++ inspect ++ ") (" ++ expression ++ ")"] }
  IO.ofExcept (Lean.Json.parse raw >>= Lean.fromJson?)

private def checkAggregate {partition : Geometry} (executable : System.FilePath) (stock : String)
    (store : JournalStore) (chunk : Fin partition.count) (number : UInt64) (member : String)
    (complete : Bool) : IO (List Iets.Job) := do
  let bind := fun expression => IetsInventoryLive.prepare "aggregate fixture" ⟨912, number⟩
    chunk executable (.expression expression) trustedContext options
  let source := aggregate member
  let launch ← IO.ofExcept (bind source)
  let declared ← declarations stock source
  check (declared.map (fun row => (row.name, row.members)) ==
    [("leaf", []), ("mid", [member]), ("top", ["mid"])]) "stock Nix missed a direct edge"
  let table : List JobRequirement := declared.map fun row => ⟨[row.name], row.members.map ([·])⟩
  let (sealed, some (ordinal, bytes)) ← recordLaunch store launch ["leaf"]
    | throw (IO.userError "missing early aggregate member")
  let root := ["top"]
  let some p := sealed.reportTree | throw (IO.userError "missing named tree")
  let jobs ← declared.mapM fun row => do
    let some (.ok job) := p.answer [row.name] | throw (IO.userError "lost declared job")
    check (job.drvPath == row.drv && job.outputs == #[("out", some row.output)])
      "stock declaration differs from mixed report"
    return job
  check (sealed.requireJobs [⟨root, [["mid"]]⟩]).isSome "direct member was absent"
  let closed := sealed.requireClosure launch.invocation root
  check ((closed table).isSome == complete) "transitive member coverage"
  if !complete then
    check ((p.omission [member]).isSome && (sealed.requireJobs table).isNone)
      "an absent member became an available job"
    -- A caller inventing a leaf at mid can hide the missing dependency.
    check (closed [⟨root, [["mid"]]⟩, ⟨["mid"], []⟩]).isSome
      "the collector unexpectedly supplied the hidden edge"
  check ((closed (table.filter (·.target != ["mid"]))).isNone &&
    (closed (table ++ table)).isNone) "defaulted a missing or ambiguous edge row"
  let other ← IO.ofExcept (bind (aggregate (if complete then "absent" else "leaf")))
  check ((sealed.requireClosure other.invocation root table).isNone)
    "accepted the other expression's producer"
  let replayed ← IO.ofExcept ((← replay launch.invocation (route launch store) 1 128).mapError reprStr)
  let projected ← IO.ofExcept (replayed.project.mapError reprStr)
  let some early := projected.reportAt ["leaf"] | throw (IO.userError "lost early member")
  check (early.ordinal == ordinal && early.raw == bytes) "closure decision displaced a positive"
  return jobs

def main (args : List String) : IO Unit := do
  let [iets, sqlite, database, stock] := args | throw (IO.userError "expected IETS SQLITE DATABASE NIX_INSTANTIATE")
  let executable : System.FilePath := ⟨iets⟩
  let store ← SQLiteJournal.openJournal ⟨sqlite⟩ ⟨database⟩
  let singleton ← IO.ofExcept (geometry 1 1 2)
  let some only := singleton.chunks[0]? | throw (IO.userError "missing singleton producer")
  for override in #[#["--chunks", "2"], #["--chunk=0"], #["--chunk-depth", "2"], #["--"],
      #["--worker"], #["--worker-args-from-pipe"], #["--constituents"], #["--emit-branch-inventory"],
      #["--max-memory-size", "0"], #["--max-memory-size", "4096", "--max-memory-size", "1"],
      #["--expr", "null"], #["-Enull"]] do
    check (!(prepare executable singleton only 0 (options ++ override)).isOk)
      s!"accepted a competing collector option: {repr override}"
  runPartition executable store singleton only 1
  runPartition executable store singleton only 5 false
  let present ← checkAggregate executable stock store only 6 "leaf" true
  let missing ← checkAggregate executable stock store only 7 "absent" false
  check (present == missing) "changed edges altered the named jobs"
  for expression in [aggregate "leaf.*", "{ nested.job = 1; }"] do
    let .error _ ← (declarations stock expression).toBaseIO
      | throw (IO.userError "unsupported aggregate syntax supplied edges")
  let split ← IO.ofExcept (geometry 2 2 2)
  for chunk in split.chunks do
    runPartition executable store split chunk (2 + chunk.val.toUInt64)
  let bounded ← IO.ofExcept (prepare executable singleton only 4)
  let .ok (.unsealed 1 (.error (.callbackFailed _))) ← Iets.withProcesses fun processes =>
    IetsInventoryLive.capture store bounded 1 (some processes)
    | throw (IO.userError "a collector exceeding its row budget produced a seal")
  let .error .incomplete ← replay bounded.invocation (route bounded store) 1 128
    | throw (IO.userError "the bounded prefix acquired an observed terminal journal")
  IO.println "Live Iets capture retained mixed collector rows and bounded incomplete replays"
