import HydraWeb.Jobsets.NativeWorker
import HydraCompletionSQLite.Store
import HydraWorkerRecoverySQLite.ReservationScope
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraRegistryLaws.StandingEvaluation.Release
import HydraRegistryLaws.Execution.ReleaseValidator
import Grpc
import HydraRegistryLaws.StandingEvaluation
import HydraEvaluationRpc.Grpc.Client
import HydraEvaluationNixCache.IetsJournal
import HydraIngestion.Remote
import HydraEvaluationSQLite.Journal
import Lean.Data.Json
import HydraWebGatewayLaws.Jobsets.ShardReattachment
import HydraCompletionSQLiteLaws.Store

namespace HydraNixpkgsReleaseJournalTest

open Lean Hydra.Controller Hydra.Evaluator

private abbrev RawReader := Journal.Reader ByteArray ByteArray ByteArray
private abbrev ReleaseBinding := UInt64 × ByteArray

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def attempt (invocation : String) : IO Journal.Attempt := do
  let some id := invocation.toNat?
    | throw (IO.userError "expected a decimal invocation identifier")
  require (id < UInt64.size) "invocation identifier exceeds UInt64"
  require (toString id == invocation) "expected a canonical decimal invocation identifier"
  return ⟨id.toUInt64, 0⟩

private def endpoint (address : String) : IO (String × UInt16) := do
  let [host, port] := address.splitOn ":"
    | throw (IO.userError "expected the host and port of the journal service")
  let some number := port.toNat?
    | throw (IO.userError "expected a decimal port")
  require (!host.isEmpty && number > 0 && number < 65536) "invalid host or port"
  return (host, number.toUInt16)

private def protectedReader (id : JournalAuthority.Id) (address : String) :
    IO (JournalAuthority.Reader id) := do
  let (host, port) ← endpoint address
  return Hydra.Evaluator.Grpc.readerAtAuthority { host, port } id

private def withReader (id : JournalAuthority.Id) (address : String)
    (action : RawReader → IO Unit) : IO Unit := do
  action (← protectedReader id address).reader

/-- Only the effective inputs participate in revision comparison.
The journal retains the entire envelope, including the capture command. -/
private structure ReleaseInput where
  invocation : String
  source : String
  executable : String
  args : List String
  deriving FromJson, ToJson

private def releaseSelection (system : String) :=
  ["hello", "coreutils"].map fun n => ([n, system], "out")

private structure Pin where
  root : String
  rev : String
  deriving FromJson

/-- Installed by the two-guest fixture independently of the capture request. -/
private structure SourcePolicy where
  version : Nat
  system : String
  executable : String
  instantiate : String
  earlier : Pin
  later : Pin
  deriving FromJson

private def SourcePolicy.expected (policy : SourcePolicy) (invocation : String) : IO ReleaseInput := do
  require (policy.version == 1 && policy.earlier.root != policy.later.root &&
    policy.earlier.rev != policy.later.rev) "invalid installed release policy"
  let pin ← match invocation with
    | "1" => pure policy.earlier
    | "2" => pure policy.later
    | _ => throw (IO.userError "unknown release invocation")
  let system := policy.system
  let short := (pin.rev.take 12).toString
  let release := pin.root ++ "/pkgs/top-level/release.nix"
  let selection := "jobs: { inherit (jobs) hello coreutils tarball; }"
  let names := (releaseSelection system).map Prod.fst ++ [["tarball"]]
  let source := Json.mkObj [
    ("system", toJson system), ("selection", toJson selection), ("jobs", toJson names),
    ("nixpkgs", toJson pin.root), ("release", toJson release), ("rev", toJson pin.rev),
    ("revCount", toJson 1), ("shortRev", toJson short)]
  let checkout := "{ outPath = builtins.storePath " ++ (toJson pin.root).compress ++
    "; revCount = 1; shortRev = " ++ (toJson short).compress ++ "; rev = " ++
    (toJson pin.rev).compress ++ "; revision = " ++ (toJson pin.rev).compress ++ "; }"
  let args := ["--gc-roots-dir", "/run/hydra-nixpkgs-release-journal/roots-" ++ invocation,
    "--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon",
    "--option", "allow-import-from-derivation", "false", "--argstr", "system", system,
    "--arg", "supportedSystems", (toJson [system]).compress, "--arg", "nixpkgs", checkout,
    "--select", selection, release]
  return ⟨invocation, source.compress, policy.executable, args⟩

private def checkedInput (attempt : Journal.Attempt) (binding : String) :
    IO (ReleaseInput × SourcePolicy) := do
  let input : ReleaseInput ← IO.ofExcept (Json.parse binding >>= fromJson?)
  require (input.invocation == toString attempt.invocation) "release invocation mismatch"
  let text ← IO.FS.readFile "/etc/hydra-nixpkgs-release-journal/source-policy.json"
  let policy : SourcePolicy ← IO.ofExcept (Json.parse text >>= fromJson?)
  let expected ← policy.expected input.invocation
  require (binding == (toJson expected).compress) "release input differs from installed pin"
  return (expected, policy)

private def releaseInput (attempt : Journal.Attempt) (binding : String) : IO ReleaseInput := do
  return (← checkedInput attempt binding).1

private def selectedJobs (source : Json) : IO (Array (List String)) := do
  let jobs : Array (List String) ← IO.ofExcept (source.getObjValAs? (Array (List String)) "jobs")
  require (!jobs.isEmpty) "select at least one release job"
  return jobs

private def allocation :=
  JobsetRunRegistry.Allocation.reserve "release" #[⟨"release", 1, 2⟩]

private def releaseRow (system : String) (raw : Json) (report : Iets.Report) :
    Except String (List String × Iets.Job) := do
  let .ok job := report.result
    | throw s!"release job {repr report.name} returned a diagnostic"
  let observed ← raw.getObjValAs? String "system"
  unless observed == system do throw "release system mismatch"
  unless (job.drvPath.startsWith "/nix/store/" && job.drvPath.endsWith ".drv" &&
    job.outputs.any (fun (name, _) => name == "out") &&
    job.outputs.all fun (name, path) =>
      !name.isEmpty && path.any (·.startsWith "/nix/store/")) do throw "missing named derivation output"
  return (report.name, job)

private def previewJobs (system : String) (rows : List Json) :=
  rows.mapM fun row => do releaseRow system row (← Iets.decodeReport row)

/-- Test oracle. Read the three fixed attributes directly without instantiating
derivations, traversing either report stream or building any outputs. -/
private def stockInventory (policy : SourcePolicy) (source : String) :
    IO (List (List String × Iets.Job)) := do
  let expr := r#"
    { manifest }:
    let
      pin = builtins.fromJSON manifest;
      release = import pin.release {
        inherit (pin) system;
        supportedSystems = [ pin.system ];
        nixpkgs = {
          inherit (pin) rev revCount shortRev;
          revision = pin.rev;
          outPath = builtins.storePath pin.nixpkgs;
        };
      };
      observe = attrPath:
        let job = builtins.foldl' (set: name: builtins.getAttr name set) release attrPath;
        in {
          inherit attrPath;
          inherit (job) drvPath system;
          outputs = builtins.listToAttrs (map (name: {
            inherit name;
            value = (builtins.getAttr name job).outPath;
          }) job.outputs);
        };
    in map observe pin.jobs
  "#
  let raw ← IO.Process.run { cmd := policy.instantiate, args := #[
    "--eval", "--json", "--strict", "--option", "allow-import-from-derivation", "false",
    "--expr", expr, "--argstr", "manifest", source] }
  let rows : List Json ← IO.ofExcept (Json.parse raw >>= fromJson?)
  IO.ofExcept (previewJobs policy.system rows)

/-- The accepted request records the exact binding and all stock jobs.
The report order is unknown until after capture. -/
private structure Submission where
  version : Nat
  binding : String
  selection : List (List String × String)
  jobs : List Json
  deriving FromJson, ToJson

private def Submission.decode (bytes : ByteArray) :
    Except String (Hydra.Release.Validator.Source × List (List String × String) × List (List String × Iets.Job)) := do
  let some text := String.fromUTF8? bytes | throw "invalid submission encoding"
  let saved : Submission ← Json.parse text >>= fromJson?
  unless saved.version == 2 do throw "unsupported release submission"
  let input : ReleaseInput ← Json.parse saved.binding >>= fromJson?
  let effective ← Json.parse input.source
  let names ← effective.getObjValAs? (List (List String)) "jobs"
  let jobs ← previewJobs (← effective.getObjValAs? String "system") saved.jobs
  unless names.Nodup ∧ (jobs.map Prod.fst).Perm names do throw "invalid discovery roster"
  return ((input.invocation, input.source, saved.binding), saved.selection, jobs)

private def capture (id : JournalAuthority.Id) (sqlite database executable invocation binding preview : String)
    (args : List String) : IO Unit := do
  let attempt ← attempt invocation
  let (input, policy) ← checkedInput attempt binding
  require (input.executable == executable && input.args == args) "release command mismatch"
  let effective ← IO.ofExcept (Json.parse input.source)
  let selected ← selectedJobs effective
  let selection := releaseSelection (← IO.ofExcept (effective.getObjValAs? String "system"))
  require (selected.toList == selection.map Prod.fst ++ [["tarball"]]) "changed discovery roster"
  let jobs : List Json ← IO.ofExcept (Json.parse preview >>= fromJson?)
  let request := (toJson (⟨2, binding, selection, jobs⟩ : Submission)).compress.toUTF8
  let (source, _, offered) ← IO.ofExcept (Submission.decode request)
  let stock ← stockInventory policy input.source
  require (decide (stock.Perm offered)) "stock release inventory mismatch"
  let db : System.FilePath := database
  let journal := (← SQLiteJournal.openProtected sqlite database id).store
  let .unknown ← journal.reader.readPage attempt 0 1
    | throw (IO.userError "release attempt already exists")
  -- The fixture serializes captures and retains both files. Allocation uses
  -- the greatest invocation across all scopes, even for a new trigger.
  let ledger := db.addExtension "runs"
  let runs ← SQLiteJobsetRunRegistry.recoverAssigned sqlite ledger ⟨← IO.ofExcept allocation, none⟩
  require (← SQLiteJobsetRunRegistry.byInvocation sqlite ledger 2).isNone "release range exhausted"
  if invocation == "1" then
    require (← SQLiteJobsetRunRegistry.byInvocation sqlite ledger 1).isNone "release range already used"
  else
    let some first ← runs.lookup id.val.toUTF8 "1".toUTF8
      | throw (IO.userError "missing first release trigger")
    require (first.attempt == ⟨1, 0⟩ &&
      first.binding == (toJson (← policy.expected "1")).compress.toUTF8) "changed first release trigger"
    let .ok tail ← Remote.pollFresh journal.reader first.attempt first.binding selected.size none 1
      | throw (IO.userError "missing first release tail")
    require (tail.reports.isEmpty &&
      tail.terminal == some ⟨selected.size, IetsJournal.encodeTerminal .completed⟩)
      "missing first release completion"
  let token := invocation.toUTF8
  let pinned : StandingEvaluation.ResolvedInput String String String String :=
    ⟨⟨invocation, input.source, binding⟩, executable⟩
  let permits := fun (q : ByteArray × ByteArray) (pair : String × String) =>
    q.1 == pair.1.toUTF8 && q.2 == request && (source.1, source.2.1) == pair
  let some (.accepted run) ← StandingEvaluation.registerPinned runs id.val.toUTF8
    ⟨[(token, request)], []⟩ permits token request pinned (fun x => x.source.provenance.toUTF8)
    | throw (IO.userError "missing new release trigger")
  require (run.attempt == attempt) "release trigger allocated the wrong invocation"
  match ← IetsJournal.capture journal run.attempt run.binding executable args.toArray with
  | .ok (.sealed count (.ok ())) =>
    require (count == selected.size)
      s!"the selected release slice reported {count} jobs, expected {selected.size}"
  | .ok (.sealed _ (.error (.commandFailed code diagnostic))) =>
    throw (IO.userError s!"Iets exited with status {code}\n{diagnostic}")
  | .ok (.unsealed _ (.error (.processFailed cause))) => throw cause
  | .error (.beginFailed cause) | .error (.appendFailed _ cause) |
    .error (.evaluatorFailed _ cause) | .error (.sealFailed _ cause) => throw cause
  | _ => throw (IO.userError "the pinned Nixpkgs release slice did not complete and seal")

/-- The caller freezes the preview before capture and separately retains
the segmented names in SQLite ordinal order immediately after capture. -/
private structure Offer where
  binding : String
  jobs : List Json
  order : List (List String)
  deriving FromJson

private def declared (job : Iets.Job) (output : String) : Option (String × String) := do
  let some path ← job.outputs.toList.lookup output | none
  return (job.drvPath, path)

private def observe (raw : RawReader) (attempt : Journal.Attempt) (binding offer : String) :
    IO ((UInt64 × String) × Array (List String × Iets.Job)) := do
  let input ← releaseInput attempt binding
  let source ← IO.ofExcept (Json.parse input.source)
  let selected ← selectedJobs source
  let system ← IO.ofExcept (source.getObjValAs? String "system")
  let expected : Offer ← IO.ofExcept (Json.parse offer >>= fromJson?)
  let offered ← IO.ofExcept (previewJobs system expected.jobs)
  let reader := IetsJournal.reader raw
  let mut cursor := Remote.Cursor.initial attempt binding.toUTF8
  let mut observed : Array (List String × Iets.Job) := #[]
  for ordinal in [:selected.size] do
    let progress ← match ← Remote.poll reader cursor 1 with
      | .ok progress => pure progress
      | .error cause => throw (IO.userError s!"remote page validation at ordinal {ordinal}: {repr cause}")
    let #[entry] := progress.reports
      | throw (IO.userError "expected exactly one report on the current page")
    require (entry.ordinal == ordinal) "unexpected report ordinal"
    let row ← IO.ofExcept (releaseRow system (← IO.ofExcept (Json.parse entry.report.2)) entry.report.1)
    observed := observed.push row
    require (progress.cursor.next == ordinal + 1) "cursor did not advance by one report"
    if ordinal + 1 == selected.size then
      require (progress.cursor.outcome == some .completed) "the final page lost its successful terminal"
    else
      require progress.cursor.outcome.isNone "a partial page prematurely completed the cursor"
    cursor := progress.cursor
  let .ok tail ← Remote.pollFresh reader attempt binding.toUTF8 cursor.next none 1
    | throw (IO.userError "the sealed cursor lost its final offset")
  require (tail.source == binding.toUTF8 && tail.reports.isEmpty &&
    tail.terminal == some ⟨selected.size, .completed⟩) "the closed tail lost its source or marker"
  require (cursor.attempt == attempt && cursor.source == binding.toUTF8 &&
    cursor.outcome == some .completed) "standing demand requires the bound completed observation"
  require (StandingEvaluation.matchesInventory expected.binding.toUTF8 tail.source
    selected.toList offered observed.toList) "release inventory mismatch"
  -- The independent preview supplies the expected declarations. Only
  -- the recorded history supplies the ordering, including after restart.
  let projected := StandingEvaluation.orderedOutputs (selected.toList.map (·, "out"))
    (fun (report, _) => (report.name, report.result.toOption)) declared cursor.received.toList
  let claims ← expected.order.mapM fun name => do
    let some job := offered.lookup name | throw (IO.userError "unknown cited release job")
    let some (drv, path) := declared job "out" | throw (IO.userError "missing cited output")
    pure (some (name, drv, "out", path))
  require (projected == claims) "release citation mismatch"
  return ((cursor.attempt.invocation, input.source), observed)

private def verify (raw : RawReader) (attempt : Journal.Attempt) (binding offer : String) : IO Unit := do
  let ((invocation, source), rows) ← observe raw attempt binding offer
  let jobs := rows.map fun (name, job) => Json.mkObj [
    ("name", toJson name), ("drvPath", toJson job.drvPath),
    ("outputs", Json.mkObj (job.outputs.toList.map fun (key, path) => (key, toJson path)))]
  IO.println (Json.mkObj [("invocation", toJson invocation), ("source", ← IO.ofExcept (Json.parse source)),
    ("jobs", .arr jobs)]).compress

private structure CopyPlan where
  producer : String
  rank : Nat
  receiver : String
  epoch : Nat
  name : List String
  output : String
  deriving FromJson, DecidableEq

private structure Built where
  binding : String
  retry : Nat
  ordinal : Nat
  drvPath : String
  artifact : String
  deriving FromJson, ToJson, DecidableEq

private structure ObjectRow where
  path : String
  narHash : String
  narSize : Nat
  references : List String
  deriving FromJson

private def ObjectRow.entry (row : ObjectRow) :=
  (row.path, (row.narHash, row.narSize), row.references)

private structure Copy where
  plan : CopyPlan
  built : Built
  origin : List ObjectRow
  received : List ObjectRow
  deriving FromJson

/-- Replay the entire discovery inventory before checking just the selected
copy. The driver supplies the expected plan independently of the receipt and
verifies both recursive store reads under their respective trust policies. -/
private def verifyCopy (raw : RawReader) (attempt : Journal.Attempt)
    (address binding offer expected evidence : String) : IO Unit := do
  let plan : CopyPlan ← IO.ofExcept (Json.parse expected >>= fromJson?)
  require (plan.producer == address) "release producer mismatch"
  let copy : Copy ← IO.ofExcept (Json.parse evidence >>= fromJson?)
  let ((_, source), rows) ← observe raw attempt binding offer
  let system ← IO.ofExcept (Json.parse source >>= (·.getObjValAs? String "system"))
  require (plan.name == ["hello", system] && plan.output == "out") "unexpected release selection"
  let some (ordinal, (_, job)) := rows.toList.zipIdx.map Prod.swap |>.find? (·.2.1 == plan.name)
    | throw (IO.userError "missing release job")
  let some (drv, path) := declared job plan.output | throw (IO.userError "missing declared output")
  let built : Built := ⟨binding, attempt.number.toNat, ordinal, drv, path⟩
  require (StandingEvaluation.matchesCopy (plan, built) (copy.plan, copy.built) path
    (copy.origin.map ObjectRow.entry) (copy.received.map ObjectRow.entry)) "release copy mismatch"

private def verifyStanding (raw : RawReader) (earlier : Journal.Attempt) (earlierSource earlierOffer : String)
    (later : Journal.Attempt) (laterSource laterOffer : String) : IO Unit := do
  -- The fixture supplies two accepted requests. Replay determines their qualifying evidence.
  let first : ReleaseBinding := (earlier.invocation, (← releaseInput earlier earlierSource).source.toUTF8)
  let second : ReleaseBinding := (later.invocation, (← releaseInput later laterSource).source.toUTF8)
  require (first.1 < second.1 && first.2 != second.2) "expected two distinct ordered release bindings"
  let recheck (request : ReleaseBinding) :=
    StandingEvaluation.recheck fun id : UInt64 => decide (request.1 ≤ id)
  let everyRevision (request : ReleaseBinding) :=
    StandingEvaluation.everyRevision (fun id : UInt64 => decide (request.1 ≤ id)) request.2

  let ((id, source), _) ← observe raw later laterSource laterOffer
  let laterBinding : ReleaseBinding := (id, source.toUTF8)
  let laterOnly : StandingEvaluation.Snapshot ReleaseBinding UInt64 ByteArray :=
    ⟨[first, second], [laterBinding]⟩
  require (laterOnly.outstanding recheck).isEmpty "the later result should discharge both rechecks"
  require (laterOnly.outstanding everyRevision == [first])
    "the first exact release request must remain outstanding"

  let ((id, source), _) ← observe raw earlier earlierSource earlierOffer
  let earlierBinding : ReleaseBinding := (id, source.toUTF8)
  let both := { laterOnly with qualified := earlierBinding :: laterOnly.qualified }
  require (both.outstanding recheck).isEmpty "the earlier result reopened a recheck"
  require (both.outstanding everyRevision).isEmpty "both exact release requests should be discharged"

namespace Family
open Hydra.Release.Validator StandingEvaluation

private structure Pin where
  invocation : String
  binding : String
  rank : Nat
  deriving FromJson

private structure Route where
  tools : Hydra.Web.Jobsets.Tools
  port : Nat
  system : String
  deriving FromJson

private def Route.openPool (route : Route) (sqlite runs : System.FilePath) :
    IO Hydra.Web.Jobsets.NativeWorker.Pool :=
  Hydra.Web.Jobsets.NativeWorker.openSQLite sqlite runs "release" 4 {
    name := "release", host := "127.0.0.1", port := route.port
    scope := .dynamic ⟨"release", route.tools.store, route.tools.store, #[route.system]⟩
  } route.tools

private def authority (sqlite runs : System.FilePath) : IO (String × String) := do
  let (lineage, some scope) ← Hydra.Agent.ReservationScope.observeSQLite sqlite runs .evidenced
    | throw (IO.userError "missing release worker activation")
  return (lineage, scope)

/-- Bind the worker policy while both registration tables are still empty. -/
def provision (sqlite db : System.FilePath) (raw : String) : IO Unit := do
  let route : Route ← IO.ofExcept (Json.parse raw >>= fromJson?)
  let runs := db.addExtension "runs"
  discard <| SQLiteJobsetRunRegistry.openWithRange sqlite runs (← IO.ofExcept allocation)
  discard <| SQLiteRealizationRegistration.openRegistration sqlite runs 1 4
  discard <| Hydra.Completion.SQLite.openGuardedStore sqlite runs
  discard <| route.openPool sqlite runs
  IO.println (toJson (← authority sqlite runs)).compress

private structure Policy where
  route : Route
  worker : String × String
  system : String
  producer : String
  receiver : String
  pins : List Pin
  deriving FromJson

/-- The driver keeps this descriptor with the actual Nix result. The result
must give exactly the selected derivation and named output. -/
private structure Assignment where
  name : Path
  request : Nat
  generation : Nat
  built : Built
  deriving FromJson, ToJson, DecidableEq

private structure Evidence where
  builds : List Assignment
  origin : List ObjectRow
  received : List ObjectRow
  receiver : String
  epoch : Nat
  deriving FromJson

private structure Entry where
  report : Iets.Job
  intent : RealizationHandoff.SelectedIntent
  job : Job
  source : Source
  attempt : Attempt

private def Entry.descriptor (e : Entry) (k : Hydra.Completion.Key) : Assignment :=
  ⟨e.intent.origin.name, k.request.toNat, k.generation.toNat,
   ⟨e.source.2.2, e.attempt.2.2, e.job.ordinal, e.job.derivation, e.job.artifact⟩⟩

private structure Queue where
  pool : Hydra.Web.Jobsets.NativeWorker.Pool
  store : Hydra.Completion.ReservedStore (Decision := Hydra.Completion.Evidenced.Decision ByteArray)
  tools : Hydra.Web.Jobsets.Tools

private def recoverQueue (sqlite runs : System.FilePath) (policy : Policy) : IO Queue := do
  require (policy.system == policy.route.system && (← authority sqlite runs) == policy.worker)
    "changed release worker authority"
  let pool ← policy.route.openPool sqlite runs
  let store ← Hydra.Completion.ReservedSQLite.openEvidenceStore sqlite runs "release" 4
  let some lineage := store.lineage | throw (IO.userError "missing worker lineage")
  require (lineage.identity == policy.worker.1 && (← authority sqlite runs) == policy.worker)
    "changed release ledger"
  return ⟨pool, store, policy.route.tools⟩

/-- Require the exact first grant, winning assignment and accepted terminal
reference. Unmanaged execution keeps the reservation charged. -/
private def Queue.completed (queue : Queue) (entry : Entry) (key : Hydra.Completion.Key) :
    IO NativePublication.Completed := do
  let offer ← IO.ofExcept (queue.pool.offer entry.report entry.job.output)
  let (.terminal .succeeded, some completed) ←
    NativePublication.readCompleted queue.store (offer.firstCall key)
    | throw (IO.userError "missing exact release worker receipt")
  let result := completed.receipt.result
  require (completed.handle.key == key && result.derivationPath == entry.job.derivation &&
      result.outputName == entry.job.output && result.path == entry.job.artifact &&
      result.targetStore == queue.tools.store && result.storeDir == queue.tools.storeDir.toString)
    "wrong realized release output"
  require ((← queue.store.held).contains (key, completed.handle.dispatch.assignment))
    "missing release worker charge"
  return completed

private def Queue.dispatch (queue : Queue) (entry : Entry) (key : Hydra.Completion.Key) :
    IO Unit := do
  let offer ← IO.ofExcept (queue.pool.offer entry.report entry.job.output)
  require (← queue.pool.lookupGrantReceipt (offer.firstCall key)).isNone "expected unused release grant"
  discard <| queue.pool.advance key entry.report entry.job.output
  let some (.recorded (.granted _)) ← queue.pool.lookupGrantReceipt (offer.firstCall key)
    | throw (IO.userError "missing release grant")
  -- The returned Boolean also requires retirement. Only the terminal
  -- evidence decides success, even when the grant remains held.
  for _ in [:600] do
    if let .terminal .. ← queue.store.authority key then
      discard <| queue.completed entry key
      IO.println (toJson (entry.descriptor key)).compress
      return
    IO.sleep 100
    discard <| queue.pool.advanceGranted key entry.report entry.job.output
  throw (IO.userError "release worker did not complete")

private def decode (system : String) (bytes : ByteArray) : Option (Path × Option Iets.Job) := do
  let (r, raw) ← (IetsJournal.decodeReport bytes).toOption
  let observed ← (Json.parse raw >>= (·.getObjValAs? String "system")).toOption
  guard (observed == system)
  return (r.name, r.result.toOption)

/-- The offer was frozen before evaluation. Its order was separately
retained immediately after capture. Recover the original SQLite trigger
before comparing both projections with protected remote reads. -/
private def collect (id : JournalAuthority.Id) (sqlite db : System.FilePath)
    (policy : Policy) (offers : List Offer) :
    IO (Manifest × List Entry × List Release.Seal) := do
  require (policy.pins.map (·.invocation) == ["1", "2"] &&
    policy.pins.map (·.rank) == [1, 2] && offers.length == 2) "release roster mismatch"
  let runs ← SQLiteJobsetRunRegistry.recoverAssigned sqlite (db.addExtension "runs")
    ⟨← IO.ofExcept allocation, none⟩
  let inventory ← runs.inventory id.val.toUTF8
  require (inventory.size == 2) "unexpected release trigger inventory"
  let reader ← protectedReader id policy.producer
  let candidates ← policy.pins.mapM fun pin => do
    let requested ← attempt pin.invocation
    let input ← releaseInput requested pin.binding
    let source : Source := (pin.invocation, input.source, pin.binding)
    return ((policy.producer, requested.invocation.toNat, requested.number.toNat), source, pin.rank)
  let selection := releaseSelection policy.system
  let m : Manifest := ⟨selection, candidates, policy.worker.1, (policy.receiver, 1)⟩
  let mut entries := []
  let mut seals := []
  for (a, source, _) in candidates, offer in offers do
    let some run := inventory.toList.lookup source.1.toUTF8
      | throw (IO.userError "missing original trigger")
    require (run.attempt == (← attempt source.1) &&
      run.binding == source.2.2.toUTF8 && offer.binding == source.2.2) "release trigger mismatch"
    let effective ← IO.ofExcept (Json.parse source.2.1)
    let required ← selectedJobs effective
    let system ← IO.ofExcept (effective.getObjValAs? String "system")
    require (system == policy.system && required.toList == names m ++ [["tarball"]])
      "changed discovery roster"
    let offered ← IO.ofExcept (previewJobs policy.system offer.jobs)
    let jobs := offered.filter fun row => (names m).contains row.1
    let preview : Release.Preview ByteArray Iets.Job := ⟨(id.val, 1), a, source, run.binding, jobs⟩
    let full : Release.Replay.Inventory Iets.Job := ⟨required.toList, offered, offer.order⟩
    let some retained ← Release.Replay.readAccepted (fun b => (Submission.decode b).toOption)
      full m preview (decode system) declared
      (IetsJournal.encodeTerminal .completed)
      (fun s => s.2.2.toUTF8) run policy.producer 1 reader 1 3
      | throw (IO.userError "missing protected release seal or inventory mismatch")
    require (retained.count == 3 && offer.order.length == 3) "wrong release inventory size"
    seals := retained :: seals
    for (name, output) in selection do
      let ordinal := offer.order.idxOf name
      let some report := jobs.lookup name | throw (IO.userError "missing release job")
      let some (drv, path) := declared report output
        | throw (IO.userError "missing release declaration")
      require (retained.reports[ordinal]? == some (some (name, drv, output, path)))
        "release declaration moved in protected history"
      let bytes := (toJson (source, drv, output, path)).compress.toUTF8
      let intent : RealizationHandoff.SelectedIntent := ⟨⟨run.attempt, name, output⟩, ordinal, bytes⟩
      entries := (⟨report, intent, ⟨ordinal, drv, output, path⟩, source, a⟩ : Entry) :: entries
  return (m, entries.reverse, seals)

private def validate (queue : Queue) (journal : String) (m : Manifest) (entries : List Entry) (seals : List Release.Seal)
    (keys : List Hydra.Completion.Key) (ev : Evidence) : IO Unit := do
  let assigned := entries.zip keys
  let descriptors := assigned.map fun (e, k) => e.descriptor k
  require (ev.builds == descriptors) "build is not the original assigned result"
  let completed ← assigned.mapM fun (entry, key) => queue.completed entry key
  require ((← queue.store.held).size == 4) "unexpected release worker charges"
  let destination := (ev.receiver, ev.epoch)
  require (descriptors.all fun d => matchesCopy m.destination destination d.built.artifact
    (ev.origin.map ObjectRow.entry) (ev.received.map ObjectRow.entry)) "joint closure mismatch"
  for winner in completed do
    let result := winner.receipt.result
    let [root] := ev.received.filter (·.path == result.path)
      | throw (IO.userError "missing or duplicate release root")
    require (root.narHash == result.narHash && root.narSize == result.narSize)
      "worker and receiver artifacts disagree"
  let scan := fun a =>
    let selected := entries.filter (·.attempt == a)
    let src := ((m.candidates.lookup a).map Prod.fst).getD ("", "", "")
    (⟨a, src, selected.map (fun e => (e.intent.origin.name, .ok e.job)), names m, true⟩ : Scan)
  let read := fun a => seals.find? (·.attempt == a)
  let history := fun a => (read a).map fun h =>
    let original := h.reports.zipIdx.filterMap fun (report, i) => do
      let (n, drv, out, path) ← report
      return (n, Except.ok (⟨i, drv, out, path⟩ : Job))
    let rows := (names m).filterMap fun n => original.find? (·.1 == n)
    (⟨a, h.source, rows, rows.map Prod.fst, true⟩ : Scan)
  let rows : List (Origin × Binding) := assigned.map fun (e, k) =>
    (⟨e.attempt, e.intent.origin.name, e.job.output⟩, e.job.ordinal, (e.source, e.job), k)
  let receipts : List (Path × Receipt) := (entries.zip completed).map fun (e, winner) =>
    (e.intent.origin.name, ⟨winner.handle.key, e.job, winner.receipt.result.path⟩)
  let left : Batch := ⟨m.registry, (receipts.take 2).map Prod.snd⟩
  let right : Batch := ⟨m.registry, (receipts.drop 2).map Prod.snd⟩
  let objects := fun (table : List ObjectRow) => table.map fun r => (r.path, r.references)
  let observed : Observations := ⟨scan, history, ⟨m.registry, 5, rows⟩, [left, right],
    ⟨m.destination, objects ev.origin⟩⟩
  let cut := (journal, 1)
  let revision := ("nixpkgs-release", 1)
  let packet : Release.Assembly := ⟨m, cut, [⟨revision, left⟩, ⟨revision, right⟩],
    ⟨destination, objects ev.received⟩⟩
  let check : Joint.Check := fun _ rs => rs.map Prod.fst == names m
  let compare := Release.Assembly.validate m observed check cut read revision
  let [(first, _, _), (later, _, _)] := m.candidates | throw (IO.userError "release pins")
  let candidates := Joint.candidates m observed (Release.confirmed observed check cut read)
  require (candidates.map Prod.fst == [first, later]) "both release pins must qualify"
  let some [(winner, selected)] := compare packet | throw (IO.userError "missing unique release")
  let fields := fun (r : Path × Receipt) => (r.1, r.2.key, r.2.job, r.2.artifact)
  require (winner == later && selected.map fields == (receipts.drop 2).map fields)
    "wrong winner or receipt"
  let renamed := m.candidates.map fun (a, s, rank) => (a, s, 3 - rank)
  let mixed := right.successes.take 1 ++ left.successes.drop 1
  require ((compare { packet with manifest.candidates := renamed }).isNone &&
    (compare { packet with batches := [⟨revision, left⟩, ⟨revision, { right with successes := mixed }⟩] }).isNone &&
    (compare { packet with receiver.cut := (ev.receiver, ev.epoch + 1) }).isNone)
    "crossed rank, receipt or receiver epoch"
  IO.println (toJson (descriptors.drop 2)).compress

private inductive Action where
  | enroll
  | dispatch (request : String)
  | release (evidence : String)

private def process (id : JournalAuthority.Id) (sqlite db : System.FilePath)
    (policy offers : String) (action : Action) : IO Unit := do
  let config : Policy ← IO.ofExcept (Json.parse policy >>= fromJson?)
  let previews : List Offer ← IO.ofExcept (Json.parse offers >>= fromJson?)
  let (m, entries, seals) ← collect id sqlite db config previews
  let intents := db.addExtension "runs"
  let queue ← recoverQueue sqlite intents config
  if let .enroll := action then
    let registry ← SQLiteRealizationRegistration.openRegistration sqlite intents 1 4
    require (← registry.observe).isEmpty "expected fresh registration"
    for e in entries do
      let .registered _ ← registry.ensure e.intent | throw (IO.userError "registration failed")
  -- One extra row detects an unexpected assignment without creating a
  -- missing registry on the read path.
  let retained := (← SQLiteRealizationRegistration.page sqlite intents none 5).toList
  require (decide (retained.map Prod.fst = entries.map Entry.intent)) "changed release registration"
  let keys := retained.map Prod.snd
  require (keys == [⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩]) "unexpected release keys"
  match action with
  | .enroll => IO.println (toJson (entries.zipWith Entry.descriptor keys)).compress
  | .dispatch request =>
    let some (entry, key) := (entries.zip keys).find? (fun pair => toString pair.2.request == request)
      | throw (IO.userError "unregistered release request")
    queue.dispatch entry key
  | .release raw => validate queue id.val m entries seals keys (← IO.ofExcept (Json.parse raw >>= fromJson?))

end Family

private def command (id : JournalAuthority.Id) : List String → IO Unit
  | ["provision", sqlite, db, route] => Family.provision sqlite db route
  | ["enroll", sqlite, db, policy, offers] => Family.process id sqlite db policy offers .enroll
  | ["dispatch", sqlite, db, policy, offers, request] =>
    Family.process id sqlite db policy offers (.dispatch request)
  | ["release", sqlite, db, policy, offers, evidence] => Family.process id sqlite db policy offers (.release evidence)
  | "capture" :: sqlite :: database :: executable :: invocation :: source :: preview :: "--" :: args =>
    capture id sqlite database executable invocation source preview args
  | ["ready", address] => withReader id address fun reader => do
    let .unknown ← reader.readPage ⟨0, 0⟩ 0 1
      | throw (IO.userError "the journal did not return unknown for an unused attempt")
    pure ()
  | ["verify", address, invocation, source, offer] => do
    let attempt ← attempt invocation
    withReader id address fun reader => verify reader attempt source offer
  | ["verify-copy", address, invocation, source, offer, plan, evidence] => do
    let attempt ← attempt invocation
    withReader id address fun reader => verifyCopy reader attempt address source offer plan evidence
  | ["verify-standing", address, earlierId, earlierSource, earlierOffer,
      laterId, laterSource, laterOffer] => do
    let earlier ← attempt earlierId
    let later ← attempt laterId
    withReader id address fun reader =>
      verifyStanding reader earlier earlierSource earlierOffer later laterSource laterOffer
  | ["reject-source", address, invocation, source] => do
    let attempt ← attempt invocation
    withReader id address fun reader => do
      let .error .wrongSource ← Remote.poll reader (.initial attempt source.toUTF8) 1
        | throw (IO.userError "a mismatched revision binding was accepted")
      pure ()
  | _ => throw (IO.userError "expected capture, ready, verify, verify-copy, verify-standing, reject-source, provision, enroll, dispatch or release")

def run (args : List String) : IO Unit := do
  let authority :: rest := args | throw (IO.userError "expected protected journal authority")
  command (← IO.ofExcept (JournalAuthority.parse authority)) rest

end HydraNixpkgsReleaseJournalTest
