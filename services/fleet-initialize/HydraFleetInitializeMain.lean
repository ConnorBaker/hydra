module

import HydraEvaluationApi.JournalAuthority
import HydraFoundation.Cli
import HydraFoundation.Hex
import HydraFoundationIo.Fs
import HydraQueue.Installation

/-! Grouped PostgreSQL bootstrap. The high-level installer serializes one
trusted evidence directory. Hosts with split logins and Kubernetes with
create-only writer Pods supply their own transport journals and use the same
stage commands. Never derive authorization from an exit status alone. -/

open Lean (Json toJson)
open Hydra.GroupedInstallation
open System (FilePath)

private abbrev Run := ExceptT UInt32 IO

private def check (b : Bool) (message : String) : Run Unit := do
  unless b do throwThe IO.Error (IO.userError message)

private def decode (x : Except String α) : Run α := liftM (IO.ofExcept x)

private def get (obj : Json) (key : String) : Run Json :=
  decode (obj.getObjVal? key)

private def text (obj : Json) (key : String) : Run String := do
  decode (← get obj key).getStr?

private def parse (raw : String) : Run Json := do
  match Json.parse raw with
  | .ok value => return value
  | .error _ => throwThe IO.Error (IO.userError "Repeated fleet field or invalid JSON response")

private def call (cmd : String) (args : Array String) (input : Option String := none) : Run String := do
  let out ← IO.Process.output {cmd, args} input
  if out.exitCode != 0 then
    IO.eprintln s!"{cmd} failed ({out.exitCode}); preserve original intent and reconcile"
    throwThe UInt32 out.exitCode
  return out.stdout

private def invoke (cmd : String) (args : Array String) (config : Json) : Run String :=
  IO.FS.withTempFile fun file path => do
    file.putStr config.compress
    file.flush
    call cmd (args.push path.toString)

private def journal (slot : String) (config : Json) (token : Option String := none)
    (recover := false) : Run String := do
  let target ← get config "postgresJournal"
  check ((← text target "service") == "journal_" ++ slot &&
    (← get target "epoch") == toJson 0) "Unexpected physical journal"
  let flags := match token with
    | none => #["--provision-journal"]
    | some tag => #[if recover then "--recover-journal" else "--provision-journal-for", tag]
  if !recover && token.isNone then discard <| invoke "hydra-evaluator-worker" #["--validate-journal"] config
  let raw ← invoke "hydra-evaluator-worker" flags config
  let result := (raw.dropSuffix "\n").toString
  discard <| decode (Hydra.Evaluator.JournalAuthority.parse result)
  return result

private def validateLane (lane : String) (s : Json) : Run Unit := do
  let port ← decode (← get s "port").getNat?
  let rule ← get s "rule"
  check ((← text s "jobset") == lane && (← text rule "profile") == "lane-" ++ lane &&
    !(← text s "host").isEmpty && port > 0 && port ≤ 65535 &&
    (← text (← get s "source") "service") == "source_" ++ lane &&
    (← text (← get s "ledger") "service") == "ledger_" ++ lane &&
    (← text (← get s "managed") "service") == "managed" &&
    (← get s "groupedManaged") == .bool true) "Invalid grouped setup"

-- Fresh source and ledger do not imply a fresh attachment: its intent
-- commits on managed first. Reject an interrupted writer even after a stale
-- operator backup lost its local intent. Never invoke a continuation here.
private def uninitialized (lane : String) (request : Json) : Run Unit := do
  let flag := if lane == "b" then "--inspect-attach-installation" else "--inspect-installation"
  let evidence ← parse (← invoke "hydra-managed-warm-setup-postgres" #[flag] request)
  check (evidence == Json.mkObj [("status", .str "uninitialized"), ("resumable", .bool false),
      ("kind", .str (if lane == "b" then "attach-group" else "setup"))])
    "Not an uninitialized lane: reconcile the original installation"

private def setup (lane : String) (s : Json) (recover : Bool := false) : Run Json := do
  validateLane lane s
  let rule ← get s "rule"
  discard <| decode (Hydra.Evaluator.JournalAuthority.parse (← text rule "authority"))
  let attach := lane == "b"
  if attach then
    let pins ← decode (← get s "existingManaged").getObj?
    let limits ← decode (← get (Json.obj pins) "resourceLimits").getArr?
    check (pins.size == 7 && !limits.isEmpty && limits.all (·.getObj?.isOk)) "Invalid group attachment"
    for k in ["ledgerHistory", "evaluationOrigin", "realizationOrigin", "pool", "scope", "wireHistory"] do
      check (!(← text (Json.obj pins) k).isEmpty) "Missing group binding"
  unless recover do uninitialized lane s
  let flags := if recover then #[if attach then "--recover-attach-receipt" else "--recover-receipt"]
               else if attach then #["--attach-group"] else #[]
  let receipt ← parse (← invoke "hydra-managed-warm-setup-postgres" flags s)
  for key in ["jobset", "host", "port", "project"] do
    check ((← get receipt key) == (← get s key)) "Setup receipt does not match request"
  check ((← get (← get receipt "managedWarmQueue") "rule") == rule) "Conflicting setup rule"
  return receipt

private def pin (s authority : Json) : Run Json := do
  return s.setObjVal! "rule" ((← get s "rule").setObjVal! "authority" authority)

-- Validate the journal and setup templates for BOTH lanes before provisioning.
-- The two values generated by future writes (journal IDs and managed pins)
-- are represented only for decoding. These placeholders never go to writers.
private def preflight (request : Json) : Run Unit := do
  let a ← get request "setup_a"
  let b ← get request "setup_b"
  let fields ← decode request.getObj?
  if fields.contains "evaluationRouting" then
    check (request.getObjValD "evaluationRouting" == .str "shared-v1") "Invalid evaluation routing"
    check ((← get a "host") == (← get b "host") && (← get a "port") == (← get b "port"))
      "Shared evaluation requires one primary endpoint"
  for lane in ["a", "b"] do
    let s ← get request ("setup_" ++ lane)
    validateLane lane s
    check ((← get (← get s "rule") "authority").isNull) "Unexpected journal pin"
    let target ← get (← get request ("eval_" ++ lane)) "postgresJournal"
    check ((← text target "service") == "journal_" ++ lane &&
      (← get target "epoch") == toJson 0) "Unexpected journal target"
    discard <| invoke "hydra-evaluator-worker" #["--validate-journal"] (← get request ("eval_" ++ lane))
    let sample := String.ofList (List.replicate 64 '0')
    let cfg ← pin s (.str ("hydra-journal-v1:" ++ sample))
    if lane == "a" then
      discard <| invoke "hydra-managed-warm-setup-postgres" #["--validate-setup"] cfg
    else
      let pins := Json.mkObj [("evaluationOrigin", .str sample), ("realizationOrigin", .str sample),
        ("ledgerHistory", .str sample), ("pool", .str "warm"), ("wireHistory", .str sample),
        ("scope", .str sample), ("resourceLimits", ← get a "realizationResourceLimits")]
      discard <| invoke "hydra-managed-warm-setup-postgres" #["--validate-attach-group"]
        (cfg.setObjVal! "existingManaged" pins)

private def first (request : Json) : Run Json := do
  preflight request
  let a ← get request "setup_a"
  let primary ← journal "a" (← get request "eval_a")
  let standby ← journal "b" (← get request "eval_b")
  check (primary != standby) "Aliased journal authorities"
  let receipt ← setup "a" (← pin a (.str primary))
  return Json.mkObj [("authorities", toJson [primary, standby]), ("receipt_a", receipt)]

private structure RosterStep where
  flag : String
  «omit» : List String
  deriving Lean.FromJson

private structure RosterPlan where
  lanes : List String
  steps : List RosterStep
  deriving Lean.FromJson

private def rosters (request : Json) : Run Unit := do
  let some path ← IO.getEnv "HYDRA_FLEET_ROSTER" | throwThe IO.Error (IO.userError "missing packaged roster plan")
  let plan ← liftM (Hydra.Cli.readJsonFile path : IO RosterPlan)
  check (plan.lanes == ["a", "b"] && !plan.steps.isEmpty && (← decode request.getObj?).size == 2)
    "Expected both roster lanes"
  let configs ← plan.lanes.mapM fun lane => do
    let full ← get request lane
    let obj ← decode full.getObj?
    check ((← text full "jobset") == lane && (← get full "groupedManaged") == .bool true &&
      (← get full "managedSuccessorPolicy").getObj?.isOk) "Invalid roster configuration"
    discard <| invoke "hydra-evaluation-reconciler-postgres" #["--validate-roster"] full
    return obj
  for cfg in configs do
    for step in plan.steps do
      discard <| invoke "hydra-evaluation-reconciler-postgres" #[step.flag]
        (.obj (step.«omit».foldl (fun o k => o.erase k) cfg))

-- A coordinator with access to all seven application logins may run the
-- whole installation directly. Split-login platforms use the commands
-- below *only* behind their own durable create-before-dispatch barrier.
private def observe (phase : String) : Run Json := do
  let raw ← call "hydra-fleet-observe" #[phase]
  if phase == "fresh" then
    check raw.isEmpty "Unexpected fresh observation"
    return .null
  parse raw

private def project (phase : String) (plan live boot : Json) : Run Json := do
  let some expr ← IO.getEnv "HYDRA_FLEET_PLAN" | throwThe IO.Error (IO.userError "missing packaged plan")
  let input := Json.mkObj [("phase", .str phase), ("plan", plan), ("live", live), ("boot", boot)]
  parse (← call "nix-instantiate" #["--store", "dummy://", "--strict", "--eval", "--json",
    "--arg-from-stdin", "request", expr] (some input.compress))

private def publish (dir : FilePath) (name : String) (j : Json) : Run Unit := do
  let target := dir / name
  check (← Hydra.Fs.publishOnce (dir / ".staging") target (j.compress ++ "\n").toUTF8)
    "Installation evidence already exists"
  -- publishOnce supplies exclusivity but flushes userspace buffers only.
  discard <| call "sync" #["--", target.toString, dir.toString]

private def read? (dir : FilePath) (name : String) : Run (Option Json) := do
  if ← Hydra.Fs.regularFile? (dir / name) then return some (← Hydra.Cli.parseJsonFile (dir / name))
  return none

-- The last local reply may be missing. With the ORIGINAL intent only,
-- a native read-only operation can recover its exact committed result. A
-- roster has no such receipt; its live scope alone cannot seal a lost reply.
private def confirmed (dir : FilePath) (name : String) (intent : Json) (mode : Mode)
    (issue : Run Json) (recover : Option (Run Json)) : Run Json := do
  let prior ← read? dir (name ++ ".intent")
  let saved ← read? dir (name ++ ".receipt")
  check (prior.all (· == intent)) "Different installation intent"
  let reply ← match prior, recover with
    | some _, some read => do
      let live ← read
      check (saved.all (· == live)) "Original installation receipt changed"
      pure (some live)
    | _, _ => pure saved
  let evidence : Evidence := {
    sameIdentity := true, original := true, started := prior.isSome,
    receipt := reply.isSome, current := true, quiescent := false, complete := false, fresh := prior.isNone }
  match Hydra.GroupedInstallation.decide mode evidence, reply with
  | .issue, none =>
    publish dir (name ++ ".intent") intent
    let receipt ← issue
    publish dir (name ++ ".receipt") receipt
    return receipt
  | .read, some receipt => return receipt
  | _, _ => throwThe IO.Error (IO.userError s!"{name}: missing or changed evidence; reconcile, never retry a writer")

private def recovered (dir : FilePath) (mode : Mode) (step : String) (receipt : Json) (lost : Bool) : Run Json := do
  if lost && mode == .resume then publish dir (step ++ ".receipt") receipt
  return Json.mkObj [("step", .str step), ("receipt", receipt)]

private def installation (pause : Bool) (mode : Mode) (dir : FilePath) (plan : Json) (replacement : Option Json) : Run Json := do
  let settings ← get plan "settings"
  let serviceFile ← text settings "serviceFile"
  check (serviceFile.startsWith "/" && (← IO.getEnv "PGSERVICEFILE") == some serviceFile)
    "Observation and writer must use the same absolute service file"
  let actor ← text plan "actor"
  let site ← text plan "installation"
  check (!actor.isEmpty && !site.isEmpty && (← decode plan.getObj?).size == 5) "Expected a named plan and actor"
  let state ← read? dir "plan.json"
  let entries := ((← dir.readDir).map (·.fileName)).toList.erase ".lock"
  let names := ["journal-a", "journal-b", "a", "b", "roster"].flatMap fun k => [k ++ ".intent", k ++ ".receipt"]
  let files := entries.erase "plan.json"
  let n := files.length
  check (n ≤ names.length && (names.take n).all files.contains && (files.isEmpty || state.isSome))
    "Unrecognized or noncontiguous installation evidence"
  if mode == .initialize then check entries.isEmpty "Not fresh: restore the original installation"
  else check state.isSome "Missing original plan"
  let original := state.getD plan
  let sameActor := (← text original "actor") == actor
  check (original == plan.setObjVal! "actor" (← get original "actor")) "Installation plan changed"
  let complete := n == names.length
  let writing := mode == .initialize || mode == .resume
  if writing then check sameActor "Different installation actor"
  else if mode != .recover then check complete "Missing installation receipt"
  let template ← project "first" original .null .null
  preflight template
  -- A shared primary hides the standby route in both setup requests.
  let peers ← get (← get settings "endpoints") "evaluators"
  for lane in ["a", "b"] do
    discard <| invoke "hydra-evaluation-reconciler-postgres" #["--validate-route"] (← get peers lane)
  let stageMode : Mode := if writing then mode else .recover
  let mut auth := #[]
  for lane in ["a", "b"] do
    let name := "journal-" ++ lane
    let start := auth.size * 2
    let cfg ← get template ("eval_" ++ lane)
    let token ← match ← read? dir (name ++ ".intent") with
      | some i => text i "tag"
      | none => do
        check writing "Missing journal intent"
        discard <| observe (if lane == "a" then "fresh" else "journal-a")
        if state.isNone && lane == "a" then publish dir "plan.json" original
        liftM (Hydra.Hex.randomHex 32)
    let req := Json.mkObj [("tag", .str token), ("config", cfg)]
    let run := fun read => do return Json.str (← journal lane cfg (some token) read)
    let id ← confirmed dir name req stageMode (run false) (some (run true))
    auth := auth.push id
    if n == start + 1 || (mode == .recover && n == start + 2) then
      -- Even a recovered reply must match the actual, unused journal target.
      let live ← observe name
      let j ← get (← get (← get live "lanes") lane) "journal"
      check ((← get j "authority") == id) "Unexpected journal authority"
      return ← recovered dir mode name id (n == start + 1)
  check (auth[0]! != auth[1]!) "Expected both original journals"
  let a ← pin (← get template "setup_a") auth[0]!
  let readA := fun recovery => do
    let receipt ← setup "a" a recovery
    return Json.mkObj [("authorities", .arr auth), ("receipt_a", receipt)]
  if n ≤ 4 then discard <| observe "journal-b"
  let boot ← confirmed dir "a" a stageMode (readA false) (some (readA true))
  let live ← observe (if n > 6 then "live" else "setup-a")
  let b ← project "attach" original live boot
  if n ≤ 6 then uninitialized "b" b
  if n == 5 || (mode == .recover && n == 6) then return ← recovered dir mode "a" boot (n == 5)
  if pause then return boot
  let receipt ← confirmed dir "b" b stageMode (setup "b" b) (some (setup "b" b true))
  let observations ← observe (if n > 8 then "live" else "setup-b")
  let output ← project "roster" original observations (boot.setObjVal! "receipt_b" receipt)
  if n == 7 || (mode == .recover && n == 8) then return ← recovered dir mode "b" receipt (n == 7)
  let record ← get output "record"
  let requests ← get output "rosters"
  let witness ← confirmed dir "roster" output stageMode (do rosters requests; observe "roster") none
  check (witness == (← observe "roster")) "Roster scope changed"
  let fenced := replacement.any (· == Json.mkObj [("installation", .str site), ("original", original.getObjValD "actor"),
    ("replacement", .str actor), ("fingerprint", record.getObjValD "safety_fingerprint"), ("quiescent", .bool true)])
  let finalMode := if writing then Mode.restart else mode
  let finalAction := Hydra.GroupedInstallation.decide finalMode ⟨true, sameActor, true, true, true, fenced, true, false⟩
  check (if mode == .replace then finalAction == .restore else finalAction == .read)
    "Unconfirmed installation identity or missing independent replacement fence"
  return Json.mkObj [("record", record), ("roster", witness)]

private def coordinated (mode : Mode) (path directory : FilePath) (replacement : Option Json := none)
    (pause := false) : Run Unit := do
  let plan ← Hydra.Cli.parseJsonFile path
  let uid ← call "id" #["-u"]
  check ((← directory.symlinkMetadata).type == .dir &&
    (← call "stat" #["--format=%u:%a", "--", directory.toString]) == uid.trimAscii.toString ++ ":700\n")
    "Expected an existing private 0700 state directory owned by this user"
  let lock := directory / ".lock"
  let haveLock ← Hydra.Fs.regularFile? lock
  check (mode == .initialize || haveLock) "Missing original installation lock"
  let result ← Hydra.Fs.withFileLock lock (installation pause mode directory plan replacement).run (blocking := false)
  IO.println result.compress

private def usage := "usage: hydra-fleet-initialize (initialize | prepare | resume | restart | recover) PLAN STATE | replace PLAN STATE FENCE | (journal-a | journal-b | setup-a | setup-b | recover-a | recover-b | bootstrap-fleet-a-v1 | bootstrap-fleet-b-v1 | install-rosters) REQUEST"

private def run : List String → Run Unit
  | ["--help"] | ["-h"] => IO.println usage
  | ["prepare", plan, state] => coordinated .initialize plan state (pause := true)
  | ["initialize", plan, state] => coordinated .initialize plan state
  | ["resume", plan, state] => coordinated .resume plan state
  | ["restart", plan, state] => coordinated .restart plan state
  | ["recover", plan, state] => coordinated .recover plan state
  | ["replace", plan, state, fence] => do coordinated .replace plan state (some (← Hydra.Cli.parseJsonFile fence))
  | [action, path] => do
    let cfg ← Hydra.Cli.parseJsonFile path
    match action with
    | "bootstrap-fleet-a-v1" => IO.println (← first cfg).compress
    | "bootstrap-fleet-b-v1" | "setup-b" => IO.println (← setup "b" cfg).compress
    | "recover-a" => IO.println (← setup "a" cfg true).compress
    | "recover-b" => IO.println (← setup "b" cfg true).compress
    | "setup-a" => IO.println (← setup "a" cfg).compress
    | "journal-a" => IO.println (← journal "a" cfg)
    | "journal-b" => IO.println (← journal "b" cfg)
    | "install-rosters" => rosters cfg
    | _ => throwThe IO.Error (IO.userError "unknown grouped installation step")
  | _ => throwThe IO.Error (IO.userError usage)

public def main (args : List String) : IO UInt32 := do
  match ← (run args).run with
  | .ok _ => return 0
  | .error code => return code
