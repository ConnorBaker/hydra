module

import HydraFoundation.Cli
import HydraFoundation.Hex
import HydraFoundationIo.ServiceCli
import HydraFoundationIo.Time
import HydraEvaluationNixCache.Profiles
import HydraEvaluationPostgres.Protected
import HydraEvaluationSQLite.DerivationPublication.Repair
import HydraEvaluationRpc.Grpc
import HydraEvaluationRpc.Grpc.Start
import HydraEvaluationLinux.ManagedIets.Detached
import HydraEvaluationSQLite.Journal
import HydraEvaluationSQLite.InputQuote
import HydraEvaluationSQLite.JournalAuthority
import HydraSqlSQLite.Client
import Grpc.Health

open Lean Hydra.Evaluator

private structure ManagedConfig where
  directory : System.FilePath
  systemdRun : Option String := none
  telemetry : Option ManagedIets.Telemetry.Config := none
  deriving FromJson

private structure Config where
  iets : Option String := none
  profiles : Array Profiles.Profile
  inputStaging : Option (Array InputStaging.Route) := none
  controlledScratch : Option System.FilePath := none
  managedIets : Option ManagedConfig := none
  derivationPublication : Option DerivationPublication.Config := none
  /-- PostgreSQL only. Permit speculative signed copies before a journal offer. -/
  publishBeforeAppend : Option Bool := none
  /-- Opt in to applying today's cache policy to prior matching committed
  reports on every serve invocation, independently of API availability. -/
  repairPublicationOnStartup : Option Bool := none
  prelaunchAuthority : Option String := none
  /-- Range limit for one retained report or the source and outcome together at any ordinal. -/
  reportReconstructionBytes : Option Nat := none
  /-- Optional write contract shared with every promised range reader. -/
  reportAdmissionBytes : Option Nat := none
  /-- Optional stable listener instance identifier for planned single-listener drain. -/
  listenerInstance : Option String := none
  deriving FromJson

private def usage (program : String) : String := s!"usage: {program} CONFIG [HOST:PORT] (default 127.0.0.1:50060)\n" ++
  s!"       {program} --serve-postgres CONFIG HOST:PORT\n" ++
  s!"       {program} --inspect-listener CONFIG HOST:PORT [--expected-instance ID]\n" ++
  s!"       {program} --drain-listener CONFIG HOST:PORT [--expected-instance ID] [--wait-ms MS]\n" ++
  s!"       {program} --estimate-input CONFIG PROFILE\n" ++
  s!"       {program} --provision-journal CONFIG\n" ++
  s!"       {program} --advance-journal-epoch CONFIG\n" ++
  s!"       {program} --repair-publication CONFIG CITATION.json"

private def tool (configured : Option String) (envName : String) : IO String := do
  let some path ← (match configured with | some path => pure (some path) | none => IO.getEnv envName)
    | throw (IO.userError s!"supply the configured tool path or set {envName}")
  unless (System.FilePath.mk path).isAbsolute do
    throw (IO.userError s!"expected an absolute tool path for {envName}")
  return path

private def address (value : String) : IO (String × UInt16) := do
  if value.startsWith "[" then throw (IO.userError "expected IPv4 HOST:PORT")
  let some ep := Cli.ParseableType.parse? (τ := Hydra.ServiceCli.EndpointAddr) value
    | throw (IO.userError "expected IPv4 HOST:PORT")
  let (host, port) := (ep.host, ep.port.val)
  unless (Std.Net.IPv4Addr.ofString host).isSome do
    throw (IO.userError "expected an IPv4 bind address")
  return (host, port)

private def reportCapture (attempt : Journal.Attempt) (result : Profiles.CaptureResult) : BaseIO Unit := do
  let detail ← match result with
  | .ok .existing | .ok (.sealed _ _) | .error .beginConflict => return ()
  | .ok (.unsealed count _) => pure s!"no terminal marker after {count} committed reports"
  | .error (.beginFailed cause) => pure s!"begin unconfirmed: {cause}"
  | .error (.appendFailed ordinal cause) => pure s!"report {ordinal} unconfirmed: {cause}"
  | .error (.appendRejected ordinal rejection) => pure s!"report {ordinal} rejected: {repr rejection}"
  | .error (.evaluatorFailed count cause) => pure s!"evaluator failed after {count} reports: {cause}"
  | .error (.sealFailed count cause) => pure s!"terminal marker at {count} unconfirmed: {cause}"
  | .error (.sealRejected count rejection) => pure s!"terminal marker at {count} rejected: {repr rejection}"
  discard (IO.eprintln s!"evaluation {attempt.invocation}/{attempt.number}: {detail}").toBaseIO

private inductive Backend where
  | sqlite (tool journal : System.FilePath)
  | postgres (psql : System.FilePath) (target : PostgresJournal.Config)

private def readConfig (file : String) : IO (Config × Backend) := do
  let decoded ← Hydra.Cli.readJsonWith file fun json => Hydra.Config.decodeObj json fun fields =>
    (Hydra.Config.Validate.ofExcept (fromJson? (α := Config) json)).andThen fun config =>
      if fields.contains "postgresJournal" then
        if fields.contains "sqlite" || fields.contains "journal" then
          .fail "select only one evaluator journal"
        else if config.derivationPublication.isSome != config.publishBeforeAppend.getD false then
          .fail "PostgreSQL requires derivationPublication and publishBeforeAppend together"
        else if config.repairPublicationOnStartup.getD false || (config.managedIets.bind (·.telemetry)).isSome then
          .fail "PostgreSQL evaluation does not support publication repair or managed telemetry"
        else if config.reportAdmissionBytes.any (· > config.reportReconstructionBytes.getD Grpc.maxReportBytes) then
          .fail "evaluation admission exceeds server reconstruction budget"
        else
          let explicitCheck :=
            if fields.contains "psql" then
              some <$> Hydra.Config.field (α := String) fields "psql"
            else .ok none
          (fun target explicit => (config, Sum.inl (target, explicit))) <$>
            Hydra.Config.field (α := PostgresJournal.Config) fields "postgresJournal" <*>
            explicitCheck
      else if config.publishBeforeAppend.getD false then
        .fail "publishBeforeAppend requires postgresJournal"
      else if fields.contains "psql" then
        .fail "psql requires postgresJournal"
      else
        (fun path explicit => (config, Sum.inr (path, explicit))) <$>
          Hydra.Config.field (α := System.FilePath) fields "journal" <*>
          Hydra.Config.optField (α := String) fields "sqlite"
  match decoded with
  | (config, .inl (target, explicit)) =>
    return (config, .postgres (← tool explicit "HYDRA_EVALUATOR_PSQL") target)
  | (config, .inr (path, explicit)) =>
    return (config, .sqlite (← tool explicit "HYDRA_EVALUATOR_SQLITE") path)

private def parseAuthority (raw : Option String) (missingMsg : String) : IO JournalAuthority.Id := do
  let some text := raw | throw (IO.userError missingMsg)
  IO.ofExcept (JournalAuthority.parse text)

private def estimateInput (file key : String) : IO Unit := do
  let (config, .sqlite sqlite path) ← readConfig file
    | throw (IO.userError "this command requires a local SQLite journal")
  let id ← parseAuthority config.prelaunchAuthority
    "evaluation input estimate requires a provisioned prelaunchAuthority"
  let iets ← tool config.iets "HYDRA_EVALUATOR_IETS"
  let observation ← InputQuote.measure sqlite path id config.profiles
    (config.inputStaging.getD #[]) iets key
  IO.println (toJson observation).compress

private def provision (file : String) : IO Unit := do
  let (config, backend) ← readConfig file
  if config.prelaunchAuthority.isSome then
    throw (IO.userError "provision a new journal before setting prelaunchAuthority")
  let id ← match backend with
    | .sqlite sqlite path => JournalAuthority.SQLite.provision sqlite path
    | .postgres psql target => PostgresJournal.provision psql target config.reportAdmissionBytes
  IO.println id.val

private def advanceEpoch (file : String) : IO Unit := do
  let (config, .postgres psql target) ← readConfig file
    | throw (IO.userError "advancing an epoch requires postgresJournal")
  let id ← parseAuthority config.prelaunchAuthority
    "PostgreSQL evaluation requires a provisioned prelaunchAuthority"
  IO.println (← PostgresJournal.advance psql target id config.reportAdmissionBytes)

private def managedProfile (config : Config) (setting key : String) : IO Profiles.Profile := do
  let #[profile] := config.profiles.filter (·.key == key)
    | throw (IO.userError s!"{setting} requires a unique configured profile")
  unless ← IO.ofExcept (ManagedIets.enabled profile.bindingDescriptor) do
    throw (IO.userError s!"{setting} requires a managed profile")
  return profile

private def publicationProfile (config : Config) (publication : DerivationPublication.Config) :
    IO Profiles.Profile := do
  if config.managedIets.isNone then throw (IO.userError "derivationPublication requires managedIets")
  publication.validate
  managedProfile config "derivationPublication" publication.profile

private def repair (file citation : String) : IO Unit := do
  let (config, .sqlite sqlite path) ← readConfig file
    | throw (IO.userError "this command requires a local SQLite journal")
  let id ← parseAuthority config.prelaunchAuthority
    "publication repair requires a provisioned prelaunchAuthority"
  let some publication := config.derivationPublication
    | throw (IO.userError "publication repair requires derivationPublication")
  let profile ← publicationProfile config publication
  let iets ← tool config.iets "HYDRA_EVALUATOR_IETS"
  let reader ← SQLiteJournal.openReader sqlite path id
  let executable := (← IO.ofExcept profile.nixEvalJobs).getD iets
  DerivationPublication.Repair.runFile publication executable profile reader citation

private def managedExec (settings : ManagedConfig) : IO ManagedIets.Configuration := do
  let systemdRun ← tool settings.systemdRun "HYDRA_EVALUATOR_SYSTEMD_RUN"
  let execution : ManagedIets.Configuration := ⟨settings.directory, ⟨systemdRun⟩, ← IO.appPath⟩
  execution.validate
  return execution

private def resolveListenerInstance (config : Config) : IO String := do
  let raw ← match config.listenerInstance with
    | some id => pure id
    | none =>
      match ← IO.getEnv "HYDRA_EVALUATOR_INSTANCE" with
      | some id => pure id
      | none => pure s!"listener-{← Hydra.Hex.randomHex 16}"
  unless Hydra.Evaluator.Grpc.Start.validListenerInstance raw do
    throw (IO.userError "invalid evaluator listener instance identifier")
  return raw

private def serveEvaluator (host : String) (port : UInt16) (config : Config) (iets : String)
    (journal : Journal.Store ByteArray ByteArray ByteArray) (managedIets : Option Profiles.ManagedStart)
    (readBounded : Nat → Journal.Attempt → Nat → Nat → IO (Option (Journal.ReadResult ByteArray ByteArray ByteArray)))
    (chunks : Hydra.Evaluator.Grpc.BlobHandlers) (authority : Option JournalAuthority.Id)
    (serverBytes : Nat) (prelaunch : Option (JournalAuthority.Id × Journal.Prelaunch ByteArray ByteArray))
    (epoch : Option UInt64 := none)
    (startup : Option (IO Unit) := none) : IO Unit := do
  let instanceId ← resolveListenerInstance config
  let worker ← Profiles.openService journal iets config.profiles reportCapture
    (controlledScratch := config.controlledScratch) (managedIets := managedIets)
    (inputStaging := config.inputStaging.getD #[])
  let server := Hydra.Evaluator.Grpc.registerBounded (_root_.Grpc.Health.register _root_.Grpc.Server.empty)
    readBounded (authority := authority)
  let server := Hydra.Evaluator.Grpc.registerBlobChunks server chunks
    (authority := authority) (reconstructionBytes := serverBytes)
  let server := Hydra.Evaluator.Grpc.Start.register server worker prelaunch (some ⟨instanceId, epoch⟩)
  let listen := H2.Server.listen { host, port } (Hydra.Evaluator.Grpc.Start.handlerFor server)
  let some sweep := startup | listen
  let task ← IO.asTask (prio := .dedicated) do
    try sweep catch cause => IO.eprintln s!"startup publication sweep interrupted: {cause}"
  try listen
  finally
    IO.cancel task
    discard (IO.wait task)

private def serveLocal (host : String) (port : UInt16) (config : Config) (iets : String)
    (sqlite path : System.FilePath) : IO Unit := do
  let publicationProfile? ← config.derivationPublication.mapM (publicationProfile config)
  let identity ← config.prelaunchAuthority.mapM fun raw => IO.ofExcept (JournalAuthority.parse raw)
  let startup : Option (IO Unit) ← if config.repairPublicationOnStartup.getD false then do
      let some id := identity
        | throw (IO.userError "startup publication repair requires a provisioned prelaunchAuthority")
      let (some publication, some profile) := (config.derivationPublication, publicationProfile?)
        | throw (IO.userError "startup publication repair requires derivationPublication")
      let executable := (← IO.ofExcept profile.nixEvalJobs).getD iets
      pure (some (DerivationPublication.Repair.SQLite.sweep sqlite path id publication executable profile))
    else pure none
  if let some telemetry := config.managedIets.bind (·.telemetry) then
    unless identity.isSome do
      throw (IO.userError "managedIets.telemetry requires a provisioned prelaunchAuthority")
    telemetry.check
    discard <| managedProfile config "managedIets.telemetry" telemetry.profile
  let (journal, chunks, prelaunch) ← match identity with
    | none => do
      let journal ← SQLiteJournal.openJournal sqlite path
      pure (journal, SQLiteJournal.reportChunks sqlite path, none)
    | some id => do
      let handle ← SQLiteJournal.openProtected sqlite path id
      pure (handle.store, handle.reportChunks, some (id, handle.prelaunch))
  let serverBytes := config.reportReconstructionBytes.getD Hydra.Evaluator.Grpc.maxReportBytes
  if let some cap := config.reportAdmissionBytes then
    SQLiteJournal.checkAdmission sqlite path identity serverBytes cap
  let journal := SQLiteJournal.withAdmission sqlite path identity config.reportAdmissionBytes journal
  let prelaunch := prelaunch.map fun (id, reject) =>
    (id, SQLiteJournal.prelaunchWithAdmission config.reportAdmissionBytes reject)
  let managedIets ← config.managedIets.mapM fun settings => do
    let authority : ManagedIets.Detached.Authority := ⟨← managedExec settings, sqlite, path⟩
    pure (authority.start (publication := config.derivationPublication)
      (reportAdmissionBytes := config.reportAdmissionBytes)
      (journalAuthority := identity) (telemetry := settings.telemetry) (inputStaging := config.inputStaging.getD #[]))
  serveEvaluator host port config iets journal managedIets
    (SQLiteJournal.readBounded sqlite path identity)
    { report? := some chunks
      terminal? := some (SQLiteJournal.terminalChunks sqlite path identity)
      record? := some (SQLiteJournal.recordChunks sqlite path identity)
      openSource? := some (SQLiteJournal.openSourceChunks sqlite path identity) }
    identity serverBytes prelaunch (epoch := none) startup

-- The systemd owner reopens exactly this service and epoch. Credentials
-- stay in the protected service file outside of the handoff.
private structure CaptureLocator where
  psql : System.FilePath
  target : PostgresJournal.Config
  serverBytes : Nat
  deriving FromJson, ToJson

private def capturePostgres (file : String) : IO Unit := do
  let (attempt, result) ← ManagedIets.Detached.executeProtected file fun
      (locator : CaptureLocator) id cap => do
    let h ← PostgresJournal.openProtected locator.psql locator.target id locator.serverBytes cap
    return h.store
  reportCapture attempt result

private def servePostgres (host : String) (port : UInt16) (config : Config) (iets : String)
    (psql : System.FilePath) (target : PostgresJournal.Config) : IO Unit := do
  discard <| config.derivationPublication.mapM (publicationProfile config)
  let id ← parseAuthority config.prelaunchAuthority
    "PostgreSQL evaluation requires a provisioned prelaunchAuthority"
  let serverBytes := config.reportReconstructionBytes.getD Hydra.Evaluator.Grpc.maxReportBytes
  let h ← PostgresJournal.openProtected psql target id serverBytes config.reportAdmissionBytes
  let managedIets ← config.managedIets.mapM fun settings => do
    let execution ← managedExec settings
    let locator : CaptureLocator := ⟨psql, target, serverBytes⟩
    return ManagedIets.Detached.startProtected execution locator id h.readBeginSource
      (publication := config.derivationPublication)
      (inputStaging := config.inputStaging.getD #[]) (reportAdmissionBytes := config.reportAdmissionBytes)
  serveEvaluator host port config iets h.store managedIets h.readBounded
    { report? := some h.reportChunks, terminal? := some h.terminalChunks
      record? := some h.recordChunks, openSource? := some h.openSourceChunks }
    (some id) serverBytes (some (id, h.prelaunch)) (epoch := some target.epoch)

private def serve (file bind : String) (requirePostgres := false) : IO Unit := do
  let (host, port) ← address bind
  let (config, backend) ← readConfig file
  let iets ← tool config.iets "HYDRA_EVALUATOR_IETS"
  match backend with
  | .sqlite sqlite path =>
    if requirePostgres then throw (IO.userError "--serve-postgres requires postgresJournal")
    serveLocal host port config iets sqlite path
  | .postgres psql target => servePostgres host port config iets psql target

private def listenerReportJson (r : Hydra.Evaluator.Grpc.Start.ListenerReport) : Json :=
  let status :=
    if r.safeToRemove then "drained"
    else if r.draining then "draining"
    else "serving"
  let attempts := r.activeAttempts.map fun a =>
    Json.mkObj [("invocation", toJson (toString a.invocation)), ("attempt", toJson (toString a.number))]
  Json.mkObj [
    ("status", Json.str status),
    ("authority", match r.authority with | some a => Json.str a | none => Json.null),
    ("epoch", match r.epoch with | some ep => toJson ep.toNat | none => Json.null),
    ("listenerInstance", Json.str r.listenerInstance),
    ("draining", toJson r.draining),
    ("quiescent", toJson r.quiescent),
    ("safeToRemove", toJson r.safeToRemove),
    ("pendingStarts", toJson r.pendingStarts),
    ("activeProducers", toJson r.activeAttempts.size),
    ("activeAttempts", Json.arr attempts),
    ("drainReceipt", match r.drainReceipt with | some rc => Json.str rc | none => Json.null)
  ]

private def statusCodeName : _root_.Grpc.StatusCode → String
  | .ok => "OK" | .cancelled => "CANCELLED" | .unknown => "UNKNOWN"
  | .invalidArgument => "INVALID_ARGUMENT" | .deadlineExceeded => "DEADLINE_EXCEEDED"
  | .notFound => "NOT_FOUND" | .alreadyExists => "ALREADY_EXISTS"
  | .permissionDenied => "PERMISSION_DENIED" | .resourceExhausted => "RESOURCE_EXHAUSTED"
  | .failedPrecondition => "FAILED_PRECONDITION" | .aborted => "ABORTED"
  | .outOfRange => "OUT_OF_RANGE" | .unimplemented => "UNIMPLEMENTED"
  | .internal => "INTERNAL" | .unavailable => "UNAVAILABLE"
  | .dataLoss => "DATA_LOSS" | .unauthenticated => "UNAUTHENTICATED"

private def formatStartError : Hydra.Evaluator.Grpc.Start.Error → String
  | .invalidRequest msg => msg
  | .transport cause => s!"transport error: {cause}"
  | .status status => s!"gRPC {statusCodeName status.code}: {status.message}"
  | .invalidReply msg => s!"invalid reply: {msg}"

private def listenerControl (file bind : String) (drain : Bool)
    (expectedInstance : Option String) (waitMs : Nat) : IO Unit := do
  let (host, port) ← address bind
  let (config, backend) ← readConfig file
  let epoch : Option UInt64 := match backend with
    | .postgres _ target => some target.epoch
    | .sqlite .. => none
  if let some exp := expectedInstance then
    unless Hydra.Evaluator.Grpc.Start.validListenerInstance exp do
      throw (IO.userError "invalid expected listener instance identifier")
  let endpoint : Hydra.Evaluator.Grpc.Endpoint := ⟨host, port, 10000⟩
  let first ← if drain then
      Hydra.Evaluator.Grpc.Start.drainListenerOn endpoint config.prelaunchAuthority epoch expectedInstance
    else
      Hydra.Evaluator.Grpc.Start.inspectListenerOn endpoint config.prelaunchAuthority epoch expectedInstance
  let mut report ← match first with
    | .ok r => pure r
    | .error err => throw (IO.userError s!"listener control failed: {formatStartError err}")
  if drain && waitMs > 0 && !report.safeToRemove then
    let deadline := (← IO.monoMsNow) + waitMs
    let latest ← IO.mkRef report
    discard <| Hydra.Time.pollUntil? deadline 50
      (fun _ => do
        match ← Hydra.Evaluator.Grpc.Start.inspectListenerOn endpoint config.prelaunchAuthority epoch
            (some report.listenerInstance) with
        | .ok next =>
          latest.set next
          if next.safeToRemove then return some next else return none
        | .error err => throw (IO.userError s!"listener drain poll failed: {formatStartError err}"))
      (checkCancel := pure false)
    report ← latest.get
  IO.println (listenerReportJson report).compress
  if drain && !report.safeToRemove then
    throw (IO.userError s!"evaluator listener {report.listenerInstance} is draining ({report.activeAttempts.size} active producer(s), {report.pendingStarts} pending start(s)); wait for completion before removal")

private inductive EvaluatorCommand where
  | servePostgres (file bind : String)
  | inspectListener (file bind : String) (expectedInstance : Option String)
  | drainListener (file bind : String) (expectedInstance : Option String) (waitMs : Nat)
  | repairPublication (file citation : String)
  | estimateInput (file key : String)
  | provisionJournal (file : String)
  | advanceJournalEpoch (file : String)
  | executeManagedIets (handoff : String)
  | captureManagedIetsPostgres (handoff : String)
  | captureManagedIets (handoff : String)
  | serve (file bind : String)

private def parseDrainFlags (usageText : String) (expected : Option String) (waitMs : Nat) :
    List String → Except String (Option String × Nat)
  | [] => .ok (expected, waitMs)
  | "--expected-instance" :: id :: rest =>
    if expected.isSome || id.isEmpty then Hydra.Cli.failUsage usageText
    else parseDrainFlags usageText (some id) waitMs rest
  | "--wait-ms" :: raw :: rest =>
    match Hydra.ServiceCli.parseCanonicalNat? raw with
    | some n => parseDrainFlags usageText expected n rest
    | none => Hydra.Cli.failUsage usageText
  | _ => Hydra.Cli.failUsage usageText

private def parseArgs (usageText : String) : List String → Except String EvaluatorCommand
  | ["--serve-postgres", file, bind] => .ok (.servePostgres file bind)
  | "--serve-postgres" :: _ => Hydra.Cli.failUsage usageText
  | "--inspect-listener" :: file :: bind :: rest => do
    let (exp, waitMs) ← parseDrainFlags usageText none 0 rest
    if waitMs != 0 then Hydra.Cli.failUsage usageText
    return .inspectListener file bind exp
  | "--inspect-listener" :: _ => Hydra.Cli.failUsage usageText
  | "--drain-listener" :: file :: bind :: rest => do
    let (exp, waitMs) ← parseDrainFlags usageText none 0 rest
    return .drainListener file bind exp waitMs
  | "--drain-listener" :: _ => Hydra.Cli.failUsage usageText
  | ["--repair-publication", file, citation] => .ok (.repairPublication file citation)
  | ["--estimate-input", file, key] => .ok (.estimateInput file key)
  | ["--provision-journal", file] => .ok (.provisionJournal file)
  | ["--advance-journal-epoch", file] => .ok (.advanceJournalEpoch file)
  | ["--execute-managed-iets", handoff] => .ok (.executeManagedIets handoff)
  | ["--capture-managed-iets-postgres", handoff] => .ok (.captureManagedIetsPostgres handoff)
  | ["--capture-managed-iets", handoff] => .ok (.captureManagedIets handoff)
  | [file] => .ok (.serve file "127.0.0.1:50060")
  | [file, bind] => .ok (.serve file bind)
  | _ => Hydra.Cli.failUsage usageText

private def execute : EvaluatorCommand → IO Unit
  | .servePostgres file bind => serve file bind (requirePostgres := true)
  | .inspectListener file bind exp => listenerControl file bind false exp 0
  | .drainListener file bind exp waitMs => listenerControl file bind true exp waitMs
  | .repairPublication file citation => repair file citation
  | .estimateInput file key => estimateInput file key
  | .provisionJournal file => provision file
  | .advanceJournalEpoch file => advanceEpoch file
  | .executeManagedIets handoff => ManagedIets.execute handoff
  | .captureManagedIetsPostgres handoff => capturePostgres handoff
  | .captureManagedIets handoff => do
    let (attempt, result) ← ManagedIets.Detached.execute handoff
    reportCapture attempt result
  | .serve file bind => serve file bind

public def main (args : List String) : IO Unit := do
  let program := if (← IO.getEnv "HYDRA_CLI_NAME") == some "hydra-evaluator-worker" then
      "hydra-evaluator-worker"
    else "hydra-lean-evaluator"
  let usageText := usage program
  Hydra.Cli.dispatchUnit usageText (parseArgs usageText) (fun cmd =>
    try execute cmd
    finally
      try Hydra.Sql.Postgres.closePool
      finally Hydra.Sql.SQLite.closePool) args
