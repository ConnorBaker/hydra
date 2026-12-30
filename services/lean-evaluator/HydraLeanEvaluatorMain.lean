module

import Grpc.Health
import HydraEvaluationLinux.ManagedIets.Detached
import HydraEvaluationLinux.Runtime.Service
import HydraEvaluationPostgres.Protected
import HydraEvaluationRpc.Grpc
import HydraEvaluationRpc.Grpc.Start
import HydraFoundation.Cli
import HydraFoundation.Hex
import HydraFoundationIo.ServiceCli
import HydraFoundationIo.Time

/-! Thin CLI entrypoint for `hydra-lean-evaluator`. -/

open Lean Hydra.Evaluator Hydra.Evaluator.LinuxService

private structure CaptureLocator where
  psql : System.FilePath
  target : PostgresJournal.Config
  serverBytes : Nat
  deriving FromJson, ToJson

private def serveEvaluator (host : String) (port : UInt16) (config : Config) (iets : String)
    (journal : Journal.Writer ByteArray ByteArray ByteArray) (managedIets : Option Profiles.ManagedStart)
    (readBounded : Nat → Journal.Attempt → Nat → Nat → IO (Option (Journal.ReadResult ByteArray ByteArray ByteArray)))
    (chunks : Hydra.Evaluator.Grpc.BlobHandlers) (authority : Option JournalAuthority.Id)
    (serverBytes : Nat) (prelaunch : Option (JournalAuthority.Id × Journal.Prelaunch ByteArray ByteArray))
    (epoch : Option UInt64 := none) (startup : Option (IO Unit) := none) : IO Unit := do
  let instanceId ← resolveListenerInstance config Hydra.Evaluator.Grpc.Start.validListenerInstance
  let worker ← Profiles.openService journal iets config.profiles reportCapture
    (controlledScratch := config.controlledScratch) (managedIets := managedIets) (inputStaging := config.inputStaging.getD #[])
  let server := Hydra.Evaluator.Grpc.registerBounded (_root_.Grpc.Health.register _root_.Grpc.Server.empty) readBounded (authority := authority)
  let server := Hydra.Evaluator.Grpc.registerBlobChunks server chunks (authority := authority) (reconstructionBytes := serverBytes)
  let server := Hydra.Evaluator.Grpc.Start.register server worker prelaunch (some ⟨instanceId, epoch⟩)
  runWithStartup (H2.Server.listen { host, port } (Hydra.Evaluator.Grpc.Start.handlerFor server)) startup

private def serveLocal (host : String) (port : UInt16) (config : Config) (iets : String)
    (sqlite path : System.FilePath) : IO Unit := do
  let publicationProfile? ← config.derivationPublication.mapM (publicationProfile config)
  let identity ← config.prelaunchAuthority.mapM fun raw => IO.ofExcept (JournalAuthority.parse raw)
  let startup : Option (IO Unit) ← if config.repairPublicationOnStartup.getD false then do
      let some id := identity | throw (IO.userError "startup publication repair requires a provisioned prelaunchAuthority")
      let (some publication, some profile) := (config.derivationPublication, publicationProfile?)
        | throw (IO.userError "startup publication repair requires derivationPublication")
      let executable := (← IO.ofExcept profile.nixEvalJobs).getD iets
      pure (some (DerivationPublication.Repair.SQLite.sweep sqlite path id publication executable profile))
    else pure none
  if let some telemetry := config.managedIets.bind (·.telemetry) then
    unless identity.isSome do throw (IO.userError "managedIets.telemetry requires a provisioned prelaunchAuthority")
    telemetry.check; discard <| managedProfile config "managedIets.telemetry" telemetry.profile
  let (journal, chunks, prelaunch) ← match identity with
    | none => pure (← SQLiteJournal.openJournal sqlite path, SQLiteJournal.reportChunks sqlite path, none)
    | some id =>
      let h ← SQLiteJournal.openProtected sqlite path id
      pure (h.store, h.reportChunks, some (id, h.prelaunch))
  let serverBytes := config.reportReconstructionBytes.getD Hydra.Evaluator.Grpc.maxReportBytes
  if let some cap := config.reportAdmissionBytes then SQLiteJournal.checkAdmission sqlite path identity serverBytes cap
  let journal := SQLiteJournal.withAdmission sqlite path identity config.reportAdmissionBytes journal
  let prelaunch := prelaunch.map fun (id, r) => (id, SQLiteJournal.prelaunchWithAdmission config.reportAdmissionBytes r)
  let managedIets ← config.managedIets.mapM fun settings => do
    let authority : ManagedIets.Detached.Authority := ⟨← managedExec settings, sqlite, path⟩
    pure (authority.start (publication := config.derivationPublication)
      (reportAdmissionBytes := config.reportAdmissionBytes)
      (journalAuthority := identity) (telemetry := settings.telemetry) (inputStaging := config.inputStaging.getD #[]))
  serveEvaluator host port config iets journal managedIets (SQLiteJournal.readBounded sqlite path identity)
    { report? := some chunks, terminal? := some (SQLiteJournal.terminalChunks sqlite path identity)
      record? := some (SQLiteJournal.recordChunks sqlite path identity)
      openSource? := some (SQLiteJournal.openSourceChunks sqlite path identity) }
    identity serverBytes prelaunch none startup

private def servePostgres (host : String) (port : UInt16) (config : Config) (iets : String)
    (psql : System.FilePath) (target : PostgresJournal.Config) : IO Unit := do
  discard <| config.derivationPublication.mapM (publicationProfile config)
  let id ← parseAuthority config.prelaunchAuthority "PostgreSQL evaluation requires a provisioned prelaunchAuthority"
  let serverBytes := config.reportReconstructionBytes.getD Hydra.Evaluator.Grpc.maxReportBytes
  let h ← PostgresJournal.openProtected psql target id serverBytes config.reportAdmissionBytes
  let managedIets ← config.managedIets.mapM fun settings => do
    return ManagedIets.Detached.startProtected (← managedExec settings) (⟨psql, target, serverBytes⟩ : CaptureLocator) id
      h.readBeginSource (publication := config.derivationPublication)
      (inputStaging := config.inputStaging.getD #[]) (reportAdmissionBytes := config.reportAdmissionBytes)
  serveEvaluator host port config iets h.store managedIets h.readBounded
    { report? := some h.reportChunks, terminal? := some h.terminalChunks
      record? := some h.recordChunks, openSource? := some h.openSourceChunks }
    (some id) serverBytes (some (id, h.prelaunch)) (some target.epoch)

private def statusCodeName : _root_.Grpc.StatusCode → String
  | .ok => "OK" | .cancelled => "CANCELLED" | .unknown => "UNKNOWN"
  | .invalidArgument => "INVALID_ARGUMENT" | .deadlineExceeded => "DEADLINE_EXCEEDED"
  | .notFound => "NOT_FOUND" | .alreadyExists => "ALREADY_EXISTS"
  | .permissionDenied => "PERMISSION_DENIED" | .resourceExhausted => "RESOURCE_EXHAUSTED"
  | .failedPrecondition => "FAILED_PRECONDITION" | .aborted => "ABORTED"
  | .outOfRange => "OUT_OF_RANGE" | .unimplemented => "UNIMPLEMENTED"
  | .internal => "INTERNAL" | .unavailable => "UNAVAILABLE"
  | .dataLoss => "DATA_LOSS" | .unauthenticated => "UNAUTHENTICATED"

private def formatStartError : Hydra.Transport.Grpc.CallError → String
  | .invalidRequest msg => msg
  | .transport cause => s!"transport error: {cause}"
  | .status st => s!"gRPC {statusCodeName st.code}: {st.message}"
  | .invalidReply msg => s!"invalid reply: {msg}"

private def listenerReportJson (r : Hydra.Evaluator.Grpc.Start.ListenerReport) : Json :=
  let status := if r.safeToRemove then "drained" else if r.draining then "draining" else "serving"
  let attempts := r.activeAttempts.map fun a =>
    Json.mkObj [("invocation", toJson (toString a.invocation)), ("attempt", toJson (toString a.number))]
  Json.mkObj [("status", .str status), ("authority", r.authority.elim .null .str),
    ("epoch", r.epoch.elim .null (toJson ·.toNat)), ("listenerInstance", .str r.listenerInstance),
    ("draining", toJson r.draining), ("quiescent", toJson r.quiescent), ("safeToRemove", toJson r.safeToRemove),
    ("pendingStarts", toJson r.pendingStarts), ("activeProducers", toJson r.activeAttempts.size),
    ("activeAttempts", .arr attempts), ("drainReceipt", r.drainReceipt.elim .null .str)]

private def readCfg := readConfigWith (PgTarget := PostgresJournal.Config) Hydra.Evaluator.Grpc.maxReportBytes

private def listenerControl (file bind : String) (drain : Bool) (expectedInstance : Option String) (waitMs : Nat) : IO Unit := do
  let (host, port) ← address bind
  let (config, backend) ← readCfg file
  let epoch := match backend with | .inl (_, t) => some t.epoch | .inr _ => none
  if let some exp := expectedInstance then
    unless Hydra.Evaluator.Grpc.Start.validListenerInstance exp do throw (IO.userError "invalid expected listener instance identifier")
  let endpoint : Hydra.Evaluator.Grpc.Endpoint := ⟨host, port, 10000⟩
  let first ← if drain then Hydra.Evaluator.Grpc.Start.drainListenerOn endpoint config.prelaunchAuthority epoch expectedInstance
    else Hydra.Evaluator.Grpc.Start.inspectListenerOn endpoint config.prelaunchAuthority epoch expectedInstance
  let mut report ← match first with
    | .ok r => pure r | .error err => throw (IO.userError s!"listener control failed: {formatStartError err}")
  if drain && waitMs > 0 && !report.safeToRemove then
    let latest ← IO.mkRef report
    discard <| Hydra.Time.pollUntil? ((← IO.monoMsNow) + waitMs) 50 (fun _ => do
      match ← Hydra.Evaluator.Grpc.Start.inspectListenerOn endpoint config.prelaunchAuthority epoch (some report.listenerInstance) with
      | .ok next => latest.set next; return if next.safeToRemove then some next else none
      | .error err => throw (IO.userError s!"listener drain poll failed: {formatStartError err}")) (checkCancel := pure false)
    report ← latest.get
  IO.println (listenerReportJson report).compress
  if drain && !report.safeToRemove then
    throw (IO.userError s!"evaluator listener {report.listenerInstance} is draining ({report.activeAttempts.size} active producer(s), {report.pendingStarts} pending start(s)); wait for completion before removal")

private def executeCommand (file? : String → IO (Config × Sum (System.FilePath × PostgresJournal.Config) (System.FilePath × System.FilePath)))
    (cmd : String × List String) : IO Unit := do
  match cmd with
  | ("serve-pg", [file, bind]) =>
    let (host, port) ← address bind; let (cfg, backend) ← file? file; let iets ← tool cfg.iets "HYDRA_EVALUATOR_IETS"
    let .inl (psql, t) := backend | throw (IO.userError "--serve-postgres requires postgresJournal")
    servePostgres host port cfg iets psql t
  | ("serve", [file, bind]) =>
    let (host, port) ← address bind; let (cfg, backend) ← file? file; let iets ← tool cfg.iets "HYDRA_EVALUATOR_IETS"
    match backend with | .inr (s, p) => serveLocal host port cfg iets s p | .inl (psql, t) => servePostgres host port cfg iets psql t
  | ("journal-intent", [action, token, file]) =>
    unless Hydra.Hex.isLowerHex 64 token do throw (IO.userError "invalid journal operation identity")
    let (cfg, .inl (psql, t)) ← file? file | throw (IO.userError "expected postgresJournal")
    if cfg.prelaunchAuthority.isSome then throw (IO.userError "expected original journal request")
    let intent := (Json.arr #[.str token, ← Hydra.Cli.parseJsonFile file]).compress.toUTF8
    let id ← if action == "--provision-journal-for" then
        PostgresJournal.provision psql t cfg.reportAdmissionBytes (some intent)
      else PostgresJournal.recoverProvision psql t cfg.reportAdmissionBytes intent
    IO.println id.val
  | ("validate-journal", [file]) =>
    let (cfg, .inl (_, target)) ← file? file | throw (IO.userError "expected postgresJournal")
    (⟨target.service, target.serviceFile⟩ : Hydra.Sql.Postgres.ServiceTarget).validate
    unless target.epoch == 0 && cfg.prelaunchAuthority.isNone && cfg.managedIets.isNone && !cfg.profiles.isEmpty do
      throw (IO.userError "expected initial grouped evaluator profiles")
    let iets ← tool cfg.iets "HYDRA_EVALUATOR_IETS"
    discard <| Profiles.prepareService iets cfg.profiles (controlledScratch := cfg.controlledScratch)
      (inputStaging := cfg.inputStaging.getD #[])
  | ("provision", [file]) =>
    let (cfg, backend) ← file? file
    if cfg.prelaunchAuthority.isSome then throw (IO.userError "provision a new journal before setting prelaunchAuthority")
    IO.println (← match backend with | .inr (s, p) => JournalAuthority.SQLite.provision s p | .inl (psql, t) => PostgresJournal.provision psql t cfg.reportAdmissionBytes).val
  | ("advance", [file]) =>
    let (cfg, .inl (psql, t)) ← file? file | throw (IO.userError "advancing an epoch requires postgresJournal")
    IO.println (← PostgresJournal.advance psql t (← parseAuthority cfg.prelaunchAuthority "PostgreSQL evaluation requires a provisioned prelaunchAuthority") cfg.reportAdmissionBytes)
  | ("repair", [file, citation]) =>
    let (cfg, .inr (s, p)) ← file? file | throw (IO.userError "this command requires a local SQLite journal")
    repairSQLite cfg s p citation
  | ("estimate", [file, key]) =>
    let (cfg, .inr (s, p)) ← file? file | throw (IO.userError "this command requires a local SQLite journal")
    estimateInputSQLite cfg s p key
  | ("exec-managed", [h]) => ManagedIets.execute h
  | ("cap-pg", [h]) =>
    let (a, r) ← ManagedIets.Detached.executeProtected h fun (loc : CaptureLocator) id cap =>
      (·.store.toWriterM) <$> PostgresJournal.openProtected loc.psql loc.target id loc.serverBytes cap
    reportCapture a r
  | ("cap", [h]) => let (a, r) ← ManagedIets.Detached.execute h; reportCapture a r
  | _ => throw (IO.userError "invalid evaluator command")

private def usage (program : String) : String := s!"usage: {program} CONFIG [HOST:PORT] (default 127.0.0.1:50060)\n" ++
  s!"       {program} --serve-postgres CONFIG HOST:PORT | --inspect-listener CONFIG HOST:PORT [--expected-instance ID] | --drain-listener CONFIG HOST:PORT [--expected-instance ID] [--wait-ms MS]\n" ++
  s!"       {program} --estimate-input CONFIG PROFILE | (--provision-journal-for | --recover-journal) TOKEN CONFIG | --validate-journal CONFIG | --provision-journal CONFIG | --advance-journal-epoch CONFIG | --repair-publication CONFIG CITATION.json"

private def parseArgs (usageText : String) : List String → Except String (IO Unit)
  | ["--serve-postgres", file, bind] => .ok (executeCommand readCfg ("serve-pg", [file, bind]))
  | "--inspect-listener" :: file :: bind :: rest => do
    let (exp, w) ← parseDrainFlags usageText none 0 rest
    if w != 0 then Hydra.Cli.failUsage usageText else return listenerControl file bind false exp 0
  | "--drain-listener" :: file :: bind :: rest => do
    let (exp, w) ← parseDrainFlags usageText none 0 rest
    return listenerControl file bind true exp w
  | ["--repair-publication", file, citation] => .ok (executeCommand readCfg ("repair", [file, citation]))
  | ["--estimate-input", file, key] => .ok (executeCommand readCfg ("estimate", [file, key]))
  | ["--provision-journal-for", token, file] => .ok (executeCommand readCfg ("journal-intent", ["--provision-journal-for", token, file]))
  | ["--recover-journal", token, file] => .ok (executeCommand readCfg ("journal-intent", ["--recover-journal", token, file]))
  | ["--validate-journal", file] => .ok (executeCommand readCfg ("validate-journal", [file]))
  | ["--provision-journal", file] => .ok (executeCommand readCfg ("provision", [file]))
  | ["--advance-journal-epoch", file] => .ok (executeCommand readCfg ("advance", [file]))
  | ["--execute-managed-iets", h] => .ok (executeCommand readCfg ("exec-managed", [h]))
  | ["--capture-managed-iets-postgres", h] => .ok (executeCommand readCfg ("cap-pg", [h]))
  | ["--capture-managed-iets", h] => .ok (executeCommand readCfg ("cap", [h]))
  | [file] => .ok (executeCommand readCfg ("serve", [file, "127.0.0.1:50060"]))
  | [file, bind] => .ok (executeCommand readCfg ("serve", [file, bind]))
  | _ => Hydra.Cli.failUsage usageText

public def main (args : List String) : IO Unit := do
  let program := if (← IO.getEnv "HYDRA_CLI_NAME") == some "hydra-evaluator-worker" then "hydra-evaluator-worker" else "hydra-lean-evaluator"
  let usageText := usage program
  Hydra.Cli.dispatchUnit usageText (parseArgs usageText) (fun act =>
    try act finally try Hydra.Sql.Postgres.closePool finally Hydra.Sql.SQLite.closePool) args
