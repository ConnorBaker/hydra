import HydraEvaluation.Profiles
import HydraEvaluationSQLite.DerivationPublication.Repair
import HydraEvaluationRpc.Grpc
import HydraEvaluationRpc.Grpc.Start
import HydraEvaluationLinux.ManagedIets.Detached
import HydraEvaluationSQLite.Journal
import HydraEvaluationSQLite.InputQuote
import HydraEvaluationSQLite.JournalAuthority
import Grpc.Health

open Lean Hydra.Evaluator

private structure ManagedConfig where
  directory : System.FilePath
  systemdRun : Option String := none
  telemetry : Option ManagedIets.Telemetry.Config := none
  deriving FromJson

private structure Config where
  iets : Option String := none
  sqlite : Option String := none
  journal : System.FilePath
  profiles : Array Profiles.Profile
  inputStaging : Option (Array InputStaging.Route) := none
  controlledScratch : Option System.FilePath := none
  managedIets : Option ManagedConfig := none
  derivationPublication : Option DerivationPublication.Config := none
  /-- Opt in to applying today's cache policy to prior matching committed
  reports on every serve invocation, independently of API availability. -/
  repairPublicationOnStartup : Option Bool := none
  prelaunchAuthority : Option String := none
  /-- Range limit for one retained report or the source and outcome together at any ordinal. -/
  reportReconstructionBytes : Option Nat := none
  /-- Optional write contract shared with every promised range reader. -/
  reportAdmissionBytes : Option Nat := none
  deriving FromJson

private def usage (program : String) : String := s!"usage: {program} CONFIG [HOST:PORT] (default 127.0.0.1:50060)\n" ++
  s!"       {program} --estimate-input CONFIG PROFILE\n" ++
  s!"       {program} --provision-journal CONFIG\n" ++
  s!"       {program} --repair-publication CONFIG CITATION.json"

private def tool (configured : Option String) (envName : String) : IO String := do
  let some path ← (match configured with | some path => pure (some path) | none => IO.getEnv envName)
    | throw (IO.userError s!"supply the configured tool path or set {envName}")
  unless (System.FilePath.mk path).isAbsolute do
    throw (IO.userError s!"expected an absolute tool path for {envName}")
  return path

private def address (value : String) : IO (String × UInt16) := do
  let [host, portText] := value.splitOn ":" | throw (IO.userError "expected IPv4 HOST:PORT")
  let some _ := Std.Net.IPv4Addr.ofString host | throw (IO.userError "expected an IPv4 bind address")
  let some port := portText.toNat? | throw (IO.userError "expected a decimal port")
  unless 0 < port && port < UInt16.size do
    throw (IO.userError "expected a port in 1 through 65535")
  return (host, port.toUInt16)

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

private def readConfig (file : String) : IO (Config × System.FilePath) := do
  let config : Config ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind fromJson?)
  let sqlite ← tool config.sqlite "HYDRA_EVALUATOR_SQLITE"
  return (config, sqlite)

private def estimateInput (file key : String) : IO Unit := do
  let (config, sqlite) ← readConfig file
  let some authority := config.prelaunchAuthority
    | throw (IO.userError "evaluation input estimate requires a provisioned prelaunchAuthority")
  let id ← IO.ofExcept (JournalAuthority.parse authority)
  let iets ← tool config.iets "HYDRA_EVALUATOR_IETS"
  let observation ← InputQuote.measure sqlite config.journal id config.profiles
    (config.inputStaging.getD #[]) iets key
  IO.println (toJson observation).compress

private def provision (file : String) : IO Unit := do
  let (config, sqlite) ← readConfig file
  if config.prelaunchAuthority.isSome then
    throw (IO.userError "provision a new journal before setting prelaunchAuthority")
  IO.println (← JournalAuthority.SQLite.provision sqlite config.journal).val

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
  let (config, sqlite) ← readConfig file
  let some authority := config.prelaunchAuthority
    | throw (IO.userError "publication repair requires a provisioned prelaunchAuthority")
  let some publication := config.derivationPublication
    | throw (IO.userError "publication repair requires derivationPublication")
  let profile ← publicationProfile config publication
  let iets ← tool config.iets "HYDRA_EVALUATOR_IETS"
  let id ← IO.ofExcept (JournalAuthority.parse authority)
  let reader ← SQLiteJournal.openReader sqlite config.journal id
  let executable := (← IO.ofExcept profile.nixEvalJobs).getD iets
  DerivationPublication.Repair.runFile publication executable profile reader citation

private def serve (file bind : String) : IO Unit := do
  let (host, port) ← address bind
  let (config, sqlite) ← readConfig file
  let iets ← tool config.iets "HYDRA_EVALUATOR_IETS"
  let publicationProfile? ← config.derivationPublication.mapM (publicationProfile config)
  let identity ← config.prelaunchAuthority.mapM fun raw => IO.ofExcept (JournalAuthority.parse raw)
  let startup : Option (IO Unit) ← if config.repairPublicationOnStartup.getD false then do
      let some id := identity
        | throw (IO.userError "startup publication repair requires a provisioned prelaunchAuthority")
      let (some publication, some profile) := (config.derivationPublication, publicationProfile?)
        | throw (IO.userError "startup publication repair requires derivationPublication")
      let executable := (← IO.ofExcept profile.nixEvalJobs).getD iets
      pure (some (DerivationPublication.Repair.SQLite.sweep sqlite config.journal id publication executable profile))
    else pure none
  if let some telemetry := config.managedIets.bind (·.telemetry) then
    unless identity.isSome do
      throw (IO.userError "managedIets.telemetry requires a provisioned prelaunchAuthority")
    telemetry.check
    discard <| managedProfile config "managedIets.telemetry" telemetry.profile
  let (journal, chunks, prelaunch) ← match identity with
    | none => do
      let journal ← SQLiteJournal.openJournal sqlite config.journal
      pure (journal, SQLiteJournal.reportChunks sqlite config.journal, none)
    | some id => do
      let handle ← SQLiteJournal.openProtected sqlite config.journal id
      pure (handle.store, handle.reportChunks, some (id, handle.prelaunch))
  let serverBytes := config.reportReconstructionBytes.getD Hydra.Evaluator.Grpc.maxReportBytes
  if let some cap := config.reportAdmissionBytes then
    SQLiteJournal.checkAdmission sqlite config.journal identity serverBytes cap
  let journal := SQLiteJournal.withAdmission sqlite config.journal identity config.reportAdmissionBytes journal
  let prelaunch := prelaunch.map fun (id, reject) =>
    (id, SQLiteJournal.prelaunchWithAdmission config.reportAdmissionBytes reject)
  let managedIets ← config.managedIets.mapM fun settings => do
    let systemdRun ← tool settings.systemdRun "HYDRA_EVALUATOR_SYSTEMD_RUN"
    let authority : ManagedIets.Detached.Authority :=
      ⟨⟨settings.directory, ⟨systemdRun⟩, ← IO.appPath⟩, sqlite, config.journal⟩
    authority.validate
    pure (authority.start (publication := config.derivationPublication)
      (reportAdmissionBytes := config.reportAdmissionBytes)
      (journalAuthority := identity) (telemetry := settings.telemetry) (inputStaging := config.inputStaging.getD #[]))
  let worker ← Profiles.openService journal iets config.profiles reportCapture
    (controlledScratch := config.controlledScratch) (managedIets := managedIets)
    (inputStaging := config.inputStaging.getD #[])
  let server := Hydra.Evaluator.Grpc.registerBounded (_root_.Grpc.Health.register _root_.Grpc.Server.empty)
    (SQLiteJournal.readBounded sqlite config.journal identity) (authority := identity)
  let server := Hydra.Evaluator.Grpc.registerChunks server chunks (authority := identity)
    (reconstructionBytes := serverBytes)
  let server := Hydra.Evaluator.Grpc.registerTerminalChunks server
    (SQLiteJournal.terminalChunks sqlite config.journal identity) (authority := identity)
    (reconstructionBytes := serverBytes)
  let server := Hydra.Evaluator.Grpc.registerRecordChunks server
    (SQLiteJournal.recordChunks sqlite config.journal identity) (authority := identity)
    (reconstructionBytes := serverBytes)
  let server := Hydra.Evaluator.Grpc.registerOpenSourceChunks server
    (SQLiteJournal.openSourceChunks sqlite config.journal identity) (authority := identity)
    (reconstructionBytes := serverBytes)
  let server := Hydra.Evaluator.Grpc.Start.register server worker prelaunch
  let listen := H2.Server.listen { host, port } (Hydra.Evaluator.Grpc.Start.handlerFor server)
  let some sweep := startup | listen
  let task ← IO.asTask (prio := .dedicated) do
    try sweep catch cause => IO.eprintln s!"startup publication sweep interrupted: {cause}"
  try listen
  finally
    IO.cancel task
    discard (IO.wait task)

private def runCommand (usage : String) : List String → IO Unit
  | ["--repair-publication", file, citation] => repair file citation
  | ["--estimate-input", file, key] => estimateInput file key
  | ["--provision-journal", file] => provision file
  | ["--help"] | ["-h"] => IO.println usage
  | ["--execute-managed-iets", handoff] => ManagedIets.execute handoff
  | ["--capture-managed-iets", handoff] => do
    let (attempt, result) ← ManagedIets.Detached.execute handoff
    reportCapture attempt result
  | [file] => serve file "127.0.0.1:50060"
  | [file, bind] => serve file bind
  | _ => throw (IO.userError usage)

def main (args : List String) : IO Unit := do
  let program := if (← IO.getEnv "HYDRA_CLI_NAME") == some "hydra-evaluator-worker" then
      "hydra-evaluator-worker"
    else "hydra-lean-evaluator"
  runCommand (usage program) args
