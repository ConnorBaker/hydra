module

public import HydraEvaluationLinux.ManagedIets
public import HydraEvaluationLinux.ManagedIets.Detached
public import HydraEvaluationLinux.ManagedIets.Telemetry
public import HydraEvaluationNixCache.Profiles
public import HydraEvaluationSQLite.DerivationPublication.Repair
public import HydraEvaluationSQLite.InputQuote
public import HydraEvaluationSQLite.Journal
public import HydraEvaluationSQLite.JournalAuthority
public import HydraFoundation.Cli
public import HydraFoundation.Hex
public import HydraFoundationIo.ServiceCli
public import HydraSqlSQLite.Client

/-! Shared configuration, SQLite journal lifecycle, managed-IETS launch, and
listener control helpers for `hydra-lean-evaluator`. -/

@[expose] public section

namespace Hydra.Evaluator.LinuxService

open Lean Hydra.Evaluator

structure ManagedConfig where
  directory : System.FilePath
  systemdRun : Option String := none
  telemetry : Option ManagedIets.Telemetry.Config := none
  deriving FromJson

structure Config where
  iets : Option String := none
  profiles : Array Profiles.Profile
  inputStaging : Option (Array InputStaging.Route) := none
  controlledScratch : Option System.FilePath := none
  managedIets : Option ManagedConfig := none
  derivationPublication : Option DerivationPublication.Config := none
  publishBeforeAppend : Option Bool := none
  repairPublicationOnStartup : Option Bool := none
  prelaunchAuthority : Option String := none
  reportReconstructionBytes : Option Nat := none
  reportAdmissionBytes : Option Nat := none
  listenerInstance : Option String := none
  deriving FromJson

def tool (configured : Option String) (envName : String) : IO String := do
  let some path ← (match configured with | some path => pure (some path) | none => IO.getEnv envName)
    | throw (IO.userError s!"supply the configured tool path or set {envName}")
  unless (System.FilePath.mk path).isAbsolute do
    throw (IO.userError s!"expected an absolute tool path for {envName}")
  return path

def address (value : String) : IO (String × UInt16) := do
  if value.startsWith "[" then throw (IO.userError "expected IPv4 HOST:PORT")
  let some ep := Cli.ParseableType.parse? (τ := Hydra.ServiceCli.EndpointAddr) value
    | throw (IO.userError "expected IPv4 HOST:PORT")
  unless (Std.Net.IPv4Addr.ofString ep.host).isSome do
    throw (IO.userError "expected an IPv4 bind address")
  return (ep.host, ep.port.val)

def reportCapture (attempt : Journal.Attempt) (result : Profiles.CaptureResult) : BaseIO Unit := do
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

def readConfigWith {PgTarget : Type} [FromJson PgTarget] (defaultMaxBytes : Nat) (file : String) :
    IO (Config × Sum (System.FilePath × PgTarget) (System.FilePath × System.FilePath)) := do
  let decoded ← Hydra.Cli.readJsonWith file fun json => Hydra.Config.decodeObj json fun fields =>
    (Hydra.Config.Validate.ofExcept (fromJson? (α := Config) json)).andThen fun config =>
      if fields.contains "postgresJournal" then
        if fields.contains "sqlite" || fields.contains "journal" then .fail "select only one evaluator journal"
        else if config.derivationPublication.isSome != config.publishBeforeAppend.getD false then
          .fail "PostgreSQL requires derivationPublication and publishBeforeAppend together"
        else if config.repairPublicationOnStartup.getD false || (config.managedIets.bind (·.telemetry)).isSome then
          .fail "PostgreSQL evaluation does not support publication repair or managed telemetry"
        else if config.reportAdmissionBytes.any (· > config.reportReconstructionBytes.getD defaultMaxBytes) then
          .fail "evaluation admission exceeds server reconstruction budget"
        else
          let explicitCheck := if fields.contains "psql" then some <$> Hydra.Config.field (α := String) fields "psql" else .ok none
          (fun target explicit => (config, Sum.inl (target, explicit))) <$>
            Hydra.Config.field (α := PgTarget) fields "postgresJournal" <*> explicitCheck
      else if config.publishBeforeAppend.getD false then .fail "publishBeforeAppend requires postgresJournal"
      else if fields.contains "psql" then .fail "psql requires postgresJournal"
      else
        (fun path explicit => (config, Sum.inr (path, explicit))) <$>
          Hydra.Config.field (α := System.FilePath) fields "journal" <*>
          Hydra.Config.optField (α := String) fields "sqlite"
  match decoded with
  | (config, .inl (target, explicit)) => return (config, .inl (← tool explicit "HYDRA_EVALUATOR_PSQL", target))
  | (config, .inr (path, explicit)) => return (config, .inr (← tool explicit "HYDRA_EVALUATOR_SQLITE", path))

def parseAuthority (raw : Option String) (missingMsg : String) : IO JournalAuthority.Id := do
  let some text := raw | throw (IO.userError missingMsg)
  IO.ofExcept (JournalAuthority.parse text)

def managedProfile (config : Config) (setting key : String) : IO Profiles.Profile := do
  let #[profile] := config.profiles.filter (·.key == key)
    | throw (IO.userError s!"{setting} requires a unique configured profile")
  unless ← IO.ofExcept (ManagedIets.enabled profile.bindingDescriptor) do
    throw (IO.userError s!"{setting} requires a managed profile")
  return profile

def publicationProfile (config : Config) (publication : DerivationPublication.Config) : IO Profiles.Profile := do
  if config.managedIets.isNone then throw (IO.userError "derivationPublication requires managedIets")
  publication.validate
  managedProfile config "derivationPublication" publication.profile

def managedExec (settings : ManagedConfig) : IO ManagedIets.Configuration := do
  let execution : ManagedIets.Configuration := ⟨settings.directory, ⟨← tool settings.systemdRun "HYDRA_EVALUATOR_SYSTEMD_RUN"⟩, ← IO.appPath⟩
  execution.validate
  return execution

def resolveListenerInstance (config : Config) (valid : String → Bool) : IO String := do
  let raw ← match config.listenerInstance with
    | some id => pure id
    | none => match ← IO.getEnv "HYDRA_EVALUATOR_INSTANCE" with
      | some id => pure id | none => pure s!"listener-{← Hydra.Hex.randomHex 16}"
  unless valid raw do throw (IO.userError "invalid evaluator listener instance identifier")
  return raw

def estimateInputSQLite (config : Config) (sqlite path : System.FilePath) (key : String) : IO Unit := do
  let id ← parseAuthority config.prelaunchAuthority "evaluation input estimate requires a provisioned prelaunchAuthority"
  let observation ← InputQuote.measure sqlite path id config.profiles (config.inputStaging.getD #[])
    (← tool config.iets "HYDRA_EVALUATOR_IETS") key
  IO.println (toJson observation).compress

def repairSQLite (config : Config) (sqlite path : System.FilePath) (citation : String) : IO Unit := do
  let id ← parseAuthority config.prelaunchAuthority "publication repair requires a provisioned prelaunchAuthority"
  let some publication := config.derivationPublication | throw (IO.userError "publication repair requires derivationPublication")
  let profile ← publicationProfile config publication
  let iets ← tool config.iets "HYDRA_EVALUATOR_IETS"
  DerivationPublication.Repair.runFile publication ((← IO.ofExcept profile.nixEvalJobs).getD iets) profile
    (← SQLiteJournal.openReader sqlite path id) citation

def parseDrainFlags (usageText : String) (expected : Option String) (waitMs : Nat) :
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

def runWithStartup (listen : IO Unit) (startup : Option (IO Unit)) : IO Unit := do
  let some sweep := startup | listen
  let task ← IO.asTask (prio := .dedicated) do
    try sweep catch cause => IO.eprintln s!"startup publication sweep interrupted: {cause}"
  try listen finally IO.cancel task; discard (IO.wait task)

end Hydra.Evaluator.LinuxService
