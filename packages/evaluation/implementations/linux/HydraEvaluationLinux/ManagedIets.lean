module

public import HydraEvaluation.IetsJournal
public import HydraEvaluation.ManagedIets.JoinReceipt
public import HydraEvaluationLinux.ManagedIets.Telemetry

/-! A Linux systemd execution boundary for a local evaluator process tree.
The manager supplies the whole-cgroup observation. The producer owns its report
stream. The protected command receipt survives the helper's exit so the
supervisor can distinguish that exit from the manager's reply. -/

namespace Hydra.Evaluator.ManagedIets

open Lean Journal

/-- A fresh name for an invocation of the protected local system manager. -/
public def freshNonce : IO String := do
  return String.ofList ((← IO.getRandomBytes 16).data.toList.flatMap fun byte =>
    (Nat.toDigits 16 (256 + byte.toNat)).drop 1)

/-- Publish a fresh request in the trusted authority directory before sending
its path across the process boundary. -/
public def writeHandoff (file : System.FilePath) (wire : String) : IO Unit := do
  let handle ← IO.FS.Handle.mk file .writeNew
  handle.putStr wire
  handle.flush

/-- The trusted system manager, helper, and private state directory. -/
public structure Configuration where
  directory : System.FilePath
  systemdRun : System.FilePath
  worker : System.FilePath
  deriving FromJson, ToJson

public def Configuration.validate (config : Configuration) : IO Unit := do
  unless [config.directory, config.systemdRun, config.worker].all System.FilePath.isAbsolute do
    throw (IO.userError "managed evaluation requires absolute authority and executable paths")
  unless ← config.directory.isDir do
    throw (IO.userError "managed evaluation requires a provisioned private directory")
  IO.FS.createDirAll (config.directory / "scratch")

private structure Command where
  invocation : UInt64
  attempt : UInt64
  source : Array Nat
  provider : Provider
  executable : System.FilePath
  -- Full argv after the executable. A legacy helper expects "arguments"
  -- and would prepend an Iets subcommand a second time.
  argv : Array String
  directory : System.FilePath
  nonce : String
  deriving BEq, FromJson, ToJson

private def Command.valid (command : Command) : Bool :=
  validNonce command.nonce &&
    command.directory.isAbsolute && command.executable.isAbsolute &&
    !command.executable.toString.contains '\x00' && command.argv.all (!·.contains '\x00')

private def Command.unit (command : Command) : String := commandUnit command.nonce

private def Command.receipt (command : Command) : System.FilePath :=
  command.directory / s!"{command.nonce}.exit.json"

private def Command.handoff (command : Command) : System.FilePath :=
  command.directory / s!"{command.nonce}.command.json"

private structure CommandExit where
  command : Command
  exitCode : Nat
  reports : Nat
  deriving FromJson, ToJson

/-- The transient service runs this helper. Reports and diagnostics retain
their own streams, and the helper alone emits the observed command receipt. -/
public def execute (handoff : String) : IO Unit := do
  let file : System.FilePath := ⟨handoff⟩
  let wire ← IO.FS.readFile file
  let command : Command ← IO.ofExcept ((Json.parse wire).bind fromJson?)
  unless command.valid && command.handoff == file do throw (IO.userError "invalid managed evaluator command")
  IO.FS.removeFile file
  let scratch := (command.directory / "scratch").toString
  let child ← IO.Process.spawn {
    stdin := .null
    stdout := .piped
    cmd := command.executable.toString
    args := command.argv
    env := #[
      ("HOME", some scratch), ("TMPDIR", some scratch),
      ("NIX_CONF_DIR", some scratch), ("NIX_USER_CONF_FILES", some ""),
      ("IETS_NIX_FALLBACK", some "never"), ("IETS_OFFLINE", some "1"),
      ("IETS_PROGRESS", some "false"), ("LANG", some "C")
    ]
    inheritEnv := false
  }
  Telemetry.markStarted command.directory command.nonce ⟨command.invocation, command.attempt⟩ command.source
  let stdout ← IO.getStdout
  let mut reports := 0
  repeat
    let line ← child.stdout.getLine
    if line.isEmpty then break
    stdout.putStr line
    stdout.flush
    reports := reports + 1
  let exitCode ← child.wait
  let record : CommandExit := ⟨command, exitCode.toNat, reports⟩
  let receipt ← IO.FS.Handle.mk command.receipt .writeNew
  receipt.putStr (toJson record).compress
  receipt.flush

private def Command.observe (command : Command) (reports : Nat) : IO UInt32 := do
  let wire ← IO.FS.readFile command.receipt
  let record : CommandExit ← IO.ofExcept ((Json.parse wire).bind fromJson?)
  unless record.command == command && record.reports == reports &&
      record.exitCode < UInt32.size && (toJson record).compress == wire do
    throw (IO.userError "invalid managed evaluator command receipt")
  return record.exitCode.toUInt32

-- The command's own exit controls its logical outcome. The manager's
-- status controls whether the local execution boundary reports a join.
private def Command.completion (command : Command) (reports : Nat) (manager : UInt32) :
    IO (UInt32 × Option String) := do
  let code ← command.observe reports
  return (code, if manager == 0 then some command.unit else none)

private def Command.joinClaim (command : Command) (identity : JournalAuthority.Id)
    (reports : Nat) (code : UInt32) : JoinReceipt.Claim :=
  ⟨identity, ⟨command.invocation, command.attempt⟩, ⟨command.source.map UInt8.ofNat⟩,
    command.provider, command.unit, reports, code⟩

private def Command.archiveJoin (command : Command) (identity : JournalAuthority.Id)
    (reports : Nat) (code : UInt32) : IO Unit := do
  let claim := command.joinClaim identity reports code
  let file ← IO.ofExcept (claim.path command.directory)
  let handle ← IO.FS.Handle.mk file .writeNew
  handle.putStr claim.encode
  handle.flush

private def Command.completeAndRetain (command : Command) (reports : Nat) (manager : UInt32)
    (identity : Option JournalAuthority.Id) : IO (UInt32 × Option String) := do
  let outcome ← command.completion reports manager
  if let (some id, some _) := (identity, outcome.2) then
    try command.archiveJoin id reports outcome.1 catch cause =>
      discard (IO.eprintln s!"could not retain managed evaluator join: {cause}").toBaseIO
  return outcome

private def Configuration.launch (config : Configuration) (command : Command)
    (telemetry : Option Telemetry.Attachment) : IO.Process.SpawnArgs :=
  let observation := telemetry.elim #[] fun attachment => #[
    s!"--setenv=HYDRA_IETS_TELEMETRY={command.nonce}",
    s!"--setenv=HYDRA_IETS_TELEMETRY_AUTHORITY={attachment.authority.val}"]
  { cmd := config.systemdRun.toString
    args := #["--quiet", "--wait", "--pipe", "--collect",
      s!"--unit={command.unit}", "--property=Type=exec", "--property=ExitType=cgroup",
      "--property=KillMode=control-group", "--property=ProtectControlGroups=yes",
      "--property=PrivateNetwork=yes", "--property=NoNewPrivileges=yes",
      "--property=InaccessiblePaths=-/run/dbus/system_bus_socket"] ++ observation ++ #[
      "--", config.worker.toString, "--execute-managed-iets", command.handoff.toString]
    setsid := true }

private abbrev RunResult := Except Iets.RunError Unit

/-- The command receipt records the full argument vector handed to the OS.
Only the Iets CLI needs a subcommand. -/
public def Provider.argv (provider : Provider) (options : Array String) (input : String) : Array String :=
  let subcommand := match provider with
    | .iets => #["eval-jobs"]
    | .nixEvalJobs => #[]
  subcommand ++ options ++ #["--eval-store", "daemon", "--option", "allow-import-from-derivation",
    "false", "--max-jobs", "0", input]

/-- With the provider fixed by the receipt, equal command arguments recover
the original configured options and input, including their order. -/
public theorem Provider.argv_injective {provider : Provider} {a b : Array String} {x y : String}
    (same : provider.argv a x = provider.argv b y) : a = b ∧ x = y := by
  unfold argv at same
  have len := congrArg Array.size same
  simp only [Array.size_append] at len
  obtain ⟨eq, source⟩ := Array.append_inj same
    (by simpa only [Array.size_append] using Nat.add_right_cancel len)
  exact ⟨(Array.append_right_inj _).mp eq, by simpa using source⟩

private def Configuration.run (config : Configuration) (provider : Provider) (attempt : Attempt) (source : ByteArray)
    (executable : String) (arguments : Array String) (telemetry : Option Telemetry.Attachment)
    (identity : Option JournalAuthority.Id) (observer : IO.Ref (Option (Task (Except IO.Error Unit)))) (emit : Iets.Report × String → IO Unit) :
    IO (RunResult × Option String) := do
  let some input := arguments.back?
    | return (.error (.prelaunchRejected (IO.userError "managed evaluator requires a local input")), none)
  if arguments.contains "--" then
    return (.error (.prelaunchRejected (IO.userError "invalid managed evaluator arguments")), none)
  let nonce ← freshNonce
  let command : Command := ⟨attempt.invocation, attempt.number, source.data.map UInt8.toNat,
    provider, ⟨executable⟩, provider.argv arguments.pop input, config.directory, nonce⟩
  writeHandoff command.handoff (toJson command).compress
  let joined ← IO.mkRef (none : Option String)
  let reports ← IO.mkRef 0
  if let some attachment := telemetry then
    observer.set (some (← IO.asTask (prio := .dedicated)
      (Telemetry.observe attachment config.directory attempt command.nonce source)))
  let pending ← Iets.runCommand (config.launch command telemetry) (fun code => do
    let (observed, completed) ← command.completeAndRetain (← reports.get) code identity
    joined.set completed
    return observed) fun report line => do
      emit (report, line)
      reports.modify (· + 1)
  return (pending, ← joined.get)

/-- Commit each report through the existing journal capture path. Only a
matching command receipt and a positive manager reply supply a joined marker.
A matching observed command exit can still supply the logical marker by itself.
Only the fresh capture owner prepares the input, before launching the command.
For a protected capture, use the identity of the opened journal to archive the
same confirmed join. An archive failure preserves the original terminal observation. -/
public def capture (config : Configuration) (store : Store ByteArray ByteArray ByteArray)
    (attempt : Attempt) (source : ByteArray) (executable : String) (arguments : Array String)
    (telemetry : Option Telemetry.Attachment := none) (provider : Provider := .iets)
    (prepare : IO Unit := pure ()) (identity : Option JournalAuthority.Id := none) :
    BaseIO (Except Capture.Error (Capture.Result (Except Iets.RunError Unit))) := do
  let observer ← IO.mkRef none
  let backend : Backend (Iets.Report × String) Iets.Job Iets.Diagnostic (RunResult × Option String) := {
    interpret := fun (report, _) => (report.name, report.result)
    run := fun emit => do
      try prepare catch cause => return (.error (.prelaunchRejected cause), none)
      config.run provider attempt source executable arguments telemetry identity observer emit }
  let result ← Capture.run store attempt source backend IetsJournal.encodeReport fun (outcome, joined) => do
    let marker ← IetsJournal.observeTerminal outcome
    match joined with
    | none => some marker
    | some unit => IetsJournal.encodeJoined attempt source unit marker
  -- No observer result can gate report delivery, terminal evidence or capacity release.
  if let some task ← observer.get then IO.cancel task
  return result.map fun
    | .existing => .existing
    | .sealed count (outcome, _) => .sealed count outcome
    | .unsealed count (outcome, _) => .unsealed count outcome

end Hydra.Evaluator.ManagedIets
