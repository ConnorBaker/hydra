module

public import HydraEvaluationLinux.ManagedIets
public import HydraEvaluationNixCache.Profiles
public import HydraEvaluationApi.JournalAuthority
public import HydraEvaluationNixCache.DerivationPublication
import HydraEvaluationSQLite.Journal

/-! The transient capture service owns both the journal begin and the report
stream. The public evaluator can disappear while that service is waiting for
the separately scoped build manager, committing reports, or recording a seal.
Only the journal begin's fresh committed decision authorizes its producer. -/

namespace Hydra.Evaluator.ManagedIets.Detached

open Lean Journal

/-- Stable local endpoints used by every participant in this journal. -/
public structure Authority where
  execution : Configuration
  sqlite : System.FilePath
  database : System.FilePath
  deriving ToJson

-- Preserve legacy field decoding, but a locator must never be ignored
-- when dispatching a mixed handoff through the SQLite entry point.
public instance : FromJson Authority where
  fromJson? json := do
    let obj ← json.getObj?
    if obj.contains "locator" then throw "unexpected protected journal locator"
    return ⟨← json.getObjValAs? Configuration "execution", ← json.getObjValAs? System.FilePath "sqlite",
      ← json.getObjValAs? System.FilePath "database"⟩

public def Authority.validate (authority : Authority) : IO Unit := do
  authority.execution.validate
  unless authority.sqlite.isAbsolute && authority.database.isAbsolute do
    throw (IO.userError "managed capture requires absolute SQLite executable and database paths")

-- The original SQLite handoff keeps its wire format. A separate command
-- requires a protected locator and cannot select an unprotected journal.
private structure ProtectedTarget (Locator : Type) where
  execution : Configuration
  locator : Locator
  deriving FromJson, ToJson

private class Target (α : Type) where
  config : α → Configuration
  validate : α → IO Unit

private instance : Target Authority := ⟨Authority.execution, Authority.validate⟩
private instance : Target (ProtectedTarget α) :=
  ⟨ProtectedTarget.execution, fun target => target.execution.validate⟩

private structure Handoff (α : Type := Authority) where
  authority : α
  invocation : UInt64
  number : UInt64
  profile : Profiles.Profile
  -- A legacy Iets-only capture owner expects "executable". Require a
  -- provider-aware decoder before the owner can commit the begin.
  producerExecutable : String
  operation : Array Nat
  nonce : String
  publication : Option DerivationPublication.Config := none
  journalAuthority : Option String := none
  telemetry : Option Telemetry.Config := none
  inputStaging : Option InputStaging.Route := none
  reportAdmissionBytes : Option Nat := none
  deriving FromJson, ToJson

private def Handoff.attempt (request : Handoff α) : Attempt :=
  ⟨request.invocation, request.number⟩

private def Handoff.source (request : Handoff α) : ByteArray :=
  let operation : ByteArray := ⟨request.operation.map UInt8.ofNat⟩
  Profiles.journalBinding (request.profile.binding request.producerExecutable) (some operation)

private def Handoff.checkAdmission (request : Handoff α) : IO Unit := do
  if let some cap := request.reportAdmissionBytes then
    unless request.source.size ≤ cap do
      throw (IO.userError "evaluation record exceeds the configured admission budget")

private def Handoff.check [Target α] (request : Handoff α) : IO Provider := do
  Target.validate request.authority
  request.checkAdmission
  unless !request.profile.source.trimAscii.isEmpty && !request.profile.source.startsWith "-" &&
      Profiles.validKey request.profile.key && request.operation.size == 32 &&
      request.operation.all (· < 256) && request.nonce.length == 32 &&
      request.nonce.toList.all ("0123456789abcdef".contains ·) do
    throw (IO.userError "invalid detached evaluator capture handoff")
  if let some telemetry := request.telemetry then
    telemetry.check
    unless telemetry.profile == request.profile.key do
      throw (IO.userError "managed telemetry profile differs from the capture profile")
  IO.ofExcept (request.profile.managedProvider request.producerExecutable)

private def Handoff.acknowledgement [Target α] (request : Handoff α) : System.FilePath :=
  (Target.config request.authority).directory / s!"{request.nonce}.begin.json"

private def Handoff.file [Target α] (request : Handoff α) : System.FilePath :=
  (Target.config request.authority).directory / s!"{request.nonce}.capture.json"

private def Handoff.unit (request : Handoff α) : String :=
  s!"hydra-iets-capture-{request.nonce}.service"

private inductive Admission where
  | created | replayed | conflict
  deriving FromJson, ToJson

private structure Acknowledgement where
  handoff : String
  admission : Admission
  deriving FromJson, ToJson

private def Handoff.acknowledge [Target α] (request : Handoff α) (wire : String) (begin : BeginResult) : IO Unit := do
  let admission : Admission := match begin with
    | .created => .created
    | .replayed => .replayed
    | .conflict => .conflict
  let receipt : Acknowledgement := ⟨wire, admission⟩
  let staging := request.acknowledgement.withExtension "pending"
  let out ← IO.FS.Handle.mk staging .writeNew
  try
    out.putStr (toJson receipt).compress
    out.flush
    IO.FS.hardLink staging request.acknowledgement
  finally
    IO.FS.removeFile staging

private def Handoff.observe [Target α] (request : Handoff α) (wire : String) : IO (Option BeginResult) := do
  let observed ← try some <$> IO.FS.readFile request.acknowledgement catch error =>
    match error with
    | .noFileOrDirectory .. => pure none
    | _ => throw error
  let some content := observed | return none
  let receipt : Acknowledgement ← IO.ofExcept ((Json.parse content).bind fromJson?)
  unless receipt.handoff == wire do throw (IO.userError "detached evaluator acknowledgement mismatch")
  return some <| match receipt.admission with
    | .created => .created
    | .replayed => .replayed
    | .conflict => .conflict

/-- Enter in the independent systemd service. Losing the begin reply does not
undo a committed admission or interrupt a capture that owns it. A telemetry
attachment takes its identity from the protected open in this process.
The fresh begin inside capture determines whether a command can be sampled. -/
public def execute (file : String) : IO (Attempt × Profiles.CaptureResult) := do
  let file : System.FilePath := ⟨file⟩
  let wire ← IO.FS.readFile file
  let request : Handoff ← IO.ofExcept ((Json.parse wire).bind fromJson?)
  let provider ← request.check
  let prepare ← IO.ofExcept (request.profile.prepareInput request.inputStaging)
  unless request.file == file do throw (IO.userError "managed capture handoff path mismatch")
  IO.FS.removeFile file
  let authority := request.authority
  let (journal, telemetry, identity) ← match request.journalAuthority with
    | none => do
      if request.telemetry.isSome then
        throw (IO.userError "managed telemetry requires a protected capture journal")
      pure (← SQLiteJournal.openJournal authority.sqlite authority.database, none, none)
    | some raw => do
      let id ← IO.ofExcept (JournalAuthority.parse raw)
      let handle ← SQLiteJournal.openProtected authority.sqlite authority.database id
      let attachment := request.telemetry.map fun config => (⟨config, id⟩ : Telemetry.Attachment)
      pure (handle.store, attachment, some id)
  let journal := request.publication.elim journal fun publication =>
    DerivationPublication.onAppend publication request.profile.key journal
  -- The handoff already checked this exact source before consuming the file.
  let limited := SQLiteJournal.withAdmission authority.sqlite authority.database identity
    request.reportAdmissionBytes journal
  let acknowledging := { limited with begin := fun attempt source => do
    let result ← journal.begin attempt source
    try request.acknowledge wire result catch error =>
      discard (IO.eprintln s!"unable to acknowledge managed capture: {error}").toBaseIO
    return result }
  let deterministic ← IO.ofExcept (Profiles.deterministicReports request.profile.bindingDescriptor)
  let result ← ManagedIets.capture authority.execution acknowledging request.attempt request.source
    request.producerExecutable (request.profile.evaluationArgs.push request.profile.source) telemetry provider prepare
    (identity := identity) (deterministicReports := deterministic)
  return (request.attempt, result)

/-- Reopen the pinned journal in the independent capture service. The
adapter must check the authority, writer generation and admission budget
on the supplied store. Only its fresh committed begin permits a producer. -/
public def executeProtected [FromJson α] [ToJson α] (file : String)
    (openStore : α → JournalAuthority.Id → Option Nat → IO (Store ByteArray ByteArray ByteArray)) :
    IO (Attempt × Profiles.CaptureResult) := do
  let file : System.FilePath := ⟨file⟩
  let wire ← IO.FS.readFile file
  let request : Handoff (ProtectedTarget α) ← IO.ofExcept ((Json.parse wire).bind fromJson?)
  let some raw := request.journalAuthority
    | throw (IO.userError "missing protected capture journal identity")
  let id ← IO.ofExcept (JournalAuthority.parse raw)
  unless (toJson request).compress == wire && request.file == file &&
      request.telemetry.isNone do
    throw (IO.userError "invalid protected capture handoff")
  if let some publication := request.publication then
    unless publication.profile == request.profile.key do
      throw (IO.userError "publication profile differs from the capture profile")
    publication.validate
  let provider ← request.check
  let prepare ← IO.ofExcept (request.profile.prepareInput request.inputStaging)
  IO.FS.removeFile file
  let opened ← openStore request.authority.locator id request.reportAdmissionBytes
  let journal := request.publication.elim opened fun publication =>
    DerivationPublication.beforeAppend publication request.reportAdmissionBytes opened
  let acknowledging := { journal with begin := fun attempt source => do
    let result ← journal.begin attempt source
    try request.acknowledge wire result catch error =>
      discard (IO.eprintln s!"unable to acknowledge managed capture: {error}").toBaseIO
    return result }
  let deterministic ← IO.ofExcept (Profiles.deterministicReports request.profile.bindingDescriptor)
  let result ← ManagedIets.capture request.authority.execution acknowledging request.attempt request.source
    request.producerExecutable (request.profile.evaluationArgs.push request.profile.source) none provider prepare
    (identity := some id) (deterministicReports := deterministic)
  return (request.attempt, result)

private def startWith [Target α] [ToJson α] (authority : α) (command : String)
    (readBeginSource : Attempt → IO (Option ByteArray)) (publication : Option DerivationPublication.Config)
    (journalAuthority : Option JournalAuthority.Id) (telemetry : Option Telemetry.Config)
    (inputStaging : Array InputStaging.Route) (reportAdmissionBytes : Option Nat) : Profiles.ManagedStart :=
  fun attempt profile executable operation => do
    let selected := telemetry.filter (·.profile == profile.key)
    let route := inputStaging.find? (·.profile == profile.key)
    if selected.isSome && journalAuthority.isNone then
      throw (IO.userError "managed telemetry requires a protected capture journal")
    let request : Handoff α := ⟨authority, attempt.invocation, attempt.number, profile,
      executable, operation.data.map UInt8.toNat, ← freshNonce, publication,
      journalAuthority.map Subtype.val, selected, route, reportAdmissionBytes⟩
    if let some source ← readBeginSource attempt then
      return if source == request.source then .replayed else .conflict
    request.checkAdmission
    discard <| IO.ofExcept (profile.prepareInput route)
    let wire := (toJson request).compress
    writeHandoff request.file wire
    let execution := Target.config authority
    let child ← IO.Process.spawn {
      stdin := .null, stdout := .null, stderr := .null
      cmd := execution.systemdRun.toString
      args := #["--quiet", "--no-block", "--collect", "--property=Type=exec",
        s!"--setenv=TMPDIR={execution.directory / "scratch"}",
        s!"--unit={request.unit}", "--", execution.worker.toString, command,
        request.file.toString] }
    let deadline := (← IO.monoMsNow) + 3000
    try
      repeat
        if let some recorded ← request.observe wire then
          discard (IO.FS.removeFile request.acknowledgement).toBaseIO
          return recorded
        if (← IO.monoMsNow) ≥ deadline then
          throw (IO.userError "detached evaluator begin remains unconfirmed")
        IO.sleep 25
    finally
      unless (← child.tryWait).isSome do
        child.kill
        discard child.wait

/-- Check for replay at the same SQLite path and authority sent to the
transient owner. On a miss, submit that owner and wait for its authoritative
begin reply. No journal mutation precedes the
handoff. A wait failure leaves that service and its possible effect intact.
The operator can observe one managed profile on a protected journal.
Observation settings travel only in the private handoff and play no part
in the source binding or a decision to replay an existing attempt. -/
public def Authority.start (authority : Authority)
    (publication : Option DerivationPublication.Config := none)
    (journalAuthority : Option JournalAuthority.Id := none)
    (telemetry : Option Telemetry.Config := none)
    (inputStaging : Array InputStaging.Route := #[])
    (reportAdmissionBytes : Option Nat := none) : Profiles.ManagedStart :=
  startWith authority "--capture-managed-iets"
    (SQLiteJournal.readBeginSource authority.sqlite authority.database journalAuthority)
    publication journalAuthority telemetry inputStaging reportAdmissionBytes

/-- Read through the service's protected handle. A miss submits the
locator and authority for an independent open in the capture service.
The locator must identify the same history without embedding credentials. -/
public def startProtected [ToJson α] (execution : Configuration) (locator : α)
    (id : JournalAuthority.Id) (readBeginSource : Attempt → IO (Option ByteArray))
    (inputStaging : Array InputStaging.Route := #[])
    (reportAdmissionBytes : Option Nat := none)
    (publication : Option DerivationPublication.Config := none) : Profiles.ManagedStart :=
  fun attempt profile =>
    startWith (⟨execution, locator⟩ : ProtectedTarget α) "--capture-managed-iets-postgres"
      readBeginSource (publication.filter (·.profile == profile.key)) (some id) none
      inputStaging reportAdmissionBytes attempt profile

end Hydra.Evaluator.ManagedIets.Detached
