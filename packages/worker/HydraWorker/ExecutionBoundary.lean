module

public import HydraWorker.ExecutionAuthority.Core
import Lean.Data.Json

/-!
A file-backed handoff between a controller and a trusted executor. An exclusive
hard link publishes one decision for each attempt, including its exact grant
binding. A recovering caller can win the handoff by publishing permanent
prevention. An executor that wins can later publish whole-action completion.

The caller provisions a stable, protected local filesystem namespace shared by
all participants for this boundary. Keep the namespace and every attempt record
for the lifetime of the corresponding permissions. The implementation accounts
for process replacement. Persistence across storage or host failure depends on
the deployment. The executor may report completion only after all work it can
cause, including any delegation, has joined.
-/

namespace Hydra.Agent.ExecutionBoundary

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)
open Hydra.Agent.ExecutionAuthority (Handle ManagedExecution)
open Lean (FromJson Json ToJson toJson fromJson?)

/-- Exact grant handled by the execution boundary. -/
public structure Binding where
  key : Key
  dispatch : Dispatch UInt64 UInt64 String

/-- Numeric occurrence key within a boundary. The record retains the rest of
the exact grant for validation. -/
public def Binding.occurrence (binding : Binding) : String :=
  s!"{binding.key.request}-{binding.key.generation}-{binding.dispatch.assignment}"

private def Binding.record (binding : Binding) (decision : String) : String :=
  (Json.mkObj [
    ("request", toJson (toString binding.key.request)),
    ("generation", toJson (toString binding.key.generation)),
    ("assignment", toJson (toString binding.dispatch.assignment)),
    ("operation", toJson (toString binding.dispatch.operation)),
    ("claimant", toJson (toString binding.dispatch.claimant)),
    ("descriptor", toJson binding.dispatch.descriptor),
    ("decision", toJson decision)
  ]).compress

private structure JoinedRecord where
  version : Nat
  scope : String
  admission : String
  result : Option String
  deriving FromJson, ToJson

private def joined := "whole-action-joined"

private def Binding.admission (binding : Binding) : String :=
  binding.record "admitted-bound-join"

/-- A protected execution directory and its retained scope identity. -/
public structure Boundary where
  private mk ::
  private directory : System.FilePath
  /-- A retained token distinguishing this authority from another directory. -/
  name : String
  private pinned : IO.Ref (Option (Option (String × String)))

private def readIfPresent (file : System.FilePath) : IO (Option ByteArray) := do
  try
    return some (← IO.FS.readBinFile file)
  catch error =>
    match error with
    | .noFileOrDirectory .. => return none
    | _ => throw error

private def writeRecord (file : System.FilePath) (contents : String) : IO Unit := do
  let staging := file.withExtension "pending"
  IO.FS.writeBinFile staging contents.toUTF8
  IO.FS.rename staging file

private def freshNonce : IO String := do
  return (toJson ((← IO.getRandomBytes 16).data.map UInt8.toNat)).compress

/-- Open an authority provisioned earlier. An absent or malformed scope record
cannot supply authority over permits. -/
public def Boundary.reopen (directory : System.FilePath) : IO Boundary := do
  unless directory.isAbsolute do
    throw (IO.userError "execution boundary requires an absolute path")
  let directory ← IO.FS.realPath directory
  let bytes ← IO.FS.readBinFile (directory / "boundary.json")
  let some name := String.fromUTF8? bytes
    | throw (IO.userError "invalid execution boundary scope record")
  let parsed : Except String (Array Nat) := (Json.parse name).bind fromJson?
  unless parsed.toOption.any (fun nonce =>
      nonce.size == 16 && nonce.all (· < 256) && (toJson nonce).compress == name) do
    throw (IO.userError "invalid execution boundary scope record")
  return ⟨directory, name, ← IO.mkRef none⟩

/-- Provision a new authority inside an existing protected parent. Operators
reopen this same directory when a controller or executor is replaced. -/
public def Boundary.openNew (directory : System.FilePath) : IO Boundary := do
  unless directory.isAbsolute do
    throw (IO.userError "execution boundary requires an absolute path")
  let name ← freshNonce
  IO.FS.createDir directory
  writeRecord (directory / "boundary.json") name
  Boundary.reopen directory

private def linkIfAbsent (staging file : System.FilePath) : IO Bool := do
  try
    IO.FS.hardLink staging file
    return true
  catch error =>
    match error with
    | .alreadyExists .. => return false
    | _ => throw error

private def Boundary.decide (boundary : Boundary) (file : System.FilePath)
    (record : ByteArray) : IO Bool := do
  let staging := boundary.directory / s!".{← freshNonce}.pending"
  let handle ← IO.FS.Handle.mk staging .writeNew
  try
    handle.write record
    handle.flush
    linkIfAbsent staging file
  finally
    IO.FS.removeFile staging

private def Boundary.checkScope (boundary : Boundary) : IO Unit := do
  unless (← IO.FS.readBinFile (boundary.directory / "boundary.json")) == boundary.name.toUTF8 do
    throw (IO.userError "execution boundary scope identity changed")

-- Recording even the absence of lineage prevents crossing between a
-- lineage-aware ledger and an adapter with external fencing.
private def Boundary.record (boundary : Boundary) (origin : Option (String × String)) : ByteArray :=
  (toJson (boundary.name, origin)).compress.toUTF8

/-- Reopen the existing reservation binding. A detached executor cannot
provision it from a delayed handoff. -/
public def Boundary.requireLedger (boundary : Boundary) (origin : Option (String × String)) : IO Unit := do
  boundary.checkScope
  unless (← IO.FS.readBinFile (boundary.directory / "ledger.json")) == boundary.record origin do
    throw (IO.userError "execution boundary belongs to another ledger")
  if let some prior ← boundary.pinned.get then
    unless prior == origin do throw (IO.userError "execution boundary ledger changed")
  else boundary.pinned.set (some origin)

/-- Publish the ledger identity once by hard link before a worker can use
the directory. Never adopt earlier decisions with no recorded owner. -/
public def Boundary.pinLedger (boundary : Boundary) (ledger : Option LedgerLineage) : IO Unit := do
  let origin := ledger.map fun l => (l.domain, l.identity)
  boundary.checkScope
  let file := boundary.directory / "ledger.json"
  if (← readIfPresent file).isNone then
    if (← boundary.pinned.get).isSome || (← boundary.directory.readDir).any (fun entry =>
        entry.fileName.endsWith ".decision" || entry.fileName.endsWith ".quiescence") then
      throw (IO.userError "execution boundary missing ledger binding")
    discard <| boundary.decide file (boundary.record origin)
  boundary.requireLedger origin

/-- Supply the worker's immutable binding for a detached handoff. -/
public def Boundary.ledger (boundary : Boundary) : IO (Option (String × String)) := do
  let some origin ← boundary.pinned.get | throw (IO.userError "execution boundary not pinned")
  boundary.requireLedger origin
  return origin

private def Boundary.decisionFile (boundary : Boundary) (binding : Binding) :
    IO System.FilePath := do
  if let some origin ← boundary.pinned.get then boundary.requireLedger origin
  else boundary.checkScope
  return boundary.directory / s!"{binding.occurrence}.decision"

/-- The stable identity that the worker binds in its durable launch claim. -/
public def Boundary.identity (boundary : Boundary) (binding : Binding) :
    Recovery.ExecutionIdentity :=
  ⟨boundary.name, binding.occurrence⟩

/-- Observe the exact admission before a join has been recorded. This does not
establish that the action is still running or convey execution permission. -/
public def Boundary.observesUnjoinedAdmission (boundary : Boundary) (binding : Binding) : IO Bool := do
  let file ← boundary.decisionFile binding
  return (← readIfPresent file) == some binding.admission.toUTF8 &&
    (← readIfPresent (file.withExtension "quiescence")).isNone

/-- Publish one terminal record from the trusted executor after it joins the
whole action. A checked result, when available, is retained in that record
with its scope and complete grant. A thrown action remains uncertain. -/
public def Boundary.runRetaining (boundary : Boundary) (binding : Binding)
    (joinWholeAction : IO (Output × Option String)) : IO (Option Output) := do
  let decision ← boundary.decisionFile binding
  let admission := binding.admission
  unless ← boundary.decide decision admission.toUTF8 do return none
  let (output, retained) ← joinWholeAction
  discard <| boundary.decisionFile binding
  let record : JoinedRecord := ⟨2, boundary.name, admission, retained⟩
  writeRecord (decision.withExtension "quiescence") (toJson record).compress
  return some output

/-- Join the whole action without retaining a result. The executor covers
all work it can cause, including any delegation. -/
public def Boundary.run (boundary : Boundary) (binding : Binding)
    (joinWholeAction : IO Output) : IO (Option Output) :=
  boundary.runRetaining binding (do return (← joinWholeAction, none))

private def Boundary.readJoined (boundary : Boundary) (binding : Binding)
    (decision : System.FilePath) (admission : ByteArray) : IO (Option (Option String)) := do
  let legacy := admission == (binding.record "admitted").toUTF8
  unless legacy || admission == binding.admission.toUTF8 do return none
  let some bytes ← readIfPresent (decision.withExtension "quiescence") | return none
  if legacy && bytes == joined.toUTF8 then return some none
  return do
    let text ← String.fromUTF8? bytes
    let record : JoinedRecord ← ((Json.parse text).bind fromJson?).toOption
    if record.version == (if legacy then 1 else 2) && record.scope == boundary.name &&
        record.admission.toUTF8 == admission then
      some record.result
    else none

/-- Read historical result bytes only from the terminal record for the exact
admitted occurrence. A missing record or a bare quiescence marker supplies no
result. -/
public def Boundary.recoverResult (boundary : Boundary) (binding : Binding) : IO (Option String) := do
  let decision ← boundary.decisionFile binding
  let some admission ← readIfPresent decision | return none
  return (← boundary.readJoined binding decision admission).join

/-- Close future handoff. If the executor already entered, observe only its
completed whole-action record. A published pre-launch decision is replayable
even if its caller lost the response. A conflicting grant or an ambiguous
executor failure supplies no positive evidence. -/
public def Boundary.retire (boundary : Boundary) (binding : Binding) :
    IO (Option Recovery.Quiescence) := do
  let decision ← boundary.decisionFile binding
  let prevention := "prevented-before-launch"
  let prevented := (binding.record prevention).toUTF8
  if (← readIfPresent decision).isNone then
    discard <| boundary.decide decision prevented
  let some recorded ← readIfPresent decision | return none
  if recorded == prevented then return some ⟨boundary.identity binding, prevention⟩
  if (← boundary.readJoined binding decision recorded).isSome then
    return some ⟨boundary.identity binding, joined⟩
  return none

private def bindingOf (handle : Handle UInt64 UInt64 String) : Binding :=
  ⟨handle.key, handle.dispatch⟩

/-- Connect the file-backed boundary to a managed worker. The action is executed
under this boundary and returns only after joining the entire occurrence.
An asynchronous or remote adapter must arrange for its executor to enter
`Boundary.run` in the executor process, so losing a caller cannot publish a
terminal observation. -/
public def Boundary.managed (boundary : Boundary)
    (joinWholeAction : Handle UInt64 UInt64 String → IO Output) :
    ManagedExecution UInt64 UInt64 String Output where
  scope := boundary.name
  pinLedger := boundary.pinLedger
  occurrence handle := (bindingOf handle).occurrence
  execute expected handle := do
    discard boundary.ledger
    let binding := bindingOf handle
    unless expected = boundary.identity binding do
      throw (IO.userError "managed launch identity does not match the execution boundary")
    let some output ← boundary.run binding (joinWholeAction handle)
      | throw (IO.userError "the execution handoff was already reserved or retired")
    return output
  quiesce expected handle := do
    discard boundary.ledger
    let binding := bindingOf handle
    if expected = boundary.identity binding then boundary.retire binding else pure none

end Hydra.Agent.ExecutionBoundary
