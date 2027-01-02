module

public import HydraWorker.ExecutionAuthority.Core
import HydraFoundation.Config
import HydraFoundationIo.Fs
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

namespace Hydra.Agent

open Hydra.Completion
open Control (DispatchHandle)
open ExecutionAuthority (ManagedExecution)
open Lean (FromJson Json ToJson toJson fromJson?)

/-- Numeric key within a boundary. The exact dispatch is retained and
checked separately: a cursor is not a launch permission. -/
public def Recovery.ManagedCursor.occurrence (c : Recovery.ManagedCursor) : String :=
  s!"{c.key.request}-{c.key.generation}-{c.assignment}"

/-- Local execution record name, shared by staging and whole-action recovery. -/
public def ExecutionAuthority.Handle.occurrence (h : Control.DispatchHandle) : String :=
  Recovery.ManagedCursor.occurrence ⟨h.key, h.assignment⟩

namespace ExecutionAuthority.Handle

private def record (binding : DispatchHandle) (decision : String) : String :=
  (Json.mkObj [
    ("request", toJson (toString binding.key.request)),
    ("generation", toJson (toString binding.key.generation)),
    ("assignment", toJson (toString binding.dispatch.assignment)),
    ("operation", toJson (toString binding.dispatch.operation)),
    ("claimant", toJson (toString binding.dispatch.claimant)),
    ("descriptor", toJson binding.dispatch.descriptor),
    ("decision", toJson decision)
  ]).compress

private def admission (binding : DispatchHandle) : String :=
  binding.record "admitted-bound-join"

end ExecutionAuthority.Handle

namespace ExecutionBoundary

private structure JoinedRecord where
  version : Nat
  scope : String
  admission : String
  result : Option String
  deriving FromJson, ToJson

private def joined := "whole-action-joined"

/-- A protected execution directory and its retained scope identity. -/
public structure Boundary where
  private mk ::
  private directory : System.FilePath
  /-- A retained token distinguishing this authority from another directory. -/
  name : String
  private pinned : IO.Ref (Option (Option (String × String)))

private def readIfPresent (file : System.FilePath) : IO (Option ByteArray) :=
  Hydra.Fs.absentOr (IO.FS.readBinFile file)

private def writeRecord (file : System.FilePath) (contents : String) : IO Unit :=
  Hydra.Fs.writeAtomic file contents (file.withExtension "pending")

private def freshNonce : IO String :=
  Hydra.Hex.randomHex 16

/-- Open an authority provisioned earlier. An absent or malformed scope record
cannot supply authority over permits. -/
public def Boundary.reopen (directory : System.FilePath) : IO Boundary := do
  unless Hydra.Config.isSafeAbsolutePath directory do
    throw (IO.userError "execution boundary requires an absolute path")
  let directory ← IO.FS.realPath directory
  let bytes ← IO.FS.readBinFile (directory / "boundary.json")
  let some name := String.fromUTF8? bytes
    | throw (IO.userError "invalid execution boundary scope record")
  unless Hydra.Hex.isLowerHex 32 name do
    throw (IO.userError "invalid execution boundary scope record")
  return ⟨directory, name, ← IO.mkRef none⟩

/-- Provision a new authority inside an existing protected parent. Operators
reopen this same directory when a controller or executor is replaced. -/
public def Boundary.openNew (directory : System.FilePath) : IO Boundary := do
  unless Hydra.Config.isSafeAbsolutePath directory do
    throw (IO.userError "execution boundary requires an absolute path")
  let name ← freshNonce
  IO.FS.createDir directory
  writeRecord (directory / "boundary.json") name
  Boundary.reopen directory

private def Boundary.decide (boundary : Boundary) (file : System.FilePath)
    (record : ByteArray) : IO Bool := do
  let staging := boundary.directory / s!".{← freshNonce}.pending"
  Hydra.Fs.publishOnce staging file record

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

private def Boundary.decisionFile (boundary : Boundary) (binding : DispatchHandle) :
    IO System.FilePath := do
  if let some origin ← boundary.pinned.get then boundary.requireLedger origin
  else boundary.checkScope
  return boundary.directory / s!"{binding.occurrence}.decision"

/-- The stable identity that the worker binds in its durable launch claim. -/
public def Boundary.identity (boundary : Boundary) (binding : DispatchHandle) :
    Recovery.ExecutionIdentity :=
  ⟨boundary.name, binding.occurrence⟩

/-- Observe the exact admission before a join has been recorded. This does not
establish that the action is still running or convey execution permission. -/
public def Boundary.observesUnjoinedAdmission (boundary : Boundary) (binding : DispatchHandle) : IO Bool := do
  let file ← boundary.decisionFile binding
  return (← readIfPresent file) == some binding.admission.toUTF8 &&
    (← readIfPresent (file.withExtension "quiescence")).isNone

/-- Publish one terminal record from the trusted executor after it joins the
whole action. A checked result, when available, is retained in that record
with its scope and complete grant. A thrown action remains uncertain. -/
public def Boundary.runRetaining (boundary : Boundary) (binding : DispatchHandle)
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
public def Boundary.run (boundary : Boundary) (binding : DispatchHandle)
    (joinWholeAction : IO Output) : IO (Option Output) :=
  boundary.runRetaining binding (do return (← joinWholeAction, none))

private def Boundary.readJoined (boundary : Boundary) (binding : DispatchHandle)
    (decision : System.FilePath) (admission : ByteArray) : IO (Option (Option String)) := do
  unless admission == binding.admission.toUTF8 do return none
  let some bytes ← readIfPresent (decision.withExtension "quiescence") | return none
  return do
    let text ← String.fromUTF8? bytes
    let record : JoinedRecord ← ((Json.parse text).bind fromJson?).toOption
    if record.version == 2 && record.scope == boundary.name &&
        record.admission.toUTF8 == admission then
      some record.result
    else none

/-- Read historical result bytes only from the terminal record for the exact
admitted occurrence. A missing record or a bare quiescence marker supplies no
result. -/
public def Boundary.recoverResult (boundary : Boundary) (binding : DispatchHandle) : IO (Option String) := do
  let decision ← boundary.decisionFile binding
  let some admission ← readIfPresent decision | return none
  return (← boundary.readJoined binding decision admission).join

/-- Close future handoff. If the executor already entered, observe only its
completed whole-action record. A published pre-launch decision is replayable
even if its caller lost the response. A conflicting grant or an ambiguous
executor failure supplies no positive evidence. -/
public def Boundary.retire (boundary : Boundary) (binding : DispatchHandle) :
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

/-- Obtain *prevention*, not just any terminal evidence. If the journal already
records prevention, require its original decision file too. A stranded join
record is not a free name. Protect both files throughout recovery. -/
public def Boundary.preventEntry (boundary : Boundary) (h : DispatchHandle)
    (claim : Recovery.ManagedPermission) : IO (ExecutionAuthority.BoundQuiet h claim.identity) := do
  if same : boundary.identity h = claim.identity then
    let path ← boundary.decisionFile h
    if (← Hydra.Fs.absentOr (path.withExtension "quiescence").symlinkMetadata).isSome then
      throw (IO.userError "execution already has a join record")
    if claim.quiescence.isSome then
      if (← readIfPresent path).isNone then throw (IO.userError "missing recorded execution prevention")
    let some quiet ← boundary.retire h | throw (IO.userError "execution entry was not prevented")
    if exact : quiet = ⟨boundary.identity h, "prevented-before-launch"⟩ then
      return ⟨(h, quiet), rfl, by simpa only [exact] using same⟩
    throw (IO.userError "execution entry was not prevented")
  else throw (IO.userError "wrong managed occurrence")

/-- Connect the file-backed boundary to a managed worker. The action is executed
under this boundary and returns only after joining the entire occurrence.
An asynchronous or remote adapter must arrange for its executor to enter
`Boundary.run` in the executor process, so losing a caller cannot publish a
terminal observation. -/
public def Boundary.managed (boundary : Boundary)
    (joinWholeAction : DispatchHandle → IO Output) :
    ManagedExecution UInt64 UInt64 String Output where
  scope := boundary.name
  pinLedger := boundary.pinLedger
  occurrence := ExecutionAuthority.Handle.occurrence
  execute expected handle := do
    discard boundary.ledger
    unless expected = boundary.identity handle do
      throw (IO.userError "managed launch identity does not match the execution boundary")
    let some output ← boundary.run handle (joinWholeAction handle)
      | throw (IO.userError "the execution handoff was already reserved or retired")
    return output
  quiesce expected handle := do
    discard boundary.ledger
    if expected = boundary.identity handle then boundary.retire handle else pure none

end ExecutionBoundary

end Hydra.Agent
