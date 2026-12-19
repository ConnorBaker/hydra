module

public import HydraNixExecution.NixExecutionBoundary.NamedDemand
public import HydraCompletionApi.ReservedEvidence

/-! A local, opt-in managed worker for a static named demand. It uses the
existing authority and whole-group build helper. Death of the supervising
process before a durable join leaves an uncertain occurrence. No retry
acquires permission to execute it again. -/

namespace Hydra.Agent.NixExecutionBoundary.NamedDemand

open Lean Hydra.Completion Hydra.Store Hydra.Agent.ExecutionBoundary Hydra.Agent.ExecutionAuthority
open Hydra.Agent.Control (DispatchHandle)

public abbrev Ledger := ReservedEvidenceStore UInt64 UInt64 String ByteArray
public abbrev Authority := Worker UInt64 UInt64 String String (Evidenced.Decision ByteArray)

/-- The managed boundary pins this exact ledger. The existing service
configuration supplies the package's build helper and trusted executables. -/
public structure Local where
  config : ExecutionConfig Unit
  nixStore : System.FilePath

public def Local.client (localStore : Local) : Nix.Client := ⟨localStore.nixStore, "local"⟩

public def binding (h : DispatchHandle) : Binding := ⟨h.key, h.dispatch⟩

public def scope (id : Recovery.ExecutionIdentity) (stage : String) : PublicationEvidence.Scope :=
  ⟨id.boundary, id.occurrence ++ "/" ++ stage, "/nix/store"⟩

/-- One registered indirect root for every selected name, installed by the
same command before it returns. The subsequent joint capture verifies NAR
bytes and metadata. The deployment supplies continuity across those calls. -/
private def build (target : Local) (owner : Subject) (id : Recovery.ExecutionIdentity)
    (work : Work) : IO String := do
  let config := target.config
  let first :: _ := work.names | throw (IO.userError "empty joint demand")
  let request ← IO.ofExcept (Evaluator.DerivationEvidence.request "/nix/store" work.job first)
  let doc ← Agent.observeDerivation config.nix target.client request
  let mode ← IO.ofExcept (work.mode doc.document)
  let link ← OutputRoot.reserve config.directory id
  let command ← config.joinBuild id work.installable mode (some link)
  unless command.exitCode == 0 do throw (IO.userError "joint build command failed")
  let chain ← IO.ofExcept (work.interpret target.client doc.json command.report)
  let paths ← work.names.mapM fun name => do
    let some path := chain.terminal.output? name | throw (IO.userError "missing terminal output")
    OutputRoot.check config.directory id name path target.client
    return path
  let capture ← PublicationEvidence.capturePaths config.nix target.client (scope id "joined") paths.toArray
  let some selected := PublicationRefinement.select work.request chain capture
    | throw (IO.userError "incomplete joint NAR capture")
  let terminal : Terminal := ⟨owner, doc.json, command.report, rows work selected.result⟩
  unless terminal.roots = capture.roots do throw (IO.userError "changed joint root ordering")
  return (toJson terminal).compress

/-- The grant must match in the managed journal and the protected directory.
The read here independently identifies the same admitted occurrence. -/
private def recover (dir : Boundary) (journal : Recovery.ManagedJournal UInt64 UInt64 String)
    (expected : Recovery.ExecutionIdentity) (h : DispatchHandle) : IO (Option String) :=
  OptionT.run do
    guard (expected = dir.identity (binding h))
    let claim ← OptionT.mk (journal.read h.key h.dispatch)
    guard (claim.identity = expected)
    OptionT.lift (discard dir.ledger)
    OptionT.mk (dir.recoverResult (binding h))

/-- A private pairing of the independent configured authority and its worker. -/
public structure Session where
  private mk ::
  target : Local
  origin : String × String
  directory : Boundary
  journal : Recovery.ManagedJournal UInt64 UInt64 String
  ledger : Ledger
  worker : Authority

/-- Establish a protected local worker for the joint descriptor version.
A live claim remains consumed if a command or capture raises before join. -/
public def openSession (target : Local) (ledger : Ledger)
    (launches : Recovery.Journal UInt64 UInt64 String) : IO Session := do
  let config := target.config
  unless [config.directory, config.nix, config.worker, config.systemdRun, target.nixStore].all
      System.FilePath.isAbsolute do throw (IO.userError "expected absolute execution paths")
  let some lineage := ledger.lineage | throw (IO.userError "missing protected history")
  let some journal := launches.managed | throw (IO.userError "missing managed launch journal")
  let origin := (lineage.domain, lineage.identity)
  let dir ← Boundary.reopen config.directory
  let base : ManagedExecution UInt64 UInt64 String String :=
    dir.managed fun _ => throw (IO.userError "missing protected executor")
  let adapter := { base with
    recoverResult := some (recover dir journal)
    execute := fun expected h => do
      let work ← IO.ofExcept (decode h.dispatch.descriptor)
      dir.requireLedger (some origin)
      let some claim ← journal.read h.key h.dispatch | throw (IO.userError "missing exact managed claim")
      unless claim.identity = expected ∧ expected = dir.identity (binding h) ∧ claim.quiescence = none do
        throw (IO.userError "wrong or retired managed occurrence")
      let some result ← dir.runRetaining (binding h) (do
        let value ← build target (subject origin dir.name h) expected work
        return (value, some value)) | throw (IO.userError "joint launch already reserved or retired")
      return result }
  let worker ← openManagedWorker ledger launches adapter
  return ⟨target, origin, dir, journal, ledger, worker.withLaunchCheck fun h =>
    pure (decode h.dispatch.descriptor).isOk⟩

/-- Only a canonical success in the admission's own protected record can
supply evidence. A caller-provided result cannot replace that observation. -/
public def Session.retained (session : Session) (h : DispatchHandle) : IO (Option Terminal) :=
  OptionT.run do
    let dir := session.directory
    OptionT.lift (dir.requireLedger (some session.origin))
    let text ← OptionT.mk (recover dir session.journal (dir.identity (binding h)) h)
    let terminal ← OptionT.mk (pure ((Json.parse text).bind (fromJson? (α := Terminal))).toOption)
    guard ((toJson terminal).compress = text ∧ terminal.owner = subject session.origin dir.name h ∧
        readReference terminal.owner terminal.reference = some terminal.rows)
    return terminal

/-- Read the original named root identities again. Any changed root aborts
before proposing a completion. The proposal carries the original rows. -/
public def Session.classify (session : Session) (h : DispatchHandle) (expected : ByteArray) (reply : Except IO.Error String) :
    IO (Option (Evidenced.Decision ByteArray)) := OptionT.run do
  let text ← OptionT.mk (pure reply.toOption)
  let terminal ← OptionT.mk (session.retained h)
  guard (text = (toJson terminal).compress ∧ expected = terminal.reference)
  let id := session.directory.identity (binding h)
  let fresh ← OptionT.lift (PublicationEvidence.capture session.target.config.nix session.target.client
    (scope id "completion") terminal.roots)
  let _ ← OptionT.mk (pure (confirm (subject session.origin session.directory.name h) terminal session.target.client fresh))
  return .succeeded terminal.reference

/-- Reobserve the protected journal and committed bytes without asking the
store for current availability. -/
public def Session.committed (session : Session) (h : DispatchHandle) : IO (Option Terminal) := do
  let some terminal ← session.retained h | return none
  let .terminal (.succeeded bytes) ← session.ledger.read h.key | return none
  unless bytes == terminal.reference do return none
  return some terminal

/-- A guard response alone does not establish that these exact bytes won. -/
public def Session.complete (session : Session) (h : DispatchHandle) (expected : ByteArray) : IO (Option Terminal) :=
  OptionT.run do
    let .proposed (.succeeded bytes) (.ok result) ←
        OptionT.lift (session.worker.complete h (session.classify h expected))
      | failure
    guard (result = .committed ∨ result = .alreadyCommitted)
    let terminal ← OptionT.mk (session.committed h)
    guard (bytes == terminal.reference)
    return terminal

end Hydra.Agent.NixExecutionBoundary.NamedDemand
