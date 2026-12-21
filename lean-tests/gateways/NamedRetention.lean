import HydraDeliveryFiles.NamedDelivery.Issuance
import HydraDeliveryFiles.NamedDelivery.Command
import HydraDeliverySQLite.NamedDelivery.Worker
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRecoverySQLite.ReservationScope
import HydraDeliveryNix.NamedRetention
import HydraCompletionSQLite.ResourceReserved
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorker.LaunchDescriptor.NamedCapacity
import HydraNixExecution.NixExecutionBoundary.Result
import HydraNixExecution.NixExecutionBoundary.OutputRoot
import HydraStore.ArtifactTransfer
import HydraSystemLaws.Store.PublicationRefinement
import HydraDeliveryFilesLaws.NamedDelivery.Command
import HydraDeliverySQLiteLaws.NamedDelivery.Worker

/-! A protected, synthetic joined report in a real named SQLite history.
Use two private local Nix stores. The fixture supplies a provisional link. The production adapter installs durable roots. -/

open Hydra.Agent Hydra.Completion Hydra.Controller Hydra.Store

private def require (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def refuses (act : IO α) (message : String) : IO Unit := do
  let .error error ← act.toBaseIO | throw (IO.userError s!"accepted: {message}")
  unless error.toString.contains message do throw error

private def run (cmd : System.FilePath) (store : String) (args : Array String) : IO String := do
  let result ← IO.Process.output {
    cmd := cmd.toString
    args := #["--store", store, "--option", "plugin-files", "", "--option", "substitute", "false"] ++ args }
  require (result.exitCode == 0) result.stderr
  return result.stdout

private def expectCollected (client : Nix.Client) (output dependency : String) : IO Unit := do
  discard <| run client.executable client.store #["--gc"]
  let deleted ← run client.executable client.store
    #["--check-validity", "--print-invalid", "--", output, dependency]
  let paths := deleted.trimAscii.toString.splitOn "\n"
  require (paths.contains output && paths.contains dependency)
    s!"expected collection of both paths in {client.store}"

private def withReceiver (dir : System.FilePath) (source : Retention.Registry)
    (first : Retention.Retained) (dependency : String) (releaseSource : IO Unit) : IO Unit := do
  let #[root] := first.observation.roots | throw (IO.userError "expected one selected output")
  let key := first.handle.key
  let dest : Nix.Client := ⟨source.client.executable, "local?root=" ++ (dir / "receiver").toString⟩
  let openReceiver := Retention.openLocal source.nix dest (dir / "receiver-pins") "receiver" source.storeDir
  let (receiver, _) ← openReceiver
  let copy := fun tag => do
    let copied ← VerifiedTransfer.copyArtifact source.nix source.client
      ⟨source.destination, tag, source.storeDir⟩ dest ⟨receiver.destination, tag, receiver.storeDir⟩ root
    require (PublicationEvidence.sameMetadata first.original copied.origin.table)
      "the current source differs from the worker's retained closure"
    return copied.destination

  -- A preparation survives collection of the as yet unpinned copy.
  let previous ← copy "first"
  let prepared ← receiver.reserve key previous
  let .pending ← receiver.observe prepared "before-pin"
    | throw (IO.userError "a manifest alone supplied retention")
  expectCollected dest root.path dependency
  discard <| receiver.ensure key (← copy "retry")

  -- Lose the ensure reply. Reopen in this process with the pre-existing
  -- reference and observe without reinstalling any roots.
  let observe := fun tag => do
    let (fresh, _) ← openReceiver
    let some bytes ← fresh.lookupReference key | throw (IO.userError "missing receiver binding")
    require (bytes == prepared.reference && (← fresh.matchesReference key bytes #[root]))
      "receiver binding changed"
    let .retained live ← fresh.observeReference bytes tag
      | throw (IO.userError "expected live receiver retention")
    require (PublicationRecovery.checkRecovery previous key prepared.reference tag live)
      "receiver observation failed to recover the original publication"
    require (PublicationEvidence.sameMetadata first.original live.observation.table)
      "receiver closure differs from the retained worker closure"
    return (fresh, live)
  let (ack, verified) ← observe "before-source-release"
  let accepts := fun k ref tag => PublicationRecovery.checkRecovery previous k ref tag verified
  require (!(accepts "wrong-key" prepared.reference "before-source-release")) "accepted another key"
  require (!(accepts key first.handle.reference "before-source-release")) "accepted the source reference"
  require (!(accepts key prepared.reference "source-gone")) "accepted an earlier observation"
  require (!(PublicationRecovery.checkRecovery first.observation key prepared.reference
    "before-source-release" verified)) "accepted a source receipt as receiver history"
  let .retained original ← source.observe first.handle "source-still-active"
    | throw (IO.userError "source retention lost before acknowledgement")
  require (PublicationEvidence.sameMetadata first.original original.observation.table) "source drift"
  ack.withRetained key verified releaseSource
  expectCollected source.client root.path dependency
  discard <| run dest.executable dest.store #["--gc"]
  discard <| observe "source-gone"

  -- A private-store symlink may be dangling in the host namespace.
  -- Remove only the root and check the directory entry directly.
  let name := key ++ ".root-0"
  let pin := receiver.directory / name
  let .symlink := (← pin.symlinkMetadata).type | throw (IO.userError "missing receiver symlink")
  IO.FS.removeFile pin
  let (lost, cleanup) ← openReceiver
  let pending := fun tag => do
    require (← lost.matchesReference key prepared.reference #[root]) "lost historical binding"
    let .pending ← lost.observeReference prepared.reference tag
      | throw (IO.userError "unprotected receiver supplied retention")
    require ((← lost.directory.readDir).all (·.fileName != name)) "observation reinstalled a root"
  pending "root-removed"
  discard <| run dest.executable dest.store #["--verify-path", root.path, dependency]
  expectCollected dest root.path dependency
  pending "receiver-collected"
  require (← cleanup.release prepared) "receiver release lost its binding"
  let .released ← lost.observeReference prepared.reference "released"
    | throw (IO.userError "receiver release was not observable")

private def drv := "/nix/store/selected.drv"

private def replay (boundary : ExecutionBoundary.Boundary) (client : Nix.Client) (path : String) :
    ExecutionAuthority.ManagedExecution UInt64 UInt64 String Realization.Bundle :=
  let adapter : ExecutionAuthority.ManagedExecution UInt64 UInt64 String Realization.Bundle :=
    boundary.managed fun _ => throw (IO.userError "unexpected execution")
  { adapter with recoverResult := some fun identity handle => do
      unless identity == adapter.identity handle do return none
      let some report ← boundary.recoverResult ⟨handle.key, handle.dispatch⟩ | return none
      let some name := (System.FilePath.mk path).fileName | return none
      let doc := r#"{"version":4,"derivations":{"selected.drv":{"version":4,"system":"fixture","outputs":{"dev":{"path":"EXPECTED"}},"inputs":{"drvs":{},"srcs":[]}}}}"#
      let payload : NixExecutionBoundary.Result.Payload := ⟨doc.replace "EXPECTED" name, report⟩
      return payload.interpret ⟨client, client, "/nix/store", ⟨drv, #[("dev", some path)]⟩, "dev"⟩ }

private def checkRetirement {id : NamedRealizationConsumer.Identity}
    (ledger : NamedRealizationConsumer.Ledger id)
    (execution : ExecutionAuthority.ManagedExecution UInt64 UInt64 String Realization.Bundle)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String)
    (quiet : Recovery.Quiescence) (other : String) : IO Unit := do
  let target : NamedRetention.Target := ⟨id, call, 1⟩
  let receipt ← NamedRetention.readRetired ledger call
  let some checked := NamedRetention.checkRetired target execution receipt
    | throw (IO.userError "could not correlate the original managed claim")
  require (checked.val.quiet == quiet) "changed the recorded drain"
  let reject := fun (changed : NamedRetention.Target) =>
    require (NamedRetention.checkRetired changed execution receipt).isNone "accepted a different target"
  reject { target with reservation := { id with domain := "other" } }
  reject { target with reservation := { id with history := id.scope } }
  reject { target with reservation := { id with scope := id.history } }
  reject { target with assignment := 0 }
  let withoutPrior := { call with request := { call.request with expected := none } }
  let changed := { target with proposal := withoutPrior }
  require (changed.handle == target.handle) "expected the same handle without the predecessor"
  reject changed
  refuses (NamedRetention.readRetired ledger withoutPrior) "missing exact named grant"
  for proposal in #[{ call with key := { call.key with request := 6 } },
                    { call with key := { call.key with generation := 2 } },
                    { call with operation := 7 },
                    { call with request := { call.request with claimant := 5 } },
                    { call with request := { call.request with descriptor := other } }] do
    reject { target with proposal }
  for identity in #[{ quiet.identity with boundary := "other" },
                    { quiet.identity with occurrence := "other" }] do
    let wrong := { receipt with quiet := { quiet with identity } }
    require (NamedRetention.checkRetired target execution wrong).isNone "accepted a different occurrence"
  -- Replaying a previously successful call still needs a retired launch.
  let changedJournal := { ledger.journal with read := fun _ _ => pure .claimed }
  let changedLedger := { ledger with journal := changedJournal }
  refuses (NamedRetention.readRetired changedLedger call) "expected a retired managed launch claim"

def main (args : List String) : IO Unit := do
  let [sql, cmd, storeCmd, root] := args | throw (IO.userError "expected SQLITE NIX NIX-STORE DIRECTORY")
  let dir := System.FilePath.mk root
  require (dir.isAbsolute && root.toList.all fun c => c.isAlphanum || "/_.-".contains c)
    "expected a simple absolute private directory"
  IO.FS.createDirAll dir
  let db := dir / "ledger"
  let uri := "local?root=" ++ (dir / "store").toString
  let client : Nix.Client := ⟨storeCmd, uri⟩
  let artifact (expression : String) := run cmd uri #["--extra-experimental-features", "nix-command",
    "eval", "--eval-store", uri, "--raw", "--expr", expression]
  let dependency ← artifact r#"builtins.toFile "prerequisite" "shared""#
  let output ← artifact r#"let dep = builtins.toFile "prerequisite" "shared"; in builtins.toFile "dev" "uses ${dep}""#
  let other ← artifact r#"builtins.toFile "sibling" "unselected""#
  let store ← ResourceReservedSQLite.openStore sql db "fixture" #[⟨"cpu", 2⟩]
  ReservationScope.openNamedSQLite sql db
  let inspect := ReservationScope.observeSQLite sql db .named
  let (history, some scope) ← inspect | throw (IO.userError "missing worker scope")
  let id : NamedRealizationConsumer.Identity := ⟨"hydra_resource_reserved", history, scope⟩
  let journal ← Recovery.openNamedSQLite sql db store.authority.lineage (some scope)
  let ledger ← NamedRealizationConsumer.attach id store journal inspect
  let some managed := journal.managed | throw (IO.userError "missing managed journal")
  let inner ← IO.ofExcept (LaunchDescriptor.encode
    ⟨"builder", drv, "dev", some output, some "/nix/store", some uri, some uri⟩)
  let descriptor := fun count => IO.ofExcept (ResourceReservation.Binding.encode ⟨inner, #[⟨"cpu", count⟩]⟩)
  let prior : Hydra.GrantProposal.Call UInt64 UInt64 String := ⟨⟨5, 1⟩, 7, ⟨4, none, ← descriptor 1⟩⟩
  let call := { prior with operation := 8, request := { prior.request with expected := some 0 } }
  store.authority.reserve prior.key
  let .grant (.recorded (.granted 0)) ← store.authority.grant prior.key prior.operation prior.request
    | throw (IO.userError "missing original grant")
  let .grant (.recorded (.granted 1)) ← store.authority.grant call.key call.operation call.request
    | throw (IO.userError "missing successor grant")
  require (← store.authority.release prior.key 0) "missing unused predecessor settlement"
  let some dispatch ← store.authority.dispatch call.key | throw (IO.userError "missing dispatch")
  let binding : ExecutionBoundary.Binding := ⟨call.key, dispatch⟩
  let boundary ← ExecutionBoundary.Boundary.openNew (dir / "boundary")
  boundary.pinLedger store.authority.lineage
  let execution := replay boundary client output
  let .acquired ← managed.claim call.key dispatch (boundary.identity binding)
    | throw (IO.userError "missing claim")
  let (registry, release) ← Retention.openLocal cmd client (dir / "pins") "local" "/nix/store"
  let retain := fun proposal ref => NamedRetention.retain ledger execution registry proposal ref
  let report := (r#"[{"drvPath":"/nix/store/selected.drv","outputs":{"dev":"EXPECTED"}}]"#).replace "EXPECTED" output
  let some () ← boundary.runRetaining binding (pure ((), some report))
    | throw (IO.userError "missing joined result")
  refuses (retain call none) "expected a successful named realization"
  let .committed ← store.authority.resolve call.key 4 1 .succeeded | throw (IO.userError "failed resolve")
  refuses (retain call none) "expected a retired managed launch claim"
  let .claimed ← journal.retire call.key dispatch | throw (IO.userError "missing retirement")
  refuses (retain call none) "expected a quiescent claim"
  let some quiet ← boundary.retire binding | throw (IO.userError "missing drain evidence")
  require (← managed.recordQuiet call.key dispatch quiet) "missing durable drain"
  require (← store.authority.release call.key 1) "missing settlement"
  let some lineage := store.authority.lineage | throw (IO.userError "missing ledger history")
  let fetch := ResourceReservedSQLite.recordedGrant sql db call.key
  refuses (fetch 9 lineage) "missing recorded named grant"
  let grant ← fetch call.operation lineage
  require (grant.call == call && grant.assignment == 1) "post-settlement grant changed"
  refuses (retain (← fetch prior.operation lineage).call none) "did not win the terminal assignment"
  let altered := { call.request with descriptor := ← descriptor 2 }
  refuses (retain { call with request := altered } none) "missing exact named grant"
  refuses (NamedRetention.retain ledger { execution with recoverResult := some fun _ _ => pure none }
    registry call) "missing checked joined output"
  let (foreign, _) ← Retention.openLocal cmd ⟨storeCmd, "local?root=" ++ (dir / "foreign").toString⟩ registry.directory "local" "/nix/store"
  refuses (NamedRetention.retain ledger execution foreign call) "does not match the named selection"
  refuses (retain call (some ByteArray.empty)) "retention reference does not match"
  -- A reserved occurrence directory and unrooted build bytes cannot justify
  -- a missing provisional root. Start without a link.
  let directory := dir / "boundary"
  let provisional ← NixExecutionBoundary.OutputRoot.reserve directory (boundary.identity binding)
  let handover := fun ref => NamedRetention.retain ledger execution registry call ref (some directory)
  refuses (handover none) "missing provisional root before retention"
  require ((← registry.directory.readDir).all (·.fileName == ".lock")) "rejection left a binding"
  let first ← retain grant.call none
  require (first.observation.roots.map (·.path) == #[output] && first.original.size == 2)
    "expected only dev as the root of a two-path closure"
  let bytes := first.handle.reference
  -- Simulate interruption with both roots present. A wrong target or
  -- noncanonical reference must leave the provisional link untouched.
  let link := provisional.toString ++ "-dev"
  let register := fun path => run storeCmd uri #["--realise", "--add-root", link, "--indirect", "--", path]
  let present := NixExecutionBoundary.OutputRoot.present directory (boundary.identity binding) "dev"
  discard <| register other
  refuses (handover (some bytes)) "registration mismatch"
  require (← present other client) "wrong target was removed"
  IO.FS.removeFile link
  discard <| register output
  refuses (handover (some (bytes ++ " ".toUTF8))) "retention reference does not match"
  require (← present output client) "wrong reference removed the provisional root"
  require ((← handover (some bytes)).handle.reference == bytes && !(← present output client))
    "handover failed to preserve the binding and retire the provisional root"
  discard <| run storeCmd uri #["--gc"]
  let missing ← run storeCmd uri #["--check-validity", "--print-invalid", "--", output, dependency, other]
  require (missing.trimAscii.toString == other) "GC must collect only the unselected control"
  let fresh ← ExecutionBoundary.Boundary.reopen (dir / "boundary")
  let (reopened, _) ← Retention.openLocal cmd client registry.directory "local" "/nix/store"
  checkRetirement ledger (replay fresh client output) call quiet altered.descriptor
  let forbidden := { execution with
    scope := "other"
    pinLedger := fun _ => throw (IO.userError "wrong authority reached the execution ledger")
    recoverResult := some fun _ _ => throw (IO.userError "wrong authority reached recovery") }
  refuses (NamedRetention.retain ledger forbidden reopened call) "expected a quiescent claim"
  let retry := fun ref => NamedRetention.retain ledger (replay fresh client output) reopened call ref
  refuses (retry (some (bytes ++ " ".toUTF8))) "retention reference does not match"
  let live ← retry (some bytes)
  require (live.handle.reference == bytes && (← retry none).handle.reference == bytes)
    "recovery changed the original binding"
  -- Retention accepts the replacement above. Scheduled issuance needs an
  -- original offer, even if a replacement with the same descriptor succeeded.
  let source ← IO.ofExcept (NamedReceipt.encode first >>= (·.getObjValAs? String "reference"))
  let read := fun who => NamedDelivery.SQLite.Worker.read sql db who ledger (replay fresh client output) reopened
  refuses (read 4 call.key source) "missing exact named grant"
  -- Another generation selects the identical artifact on its first grant.
  let schedule (number : UInt64) := do
    let original := { prior with key := ⟨number, 0⟩ }
    store.authority.reserve original.key
    let .grant (.recorded (.granted 0)) ←
        store.authority.grant original.key original.operation original.request
      | throw (IO.userError "missing scheduled grant")
    let some won ← store.authority.dispatch original.key | throw (IO.userError "missing scheduled dispatch")
    let selected := ExecutionBoundary.Binding.mk original.key won
    let .acquired ← managed.claim original.key won (fresh.identity selected)
      | throw (IO.userError "missing scheduled claim")
    let some () ← fresh.runRetaining selected (pure ((), some report))
      | throw (IO.userError "missing scheduled result")
    let .committed ← store.authority.resolve original.key 4 0 .succeeded
      | throw (IO.userError "missing scheduled decision")
    let .claimed ← journal.retire original.key won | throw (IO.userError "missing scheduled retirement")
    let some stopped ← fresh.retire selected | throw (IO.userError "missing scheduled drain")
    require (← managed.recordQuiet original.key won stopped) "missing scheduled quiescence"
    require (← store.authority.release original.key 0) "missing scheduled settlement"
    let held ← retain original none
    return (original, held)
  let (original, held) ← schedule 5
  let ref ← IO.ofExcept (NamedReceipt.encode held >>= (·.getObjValAs? String "reference"))
  refuses (read 4 original.key source) "does not match the winning selection"
  refuses (read 9 original.key ref) "belongs to another worker"
  let winner ← read 4 original.key ref
  let claim ← IO.ofExcept (NamedReceipt.decode winner.retained ref)
  require (winner.history == history && winner.scope == scope && winner.request == 5 &&
    winner.generation == 0 && winner.assignment == 0 && winner.offer.operation == original.operation &&
    winner.offer.claimant == 4 && winner.offer.descriptor == original.request.descriptor &&
    winner.derivation == drv && winner.output == "dev" && winner.path == output &&
    claim.root.path == output && PublicationEvidence.sameMetadata claim.table held.original)
    "issuance lost the terminal grant or selected root"
  -- Use a synthetic registration and the SQLite worker reader. Interrupt
  -- export, then record another winning grant for the identical closure.
  let order := dir / "order"
  let staging := dir / "order.new"
  let bindingFile := dir / "order.issuance"
  let job := ["ci", "pkg"]
  let selection : NamedDelivery.Issuance.Selection :=
    ⟨db.toString, "project", "jobset", "first", "1", job, "dev"⟩
  let request : NamedDelivery.Issuance.Request :=
    ⟨"receiver", (dir / "receiver-pins").toString, ref, history, scope, selection⟩
  let citation : NamedDelivery.Issue.Citation :=
    ⟨history, scope, 5, 0, job, "dev", drv, some output, #[winner.offer]⟩
  let issue := fun supplied => NamedDelivery.Issuance.run order supplied fun req invocation => do
    require (req == request && invocation == 1) "issuer selected a different occurrence"
    return ⟨pure (citation, .str "first-report", .str "first-launch"), fun key => read 4 key req.source⟩
  let receipt ← IO.ofExcept (NamedReceipt.encode held)
  refuses (issue none) "missing named delivery issuance"
  IO.FS.createDir staging
  refuses (issue (some (request, receipt))) "expected a regular named delivery file"
  IO.FS.removeDir staging
  let saved ← IO.FS.readFile bindingFile
  require (!(← order.pathExists)) "order exported despite interrupted issuance"
  let (later, current) ← schedule 6
  let otherRef ← IO.ofExcept (NamedReceipt.encode current >>= (·.getObjValAs? String "reference"))
  let next ← read 4 later.key otherRef
  require (next.path == winner.path && otherRef != ref &&
    PublicationEvidence.sameMetadata current.original held.original) "expected identical later bytes"
  let replacement := { request with selection := { selection with invocation := "2" } }
  refuses (issue (some (replacement, receipt))) "named delivery issuance changed"
  require (!(← order.pathExists)) "changed invocation exported the order"
  issue none
  let issued : NamedDelivery.Order ← NamedDelivery.Command.readExact order
  require (issued.request == "5" && issued.source == ref && issued.receipt == receipt &&
    (← IO.FS.readFile bindingFile) == saved) "recovery changed the first issuance"
  let exported ← IO.FS.readFile order
  require (← release.release held.handle) "lost scheduled retention"
  refuses (read 4 original.key ref) "requires active worker retention"
  refuses (issue none) "requires active worker retention"
  require ((← IO.FS.readFile order) == exported && (← IO.FS.readFile bindingFile) == saved)
    "failed recovery changed the order or its binding"
  require (← release.release current.handle) "lost later retention"
  -- Exercise the post-removal retry with the real registered successor.
  require ((← handover (some bytes)).handle.reference == bytes) "handover retry changed the binding"
  let handed ← IO.mkRef false
  let handoff := fun key => registry.withRetained key live (handed.set true)
  refuses (handoff "wrong-key") "retention operation changed"
  require (!(← handed.get)) "foreign operation ran the handoff"
  handoff live.handle.key
  require (← handed.get) "live binding did not permit handoff"
  handed.set false
  withReceiver dir registry first dependency do
    require (← release.release first.handle) "lost retention operation"
    refuses (handoff live.handle.key) "retention key has been released"
    require (!(← handed.get)) "released binding ran the handoff"
    refuses (handover (some bytes)) "missing active retention after provisional root removal"
    refuses (retry (some bytes)) "missing or released"
    refuses (retry none) "retention key has been released"
  require ((← store.authority.held).isEmpty) "retention reacquired capacity"
  let .terminal 1 .succeeded ← store.authority.authority call.key
    | throw (IO.userError "retention changed historical success")
