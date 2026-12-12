import Hydra.Controller.NamedRetention
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Agent.ExecutionBoundary
import Hydra.Agent.LaunchDescriptor.NamedCapacity
import Hydra.Agent.NixExecutionBoundary.Result
import Hydra.Agent.NixExecutionBoundary.OutputRoot

/-! A protected, synthetic joined report in a real named SQLite history.
Use a private local Nix store. Only the production adapter installs roots. -/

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
  let (registry, release) ← Retention.openLocal cmd client (dir / "pins") "fixture" "/nix/store"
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
  let (foreign, _) ← Retention.openLocal cmd ⟨storeCmd, "local?root=" ++ (dir / "foreign").toString⟩ registry.directory "fixture" "/nix/store"
  refuses (NamedRetention.retain ledger execution foreign call) "does not match the named selection"
  refuses (retain call (some ByteArray.empty)) "retention reference does not match"
  -- A reserved occurrence directory and unrooted build bytes cannot justify
  -- a missing provisional root. No synthetic GC roots are installed here.
  let directory := dir / "boundary"
  discard <| NixExecutionBoundary.OutputRoot.reserve directory (boundary.identity binding)
  let handover := fun ref => NamedRetention.retain ledger execution registry call ref (some directory)
  refuses (handover none) "missing provisional root before retention"
  require ((← registry.directory.readDir).all (·.fileName == ".lock")) "rejection left a binding"
  let first ← retain grant.call none
  require (first.observation.roots.map (·.path) == #[output] && first.original.size == 2)
    "expected only dev as the root of a two-path closure"
  let bytes := first.handle.reference
  discard <| run storeCmd uri #["--gc"]
  let missing ← run storeCmd uri #["--check-validity", "--print-invalid", "--", output, dependency, other]
  require (missing.trimAscii.toString == other) "GC must collect only the unselected control"
  let fresh ← ExecutionBoundary.Boundary.reopen (dir / "boundary")
  let (reopened, _) ← Retention.openLocal cmd client registry.directory "fixture" "/nix/store"
  let retry := fun ref => NamedRetention.retain ledger (replay fresh client output) reopened call ref
  refuses (retry (some (bytes ++ " ".toUTF8))) "retention reference does not match"
  let live ← retry (some bytes)
  require (live.handle.reference == bytes && (← retry none).handle.reference == bytes)
    "recovery changed the original binding"
  -- Exercise the post-removal retry with the real registered successor.
  require ((← handover (some bytes)).handle.reference == bytes) "handover retry changed the binding"
  let handed ← IO.mkRef false
  let handoff := fun key => registry.withRetained key live (handed.set true)
  refuses (handoff "wrong-key") "retention operation changed"
  require (!(← handed.get)) "foreign operation ran the handoff"
  handoff live.handle.key
  require (← handed.get) "live binding did not permit handoff"
  handed.set false
  require (← release.release first.handle) "lost retention operation"
  refuses (handoff live.handle.key) "retention key has been released"
  require (!(← handed.get)) "released binding ran the handoff"
  refuses (handover (some bytes)) "missing active retention after provisional root removal"
  refuses (retry (some bytes)) "missing or released"
  refuses (retry none) "retention key has been released"
  discard <| run storeCmd uri #["--gc"]
  let deleted ← run storeCmd uri #["--check-validity", "--print-invalid", "--", output, dependency]
  let paths := deleted.trimAscii.toString.splitOn "\n"
  require (paths.contains output && paths.contains dependency) "release failed to unpin the closure"
  require ((← store.authority.held).isEmpty) "retention reacquired capacity"
  let .terminal 1 .succeeded ← store.authority.authority call.key
    | throw (IO.userError "retention changed historical success")
