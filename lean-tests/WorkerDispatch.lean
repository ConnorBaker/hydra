import Hydra.Agent.Grpc
import Hydra.Completion.ReservedSQLite
import Hydra.Controller.SQLiteGrantProposalJournal
import Hydra.Controller.WorkerDispatch

open Hydra.Agent.ExecutionAuthority Hydra.Completion
open Hydra.Controller.WorkerDispatch
open Hydra.Agent.Grpc (Command Evidence)
open Std.Async Std.Net

private def require (test : Bool) (message : String) : IO Unit := do
  unless test do throw (IO.userError message)

private def proposal : Hydra.GrantProposal.Call UInt64 UInt64 String :=
  ⟨⟨1, 1⟩, 8, ⟨4, none, "controller profile"⟩⟩

private def evidence : Evidence := ⟨"/nix/store/demo.drv", "out", "/nix/store/demo"⟩

private def testBundle : IO Hydra.Store.Realization.Bundle := do
  let document : Hydra.Evaluator.DerivationJson.Document := ⟨#[
    ("demo.drv", ⟨"fixture-system", #[("out", .inputAddressed "demo")], #[], #[]⟩)
  ]⟩
  IO.ofExcept (Hydra.Store.Realization.observeBuild ⟨"/fixture", "local"⟩ "/nix/store"
    document evidence.derivationPath
    "[{\"drvPath\":\"/nix/store/demo.drv\",\"outputs\":{\"out\":\"/nix/store/demo\"}}]")

private def withServer (server : _root_.Grpc.Server) (exercise : UInt16 → IO Unit) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 8
    let .v4 address ← listener.getSockName | throw (IO.userError "expected a loopback fixture socket")
    -- Register each accept before the corresponding client can connect.
    let first ← listener.accept.asTask
    let peer ← IO.asTask (prio := .dedicated) do
      let mut next := first
      repeat
        let socket ← next.block
        next ← listener.accept.asTask
        discard <| IO.asTask (prio := .dedicated) do
          try
            (H2.serveTransportAsync (H2.tcpTransportAsync socket) server.handlerFor).block
          finally
            socket.close
    try exercise address.port finally IO.cancel peer
  finally
    listener.close

private def withClient (port : UInt16) (exercise : Client → IO α) : IO α := do
  let channel ← _root_.Grpc.Channel.connectH2c "127.0.0.1" port
  try exercise (.onChannel channel) finally _root_.Grpc.Channel.close channel

private def cutAfter (client : Client) (operation : Command)
    (delivered : Hydra.Agent.Grpc.Reply → Bool) : Client where
  send handle command := do
    let result ← client.send handle command
    if command == operation && result.toOption.any delivered then
      return .error (.transport (IO.userError "fixture discarded the exact native reply"))
    return result

private def waitingReport (client : Client) (grant : Grant) : IO Unit := do
  for _ in [:400] do
    match ← client.advance grant (fun _ => pure false) with
    | .ok (.observed (some ⟨.active, some (.ok actual)⟩) none none) =>
      require (actual == evidence) "observed a different named output"
      return
    | .ok (.observed (some ⟨.active, none⟩) none none) => IO.sleep 10
    | _ => throw (IO.userError "advance lost the active attempt or started it twice")
  throw (IO.userError "worker did not finish its local fixture result")

private def reopen (sqlite database : System.FilePath) : IO (ReservedStore × Grant) := do
  let store ← ReservedSQLite.openStore sqlite database "worker-controller" 1
  let journal ← Hydra.Controller.SQLiteGrantProposalJournal.openJournal sqlite database "controller"
  let .pending prepared ← journal.lookup proposal.key proposal.operation
    | throw (IO.userError "expected the durable original proposal with its lost grant reply")
  let .granted grant ← recover store prepared | throw (IO.userError "could not recover the exact grant")
  require (decide (grant.handle.dispatch.descriptor = proposal.request.descriptor ∧
    grant.handle.dispatch.operation = proposal.operation ∧
    grant.handle.dispatch.claimant = proposal.request.claimant)) "recovery changed the exact proposal"
  return (store, grant)

private def exercise (sqlite database : System.FilePath) : IO Unit := do
  let store ← ReservedSQLite.openStore sqlite database "worker-controller" 1
  let launches ← Hydra.Agent.Recovery.openSQLite sqlite database
  let journal ← Hydra.Controller.SQLiteGrantProposalJournal.openJournal sqlite database "controller"
  let .pending ← journal.prepare proposal | throw (IO.userError "could not durably prepare the fixture grant")
  store.reserve proposal.key
  let .unobserved ← recover store proposal
    | throw (IO.userError "an unsubmitted proposal became a grant")
  let .grant (.recorded (.granted _)) ← store.grant proposal.key proposal.operation proposal.request
    | throw (IO.userError "could not grant the fixture proposal")
  let .refused _ ← recover store { proposal with request := { proposal.request with descriptor := "other" } }
    | throw (IO.userError "recovery accepted a conflicting proposal")

  let release ← IO.Promise.new (α := Unit)
  let launchesObserved ← IO.mkRef (0 : Nat)
  let trustedDrain ← IO.mkRef false
  let worker ← openWorker store (fun _ => do
    launchesObserved.modify (· + 1)
    IO.wait release.result!
    testBundle) (fun _ => trustedDrain.get) (some launches)
  let server := Hydra.Agent.Grpc.register _root_.Grpc.Server.empty worker
    (· == proposal.request.descriptor)
  try
    withServer server fun port => do
      let some initial ← current store proposal.key | throw (IO.userError "expected current held grant")
      withClient port fun client => do
        let interrupted := cutAfter client .start (· == .start .started)
        let .error (.command .start (.transport _)) ← interrupted.advance initial (fun _ => pure false)
          | throw (IO.userError "start did not expose a lost reply")

      let (_, replacement) ← reopen sqlite database
      require (decide (replacement.handle = initial.handle)) "replacement changed the grant handle"
      withClient port fun client => do
        let .ok (.observed (some ⟨.active, none⟩) none none) ←
            client.advance replacement (fun _ => pure true)
          | throw (IO.userError "replacement did not observe the already accepted launch")
        release.resolve ()
        waitingReport client replacement
        let interrupted := cutAfter client (.complete evidence) (· == .completion (.decided .committed))
        let .error (.command (.complete _) (.transport _)) ←
            interrupted.advance replacement (fun actual => pure (actual == evidence))
          | throw (IO.userError "completion did not expose a lost reply")

      let (reopened, terminal) ← reopen sqlite database
      require ((← current reopened proposal.key).isNone) "a terminal grant remained runnable"
      require ((← reopened.read proposal.key) == .terminal .succeeded) "the first completion did not commit"
      withClient port fun client => do
        let .ok (.observed _ none (some (.decided .alreadyCommitted))) ←
            client.advance terminal (fun actual => pure (actual == evidence))
          | throw (IO.userError "exact completion replay did not recover the winning decision")
        let commands ← IO.mkRef (#[] : Array Command)
        let observed : Client := { send := fun handle command => do
          commands.modify (·.push command)
          client.send handle command }
        let .ok (.unconfirmed (some .stopping)) ← observed.retire terminal
          | throw (IO.userError "logical completion was treated as physical quiescence")
        require (!(← commands.get).contains .settle) "controller sent settlement without positive evidence"
        require ((← reopened.held).contains (terminal.handle.key, terminal.handle.dispatch.assignment))
          "the unconfirmed grant released its hold"
        trustedDrain.set true
        let interrupted := cutAfter client .settle (· == .settlement (.settled true))
        let .error (.command .settle (.transport _)) ← interrupted.retire terminal
          | throw (IO.userError "settlement did not expose a lost reply")
      let (reopened, settled) ← reopen sqlite database
      withClient port fun client => do
        let .ok (.settlement (.settled false)) ← client.retire settled
          | throw (IO.userError "settlement replay did not confirm the release")
      require ((← reopened.held).isEmpty) "the confirmed retirement kept the exact hold charged"
      require ((← launchesObserved.get) == 1) "more than one physical action started"
  finally
    release.resolve ()
  IO.println "Native worker dispatch recovered lost start, completion, and settlement replies"

def main : List String → IO Unit
  | [sqlite, database] => exercise sqlite database
  | _ => throw (IO.userError "expected SQLITE DATABASE")
