import HydraCompletionApi.ResourceReservation.Json
import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticityPostgres.Managed.Intake
import HydraSqlPostgres.Service
import HydraWorkerRpc.Grpc.RouteCheck

/-! Exercise the installed refresh producer against the original PostgreSQL
writer. Replace an admitted actor inside the listener check while preserving
the route pins and directory revision. -/

open Lean (Json toJson)
open Hydra Hydra.Agent Hydra.Completion Hydra.Controller
open Hydra.Controller.WarmPool.Postgres
open Std.Async Std.Net

private def require (test : Bool) (message : String) : IO Unit := do
  unless test do throw (IO.userError message)

private def serve (callback : IO H2.StreamHandler) (run : UInt16 → IO Unit) : IO Unit := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    socket.listen 8
    let .v4 address ← socket.getSockName | throw (IO.userError "expected a loopback socket")
    let first ← socket.accept.asTask
    let task ← IO.asTask (prio := .dedicated) do
      let mut pending := first
      repeat
        let connection ← pending.block
        pending ← socket.accept.asTask
        discard <| IO.asTask (prio := .dedicated) do
          try
            (H2.serveTransportAsync (H2.tcpTransportAsync connection) (← callback)).block
          finally
            connection.close
    try run address.port finally IO.cancel task
  finally
    socket.close

private def exercise (psql scheduler profile : System.FilePath) (controlled : Bool) : IO Unit := do
  let name := if controlled then "protected" else "plain"
  let postgres : Hydra.Sql.Postgres.ServiceTarget := ⟨name, profile⟩
  let tx := (postgres.connection psql).transaction
  let install := if controlled then Managed.Intake.provision else Managed.provision
  let fleet ← install tx ⟨"", String.ofList (List.replicate 64 'c'), "warm",
    #[⟨"cpu", 2⟩], String.ofList (List.replicate 64 'a'), #[19]⟩
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  ExecutorDirectory.Postgres.provision tx id
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let role := ExecutorDirectory.Role.realization 19
  let ledger ← if controlled then
      pure (← Managed.Intake.acquire tx fleet).ledger
    else Managed.openLedger tx fleet
  let original ← IO.ofExcept (WorkerInstance.parse "original")
  let current ← IO.ofExcept (WorkerInstance.parse "replacement")
  let seen ← IO.mkRef fleet.scope
  let replace ← IO.mkRef false
  let probes ← IO.mkRef 0
  let serving ← IO.mkRef (some original)
  let authority : Agent.Grpc.RouteAuthority := ⟨do
      probes.modify (· + 1)
      if ← replace.swap false then ledger.reopen 19 current
      return (fleet.wireHistory, some (← seen.get)), 19⟩
  let handler := do
    let base := _root_.Grpc.Server.empty
    let server := match ← serving.get with
      | none => Agent.Grpc.RouteCheck.register base (some fleet.wireHistory) authority
      | some actor => Agent.Grpc.RouteCheck.registerInstance base (some fleet.wireHistory) authority actor
    pure server.handlerFor
  serve handler fun port => do
    let path := profile.addExtension name
    let configFor := fun (host : String) => Json.mkObj [
      ("postgres", toJson postgres), ("history", toJson fleet.history), ("wireHistory", toJson fleet.wireHistory),
      ("scope", toJson fleet.scope), ("pool", toJson fleet.pool), ("resourceLimits", toJson fleet.limits),
      ("claimants", toJson fleet.claimants), ("profile", "fixture"), ("realizationBatch", toJson (2 : Nat)),
      ("route", Json.mkObj [("host", toJson host), ("port", toJson port.toNat), ("claimant", toJson (19 : UInt64))])]
    let config := configFor "127.0.0.1"
    IO.FS.writeFile path config.compress
    let run := fun (revision actor : String) (failure : Option String) (probe : Bool) => do
      let before ← probes.get
      let result ← IO.Process.output {
        cmd := scheduler.toString
        args := #["refresh-managed-warm", path.toString, revision, actor]}
      require ((← probes.get) == before + (if probe then 1 else 0))
        s!"unexpected route probe for {revision} {actor}: {result.stderr}"
      match failure with
      | some why =>
        require (result.exitCode != 0 && result.stderr.contains why)
          s!"expected {why}, got {result.exitCode} {result.stdout} {result.stderr}"
      | none => require (result.exitCode == 0 && result.stdout == "confirmed\n") result.stderr
    let advertise := fun (outcome : Except String String) => do
      let result ← IO.Process.output {
        cmd := scheduler.toString,
        args := #["advertise-managed-warm", path.toString, "--once"] }
      match outcome with
      | .ok word =>
        require (result.exitCode == 0 && result.stdout == word ++ "\n")
          s!"expected {word}, got {result.stdout} {result.stderr}"
      | .error why =>
        require (result.exitCode != 0 && result.stderr.contains why)
          s!"expected {why}, got {result.stdout} {result.stderr}"
    let check := fun rev actor => do
      let view ← directory.read
      require (view.revision role == rev && (view.lookup role).any fun e =>
        !e.draining && e.route == ⟨"127.0.0.1", port.toNat⟩ && e.worker == actor) "unexpected directory route"
    if controlled then
      ledger.reopen 19 original
      -- No mode declared in JSON. The database still requires its owner.
      run "0" original.text (some "managed refresh requires the intake owner") true
      advertise (.error "managed refresh requires the intake owner")
      require ((← directory.read).revision role == 0) "enrolled a controlled route"
      ledger.reopen 19 current
      return
    let pool ← Managed.reopen tx fleet 19
    let key : Key := ⟨17, 1⟩
    let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"pending", #[⟨"cpu", 1⟩]⟩)
    pool.store.reserve key
    let .grant (.recorded (.granted assignment)) ← pool.store.grant key 3 ⟨19, none, descriptor⟩
      | throw (IO.userError "missing cold reservation")
    -- The closed gate distinguishes route validation from network access.
    for host in ["hydra-worker-a", "hydra-worker-a.hydra.svc.cluster.local", "scheduled-builder"] do
      IO.FS.writeFile path (configFor host).compress
      run "0" original.text (some "managed worker is not admitted") false
    IO.FS.writeFile path (configFor "worker..svc").compress
    run "0" original.text (some "expected a managed warm IPv4 or DNS endpoint") false
    IO.FS.writeFile path config.compress
    advertise (.ok "unchanged")
    run "0" original.text (some "managed worker is not admitted") false
    ledger.reopen 19 original
    IO.FS.writeFile path (config.setObjVal! "controlledIntake" (toJson true)).compress
    run "0" original.text (some "managed refresh requires the intake owner") false
    advertise (.error "managed refresh requires the intake owner")
    IO.FS.writeFile path config.compress
    run "00" original.text (some "invalid directory revision") false
    run "0" "original " (some "invalid worker instance") false
    seen.set fleet.wireHistory
    run "0" original.text (some "unconfirmed managed worker route") true
    require ((← directory.read).revision role == 0) "enrolled an unconfirmed route"
    seen.set fleet.scope
    replace.set true
    run "0" original.text (some "managed supervisor instance is not admitted") true
    require ((← directory.read).revision role == 0 && (← Managed.admitted tx fleet 19) == some current)
      "late producer enrolled after replacement"
    -- The old Pod is still serving the right fleet and claimant. The
    -- legacy check succeeds but cannot identify the admitted replacement.
    let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨"127.0.0.1", port, 5000⟩
    require (← Agent.Grpc.RouteCheck.client endpoint (fleet.route 19)) "ordinary route challenge failed"
    let mismatch : Except String String := .error "unconfirmed managed worker instance"
    advertise mismatch
    serving.set none
    advertise mismatch
    require ((← directory.read).revision role == 0) "accepted stale or legacy listener"
    serving.set (some original)
    ledger.reopen 19 original
    replace.set true
    advertise (.error "managed supervisor instance is not admitted")
    require ((← directory.read).revision role == 0) "actor changed during advertisement"
    serving.set (some current)
    advertise (.ok "advertised")
    advertise (.ok "unchanged")

    check 1 current
    let stale := some "managed directory comparison failed"
    run "0" current.text stale true
    run "1" current.text none true
    check 1 current
    ledger.reopen 19 original
    replace.set true
    run "1" original.text (some "managed supervisor instance is not admitted") true
    check 1 current
    ledger.reopen 19 original
    advertise mismatch
    check 1 current
    let observer ← IO.Process.spawn {
      cmd := scheduler.toString
      args := #["advertise-managed-warm", path.toString], stdout := .null}
    try
      serving.set (some original)
      for _ in [:150] do
        if (← directory.read).revision role == 2 then break
        IO.sleep 100
      check 2 original
    finally
      observer.kill
      discard observer.wait
    run "2" original.text none true
    check 2 original
    require (← directory.update id role 2 .drain) "failed to drain"
    ledger.reopen 19 current
    serving.set (some current)
    advertise (.ok "unchanged")
    run "3" current.text stale true
    require (← directory.update id role 3 .withdraw) "failed to withdraw"
    advertise (.ok "unchanged")
    run "4" current.text stale true
    let view ← directory.read
    require (view.revision role == 4 && (view.lookup role).isNone) "revived withdrawn worker"
    let .pending ← pool.store.read key | throw (IO.userError "resolved held work")
    require ((← pool.store.held) == #[(key, assignment)] &&
      (← pool.journal.read key ⟨3, 19, assignment, descriptor⟩) == .unrecorded) "spent held work"

def main : List String → IO Unit
  | [psql, scheduler, profile] => do
    exercise psql scheduler profile false
    exercise psql scheduler profile true
  | _ => throw (IO.userError "expected psql, scheduler and service file")
