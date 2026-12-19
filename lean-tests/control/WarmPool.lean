import HydraWorker.NamedAuthority
import HydraWorkerRpc.NamedAuthority.Grpc
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRecoverySQLite.ReservationScope
import HydraCompletionSQLite.ResourceReserved
import HydraElasticityKubernetes.Directory.ExecutorDirectory
import HydraDirectoryMemory.ExecutorDirectory.Memory
import HydraElasticitySQLite.WarmPool

/-! Real direct permissions, charges and idle gate with a simulated
replica provider. The fixture claims permissions but starts no processes. -/

open Hydra.Controller
open Hydra.Agent Hydra.Completion Hydra.Controller.WarmPool
open Hydra.Agent.Control (DispatchHandle)

private def require (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

private def rejected (action : IO α) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError "unexpected success")

private def grant (ledger : ReservedStore) (id : UInt64) : IO DispatchHandle := do
  let key : Key := ⟨id, 0⟩
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"job", #[⟨"cpu", 1⟩]⟩)
  ledger.reserve key
  let .grant (.recorded (.granted 0)) ← ledger.grant key 7 ⟨19, none, descriptor⟩
    | throw (IO.userError "missing grant")
  let some dispatch ← ledger.dispatch key | throw (IO.userError "missing dispatch")
  return ⟨key, dispatch⟩

private def claimRequest (route : NamedAuthority.Route) (h : DispatchHandle)
    (worker : WorkerInstance) (challenge : UInt8) : ByteArray :=
  NamedAuthority.Grpc.encodeRequest (ByteArray.mk (Array.replicate 32 challenge)) route (.claimAt h worker)

private def deliver (service : NamedAuthority.Call) (request : ByteArray) : IO NamedAuthority.Reply := do
  let (response, status) ← NamedAuthority.Grpc.handle service request
  require (status.code == .ok) "unconfirmed claim"
  IO.ofExcept (NamedAuthority.Grpc.decodeReply request response)

private def exercise (sqlite db : System.FilePath) (seed : Option Bool)
    (zeroFirst := false) : IO Unit := do
  let store ← ResourceReservedSQLite.openStore sqlite db "pool" #[⟨"cpu", 2⟩]
  let ledger := store.authority
  let some lineage := ledger.lineage | throw (IO.userError "missing lineage")
  let localJournal ← Recovery.openNamedSQLite sqlite db (some lineage)
  ReservationScope.prepareSQLite sqlite db .named lineage
  let inspect := ReservationScope.observePinnedSQLite sqlite db .named lineage
  let (history, some scope) ← inspect | throw (IO.userError "missing worker scope")
  let route : NamedAuthority.Route := ⟨history, scope, 19⟩
  let openGate := SQLite.openLedger sqlite db lineage
  let pool ← openGate scope #[19]
  if let some charged := seed then
    if charged then discard (grant ledger 1)
    IO.println (Lean.Json.mkObj [("history", .str history), ("scope", .str scope)]).compress
    return
  let original ← IO.ofExcept (WorkerInstance.parse "pod-0")
  let first ← IO.ofExcept (WorkerInstance.parse "pod-A")
  let second ← IO.ofExcept (WorkerInstance.parse "pod-B")
  let third ← IO.ofExcept (WorkerInstance.parse "pod-C")
  let fourth ← IO.ofExcept (WorkerInstance.parse "pod-D")
  let initial ← grant ledger 1
  let direct ← Recovery.openDirectNamedSQLite sqlite db lineage scope (some 19)
  let call := NamedAuthority.serve route inspect ledger direct route
  let demand := pool.observe 19
  require ((← demand) == ⟨true, none, 1⟩) "demand while closed"
  let .claim .refused ← call (.claim initial) | throw (IO.userError "launched while closed")
  let view ← IO.mkRef (⟨"a", false, none⟩ : View)
  let writes ← IO.mkRef (#[] : Array Bool)
  let provider : Provider := {
    observe := fun c => do
      require (c == 19) "unexpected observer"
      view.get
    set := fun c version desired => do
      let current ← view.get
      require (c == 19 && version == current.version) "stale replica mutation"
      writes.modify (·.push desired)
      view.set { current with version := version ++ "+", desired, serving := if desired then current.serving else none } }
  let worker : Worker := ⟨19, false⟩
  let step := fun (now : Nat) (since : Option Idle) => reconcile pool provider 10 (pure now) worker since
  let (none, .warming) ← step 0 none | throw (IO.userError "startup")
  require (!(← demand).openForLaunch && (← view.get).desired) "desired mistaken for ready"
  view.modify fun v => { v with serving := some original, version := v.version ++ "+" }
  let (none, .activated) ← step 1 none | throw (IO.userError "activation")
  let .claim .acquired ← call (.claimAt initial original) | throw (IO.userError "first launch")
  let .claim .alreadyClaimed ← call (.claimAt initial original) | throw (IO.userError "duplicate launch")
  let .resolve .committed ← call (.resolve initial .succeeded) | throw (IO.userError "outcome")
  let (none, .running) ← step 100 none | throw (IO.userError "resolved hold")
  require (!(← pool.closeIdle 19 1)) "closed despite resolved charge"
  let .release true ← call (.release initial) | throw (IO.userError "release")

  -- A whole grant can come and go between the idle read and the close.
  let (some idle, .waiting) ← step 101 none | throw (IO.userError "first sample")
  let (some almost, .waiting) ← step 110 (some idle) | throw (IO.userError "early close")
  let transient : Ledger := { pool with closeIdle := fun c generation => do
    let h ← grant ledger 2
    let .retire .unused ← call (.retire h) | throw (IO.userError "retire")
    let .release true ← call (.release h) | throw (IO.userError "drain")
    pool.closeIdle c generation }
  let (none, .raced) ← reconcile transient provider 10 (pure 111) worker (some almost)
    | throw (IO.userError "unobserved demand failed to invalidate contraction")
  require ((← demand) == ⟨false, some original, 2⟩ && (← writes.get) == #[true, true]) "raced write"
  let (some reset, .waiting) ← step 120 (some almost) | throw (IO.userError "stale idle time")
  let (some next, .waiting) ← step 119 (some reset) | throw (IO.userError "regressing clock")
  require (next.start == 119) "regression carried old grace"
  let (none, .scaledDown) ← step 129 (some next) | throw (IO.userError "grace boundary")
  let (none, .cold) ← step 130 none | throw (IO.userError "cold replica")

  -- Keep a baseline warm even at zero demand. Then lose the reply to
  -- contraction. The old conditional write may still be in flight.
  let (none, .warming) ← reconcile pool provider 0 (pure 130) ⟨19, true⟩ none
    | throw (IO.userError "cold baseline")
  require ((← view.get).desired && !(← demand).openForLaunch) "baseline confirmation"
  view.modify fun v => { v with serving := some first, version := v.version ++ "+" }
  let (none, .activated) ← reconcile pool provider 0 (pure 131) ⟨19, true⟩ none
    | throw (IO.userError "warm floor")

  -- Only enrollment changes. The old idle close still matches the grant count.
  require ((← demand) == ⟨false, some first, 2⟩) "expected an open idle gate"
  let retiring ← openGate scope #[19, 21]
  rejected (pool.closeIdle 19 2)
  require ((← retiring.observe 19) == ⟨false, some first, 2⟩) "stale scaler closed idle worker"
  let pending ← IO.mkRef (none : Option (IO Unit))
  let delayed : Provider := { provider with set := fun c version desired => do
    require (!desired && !(← retiring.observe 19).openForLaunch) "contraction without fence"
    pending.set (some (provider.set c version desired))
    throw (IO.userError "unobserved response") }
  rejected (reconcile retiring delayed 0 (pure 132) worker none)
  let some late ← pending.get | throw (IO.userError "no scale request")
  let queued ← grant ledger 3
  let .claim .refused ← call (.claim queued) | throw (IO.userError "unguarded restart")
  -- The old listener has this exact grant while closed. Delay its
  -- serialized request past the next scaler's activation.
  let service := NamedAuthority.serve route inspect ledger direct
  let request := claimRequest route queued
  let delayedClaim := request first 1
  let .claim .refused ← deliver service (request first 2)
    | throw (IO.userError "closed launch")
  let restarted ← openGate scope #[19]
  let current := restarted.observe 19
  rejected demand
  rejected (retiring.observe 19)
  rejected (retiring.reopen 19 first)
  require ((← current) == ⟨true, none, 3⟩) "stale activation or lost demand"
  let .claim .refused ← call (.claim queued) | throw (IO.userError "stale activation enabled claim")

  -- Replacing one claimant leaves its former peer under the same scaler.
  retiring.reopen 21 first
  require ((← retiring.observe 21) == ⟨false, some first, 0⟩ && (← retiring.closeIdle 21 0))
    "replacement disabled a disjoint worker"
  require ((← retiring.observe 21) == ⟨false, none, 0⟩) "disjoint close lost"
  if zeroFirst then
    -- The original version still matches. Re-enrollment fenced the old
    -- writer but kept the gate closed and the new assignment charged.
    late
    require (!(← view.get).desired && (← current) == ⟨true, none, 3⟩ &&
      (← store.winnerWhileHeld queued.key queued.dispatch) == some queued.dispatch)
      "late zero lost the charge or reopened the gate"
    let .claim .refused ← deliver service delayedClaim | throw (IO.userError "closed gate issued permission")
    let .permission .unrecorded ← call (.permission queued) | throw (IO.userError "closed claim took effect")
    -- Deliberately bypass activation. Epoch validation alone accepts an
    -- old executor without a fresh provider read, even at desired zero.
    restarted.reopen 19 first
    let .claim .acquired ← deliver service delayedClaim | throw (IO.userError "expected stale gate counterexample")
    require (!(← view.get).desired && (← current) == ⟨true, some first, 3⟩)
      "unexpected provider or charge change after direct reopen"
    return
  let changing := { provider with set := fun c version desired => do
    provider.set c version desired
    view.modify fun v => { v with serving := some second } }
  let (none, .activated) ← reconcile restarted changing 10 (pure 133) worker none
    | throw (IO.userError "activation after uncertain write")
  rejected late
  require ((← view.get).desired && (← current) == ⟨true, some second, 3⟩) "late contraction"
  require ((← store.winnerWhileHeld queued.key queued.dispatch) == some queued.dispatch)
    "restart changed the charged assignment"
  let legacy ← Recovery.openDirectNamedSQLite sqlite db lineage scope
  let .claim .refused ← NamedAuthority.serve route inspect ledger legacy route (.claim queued)
    | throw (IO.userError "legacy route bypassed enrollment")

  let .claim .refused ← deliver service delayedClaim | throw (IO.userError "stale launch after restart")
  let .claim .refused ← call (.claim queued) | throw (IO.userError "bare warm claim")
  let .refused ← localJournal.claim queued.key queued.dispatch | throw (IO.userError "local bypass")
  let some managed := localJournal.managed | throw (IO.userError "missing managed journal")
  let .refused ← managed.claim queued.key queued.dispatch ⟨"unit", "attempt"⟩
    | throw (IO.userError "managed bypass")
  let .permission .unrecorded ← call (.permission queued)
    | throw (IO.userError "refusal changed launch state")

  -- Replace a ready replica without changing the requested count.
  -- A stalled update must not grant a different executor permission.
  let beforeChange := request second 3
  view.modify fun v => { v with serving := some third }
  let stuck : Provider := { provider with set := fun _ _ _ => pure () }
  let (none, .warming) ← reconcile restarted stuck 10 (pure 134) worker none
    | throw (IO.userError "accepted unchanged version")
  require ((← current).admitted == some second) "unchanged version rebound"
  let .claim .refused ← deliver service (request third 4)
    | throw (IO.userError "unconfirmed hot replacement")
  let (none, .activated) ← reconcile restarted provider 10 (pure 135) worker none
    | throw (IO.userError "hot replacement failed")
  let .claim .refused ← deliver service beforeChange | throw (IO.userError "prior replica acquired")
  require ((← current) == ⟨true, some third, 3⟩) "hot replacement changed grant count"
  -- Drop the successful response before decoding. Rebind and retry with
  -- both identities. Only the current instance can see alreadyClaimed.
  let (_, status) ← NamedAuthority.Grpc.handle service (request third 5)
  require (status.code == .ok) "current replica request failed"
  let .permission .claimed ← call (.permission queued) | throw (IO.userError "claim did not commit")
  view.modify fun v => { v with serving := some fourth }
  let (none, .activated) ← reconcile restarted provider 10 (pure 136) worker none
    | throw (IO.userError "rebind after claim")
  let replacement ← Recovery.openDirectNamedSQLite sqlite db lineage scope (some 19)
  let recovered := NamedAuthority.serve route inspect ledger replacement
  let .claim .refused ← deliver recovered (request third 6) | throw (IO.userError "old claim replay")
  let .claim .alreadyClaimed ← deliver recovered (request fourth 7)
    | throw (IO.userError "replacement reused launch")
  let .permission .claimed ← call (.permission queued) | throw (IO.userError "lost permission")

  -- Another claimant takes over. The original uncertain launch still
  -- holds a slot on worker 19, even though it no longer owns the request.
  let .grant (.recorded (.granted 1)) ← ledger.grant queued.key 8 ⟨20, some 0, queued.dispatch.descriptor⟩
    | throw (IO.userError "successor")
  let (none, .running) ← reconcile restarted provider 10 (pure 1000) worker none
    | throw (IO.userError "superseded worker drained")
  require ((← current) == ⟨true, some fourth, 3⟩ && !(← restarted.closeIdle 19 3)) "lost superseded charge"
  rejected (openGate scope #[19, 20])
  require ((← current) == ⟨true, some fourth, 3⟩) "failed fleet enrollment displaced scaler"
  let some successor ← ledger.dispatch queued.key | throw (IO.userError "missing replacement")
  let other := { route with claimant := 20 }
  let peer := NamedAuthority.serve other inspect ledger legacy other
  let .claim .acquired ← peer (.claim ⟨queued.key, successor⟩) | throw (IO.userError "unenrolled worker blocked")
  require ((← ledger.held).size == 2) "changed durable charges"
  let .resolve .committed ← peer (.resolve ⟨queued.key, successor⟩ .succeeded)
    | throw (IO.userError "peer decision")
  let .release true ← peer (.release ⟨queued.key, successor⟩) | throw (IO.userError "peer release")
  require ((← ledger.held).size == 1 && (← current).charged && !(← restarted.closeIdle 19 3))
    "lone superseded charge ignored"
  rejected (openGate (if history == scope then scope ++ "0" else history) #[19])

  -- A cached warm listener must still check the gate in its claim transaction.
  let fresh ← grant ledger 4
  let sql := fun statement => IO.Process.run { cmd := sqlite.toString, args := #[db.toString, statement] }
  let listener := Recovery.openDirectNamedSQLite sqlite db lineage scope (some 19)
  -- Losing one enrollment record must not turn a warm worker into
  -- an ordinary one, nor leave a gate usable without its scaler.
  discard <| sql "CREATE TABLE prior AS SELECT * FROM hydra_resource_worker_scaler"
  for key in ["19", ""] do
    discard <| sql s!"DELETE FROM hydra_resource_worker_scaler WHERE claimant='{key}'"
    rejected current
    rejected (openGate scope #[19])
    let .claim .refused ← call (.claimAt fresh fourth)
      | throw (IO.userError "orphaned gate allowed launch")
    let .claim .refused ← NamedAuthority.serve route inspect ledger (← listener) route (.claimAt fresh fourth)
      | throw (IO.userError "reopened journal trusted an orphaned gate")
    discard <| sql s!"INSERT INTO hydra_resource_worker_scaler SELECT * FROM prior WHERE claimant='{key}'"
  require ((← current).admitted == some fourth) "lost healthy binding"
  discard <| sql "DELETE FROM hydra_resource_worker_gate WHERE claimant='21'"
  rejected (openGate scope #[21])
  for blob in ["FF", "20"] do
    discard <| sql s!"UPDATE hydra_resource_worker_gate SET instance=X'{blob}' WHERE claimant='19'"
    rejected current
    rejected listener
    rejected (openGate scope #[19])
    let .claim .refused ← call (.claimAt fresh fourth)
      | throw (IO.userError "invalid gate allowed launch")
  discard <| sql "DELETE FROM hydra_resource_worker_gate WHERE claimant='19'"
  rejected current
  rejected (restarted.reopen 19 first)
  rejected (openGate scope #[19])
  let .claim .refused ← call (.claimAt fresh fourth)
    | throw (IO.userError "missing gate allowed launch")

  let .claim .refused ← NamedAuthority.serve route inspect ledger legacy route (.claim fresh)
    | throw (IO.userError "missing gate enabled plain claim")
  let .refused ← localJournal.claim fresh.key fresh.dispatch
    | throw (IO.userError "missing gate enabled local claim")
  let some managed := localJournal.managed | throw (IO.userError "missing execution journal")
  let .refused ← managed.claim fresh.key fresh.dispatch ⟨"boundary", "one"⟩
    | throw (IO.userError "missing gate enabled managed claim")

  -- A legacy open bit cannot establish which instance is serving.
  discard <| sql s!"DROP TABLE hydra_resource_worker_gate;
    CREATE TABLE hydra_resource_worker_gate (
      claimant TEXT PRIMARY KEY NOT NULL,
      scope BLOB NOT NULL CHECK (length(scope) = 32),
      enabled INTEGER NOT NULL CHECK (enabled IN (0, 1))
    ) STRICT;
    INSERT INTO hydra_resource_worker_gate VALUES ('19', X'{scope}', 1);"
  rejected listener
  rejected (openGate scope #[21])
  let .permission .unrecorded ← call (.permission fresh) | throw (IO.userError "damaged permission")
  require ((← ledger.held).size == 2) "damaged holds"

-- Exercise the read-only Kubernetes path against WarmPool.py's client.
private def directoryPass (file : System.FilePath) (warm : Bool) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let config ← IO.ofExcept (json.getObjValAs? Kubernetes.Config "kubernetes")
  let #[target] ← IO.ofExcept (json.getObjValAs? (Array Kubernetes.Target) "workers")
    | throw (IO.userError "expected one worker")
  let id : ExecutorDirectory.Identity := ⟨"pool", ← IO.ofExcept (json.getObjValAs? String "history"),
    ← IO.ofExcept (json.getObjValAs? String "scope")⟩
  let role := ExecutorDirectory.Role.realization target.claimant
  let directory ← ExecutorDirectory.Provider.localMemory (Route := String) (.empty id)
  let refresh := ExecutorDirectory.Kubernetes.refresh config id target
  let .disabled ← refresh directory | throw (IO.userError "missing enrollment")
  let old ← IO.ofExcept (WorkerInstance.parse "previous")
  require (← directory.update id role 0 (.register old "service")) "enroll"
  if !warm then
    let .unavailable ← refresh directory | throw (IO.userError "zero replicas")
    require ((← directory.read).revision role == 1) "changed cold enrollment"
    return
  let .ready worker "service" ← refresh directory | throw (IO.userError "missing replacement")
  require (worker.text == "pod-builder-a-initial") "wrong instance"
  let .ready same "service" ← refresh directory | throw (IO.userError "missing stable route")
  require (worker == same && (← directory.read).revision role == 2) "stable revision"
  -- Drain after the initial read. A delayed observation of the same UID
  -- must still fail the second comparison.
  let racing := { directory with read := do
    let before ← directory.read
    if before.revision role == 2 then require (← directory.update id role 2 .drain) "drain"
    return before }
  let .conflict ← refresh racing | throw (IO.userError "missed drain")
  let .disabled ← refresh directory | throw (IO.userError "reopened draining role")
  -- A delayed replacement cannot resurrect a withdrawn enrollment either.
  require (← directory.update id role 3 (.register old "service")) "re-enroll"
  let withdrawing := { directory with update := fun pin key revision change => do
    require (← directory.update id role 4 .withdraw) "withdraw"
    directory.update pin key revision change }
  let .conflict ← refresh withdrawing | throw (IO.userError "missed withdrawal")
  require (((← directory.read).lookup role).isNone) "resurrected worker"

-- Use the exact grant and route across independent CLI enrollments. The
-- old Pod's delayed request was serialized while the gate was closed.
private def standby (file : System.FilePath) (phase : String) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let field := fun key => IO.ofExcept (json.getObjValAs? String key)
  let sqlite := System.FilePath.mk (← field "sqlite")
  let db := System.FilePath.mk (← field "ledger")
  let route : NamedAuthority.Route := ⟨← field "history", ← field "scope", 20⟩
  let store ← ResourceReservedSQLite.openStore sqlite db "pool" #[⟨"cpu", 2⟩]
  let ledger := store.authority
  let some pin := ledger.lineage | throw (IO.userError "missing standby lineage")
  let inspect := ReservationScope.observePinnedSQLite sqlite db .named pin
  let direct ← Recovery.openDirectNamedSQLite sqlite db pin route.scope (some 20)
  let service := NamedAuthority.serve route inspect ledger direct
  let old ← IO.ofExcept (WorkerInstance.parse "pod-builder-b-active-3")
  let next ← IO.ofExcept (WorkerInstance.parse
    (if phase == "rebound" || phase == "replay" then "rebound" else "pod-builder-b-active-5"))
  let key : Key := ⟨2, 0⟩
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"standby", #[⟨"cpu", 1⟩]⟩)
  let request : GrantRecovery.Request UInt64 String := ⟨20, none, descriptor⟩
  let h : DispatchHandle := ⟨key, ⟨8, 20, 0, descriptor⟩⟩
  let delayed := db.addExtension "claim"
  if phase == "queue" then
    ledger.reserve key
    let .grant (.recorded (.granted 0)) ← ledger.grant key 8 request
      | throw (IO.userError "standby could not use remaining capacity")
    let excess : Key := ⟨3, 0⟩
    ledger.reserve excess
    let .reservationRefused ← ledger.grant excess 9 request
      | throw (IO.userError "overbooked standby capacity")
    require (← ledger.lookupGrantReceipt excess 9 request).isNone "invented excess grant receipt"
    IO.FS.writeBinFile delayed (claimRequest route h old 31)
  let some (.recorded (.granted 0)) ← ledger.lookupGrantReceipt key 8 request
    | throw (IO.userError "missing standby grant receipt")
  require ((← ledger.dispatch key) == some h.dispatch &&
    (← store.winnerWhileHeld key h.dispatch) == some h.dispatch) "standby lost charged winner"
  let #[⟨"cpu", 2, 2⟩] ← store.capacity | throw (IO.userError "standby changed capacity")
  let .claim .refused ← deliver service (claimRequest route h old 32)
    | throw (IO.userError "old Pod consumed permission")
  if phase == "replay" then
    let .permission .claimed ← service route (.permission h)
      | throw (IO.userError "lost permission after stale comparison")
    let .claim .alreadyClaimed ← deliver service (claimRequest route h next 36)
      | throw (IO.userError "reopened consumed permission")
    return
  let .permission .unrecorded ← service route (.permission h)
    | throw (IO.userError "premature standby claim")
  if phase == "active" || phase == "rebound" then
    let bytes ← IO.FS.readBinFile delayed
    require (bytes == claimRequest route h old 31) "delayed handle or route changed"
    let .claim .refused ← deliver service bytes | throw (IO.userError "delayed claim acquired")
    let .claim .acquired ← deliver service (claimRequest route h next 33)
      | throw (IO.userError "activated Pod could not claim")
    let .claim .alreadyClaimed ← deliver service (claimRequest route h next 34)
      | throw (IO.userError "activated Pod acquired twice")
  else
    require (phase == "queue" || phase == "closed") "unexpected standby phase"
    let .claim .refused ← deliver service (claimRequest route h next 35)
      | throw (IO.userError "future Pod consumed permission before activation")

def main (args : List String) : IO Unit := do
  match args with
  | ["standby", file, phase] => standby file phase
  | ["directory", file, mode] => directoryPass file (mode == "warm")
  | [sqlite, db] => do
    exercise sqlite db none
    exercise sqlite (System.FilePath.mk db |>.addExtension "late-zero") none true
  | [sqlite, db, "seed"] => exercise sqlite db (some true)
  | [sqlite, db, "empty"] => exercise sqlite db (some false)
  | _ => throw (IO.userError "expected SQLITE DATABASE [seed|empty]")
