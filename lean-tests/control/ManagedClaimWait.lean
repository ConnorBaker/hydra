import HydraCompletionApi.ResourceReservation.Json
import HydraElasticityPostgres.Managed
import HydraSqlApi.Contention
import HydraSqlPostgres.Service
import HydraTestSupport.Assertions
import HydraWorker.WorkerDispatch.Grant
import HydraWorkerFilesystem.ExecutionBoundary

/- Disposable PG18 database only. No listener, remote executor, or Nix action. -/
open Hydra.Agent Hydra.Completion Hydra.Controller.WorkerDispatch
open Hydra.Controller.WarmPool.Postgres
open Hydra.Sql.Postgres (Service Transaction)
open Hydra.TestSupport (require rejectWith)
open Control (DispatchHandle)

private inductive Cut where
  | before | timeout | wait | after | normal

-- Only the worker's managed claim. The adapter returns *after* COMMIT.
private def inject (tx : Transaction) (cut : IO.Ref Cut) (actor : WorkerInstance) : Transaction :=
  fun sql ro => do
    if ro || !sql.contains "DO $claim_act_fence$" then return ← tx sql ro
    match ← cut.get with
    | .before => throw (IO.userError "unanswered claim")
    | .timeout => tx ("SET LOCAL lock_timeout = '100ms'; " ++ sql) false
    | .wait => tx ("SET LOCAL application_name = 'hydra_worker_wait'; " ++ sql) false
    | .after =>
      let uid ← tx sql false
      require (uid == Hydra.Sql.encodeBlob actor.text.toUTF8) "did not mask a fresh insertion"
      throw (IO.userError "unanswered claim")
    | .normal => tx sql false

-- Separate reader transaction per sample: never reuse a cached activity snapshot.
private def waitAtPool (tx : Transaction) (pid : Nat) : IO Nat := do
  for _ in [:500] do
    let found ← tx s!"SELECT a.pid FROM pg_stat_activity a
      WHERE a.datname = current_database() AND a.application_name = 'hydra_worker_wait'
        AND a.state = 'active' AND a.wait_event_type = 'Lock' AND a.wait_event = 'transactionid'
        AND pg_blocking_pids(a.pid) = ARRAY[{pid}]" true
    if let some waiter := found.toNat? then return waiter
    IO.sleep 10
  throw (IO.userError "missing managed claim blocked by the pool holder")

-- Isolated database. Verify both physical clients returned to idle outside a
-- transaction, without treating idle pool connections as outstanding work.
private def idleWriters (tx : Transaction) (holder waiter : Nat) : IO Unit := do
  for _ in [:100] do
    let idle ← tx s!"SELECT count(*) FROM pg_stat_activity
      WHERE datname = current_database() AND pid IN ({holder}, {waiter})
        AND state = 'idle' AND xact_start IS NULL AND cardinality(pg_blocking_pids(pid)) = 0" true
    if idle == "2" then return
    IO.sleep 10
  throw (IO.userError "expected both writer backends idle outside transactions")

private def held (pool : Managed.Pool) (h : DispatchHandle) : IO Unit := do
  require ((← pool.store.held) == #[(h.key, h.assignment)] &&
    (← pool.store.dispatch h.key) == some h.dispatch &&
    (← pool.capacity) == #[⟨"cpu", 1, 1⟩] && (← pool.store.read h.key) == .pending)
    "expected only the original pending, fully charged dispatch"

private def claimed (pool : Managed.Pool) (fleet : Config) (actor : WorkerInstance)
    (h : DispatchHandle) (id : Recovery.ExecutionIdentity) : IO Unit := do
  held pool h
  let some journal := pool.journal.managed | throw (IO.userError "missing managed journal")
  let some permission ← journal.read h | throw (IO.userError "missing managed claim")
  let read := pool.readLaunchableAt (fleet.route 19) actor h
  require ((← pool.journal.read h) == .claimed && permission.identity == id &&
    permission.quiescence.isNone && (← pool.readInstance h id) == some actor &&
    (← read id).isSome && (← read {id with occurrence := "different"}).isNone)
    "wrong occurrence, actor or launch state"

private def probe (svc : Service) (dir : System.FilePath) : IO Unit := do
  require (← Hydra.Sql.Postgres.useFfiClient svc.psql) "expected stock psql and libpq FFI"
  let tx := svc.primaryTransaction
  require ((← tx "SELECT to_regnamespace('hydra_resource_reserved') IS NULL" true) == "t")
    "expected an empty test database"
  IO.println (← tx "SELECT 'service=probe lock_timeout=' || current_setting('lock_timeout') ||
    ' statement_timeout=' || current_setting('statement_timeout')" true)
  let physical ← ExecutionBoundary.Boundary.openNew dir
  let fleet ← Managed.provision tx ⟨"", Hydra.Sql.encodeBlob (← IO.getRandomBytes 32), "warm",
    #[⟨"cpu", 1⟩], Hydra.Sql.encodeBlob (← IO.getRandomBytes 32), #[19]⟩
  let actor ← IO.ofExcept (WorkerInstance.parse "original")
  (← Managed.openLedger tx fleet).reopen 19 actor
  let pool ← Managed.reopen tx fleet 19
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"work", #[⟨"cpu", 1⟩]⟩)
  let proposal (n : UInt64) : Hydra.GrantProposal.Call UInt64 UInt64 String :=
    ⟨⟨n, 0⟩, 8, ⟨19, none, descriptor⟩⟩
  let submit (n : UInt64) := do
    let p := proposal n
    pool.store.reserve p.key
    pool.store.grant p.key p.operation p.request
  let grant (n : UInt64) : IO DispatchHandle := do
    let .grant (.recorded (.granted 0)) ← submit n | throw (IO.userError "missing grant")
    let .granted g ← recover pool.store (proposal n) | throw (IO.userError "lost grant receipt")
    return g.handle
  let launches ← Std.Mutex.new (#[] : Array DispatchHandle)
  let run := fun actual => do
    launches.atomically (modify (·.push actual))
    return "joined".toUTF8
  let launched := launches.atomically get
  let cut ← IO.mkRef Cut.before
  let opened ← Managed.reopenScoped (inject tx cut actor) fleet 19
  let supervisor ← opened.openWorker actor (physical.managed run)
  let h ← grant 101
  let worker := supervisor.worker.withLaunchCheck (fun actual => pure (actual == h))
  require ((← worker.bind h) == .bound) "binding refused"
  let unchanged := do
    held pool h
    require ((← pool.journal.read h) == .unrecorded && (← launched).isEmpty &&
      !(← physical.observesUnjoinedAdmission h)) "premature claim or entry"
  rejectWith (worker.start h) (·.toString == "unanswered claim") "pre-send cut"
  unchanged
  let join ← IO.mkRef (pure () : IO Unit)
  let blocked := svc.session.withWrite fun blocker => do
    let some pid := (← blocker.queryScalar "SELECT pg_backend_pid() FROM
      hydra_resource_reserved.pool WHERE singleton FOR UPDATE").toNat?
      | throw (IO.userError "invalid holder PID")
    cut.set .timeout
    rejectWith (worker.start h) (fun e => Hydra.Sql.extractSqlState e.toString == some "55P03")
      "configured lock timeout"
    unchanged
    IO.println "pre-send and lock_timeout=100ms SQLSTATE=55P03: unrecorded held=1 launches=0"
    cut.set .wait
    let task ← IO.asTask (prio := .dedicated) (worker.start h)
    join.set (discard <| IO.wait task)
    let waiter ← waitAtPool tx pid
    -- Read through the controller, not through the worker mutex held around claim.
    unchanged
    require (!(← IO.hasFinished task)) "claim returned before unlocking"
    IO.println s!"pool holder={pid} blocked worker={waiter} Lock:transactionid; controller reads succeeded"
    return (pid, waiter, task)
  -- On a failed assertion, unwind the blocker first, then join its waiter.
  let (holder, waiter, pending) ← try blocked catch err => do (← join.get); throw err
  -- withWrite has committed. This is the SAME call, not a retry or repair.
  let .started ← IO.ofExcept (← IO.wait pending) | throw (IO.userError "did not resume")
  cut.set .normal
  claimed pool fleet actor h (physical.identity h)
  require ((← worker.start h) == .existing) "repeat missed the accepted task"
  for _ in [:500] do
    match ← worker.complete h (fun result => pure (result.toOption.map .succeeded)) with
    | .proposed (.succeeded _) (.ok .committed) => break
    | .noReply => IO.sleep 10
    | _ => throw (IO.userError "unexpected fixture completion")
  require ((← launched) == #[h] && (← supervisor.read h.key) == .terminal (.succeeded "joined".toUTF8) &&
    (← worker.confirmQuiescence h) == some .quiescent && (← worker.settle h) == .settled true &&
    (← pool.journal.read h) == .retiredClaimed && (← pool.store.held).isEmpty) "control did not settle"
  idleWriters tx holder waiter
  IO.println s!"after blocker commit, both writers idle: {h.occurrence} started, duplicate existing, launches=1; joined, released"

  let victim ← grant 102
  let id := physical.identity victim
  let eligible (actual : DispatchHandle) : IO Bool := pure (actual == victim)
  let live := supervisor.worker.withLaunchCheck eligible
  require ((← live.bind victim) == .bound) "victim binding refused"
  cut.set .after
  rejectWith (live.start victim) (·.toString == "unanswered claim") "post-commit cut"
  cut.set .normal
  let fresh ← Managed.reopen tx fleet 19
  let .granted recovered ← recover fresh.store (proposal 102) | throw (IO.userError "missing victim grant")
  require (recovered.handle == victim) "changed grant after reply loss"
  let retained := do
    claimed fresh fleet actor victim id
    require ((← launched) == #[h] && !(← physical.observesUnjoinedAdmission victim)) "victim launched"
  retained
  require ((← live.start victim) == .unavailable &&
    (← fresh.claimAt (fleet.route 19) actor victim id) == .alreadyClaimed &&
    (← live.observe victim).any (fun o => o.phase == .pending && o.reply.isNone)) "live replay changed"
  let boundary ← ExecutionBoundary.Boundary.reopen dir
  require (boundary.identity recovered.handle == id) "changed occurrence on boundary reopen"
  let retry ← (← Managed.reopenScoped tx fleet 19).openWorker actor (boundary.managed run)
  let cold := retry.worker.withLaunchCheck eligible
  require ((← cold.bind recovered.handle) == .bound && (← cold.start victim) == .unavailable &&
    (← cold.observe victim).any (fun o => o.phase == .active && o.reply.isNone) &&
    (← cold.settle victim) == .busy) "reopened worker replay changed"
  let (none, #[(found, .ok .busy)]) ← cold.reconcileManagedPage none 2
    | throw (IO.userError "expected a busy current unretired claim")
  require (found == victim) "sweep observed another claim"
  let .reservationRefused ← submit 103 | throw (IO.userError "another request spent the held unit")
  retained
  idleWriters tx holder waiter
  IO.println "post-commit lost reply, both writers idle: claimed, launches=0 sweep=busy held=1 peer refused"

  -- Explicitly retire the exact occurrence. The SQL guard closes *new* claim
  -- observations, not a handoff that already passed that guard.
  let some journal := fresh.journal.managed | throw (IO.userError "missing managed journal")
  let retire (d : DispatchHandle) := do
    let identity := physical.identity d
    require ((← cold.revoke d) == some .active && (← fresh.journal.read d) == .retiredClaimed &&
      (← fresh.readLaunchableAt (fleet.route 19) actor d identity).isNone &&
      (← journal.read d).any (·.quiescence.isNone) && (← cold.settle d) == .busy)
      "journal retirement proved physical closure"
    held fresh d
  let settle (d : DispatchHandle) (evidence : String) := do
    let identity := physical.identity d
    let expected : Recovery.Quiescence := ⟨identity, evidence⟩
    require ((← cold.confirmQuiescence d) == some .quiescent &&
      (← journal.read d).any (fun p => p.identity == identity && p.quiescence == some evidence) &&
      (← physical.run d (run d)).isNone) "recorded closure permitted a late entry"
    -- Direct retirement can itself prevent entry. Check replays only afterwards.
    require ((← physical.retire d) == some expected && (← boundary.retire d) == some expected)
      "closure not retained across attachments"
    held fresh d
    require ((← cold.settle d) == .settled true && (← cold.settle d) == .settled false &&
      (← fresh.store.held).isEmpty && (← fresh.store.read d.key) == .pending &&
      (← fresh.capacity) == #[⟨"cpu", 1, 0⟩]) "settlement changed completion or leaked a hold"
  retire victim
  settle victim "prevented-before-launch"
  require ((← live.start victim) == .unavailable && (← launched) == #[h]) "prevented launch ran"

  -- A separate grant. The executor saw positive permission before revocation,
  -- but enters only afterwards. The reopened worker still has no local task.
  let delayed ← grant 104
  let identity := physical.identity delayed
  require ((← pool.claimAt (fleet.route 19) actor delayed identity) == .acquired &&
    (← cold.bind delayed) == .bound && (← cold.observe delayed).any (fun o => o.phase == .active && o.reply.isNone))
    "missing delayed claim"
  claimed fresh fleet actor delayed identity
  retire delayed
  let entered ← IO.Promise.new (α := Unit)
  let done ← IO.Promise.new (α := Unit)
  let task ← IO.asTask (prio := .dedicated) do
    physical.run delayed do
      entered.resolve ()
      discard <| IO.wait done.result?
      run delayed
  try
    for _ in [:500] do
      if ← entered.isResolved then break
      IO.sleep 10
    require ((← entered.isResolved) && (← boundary.observesUnjoinedAdmission delayed) &&
      (← cold.confirmQuiescence delayed) == some .active && (← cold.settle delayed) == .busy &&
      (← journal.read delayed).any (·.quiescence.isNone) && (← submit 105) == .reservationRefused)
      "unjoined occurrence freed capacity"
    held fresh delayed
  finally done.resolve ()
  require ((← IO.ofExcept (← IO.wait task)) == some "joined".toUTF8) "executor did not report"
  settle delayed "whole-action-joined"
  let other ← grant 106
  held pool other
  require ((← boundary.run victim (run victim)).isNone && (← launched) == #[h, delayed]) "late reentry"
  IO.println "explicit retirement: prevented / delayed then joined, one release each, still pending, peer admitted"

def main (args : List String) : IO Unit := do
  let [psql, services, directory] := args | throw (IO.userError "expected psql services directory")
  let svc := (⟨"probe", services⟩ : Hydra.Sql.Postgres.ServiceTarget).connection psql
  try probe svc (System.FilePath.mk directory / "worker-boundary")
  finally Hydra.Sql.Postgres.closePool
