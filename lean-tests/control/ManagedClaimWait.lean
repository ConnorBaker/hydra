import HydraCompletionApi.ResourceReservation.Json
import HydraElasticityPostgres.Managed
import HydraSqlApi.Contention
import HydraSqlPostgres.Service
import HydraTestSupport.Assertions
import HydraWorker.WorkerDispatch.Grant
import HydraWorker.LaunchDescriptor.NamedCapacity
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

-- A successful command or the right actor alone does not prove that the
-- intended claim was inserted. Malformed insertion must roll back in the
-- writer, before any launch or durable permission can be observed.
private def damagedClaims (tx : Transaction) (start unchanged : IO Unit) : IO Unit := do
  for mutation in ["NEW.occurrence := 'wrong'", "NEW.boundary := 'other'", "NEW.instance := 'peer'",
      "NEW.state := 'retired-claimed'; NEW.quiet_evidence := 'done'", "RETURN NULL"] do
    discard <| tx s!"CREATE FUNCTION hydra_resource_reserved.alter_claim() RETURNS trigger LANGUAGE plpgsql AS $$
        BEGIN {mutation}; RETURN NEW; END; $$;
      CREATE TRIGGER alter_claim BEFORE INSERT ON hydra_resource_reserved.launches
        FOR EACH ROW EXECUTE FUNCTION hydra_resource_reserved.alter_claim(); SELECT 1" false
    try
      rejectWith start (fun e => Hydra.Sql.extractSqlState e.toString == some "P0001" &&
        e.toString.contains (if mutation == "RETURN NULL" then "missing launch claim" else "incorrect launch claim"))
        "substituted or suppressed launch claim"
      unchanged
    finally discard <| tx "DROP FUNCTION hydra_resource_reserved.alter_claim() CASCADE; SELECT 1" false

open Lean (Json toJson)

-- A callback returning the same physical cursor for a different operation
-- cannot be passed directly to the retirement action.
example (_dir : ExecutionBoundary.Boundary) (_d _sibling : DispatchHandle)
    (_p : Hydra.Agent.Recovery.ManagedPermission) : True := by
  fail_if_success
    have : IO (ExecutionAuthority.BoundQuiet _d _p.identity) := _dir.preventEntry _sibling _p
  trivial

-- A numeric occurrence, a wire history or a claim by the same actor is
-- insufficient. Exercise the actual one-shot command, never the listener.
private def operator (exe : String) (svc : Service) (dir : System.FilePath) (fleet : Config)
    (actor : WorkerInstance) (boundary : ExecutionBoundary.Boundary) (pool : Managed.Pool)
    (h : DispatchHandle) : IO Unit := do
  let id := boundary.identity h
  let cfg := dir / "config.json"
  let file := dir / "request.json"
  let config := Json.mkObj [
    ("postgres", toJson (⟨svc.name, svc.serviceFile⟩ : Hydra.Sql.Postgres.ServiceTarget)),
    ("history", toJson fleet.history), ("wireHistory", toJson fleet.wireHistory), ("scope", toJson fleet.scope),
    ("pool", toJson fleet.pool), ("resourceLimits", toJson fleet.limits), ("claimants", toJson fleet.claimants),
    ("claimant", toJson h.claimant), ("host", "127.0.0.1"), ("port", toJson 5019), ("directory", toJson dir),
    ("launchScopes", .arr #[.mkObj [("key", "fixture"), ("systems", toJson #["aarch64-linux"])]])]
  IO.FS.writeFile cfg config.compress
  -- Check the documented wire types independently of the derived encoder.
  let coords ← IO.ofExcept (Json.parse
    r#"{"request":"108","generation":"0","operation":"8","claimant":"19","assignment":0}"#)
  let literal := coords.setObjVal! "descriptor" (toJson h.descriptor)
  require (literal == toJson h) "incorrect operator wire coordinates"
  let request := literal.mergeObj (.mkObj [
    ("history", toJson fleet.history), ("wireHistory", toJson fleet.wireHistory), ("scope", toJson fleet.scope),
    ("workerInstance", toJson actor.text), ("boundary", toJson id.boundary), ("occurrence", toJson id.occurrence)])
  let invoke (mode : Array String) (r : Json) (expect : String) := do
    IO.FS.writeFile file r.compress
    let unused := "/not-an-executable"
    let reply ← IO.Process.output {
      cmd := exe
      args := mode ++ #[svc.psql.toString, unused, unused, unused, unused, cfg.toString,
        "--retire-unentered", file.toString]
      env := #[("HYDRA_WORKER_INSTANCE", some actor.text)] }
    if expect.isEmpty then
      require (reply.exitCode == 0 && reply.stdout == "entry prevented; release confirmed\n" &&
        reply.stderr.contains "input release unconfirmed") s!"unconfirmed prevention: {reply.stderr}"
    else
      require (reply.exitCode != 0 && reply.stdout.isEmpty && reply.stderr.contains expect)
        s!"expected {expect}, got {reply.exitCode} {reply.stderr}"
  let action := dir / s!"{h.occurrence}.decision"
  let ledger := dir / "ledger.json"
  let ledgerPin ← IO.FS.readBinFile ledger
  IO.FS.removeFile ledger
  try
    invoke #[] request "ledger.json"
    require (!(← ledger.pathExists)) "recovery provisioned a pin"
  finally IO.FS.writeBinFile ledger ledgerPin
  let some log := pool.journal.managed | throw (IO.userError "missing managed journal")
  let retained := do
    claimed pool fleet actor h id
    require (!(← action.pathExists)) "a refused recovery fenced an occurrence"
  for key in ["history", "wireHistory", "scope", "workerInstance", "extra"] do
    invoke #[] (request.setObjVal! key (toJson "unrelated")) "unmatched managed retirement"
  for key in ["boundary", "occurrence"] do
    invoke #[] (request.setObjVal! key (toJson "other")) "unmatched execution boundary"
  invoke #[] (request.setObjVal! "request" (toJson (108 : Nat))) "Retirement.request: String expected"
  invoke #[] (request.setObjVal! "operation" (toJson (h.operation+1))) "missing managed claim"
  invoke #["--pod"] request "Usage:"
  IO.FS.withFile (dir / "supervisor.lock") .append fun lock => do
    lock.lock
    try invoke #[] request "already has a supervisor" finally lock.unlock
  retained
  IO.FS.writeFile action "not a decision"
  try invoke #[] request "execution entry was not prevented" finally IO.FS.removeFile action
  retained
  -- A zero affected count is not evidence of a prior release.
  let tx := svc.primaryTransaction
  discard <| tx "CREATE FUNCTION hydra_resource_reserved.suppress_release() RETURNS trigger LANGUAGE plpgsql AS $$
      BEGIN RETURN NULL; END; $$;
    CREATE TRIGGER suppress_release BEFORE UPDATE OF held ON hydra_resource_reserved.slot_grants
      FOR EACH ROW EXECUTE FUNCTION hydra_resource_reserved.suppress_release(); SELECT 1" false
  try
    invoke #[] request "unconfirmed managed release"
    held pool h
    require ((← log.read h).any (·.quiescence == some "prevented-before-launch"))
      "suppressed release lost prevention"
  finally discard <| tx "DROP FUNCTION hydra_resource_reserved.suppress_release() CASCADE; SELECT 1" false
  invoke #[] request ""
  invoke #["--scoped"] request ""
  require ((← pool.store.held).isEmpty && (← pool.store.read h.key) == .pending &&
    (← log.read h).any (fun p => p.identity == id && p.quiescence == some "prevented-before-launch") &&
    (← boundary.run h (throw (IO.userError "delayed action ran") : IO Unit)).isNone)
    "settlement reopened the handoff or decided the work"
  let saved ← IO.FS.readBinFile action
  IO.FS.removeFile action
  try
    invoke #[] request "missing recorded execution prevention"
    require (!(← action.pathExists)) "recreated lost physical prevention"
  finally IO.FS.writeBinFile action saved
  let .grant (.recorded (.granted 1)) ← pool.store.grant h.key 10 ⟨19, some 0, h.descriptor⟩
    | throw (IO.userError "missing replacement grant")
  let sibling : DispatchHandle := ⟨h.key, 10, 19, 1, h.descriptor⟩
  let next := (request.setObjVal! "occurrence" (toJson sibling.occurrence))
    |>.setObjVal! "operation" (toJson sibling.operation) |>.setObjVal! "assignment" (toJson sibling.assignment)
  let nextId := boundary.identity sibling
  invoke #[] next "missing managed claim"
  require ((← pool.claimAt (fleet.route 19) actor sibling nextId) == .acquired) "missing sibling claim"
  invoke #[] request ""
  claimed pool fleet actor sibling nextId
  let some () ← boundary.run sibling (invoke #[] next "execution entry was not prevented")
    | throw (IO.userError "sibling lost its own entry")
  invoke #[] next "already has a join record"
  claimed pool fleet actor sibling nextId
  let gate ← Managed.openLedger svc.primaryTransaction fleet
  let .claimed ← pool.journal.retire sibling | throw (IO.userError "failed sibling retirement")
  let some joined ← boundary.retire sibling | throw (IO.userError "missing join")
  require (← log.recordQuiet sibling joined) "lost joined result"
  invoke #[] next "different managed claim or quiescence"
  gate.reopen 19 (← IO.ofExcept (WorkerInstance.parse "next"))
  invoke #[] request "supervisor not admitted"
  held pool sibling
  IO.println "operator: wrong pins/claim/actor, conflict, occupied, joined and lost record refused; replay preserved sibling"

private def probe (exe : String) (svc : Service) (dir : System.FilePath) : IO Unit := do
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
  let work ← IO.ofExcept (LaunchDescriptor.encode
    ⟨"fixture", "/nix/store/11111111111111111111111111111111-selected.drv", "out", none,
      some "/nix/store", some "local", some "local"⟩)
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work, #[⟨"cpu", 1⟩]⟩)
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
  cut.set .normal
  damagedClaims tx (discard <| worker.start h) unchanged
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

  -- The same operator intention across four cuts. The filesystem decision
  -- precedes the first retirement write. Repeating an already completed
  -- settlement must still check *this* assignment, not a new winner.
  let replyLoss (sqlPart : String) : Transaction := fun sql ro => do
    let reply ← tx sql ro
    if !ro && sql.contains sqlPart then throw (IO.userError "masked retirement reply")
    return reply
  let retireOnly (writer : Transaction) (d : DispatchHandle) :=
    discard <| Managed.retireUnentered writer fleet actor d boundary.preventEntry
  let failAfter (sqlPart : String) := rejectWith (retireOnly (replyLoss sqlPart) other)
    (·.toString == "masked retirement reply") "missing retirement cut"
  let permission := fresh.claimAt (fleet.route 19) actor other (boundary.identity other)
  Hydra.TestSupport.reject (retireOnly tx other) "absent claim was prevented"
  require ((← permission) == .acquired && !(← (dir / s!"{other.occurrence}.decision").pathExists))
    "pre-send loss supplied permission to retire"
  rejectWith (Managed.retireUnentered tx fleet actor other (fun grant seen => do
      discard <| boundary.preventEntry grant seen; throw (IO.userError "lost prevention")))
    (·.toString == "lost prevention") "missing prevention cut"
  claimed fresh fleet actor other (boundary.identity other)
  require ((← physical.run other (run other)).isNone) "delayed physical entry bypassed prevention"
  failAfter "INSERT INTO hydra_resource_reserved.launches AS l"
  held fresh other
  require ((← fresh.journal.read other) == .retiredClaimed &&
    (← journal.read other).any (·.quiescence.isNone)) "retirement also recorded closure"
  failAfter "SET quiet_evidence"
  held fresh other
  require ((← journal.read other).any (·.quiescence == some "prevented-before-launch")) "missing prevention"
  -- A lost quiet reply permits changing the gate *before* the old charge
  -- has been debited. Neither a new actor nor a new directory acquires the
  -- old actor's permission. The admitted same-directory sweep can settle.
  let gate ← Managed.openLedger tx fleet
  let incoming ← IO.ofExcept (WorkerInstance.parse "replacement")
  gate.reopen 19 incoming
  Hydra.TestSupport.reject (retireOnly tx other) "stale supervisor debited after replacement"
  Hydra.TestSupport.reject (Managed.retireUnentered tx fleet incoming other boundary.preventEntry)
    "new actor posed as original"
  held fresh other
  let resume ← (← Managed.reopenScoped tx fleet 19).openWorker incoming (boundary.managed run)
  let (none, #[(paid, .ok (.settled true))]) ← resume.worker.reconcileManagedPage none 8
    | throw (IO.userError "same-boundary reconciliation did not settle the old actor")
  require (paid == other && (← fresh.store.held).isEmpty) "debit not attributed to the old assignment"
  gate.reopen 19 actor
  let masked ← grant 107
  require ((← fresh.claimAt (fleet.route 19) actor masked (boundary.identity masked)) == .acquired)
    "lost-release test has no claim"
  rejectWith (retireOnly (replyLoss "SET held = false") masked)
    (·.toString == "masked retirement reply") "missing release cut"
  require ((← fresh.store.held).isEmpty && (← fresh.store.read masked.key) == .pending) "lost release"
  retireOnly tx masked
  let .grant (.recorded (.granted 1)) ← fresh.store.grant other.key 9 ⟨19, some 0, descriptor⟩
    | throw (IO.userError "could not replace prevented winner")
  retireOnly tx other
  held fresh ⟨other.key, 9, 19, 1, descriptor⟩
  require ((← launched) == #[h, delayed]) "recovery submitted an action"
  IO.println "prevention, retirement, evidence, release cuts: exact replay preserved successor and pending outcome"

  let replacement : DispatchHandle := ⟨other.key, 9, 19, 1, descriptor⟩
  require ((← pool.claimAt (fleet.route 19) actor replacement (boundary.identity replacement)) == .acquired)
    "missing replacement claim"
  -- Use a separate generation for the packaged command.
  retireOnly tx replacement
  let external ← grant 109
  let eid := boundary.identity external
  require ((← pool.claimAt (fleet.route 19) actor external eid) == .acquired &&
    (← pool.journal.retire external) == .claimed && (← journal.recordQuiet external ⟨eid, "external"⟩))
    "could not retain independent quiet evidence"
  Hydra.TestSupport.reject (retireOnly tx external) "external evidence accepted as prevention"
  held pool external
  require (!(← (dir / s!"{external.occurrence}.decision").pathExists) &&
    (← pool.store.release external.key external.assignment)) "external recovery disposition changed"
  let finalGrant ← grant 108
  cut.set .after
  let lost := supervisor.worker.withLaunchCheck (fun actual => pure (actual == finalGrant))
  require ((← lost.bind finalGrant) == .bound) "missing final binding"
  rejectWith (lost.start finalGrant) (·.toString == "unanswered claim") "operator claim loss"
  cut.set .normal
  operator exe svc dir fleet actor boundary pool finalGrant
  require ((← launched) == #[h, delayed]) "the operator posted a local action"

def main (args : List String) : IO Unit := do
  let [psql, services, directory, exe] := args | throw (IO.userError "expected psql services directory worker")
  let svc := (⟨"probe", services⟩ : Hydra.Sql.Postgres.ServiceTarget).connection psql
  try probe exe svc (System.FilePath.mk directory / "worker-boundary")
  finally Hydra.Sql.Postgres.closePool
