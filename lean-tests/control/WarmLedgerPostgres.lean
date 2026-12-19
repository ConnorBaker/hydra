import HydraWorker.WorkerDispatch.Grant
import HydraDirectoryPostgres.ExecutorDirectory
import HydraSqlApi.Batch
import HydraElasticityPostgres.Managed
import HydraElasticityPostgres.Managed.Intake
import HydraElasticityPostgres.Managed.Intake.Lease
import HydraElasticityPostgres.Managed.Registration
import HydraElasticityPostgres.Managed.Worker
import HydraElasticityPostgres.WarmPool
import HydraElasticityRuntime.WarmPool.Command
import HydraCompletionApi.ResourceReservation.Json
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorkerLaws.WorkerDispatch.Grant
import HydraElasticityPostgresLaws.Managed.Intake
import HydraElasticityPostgresLaws.Managed.Intake.Lease
import HydraElasticityPostgresLaws.Managed.Registration

open Hydra.Completion
open Hydra.Controller.WarmPool
open Hydra.Sql.Postgres (Transaction transactionOn)
open Hydra.Agent (WorkerInstance)
open Hydra.Agent.ExecutionBoundary (Binding Boundary)

private abbrev Pool := ResourceReservation.Store

private def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def reject (op : IO α) (message : String) : IO Unit := do
  let .error _ ← op.toBaseIO | throw (IO.userError message)

private def config (history : String) : Hydra.Controller.WarmPool.Postgres.Config :=
  ⟨history, String.ofList (List.replicate 64 'c'), "fleet", #[⟨"cpu", 2⟩, ⟨"gpu", 0⟩], String.ofList (List.replicate 64 'a'), #[19, 20]⟩

private def grant (pool : Pool) (key : Key) (operation who : UInt64) (expected : Option Nat)
    (result : Nat) : IO Unit := do
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"work", #[⟨"gpu", 0⟩]⟩)
  let .grant (.recorded (.granted assignment)) ←
    pool.authority.grant key operation ⟨who, expected, descriptor⟩
    | throw (IO.userError "failed to retain zero-unit assignment")
  check (result == assignment) "wrong assignment"

private def one (pool : Pool) (key : Key) : IO Unit := do
  pool.authority.reserve key
  grant pool key 1 19 none 0
  check (← pool.authority.release key 0) "failed to release the original assignment"

private def demand (ledger : Ledger) (charged : Bool) (uid : Option WorkerInstance) (n : Nat) : IO Unit := do
  let actual ← ledger.observe 19
  check (actual == ⟨charged, uid, n⟩) s!"unexpected warm demand {repr actual}"

namespace WarmTest

open Hydra.Controller.WarmPool.Postgres

private def route (c : Config) : Hydra.Agent.NamedAuthority.Route :=
  ⟨c.wireHistory, c.scope, 19⟩

-- Same roster, scope, limits and claimant on two real pools. Both the
-- configured listener and the submitted route can be independently wrong.
private def crossed (tx peer : Transaction) (c : Config) : IO Unit := do
  let pool ← ResourceReservedPostgres.openWith peer c.pool c.limits
  let some pin := pool.authority.lineage | throw (IO.userError "missing peer history")
  let other := {c with history := pin.identity, wireHistory := String.ofList (List.replicate 64 'd')}
  check (other.history != c.history) "expected distinct native histories"
  provision peer other
  let owner ← openLedger peer other
  let actor ← IO.ofExcept (WorkerInstance.parse "peer-A")
  owner.reopen 19 actor
  check ((← observeRoute peer other 19 (route other)) == some actor) "peer route unavailable"
  reject (observeRoute tx c 19 (route other)) "crossed worker route"
  reject (observeRoute tx c 19 {route c with scope := other.wireHistory}) "crossed route scope"
  reject (observeRoute tx c 20 (route c)) "crossed listener claimant"
  reject (observeRoute tx c 21 {route c with claimant := 21}) "unconfigured worker"
  reject (observeRoute peer c 19 (route c)) "crossed database"
  reject (observeRoute peer {other with history := c.history} 19 (route other)) "crossed UUID"
  let crossedWire := {c with wireHistory := other.wireHistory}
  reject (observeRoute tx crossedWire 19 (route other)) "rebound native history to another route"
  reject (openLedger tx crossedWire) "scaler acquired another worker history"
  reject (provision tx crossedWire) "reprovisioned another worker history"
  -- Remove only the new column to model the old fleet. A runtime open
  -- cannot choose a new history on behalf of already enrolled workers.
  discard <| peer "ALTER TABLE hydra_resource_reserved.warm_fleet DROP COLUMN wire_history" false
  let snapshot := peer "SELECT to_jsonb(f)::text FROM hydra_resource_reserved.warm_fleet f;
    SELECT to_jsonb(w)::text FROM hydra_resource_reserved.warm_workers w ORDER BY claimant" true
  let before ← snapshot
  reject (observeRoute peer other 19 (route other)) "observed an unbound legacy fleet"
  reject (openLedger peer other) "implicitly upgraded a legacy fleet"
  reject (provision peer other) "overwrote a legacy fleet"
  check ((← snapshot) == before) "legacy state changed"

def seed (tx peer : Transaction) (file : System.FilePath) : IO Unit := do
  let base := config ""
  let pool ← ResourceReservedPostgres.openWith tx base.pool base.limits
  let some pin := pool.authority.lineage | throw (IO.userError "missing named history")
  let c := config pin.identity
  reject (Managed.provision tx base) "adopted an ordinary pool"
  IO.FS.writeFile file c.history
  let key : Key := ⟨1, 0⟩
  pool.authority.reserve key
  grant pool key 1 19 none 0
  reject (provision tx c) "enrolled a held worker"
  check (← pool.authority.release key 0) "lost initial hold"
  provision tx c
  reject (provision tx c) "reset the fleet"
  let ledger ← openLedger tx c
  demand ledger false none 1
  let old ← IO.ofExcept (WorkerInstance.parse "old-A")
  ledger.reopen 19 old
  check ((← observeRoute tx c 19 (route c)) == some old) "initial worker binding"
  crossed tx peer c
  let later : Key := ⟨2, 0⟩
  pool.authority.reserve later
  grant pool later 2 19 none 0
  grant pool later 2 19 none 0
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"work", #[⟨"gpu", 0⟩]⟩)
  let .grant (.recorded .rejected) ← pool.authority.grant later 7 ⟨19, none, descriptor⟩
    | throw (IO.userError "expected stale grant comparison")
  demand ledger true (some old) 2
  grant pool later 3 20 (some 0) 1
  let .committed ← pool.authority.resolve later 20 1 .succeeded
    | throw (IO.userError "wrong successor")
  check (← pool.authority.release later 1) "successor not released"
  check ((← pool.capacity).all (·.held == 0)) "unexpected units consumed"
  demand ledger true (some old) 2
  check (!(← ledger.closeIdle 19 2)) "closed on superseded zero-unit hold"
  let next ← IO.ofExcept (WorkerInstance.parse "new-A")
  let intermediate ← IO.ofExcept (WorkerInstance.parse "transient-A")
  let live ← IO.mkRef (⟨"1", true, some intermediate⟩ : View)
  let provider : Provider := {
    observe := fun _ => live.get
    set := fun _ version desired => do
      check (version == "1" && desired) "wrong activation"
      live.set ⟨"2", true, some next⟩
  }
  let replacement ← openLedger tx { c with claimants := c.claimants.reverse, limits := c.limits.reverse }
  -- Only the identity returned after the conditional provider write may be bound.
  let (_, action) ← reconcile replacement provider 0 (pure 0) ⟨19, true⟩ none
  check (action == .activated) "failed to activate replacement"
  demand replacement true (some next) 2
  check ((← observeRoute tx c 19 (route c)) == some next) "stale UID after replacement"
  reject (ledger.reopen 19 old) "late worker binding overwrote the successor"
  reject (ledger.closeIdle 20 1) "late close accepted"
  reject (ledger.observe 19) "old epoch continued to read"
  demand replacement true (some next) 2

private def waitFor (condition : String) := s!"SET LOCAL statement_timeout = '10s';
  DO $$ BEGIN LOOP EXIT WHEN EXISTS (
    SELECT FROM pg_locks WHERE {condition});
    PERFORM pg_sleep(0.01); END LOOP; END $$;"

private def pauseWriter (tx : Transaction) (pause : IO.Ref Bool) : Transaction := fun sql ro => do
  let wait := waitFor "NOT granted AND pg_backend_pid() = ANY(pg_blocking_pids(pid))"
  tx (if ← pause.get then sql ++ ";" ++ wait else sql) ro

-- Keep a real grant uncommitted until closeIdle is blocked on this writer.
-- A decision using the waiting statement's snapshot would miss the grant.
private def blockedClose (tx : Transaction) (c : Config) (ledger : Ledger) : IO Unit := do
  let pause ← IO.mkRef false
  let writer := pauseWriter tx pause
  let pool ← ResourceReservedPostgres.reopen writer c.pool c.limits c.history
  let key : Key := ⟨4, 0⟩
  pool.authority.reserve key
  pause.set true
  let pending ← IO.asTask (prio := .dedicated) (grant pool key 4 19 none 0)
  discard <| tx (waitFor "relation = 'hydra_resource_reserved.slot_grants'::regclass
    AND database = (SELECT oid FROM pg_database WHERE datname = current_database())
    AND granted AND mode = 'RowExclusiveLock'") true
  let decision ← (ledger.closeIdle 19 3).toBaseIO
  IO.ofExcept (← IO.wait pending)
  check (!(← IO.ofExcept decision)) "stale snapshot closed a gate on committed work"
  pause.set false
  check (← pool.authority.release key 0) "lost competing hold"

def recover (tx : Transaction) (file : System.FilePath) : IO Unit := do
  let c := config (← IO.FS.readFile file)
  let pool ← ResourceReservedPostgres.reopen tx c.pool c.limits c.history
  let next ← IO.ofExcept (WorkerInstance.parse "new-A")
  let pause ← IO.mkRef false
  let original ← openLedger (pauseWriter tx pause) c
  check ((← observeRoute tx c 19 (route c)) == some next) "lost worker history across restart"
  demand original true (some next) 2
  reject (openLedger tx {c with scope := String.ofList (List.replicate 64 'b')}) "changed deployment"
  reject (openLedger tx {c with history := c.history ++ c.history}) "accepted padded UUID"
  reject (openLedger tx {c with history := String.ofList (List.replicate 32 '0')}) "wrong UUID"
  reject (openLedger tx {c with claimants := #[19]}) "abandoned a claimant"
  reject (openLedger tx {c with limits := #[⟨"cpu", 3⟩]}) "changed resource binding"
  reject (original.reopen 99 next) "unconfigured claimant"
  demand original true (some next) 2
  check (← pool.authority.release ⟨2, 0⟩ 0) "lost superseded assignment"
  demand original false (some next) 2
  -- Commit and release a whole grant between observe and close.
  let competing : Provider := {
    observe := fun _ => do
      one pool ⟨3, 0⟩
      return ⟨"3", true, some next⟩
    set := fun _ _ _ => throw (IO.userError "stale decision reached the provider")
  }
  let (_, result) ← reconcile original competing 0 (pure 0) ⟨19, false⟩ none
  check (result == .raced) "missed grant and release"
  demand original false (some next) 3
  blockedClose tx c original
  demand original false (some next) 4
  -- An observation waiting behind closure must not publish the old UID.
  pause.set true
  let closing ← IO.asTask (prio := .dedicated) (original.closeIdle 19 4)
  discard <| tx (waitFor "relation = 'hydra_resource_reserved.warm_workers'::regclass
    AND database = (SELECT oid FROM pg_database WHERE datname = current_database())
    AND granted AND mode = 'RowExclusiveLock'") true
  let seen ← (observeRoute tx c 19 (route c)).toBaseIO
  check (← IO.ofExcept (← IO.wait closing)) "failed a fresh close"
  check (← IO.ofExcept seen).isNone "observed a stale UID after closure"
  pause.set false
  demand original false none 4
  -- Delay the enrollment transaction after its epoch sample until a
  -- competing scaler has both acquired the epoch and changed a gate.
  let winner ← IO.mkRef (none : Option Ledger)
  let sample ← IO.mkRef true
  let delayed : Transaction := fun sql ro => do
    if ← sample.get then sample.set false
    else
      let active ← openLedger tx c
      one pool ⟨5, 0⟩
      active.reopen 19 next
      winner.set (some active)
    tx sql ro
  reject (openLedger delayed c) "late enrollment displaced the current owner"
  let some active ← winner.get | throw (IO.userError "competing owner failed")
  demand active false (some next) 5
  -- A worker endpoint cannot silently change the mode of a live scaler.
  discard <| tx "CREATE TABLE hydra_resource_reserved.launches (unexpected boolean)" false
  reject (active.closeIdle 19 5) "accepted a managed launch schema on the ordinary pool"
  discard <| tx "DROP TABLE hydra_resource_reserved.launches" false
  reject (active.observe 19) "reused epoch after failed gate transaction"
  let restored ← openLedger tx c
  demand restored false (some next) 5
  discard <| tx "DELETE FROM hydra_resource_reserved.warm_workers WHERE claimant = 20" false
  reject (restored.observe 19) "accepted incomplete roster"
  reject (openLedger tx c) "silently recreated missing gate"

private def waitWriter (tx : Transaction) (table : String) : IO Unit := do
  discard <| tx (waitFor s!"relation = 'hydra_resource_reserved.{table}'::regclass
    AND database = (SELECT oid FROM pg_database WHERE datname = current_database())
    AND granted AND mode = 'RowExclusiveLock'") true

private def key : Key := ⟨41, 0⟩

private def assignment : IO (GrantRecovery.Dispatch UInt64 UInt64 String) := do
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"work", #[⟨"gpu", 0⟩]⟩)
  return ⟨1, 19, 0, descriptor⟩

private def transactionGuard (op : IO α) : IO Unit := do
  let .error e ← op.toBaseIO | throw (IO.userError "released a live permission")
  unless e.toString.contains "slot settlement requires exact launch closure" do throw e

private def occurrence : Hydra.Agent.Recovery.ExecutionIdentity := ⟨"boundary", "1"⟩

-- Keep one epoch and one directory revision while an admitted instance
-- changes under the pool lock. A separately sampled actor is insufficient.
private def refreshRoute (tx : Transaction) (c : Config) (prior : Managed.Intake.Owner)
    (original : WorkerInstance) : IO Unit := do
  let id : Hydra.Controller.ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
  let role := Hydra.Controller.ExecutorDirectory.Role.realization 19
  let address : Hydra.Controller.ExecutorDirectory.Address := ⟨"127.0.0.1", 20070⟩
  let pause ← IO.mkRef false
  let ordered : Transaction := fun sql ro =>
    if sql.contains "UPDATE hydra_resource_reserved.warm_workers" then pauseWriter tx pause sql ro
    else tx sql ro
  let owner ← Managed.Intake.acquire ordered c
  let directory ← Hydra.Controller.ExecutorDirectory.Postgres.openWith owner.ordered id
  let refresh := Managed.refresh owner.ordered c 19
  let unchanged := fun n actor => do
    let view ← directory.read
    check (view.revision role == n && (view.lookup role).any fun e =>
      !e.draining && e.route == address && e.worker == actor) "unexpected refreshed route"
  reject (refresh 1 original address) "closed gate confirmed the matching directory entry"
  let sampled ← IO.ofExcept (WorkerInstance.parse "sampled-host")
  let current ← IO.ofExcept (WorkerInstance.parse "current-host")
  owner.ledger.reopen 19 sampled
  check ((← Managed.admitted tx c 19) == some sampled) "missing sampled worker"
  unchanged 1 original
  pause.set true
  let replacement ← IO.asTask (prio := .dedicated) (owner.ledger.reopen 19 current)
  waitWriter tx "warm_workers"
  let delayed ← (refresh 1 sampled address).toBaseIO
  IO.ofExcept (← IO.wait replacement)
  let .error denied := delayed | throw (IO.userError "registered a superseded worker")
  check (denied.toString.contains "managed supervisor instance is not admitted") denied.toString
  unchanged 1 original
  reject (refresh 1 original address) "matching directory actor bypassed the live gate"
  reject (Managed.refresh prior.ordered c 19 1 current address) "superseded epoch refreshed a route"
  let crossed := {c with limits := #[⟨"cpu", 3⟩, ⟨"gpu", 0⟩]}
  let .error mismatch ← (Managed.refresh tx crossed 19 1 current address).toBaseIO
    | throw (IO.userError "wrong native pool refreshed a route with matching wire pins")
  check (mismatch.toString.contains "missing or changed named pool") mismatch.toString
  check (!(← refresh 1 current {address with port := 20071}) &&
    !(← refresh 1 current {address with host := "127.0.0.2"})) "changed the fixed Service address"
  unchanged 1 original
  let hidden : Transaction := fun sql ro => do
    let answer ← owner.ordered sql ro
    if answer == "t" then throw (IO.userError "lost directory refresh reply")
    return answer
  let .error lost ← (Managed.refresh hidden c 19 1 current address).toBaseIO
    | throw (IO.userError "missing lost refresh reply")
  check (lost.toString == "lost directory refresh reply") lost.toString
  unchanged 2 current
  check (!(← refresh 1 current address) && (← Managed.refresh tx c 19 2 current address)) "wrong retry revision"
  unchanged 2 current
  check ((← owner.read 19).actor.isNone) "directory refresh authorized intake"
  check ((← directory.update id role 2 .drain) && !(← refresh 3 current address)) "revived drained role"
  check ((← directory.update id role 3 .withdraw) && !(← refresh 4 current address) &&
    !(← refresh 0 current address)) "revived withdrawn role"
  let retired ← directory.read
  check (retired.revision role == 4 && (retired.lookup role).isNone) "lost withdrawal tombstone"

-- Lock both writers in each order. Neither a queue observation nor the
-- loss of a commit response can decide whether admission took effect.
private def rejectPlain (tx : Transaction) (c : Config) : IO Unit := do
  let epoch := tx "SELECT epoch FROM hydra_resource_reserved.warm_fleet" true
  let before ← epoch
  let storage := Managed.storage tx c
  reject storage.inspect "plain inspection accepted a controlled installation"
  reject storage.openScaler "plain controller replaced the intake owner"
  reject (Managed.openLedger tx c) "plain ledger displaced the intake owner"
  check ((← epoch) == before) "incompatible scaler advanced the epoch"

def managedIntake (tx : Transaction) : IO Unit := do
  let c ← Managed.Intake.provision tx (config "")
  rejectPlain tx c
  reject (Managed.Intake.provision tx (config "")) "adopted an existing installation"
  let raw ← Managed.reopen tx c 19
  let actor ← IO.ofExcept (WorkerInstance.parse "host-A")
  let wrong ← IO.ofExcept (WorkerInstance.parse "other")
  let pause ← IO.mkRef false
  let lose ← IO.mkRef false
  let writer : Transaction := fun sql ro => do
    -- An already submitted directory withdrawal is delayed in the
    -- backend, before it reaches even the enclosing epoch comparison.
    let delay := if sql.contains "worker = NULL, host = NULL" then "
      SET LOCAL statement_timeout = '15s';
      DO $$ BEGIN
        PERFORM pg_advisory_xact_lock(19573);
        WHILE NOT (SELECT is_called FROM public.resume_withdrawal) LOOP
          PERFORM pg_sleep(0.01);
        END LOOP;
      END $$;" else ""
    let answer ← pauseWriter tx pause (delay ++ sql) ro
    if ← lose.get then throw (IO.userError "lost committed intake reply")
    return answer
  let owner ← Managed.Intake.acquire writer c
  let publish := owner.publish 19
  let read := owner.read 19
  check ((← read) == ⟨0, none⟩ && !(← publish 0 (some actor))) "enabled a closed gate"
  owner.ledger.reopen 19 actor
  check ((← read) == ⟨1, none⟩ && !(← publish 1 (some wrong))) "enabled the wrong actor"
  check (← publish 1 (some actor)) "failed to enable admission"
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"work", #[⟨"cpu", 1⟩]⟩)
  let request : GrantRecovery.Request UInt64 String := ⟨19, none, descriptor⟩
  let second : Key := ⟨42, 0⟩
  raw.store.reserve key
  raw.store.reserve second
  let refused := fun (attempt : IO Hydra.ReservedGrant.Result) => do
    let .error cause ← attempt.toBaseIO | throw (IO.userError "unguarded grant succeeded")
    check (cause.toString.contains "missing or stale warm intake comparison") cause.toString
  refused (raw.store.grant second 1 request)
  let (first, _) ← Managed.Intake.attach writer c 19
  -- Grant first. Lose the response after COMMIT while suspension waits.
  pause.set true
  lose.set true
  let grant ← IO.asTask (prio := .dedicated) (first.grant key 1 request)
  waitWriter tx "slot_grants"
  -- pauseWriter has already appended the barrier. The other transaction
  -- must run on an independent connection without inheriting its fault.
  pause.set false
  let .error lost ← (publish 2 none).toBaseIO | throw (IO.userError "expected lost suspension reply")
  check (lost.toString.contains "lost committed intake reply") lost.toString
  let .error missing ← IO.wait grant | throw (IO.userError "expected lost grant reply")
  check (missing.toString.contains "lost committed intake reply") missing.toString
  lose.set false
  check ((← read) == ⟨3, none⟩ && !(← publish 2 (some actor))) "stale revision after lost reply"
  demand owner.ledger true (some actor) 1
  check (!(← owner.ledger.closeIdle 19 1)) "closed a charged gate"
  let (suspended, capacity) ← Managed.Intake.attach tx c 19
  let .grant (.recorded (.granted 0)) ← suspended.grant key 1 request
    | throw (IO.userError "could not replay the exact original receipt")
  check ((← capacity).contains ⟨"cpu", 2, 1⟩ &&
    (← suspended.held) == #[(key, 0)]) "missing spare capacity or changed charge"
  refused (first.grant second 1 request)
  refused (suspended.grant second 1 request)
  refused (first.grant key 2 {request with expected := some 0})
  check (← publish 3 (some actor)) "failed to resume the same actor"
  refused (first.grant second 1 request)
  refused (suspended.grant second 1 request)
  -- Suspension first. The old grant waits on the same pool row and must
  -- see the committed suspension after waking up.
  let (before, _) ← Managed.Intake.attach tx c 19
  pause.set true
  let suspend ← IO.asTask (prio := .dedicated) (publish 4 none)
  waitWriter tx "warm_intake"
  refused (before.grant second 1 request)
  check (← IO.ofExcept (← IO.wait suspend)) "suspension lost the comparison"
  pause.set false
  check ((← read) == ⟨5, none⟩ && (← raw.store.lookupGrantReceipt second 1 request).isNone &&
    (← raw.store.held) == #[(key, 0)]) "waiting grant changed the original charge"
  check (← publish 5 (some actor)) "failed to reactivate"
  let (delayed, _) ← Managed.Intake.attach tx c 19
  let id : Hydra.Controller.ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
  let role := Hydra.Controller.ExecutorDirectory.Role.realization 19
  Hydra.Controller.ExecutorDirectory.Postgres.provision tx id
  let prior ← Hydra.Controller.ExecutorDirectory.Postgres.openWith owner.ordered id
  reject (Managed.refresh owner.ordered c 19 0 wrong ⟨"127.0.0.1", 20070⟩) "enrolled an unadmitted worker"
  check (← Managed.refresh owner.ordered c 19 0 actor ⟨"127.0.0.1", 20070⟩) "missing host route"
  discard <| tx "CREATE SEQUENCE public.resume_withdrawal" false
  let old ← IO.asTask (prio := .dedicated) (prior.update id role 1 .withdraw)
  let successor ← try
    discard <| tx (waitFor "locktype = 'advisory' AND objid = 19573 AND granted
      AND database = (SELECT oid FROM pg_database WHERE datname = current_database())") true
    let next ← Managed.Intake.acquire tx c
    let active ← Hydra.Controller.ExecutorDirectory.Postgres.openWith next.ordered id
    check ((← active.read).revision role == 1) "handoff advanced the directory"
    pure next
  finally
    discard <| tx "SELECT nextval('public.resume_withdrawal')" false
  let .error stale ← IO.wait old | throw (IO.userError "prior epoch withdrew the unchanged route")
  check (stale.toString.contains "missing, changed or superseded warm fleet") stale.toString
  let active ← Hydra.Controller.ExecutorDirectory.Postgres.openWith successor.ordered id
  let freshRoute ← active.read
  check (freshRoute.revision role == 1 && (freshRoute.lookup role).any fun e =>
    !e.draining && e.worker == actor && e.route == ⟨"127.0.0.1", 20070⟩) "lost original route on handoff"
  reject (publish 6 none) "superseded owner suspended the current worker"
  refused (delayed.grant second 1 request)
  check ((← successor.read 19) == ⟨6, some actor⟩) "lost intake policy across owner handoff"
  let (fresh, _) ← Managed.Intake.attach tx c 19
  let .grant (.recorded (.granted 0)) ← fresh.grant second 1 request
    | throw (IO.userError "replacement failed to recover the pending call")
  demand successor.ledger true (some actor) 2
  let d : GrantRecovery.Dispatch UInt64 UInt64 String := ⟨1, 19, 0, descriptor⟩
  for id in [key, second] do
    check ((← raw.journal.retire id d) == .unused && (← raw.store.release id 0) &&
      !(← raw.store.release id 0)) "lost or duplicated unused settlement"
  check (← successor.ledger.closeIdle 19 2) "could not close settled gate"
  check ((← successor.read 19) == ⟨7, none⟩) "gate closure retained the previous authorization"
  refreshRoute tx c successor actor

-- The operator fences external effects before each explicit transfer.
-- The original listener and its execution directory remain in custody.
def managedLease (tx : Transaction) (dir : System.FilePath) : IO Unit := do
  let label := fun ch => String.ofList (List.replicate 64 ch)
  let a := label 'e'
  let b := label 'f'
  let base := {config "" with claimants := #[19]}
  let (c, first) ← Managed.Intake.Lease.provision tx base (label 'd') a
  reject (Managed.Intake.Lease.provision tx base (label 'd') a) "reinstalled a leased fleet"
  rejectPlain tx c
  reject (Managed.Intake.acquire tx c) "unstamped intake owner enrolled"
  for other in [{first with installation := b}, {first with history := b},
      {first with holder := b}, {first with claimant := 20}, first.next a] do
    reject (Managed.Intake.Lease.acquire tx c other) "wrong lease enrolled"
    reject (Managed.Intake.Lease.attach tx c other) "wrong lease attached"
  let original ← Managed.Intake.Lease.acquire tx c first
  let worker ← IO.ofExcept (WorkerInstance.parse "worker-A")
  let foreign ← IO.ofExcept (WorkerInstance.parse "worker-B")
  let id : Hydra.Controller.ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
  let role := Hydra.Controller.ExecutorDirectory.Role.realization 19
  Hydra.Controller.ExecutorDirectory.Postgres.provision tx id
  let directory ← Hydra.Controller.ExecutorDirectory.Postgres.openWith original.ordered id
  check (← directory.update id role 0 (.register worker ⟨"127.0.0.1", 20070⟩)) "missing initial route"
  original.ledger.reopen 19 worker
  check (← original.publish 19 1 (some worker)) "initial publication failed"
  let raw ← Managed.reopen tx c 19
  let some journal := raw.journal.managed | throw (IO.userError "missing leased journal")
  let scope ← Boundary.openNew dir
  scope.pinLedger raw.store.lineage
  let d ← assignment
  let request : GrantRecovery.Request UInt64 String := ⟨19, none, d.descriptor⟩
  let second : Key := ⟨42, 0⟩
  raw.store.reserve key
  raw.store.reserve second
  let (legacy, _) ← Managed.Intake.attach tx c 19
  let .error denied ← (legacy.grant second 1 request).toBaseIO
    | throw (IO.userError "unstamped grant won")
  check (denied.toString.contains "missing or stale managed holder term") denied.toString
  let pause ← IO.mkRef false
  let (old, _) ← Managed.Intake.Lease.attach (pauseWriter tx pause) c first
  -- An earlier winning grant remains held across a lost transfer receipt.
  pause.set true
  let grant ← IO.asTask (prio := .dedicated) (old.grant key 1 request)
  waitWriter tx "slot_grants"
  pause.set false
  let lose : Transaction := fun sql ro => do
    discard <| tx sql ro
    throw (IO.userError "lost transfer response")
  let .error lost ← (Managed.Intake.Lease.transfer lose c first b).toBaseIO
    | throw (IO.userError "unexpected transfer receipt")
  check (lost.toString.contains "lost transfer response") lost.toString
  let .grant (.recorded (.granted 0)) ← IO.ofExcept (← IO.wait grant)
    | throw (IO.userError "missing original grant")
  check ((← Managed.Intake.Lease.confirmed tx c first b) &&
    !(← Managed.Intake.Lease.confirmed tx c first a) &&
    !(← Managed.Intake.Lease.confirmed tx c {first with holder := b} b))
    "failed to match the exact lost receipt"
  reject (Managed.Intake.Lease.transfer tx c first a) "changed delayed transfer succeeded"
  reject (directory.update id role 1 .withdraw) "prior owner withdrew the unchanged directory"
  reject (original.publish 19 3 (some worker)) "prior owner changed intake"
  let next := first.next b
  let owner ← Managed.Intake.Lease.acquire tx c next
  demand owner.ledger true (some worker) 1
  check ((← owner.read 19) == ⟨3, none⟩) "transfer kept intake enabled"
  reject (owner.ledger.reopen 19 foreign) "rebound an unclaimed held grant"
  let .grant (.recorded (.granted 0)) ← old.grant key 1 request
    | throw (IO.userError "term change prevented historical replay")
  let binding : Binding := ⟨key, d⟩
  let occurrence := scope.identity binding
  check ((← raw.claimAt (route c) worker key d occurrence) == .acquired) "preclaim charge lost"
  check (← owner.publish 19 3 (some worker)) "successor admission refused"
  let (during, _) ← Managed.Intake.Lease.attach tx c next
  let entered ← IO.Promise.new (α := Unit)
  let finish ← IO.Promise.new (α := Unit)
  let action ← IO.asTask (prio := .dedicated) <| scope.run binding do
    entered.resolve ()
    IO.wait finish.result!
  let latest ← try
    IO.wait entered.result!
    -- Transfer first. A delayed grant must fail after the pool lock wakes.
    pause.set true
    let moving ← IO.asTask (prio := .dedicated)
      (Managed.Intake.Lease.transfer (pauseWriter tx pause) c next a)
    waitWriter tx "warm_lease"
    reject (during.grant second 1 request) "waiting grant ignored handoff"
    let fresh ← IO.ofExcept (← IO.wait moving)
    pause.set false
    check (fresh == next.next a && !(← Managed.Intake.Lease.confirmed tx c first b))
      "superseded handoff still current"
    reject (Managed.Intake.Lease.acquire tx c first) "old candidate regained authority"
    let active ← Managed.Intake.Lease.acquire tx c fresh
    check ((← active.read 19) == ⟨5, none⟩) "live handoff left intake open"
    demand active.ledger true (some worker) 1
    let routes ← Hydra.Controller.ExecutorDirectory.Postgres.openWith active.ordered id
    let snapshot ← routes.read
    check (snapshot.revision role == 1 && (snapshot.lookup role).any (·.worker == worker))
      "lost serving route"
    check ((← raw.readLaunchableAt (route c) worker key d occurrence).isSome &&
      (← raw.claimAt (route c) worker key d occurrence) == .alreadyClaimed &&
      (← raw.store.held) == #[(key, 0)] && (← raw.store.lookupGrantReceipt second 1 request).isNone)
      "lost the consumed permission or granted new work"
    check (← active.publish 19 5 (some worker)) "same-worker reactivation refused"
    reject (old.grant second 1 request) "A to B to A revived an old grant comparison"
    transactionGuard (raw.store.release key 0)
    check ((← scope.retire binding).isNone && !(← active.ledger.closeIdle 19 1))
      "retired while the action was live"
    pure fresh
  finally
    finish.resolve ()
  let some () ← IO.ofExcept (← IO.wait action) | throw (IO.userError "missing local join")
  let some quiet ← scope.retire binding | throw (IO.userError "missing exact join")
  check ((← raw.journal.retire key d) == .claimed && (← journal.recordQuiet key d quiet) &&
    (← raw.store.release key 0) && !(← raw.store.release key 0)) "lost or duplicated settlement"
  let (fresh, _) ← Managed.Intake.Lease.attach tx c latest
  let .grant (.recorded (.granted 0)) ← fresh.grant second 1 request
    | throw (IO.userError "current term failed to grant")
  check ((← raw.journal.retire second d) == .unused && (← raw.store.release second 0))
    "unused grant stayed charged"

  -- Interpose a same-holder transfer after authorization but before
  -- intake capture. The new intake stamp alone would now be current.
  let third : Key := ⟨43, 0⟩
  raw.store.reserve third
  let switched ← IO.mkRef false
  let interposed : Transaction := fun sql ro => do
    let answer ← tx sql ro
    if answer == "authorized" && !(← switched.get) then
      check (sql.contains "warm_lease") "unexpected authorization point"
      switched.set true
      let installed ← Managed.Intake.Lease.transfer tx c latest latest.holder
      let supervisor ← Managed.Intake.Lease.acquire tx c installed
      check (← supervisor.publish 19 (← supervisor.read 19).revision (some worker)) "failed to restore intake"
    return answer
  let (stale, _) ← Managed.Intake.Lease.attach interposed c latest
  check ((← switched.get) && (← Managed.Intake.Lease.confirmed tx c latest latest.holder))
    "missed the same-holder transfer"
  let .error err ← (stale.grant third 1 request).toBaseIO
    | throw (IO.userError "fresh intake stamp allowed a stale term to win")
  check (err.toString.contains "missing or stale managed holder term") err.toString
  let (replacement, _) ← Managed.Intake.Lease.attach tx c (latest.next latest.holder)
  let .grant (.recorded (.granted 0)) ← replacement.grant third 1 request
    | throw (IO.userError "same-holder replacement failed to grant")
  check ((← raw.journal.retire third d) == .unused && (← raw.store.release third 0))
    "same-holder unused grant stayed charged"

-- Retry a transient provider fault on the same handle. An uncertain
-- activation must instead escape the continuous lane without reacquisition.
private def runScaler (tx : Transaction) (c : Config) (actor : WorkerInstance) : IO Unit := do
  let reversed := { c with claimants := c.claimants.reverse }
  let storage := Managed.storage tx reversed
  let before ← storage.inspect
  check (before.map Prod.fst == reversed.claimants) "inspection lost the requested order"
  let changed := Managed.storage tx { c with wireHistory := c.scope }
  reject changed.inspect "inspected a different worker history"
  reject changed.openScaler "acquired a different worker history"
  check ((← storage.inspect) == before) "inspection or failed binding changed the fleet"
  let fail : Transaction := fun sql ro => do
    let result ← tx sql ro
    if sql.contains "SET instance = decode" then throw (IO.userError "lost activation reply")
    return result
  let owner ← (Managed.storage fail c).openScaler
  let observations ← IO.mkRef 0
  let provider : Provider := {
    observe := fun _ => do
      let n ← observations.modifyGet fun i => (i, i + 1)
      if n == 0 then throw (IO.userError "transient provider fault")
      return ⟨toString n, true, some actor⟩
    set := fun _ _ _ => pure ()
  }
  let cold : Provider := {
    observe := fun _ => pure ⟨"1", false, none⟩
    set := fun _ _ _ => throw (IO.userError "scaled an idle worker")
  }
  let prepared : Prepared := ⟨"test", #[⟨⟨19, true⟩, "worker", provider, none⟩,
    ⟨⟨20, false⟩, "standby", cold, none⟩], fun _ => pure none⟩
  let task ← IO.asTask (prio := .dedicated) (prepared.run owner 1 50 1 false)
  for _ in [:500] do
    if ← IO.hasFinished task then break
    IO.sleep 10
  IO.cancel task
  let .error error ← IO.wait task | throw (IO.userError "uncertain scaler kept polling")
  check (error.toString.contains "replace the scaler" && (← observations.get) == 3)
    "wrong boundary between transient and fatal failures"
  reject owner.checkUsable "unconfirmed activation left a usable scaler"
  let snapshot ← storage.inspect
  check (snapshot == #[(20, owner.epoch, ⟨false, none, 0⟩), (19, owner.epoch, ⟨false, some actor, 0⟩)])
    "unexpected automatic takeover or lost gate"
  let replacement ← storage.openScaler
  check (replacement.epoch == owner.epoch + 1 && (← replacement.ledger.closeIdle 19 0))
    "fresh controller could not close the retained activation"

-- Delay the exact gate transaction before it reaches PostgreSQL. A close
-- under the same epoch would let the delayed activation undo that close.
private def uncertainGate (tx : Transaction) (c : Config) (actor : WorkerInstance) : IO Unit := do
  let delay ← IO.mkRef false
  let pending ← IO.mkRef ""
  let calls ← IO.mkRef 0
  let writer : Transaction := fun sql ro => do
    calls.modify (· + 1)
    if ← delay.get then
      delay.set false
      pending.set sql
      throw (IO.userError "missing transaction reply")
    tx sql ro
  let first ← Managed.openLedger writer c
  delay.set true
  reject (first.observe 19) "observation reply arrived"
  demand first false none 0
  delay.set true
  reject (first.reopen 19 actor) "activation reply arrived"
  let before ← calls.get
  reject (first.closeIdle 19 0) "closed behind a delayed activation in the same epoch"
  reject (first.observe 20) "another lane used the uncertain epoch"
  reject (first.reopen 20 actor) "another lane mutated the uncertain epoch"
  check ((← calls.get) == before) "invalidated handle still dispatched SQL"
  let fresh ← Managed.openLedger tx c
  check (← fresh.closeIdle 19 0) "replacement could not close"
  let delayed ← pending.get
  check (delayed.contains "SET instance = decode") "wrong delayed statement"
  reject (tx delayed false) "old activation overtook the replacement close"
  demand fresh false none 0
  -- A committed close with a malformed reply is uncertain too.
  let corrupt ← IO.mkRef false
  let other ← Managed.openLedger (fun sql ro => do
    let result ← tx sql ro
    if ← corrupt.get then return "2"
    return result) c
  other.reopen 19 actor
  corrupt.set true
  reject (other.closeIdle 19 0) "accepted impossible gate count"
  corrupt.set false
  reject (other.reopen 19 actor) "reused epoch after malformed closure reply"
  demand (← Managed.openLedger tx c) false none 0

def managedSeed (tx generic : Transaction) (file : System.FilePath) : IO Unit := do
  let base := config ""
  let c ← Managed.provision tx base
  IO.FS.writeFile file c.history
  reject (Managed.provision tx base) "reinstalled the fleet"
  reject (ResourceReservedPostgres.openWith tx c.pool c.limits) "installed ordinary mode"
  reject (ResourceReservedPostgres.Launch.openWith tx c.pool c.limits) "installed generic managed mode"
  reject (ResourceReservedPostgres.reopen tx c.pool c.limits c.history) "ordinary settlement bypass"
  reject (openLedger tx c) "ordinary scaler enrolled"
  let legacy ← ResourceReservedPostgres.Launch.openWith generic c.pool c.limits
  reject (Managed.provision generic base) "adopted an existing managed pool"
  let d ← assignment
  let request : GrantRecovery.Request UInt64 String := ⟨19, none, d.descriptor⟩
  legacy.store.reserve key
  discard <| legacy.store.grant key 1 request
  let some control := legacy.journal.managed | throw (IO.userError "missing generic managed journal")
  check ((← control.claim key d occurrence) == .acquired) "generic claim regression"
  check ((← tx "SELECT count(*) FROM pg_proc WHERE pronamespace = 'hydra_resource_reserved'::regnamespace
    AND proname = 'claim_launch'" true) == "0") "ungated claim function installed"
  let a ← IO.ofExcept (WorkerInstance.parse "actor-A")
  let b ← IO.ofExcept (WorkerInstance.parse "actor-B")
  runScaler tx c a
  uncertainGate tx c a
  let pool ← Managed.reopen tx c 19
  let boundary ← Boundary.openNew (file.withExtension "boundary")
  boundary.pinLedger pool.store.lineage
  let occurrence := boundary.identity ⟨key, d⟩
  let some journal := pool.journal.managed | throw (IO.userError "missing managed journal")
  let pause ← IO.mkRef false
  let writer := pauseWriter tx pause
  let ledger ← Managed.openLedger writer c
  pool.store.reserve key
  reject (pool.store.grant key 1 {request with claimant := 99}) "unrostered grant"
  discard <| pool.store.grant key 1 request
  let handle : Hydra.Agent.Control.DispatchHandle := ⟨key, d⟩
  let claim := fun uid => pool.admission.claimAt (route c) uid handle occurrence
  let launchable := pool.admission.readLaunchableAt (route c)
  check ((← claim a) == .refused) "closed gate granted permission"
  ledger.reopen 19 a
  check (← launchable a handle occurrence).isNone "unconsumed permission looked launchable"
  check ((← journal.claim key d occurrence) == .refused) "generic managed claim bypass"
  check ((← pool.journal.claim key d) == .refused) "direct claim bypass"
  reject (pool.claimAt {route c with claimant := 20} a key d occurrence) "crossed worker route"
  reject (pool.claimAt (route c) a key {d with claimant := 20} occurrence) "crossed dispatch"
  reject (Managed.reopen tx {c with wireHistory := c.scope} 19) "crossed worker history"
  check ((← pool.claimAt (route c) a key {d with descriptor := "wrong"} occurrence) == .refused)
    "crossed descriptor"
  -- Replacement first. The waiting comparison must see B, not A.
  pause.set true
  let moving ← IO.asTask (prio := .dedicated) (ledger.reopen 19 b)
  waitWriter tx "warm_workers"
  let stale ← (claim a).toBaseIO
  IO.ofExcept (← IO.wait moving)
  pause.set false
  check ((← IO.ofExcept stale) == .refused && (← pool.journal.read key d) == .unrecorded)
    "stale executor consumed permission"
  -- Claim first. A waiting replacement cannot change the gate while
  -- the original launch could still enter without a retained receipt.
  let lose : Transaction := fun sql ro => do
    let result ← writer sql ro
    if result == Hydra.Sql.encodeBlob b.text.toUTF8 then throw (IO.userError "lost actor-B insertion reply")
    return result
  let claiming ← Managed.reopen lose c 19
  let other ← Managed.openLedger tx c
  pause.set true
  let taking ← IO.asTask (prio := .dedicated) (claiming.claimAt (route c) b key d occurrence)
  waitWriter tx "launches"
  let replaced ← (other.reopen 19 a).toBaseIO
  let .error lost ← IO.wait taking | throw (IO.userError "claim reply reached caller")
  check (lost.toString.contains "lost actor-B insertion reply") "wrong insertion result"
  let .error blocked := replaced | throw (IO.userError "changed gate over an uncertain claim")
  check (blocked.toString.contains "unconfirmed warm gate activation") "unexpected rebind refusal"
  demand other true (some b) 1
  check (← launchable b handle occurrence).isSome "current worker lost its retained admission"
  check (← launchable a handle occurrence).isNone "another instance recovered an entry observation"
  check (← launchable b {handle with dispatch := {d with descriptor := "other"}} occurrence).isNone
    "crossed descriptor recovered an entry observation"
  check (← launchable b {handle with dispatch := {d with assignment := 1}} occurrence).isNone
    "crossed assignment recovered an entry observation"
  check (← launchable b {handle with key := ⟨key.request, key.generation + 1⟩} occurrence).isNone
    "crossed generation recovered an entry observation"
  check (← launchable b handle {occurrence with occurrence := "other"}).isNone
    "crossed occurrence recovered an entry observation"
  reject (pool.admission.readLaunchableAt {route c with scope := c.wireHistory} b handle occurrence)
    "crossed route received an entry observation"
  check ((← claim a) == .alreadyClaimed) "gave replacement a second launch"
  check ((← claim b) == .alreadyClaimed) "gave original worker a second launch"
  other.reopen 19 b
  demand other true (some b) 1
  transactionGuard (pool.store.release key 0)
  transactionGuard (tx "UPDATE hydra_resource_reserved.slot_grants SET held = false" false)
  check (!(← other.closeIdle 19 1)) "closed on a claimed zero-unit grant"
  -- Recreate a gate from an earlier implementation that had already
  -- replaced B without collecting the retained closure first.
  let old ← IO.ofExcept (WorkerInstance.parse "legacy-current")
  discard <| tx s!"UPDATE hydra_resource_reserved.warm_workers
    SET instance = decode('{Hydra.Sql.encodeBlob old.text.toUTF8}', 'hex') WHERE claimant = 19" false
  other.reopen 19 old
  check (← launchable b handle occurrence).isNone "superseded worker recovered a launchable occurrence"
  check (← launchable old handle occurrence).isNone "current worker inherited an older worker's occurrence"
  reject (other.reopen 19 a) "checked only the current UID instead of older retained claims"
  demand other true (some old) 1

def managedRecover (tx : Transaction) (file : System.FilePath) : IO Unit := do
  let c := config (← IO.FS.readFile file)
  let pool ← Managed.reopen tx c 19
  let some journal := pool.journal.managed | throw (IO.userError "missing journal")
  let ledger ← Managed.openLedger tx c
  let scope ← Boundary.reopen (file.withExtension "boundary")
  let some lineage := pool.store.lineage | throw (IO.userError "missing managed lineage")
  scope.requireLedger (some (lineage.domain, lineage.identity))
  let a ← IO.ofExcept (WorkerInstance.parse "actor-A")
  let b ← IO.ofExcept (WorkerInstance.parse "actor-B")
  let older ← IO.ofExcept (WorkerInstance.parse "legacy-current")
  let d ← assignment
  let binding : Binding := ⟨key, d⟩
  let original := scope.identity binding
  demand ledger true (some older) 1
  check ((← pool.readInstance key d original) == some b) "claimant lifetime changed on replacement"
  check (← pool.admission.readLaunchableAt (route c) b ⟨key, d⟩ original).isNone
    "old retained admission became launchable after restart"
  check (← pool.readInstance key d {original with occurrence := "different"}).isNone "crossed occurrence"
  let some retained ← journal.read key d | throw (IO.userError "lost permission")
  check (retained.identity == original && retained.quiescence.isNone) "lost execution identity"
  let successor := {d with operation := 2, assignment := 1}
  discard <| pool.store.grant key 2 ⟨19, some 0, d.descriptor⟩
  check ((← pool.journal.retire key successor) == .unused) "lost unused tombstone"
  check ((← pool.claimAt (route c) a key successor (scope.identity ⟨key, successor⟩)) == .refused)
    "claimed after unused retirement"
  check (← pool.store.release key 1) "unused release failed"
  check ((← pool.journal.retire key d) == .claimed) "lost prior claim at retirement"
  transactionGuard (pool.store.release key 0)
  reject (ledger.reopen 19 a) "retirement without quiescence changed the gate"
  check (!(← ledger.closeIdle 19 2)) "closed on superseded charge"

  let some prevented ← scope.retire binding | throw (IO.userError "missing local launch prevention")
  check (← journal.recordQuiet key d prevented) "missing exact prevention evidence"
  ledger.reopen 19 a
  demand ledger true (some a) 2
  let delayed : Option Unit ← scope.run binding (throw (IO.userError "delayed original executor entered"))
  check delayed.isNone "prevention allowed delayed entry"
  check (← pool.store.release key 0) "claimed settlement failed"
  check (!(← pool.store.release key 0)) "released twice"

  let fresh : Key := ⟨42, 0⟩
  let freshBinding : Binding := ⟨fresh, d⟩
  let freshIdentity := scope.identity freshBinding
  pool.store.reserve fresh
  discard <| pool.store.grant fresh 1 ⟨19, none, d.descriptor⟩
  check ((← pool.claimAt (route c) b fresh d freshIdentity) == .refused)
    "obsolete UID acquired a fresh claim after replacement"
  check ((← pool.claimAt (route c) a fresh d freshIdentity) == .acquired) "fresh claim refused"
  check ((← pool.readInstance fresh d freshIdentity) == some a) "wrong lifetime on fresh claim"
  let readFresh := pool.admission.readLaunchableAt (route c) a ⟨fresh, d⟩ freshIdentity
  check (← readFresh).isSome "failed to observe the current retained admission"
  let sibling : Key := ⟨44, 0⟩
  let siblingBinding : Binding := ⟨sibling, d⟩
  let siblingIdentity := scope.identity siblingBinding
  pool.store.reserve sibling
  discard <| pool.store.grant sibling 1 ⟨19, none, d.descriptor⟩
  check ((← pool.claimAt (route c) a sibling d siblingIdentity) == .acquired) "sibling claim refused"
  check ((← pool.readInstance sibling d siblingIdentity) == some a) "sibling uses a different UID"
  let readSibling := pool.admission.readLaunchableAt (route c) a ⟨sibling, d⟩ siblingIdentity
  check (← readSibling).isSome "current sibling claim was unavailable"
  let .committed ← pool.store.resolve sibling d.claimant d.assignment .cancelled
    | throw (IO.userError "failed to cancel the sibling grant")
  check ((← readSibling).isNone && (← pool.readInstance sibling d siblingIdentity) == some a)
    "cancelled claim lost its history or still looked launchable"
  let some siblingQuiet ← scope.retire siblingBinding | throw (IO.userError "missing sibling prevention")
  check ((← pool.journal.retire sibling d) == .claimed && (← journal.recordQuiet sibling d siblingQuiet))
    "missing exact sibling closure"
  check (← pool.store.release sibling 0) "failed to release sibling hold"
  let entered ← IO.Promise.new (α := Unit)
  let release ← IO.Promise.new (α := Unit)
  let joined ← IO.asTask (prio := .dedicated) <| scope.run freshBinding do
    entered.resolve ()
    IO.wait release.result!
  try
    IO.wait entered.result!
    let pause ← IO.mkRef false
    let heldWriter ← Managed.reopen (pauseWriter tx pause) c 19
    pause.set true
    let retiring ← IO.asTask (prio := .dedicated) (heldWriter.journal.retire fresh d)
    waitWriter tx "launches"
    let observed ← readFresh
    check ((← IO.ofExcept (← IO.wait retiring)) == .claimed) "lost fresh claim before join"
    check observed.isNone "read waiting behind retirement saw an obsolete launch permission"
    check (← scope.retire freshBinding).isNone "unfinished execution supplied quiescence"
    check (!(← journal.recordQuiet fresh d siblingQuiet)) "recorded another occurrence as this UID's closure"
    reject (ledger.reopen 19 b) "changed gate while old executor still ran"
  finally
    release.resolve ()
  let some () ← IO.ofExcept (← IO.wait joined)
    | throw (IO.userError "missing joined local action")
  let some closed ← scope.retire freshBinding | throw (IO.userError "missing local join evidence")
  check (← journal.recordQuiet fresh d closed) "failed to retain exact joined evidence"
  ledger.reopen 19 b
  demand ledger true (some b) 4
  check (← pool.store.release fresh 0) "failed to release after rebind"
  check (← ledger.closeIdle 19 4) "drained fleet remained charged"
  discard <| tx "DELETE FROM hydra_resource_reserved.warm_workers WHERE claimant = 20" false
  reject (pool.store.reserve ⟨43, 0⟩) "live handle accepted incomplete fleet"
  reject (Managed.provision tx (config "")) "repaired incomplete fleet"

def managedSupervisor (tx : Transaction) (directory : System.FilePath) (interrupt : Bool) : IO Unit := do
  let c ← Managed.provision tx (config "")
  let gateFirst ← IO.mkRef false
  let maintenanceFirst ← IO.mkRef false
  let beforeRetirement ← IO.Promise.new (α := Unit)
  let allowRetirement ← IO.Promise.new (α := Unit)
  let pauseRetirement ← IO.mkRef false
  let cut ← IO.mkRef (0 : Nat)
  let delayed : Transaction := fun sql readOnly => do
    -- Same worker-visible failure on both sides of the writer boundary.
    if interrupt && !readOnly && sql.contains ".resolve_recoverable_request(101, 0, 19," then
      match ← cut.get with
      | 0 =>
        cut.set 1
        throw (IO.userError "unanswered supervisor proposal")
      | 1 =>
        let result ← tx sql false
        check (result == "committed") s!"expected first commit, got {result}"
        cut.set 2
        throw (IO.userError "unanswered supervisor proposal")
      | _ => pure ()
    -- Cut after route verification and before the SQL retirement.
    if sql.contains "SELECT g.request_id, g.generation, g.assignment, 'retired-unused'" then
      if ← pauseRetirement.get then
        beforeRetirement.resolve ()
        IO.wait allowRetirement.result!
      pauseWriter tx maintenanceFirst sql readOnly
    else tx sql readOnly
  let supervisorPool ← Managed.reopenScoped delayed c 19
  let controller ← Managed.reopen tx c 19
  let scaler ← Managed.openLedger (pauseWriter tx gateFirst) c
  let physical ← Boundary.openNew directory
  let workerInstance ← IO.ofExcept (WorkerInstance.parse "supervisor")
  let other ← IO.ofExcept (WorkerInstance.parse "other-instance")
  let successor ← IO.ofExcept (WorkerInstance.parse "successor-instance")
  let d ← assignment
  let handle : Hydra.Agent.Control.DispatchHandle := ⟨⟨101, 0⟩, d⟩
  let peer : Hydra.Agent.Control.DispatchHandle := ⟨⟨102, 0⟩, {d with claimant := 20}⟩
  let evidence := "joined fixture output".toUTF8
  let entered ← IO.Promise.new (α := Bool)
  let resume ← IO.Promise.new (α := Unit)
  let scope := physical.managed fun actual => do
    entered.resolve (actual == handle)
    IO.wait resume.result!
    return evidence
  let supervisor ← supervisorPool.openWorker workerInstance scope
  check (supervisor.worker.ledgerIdentity == some c.wireHistory) "worker lost its wire history"
  let .some native := controller.store.lineage | throw (IO.userError "missing native history")
  check (native.identity != c.wireHistory) "conflated native and wire histories"
  physical.requireLedger (some (native.domain, c.wireHistory))
  let reserve := fun (granted : Hydra.Agent.Control.DispatchHandle) => do
    controller.store.reserve granted.key
    let .grant (.recorded (.granted 0)) ← controller.store.grant granted.key d.operation
      ⟨granted.dispatch.claimant, none, d.descriptor⟩ | throw (IO.userError "missing held grant")
  reserve handle
  reserve peer
  reject (supervisor.worker.bind peer) "bound another claimant"
  check ((← supervisor.worker.bind handle) == .bound) "exact worker bind refused"
  scaler.reopen 19 other
  check ((← supervisor.worker.start handle) == .unavailable) "obsolete actor started work"
  check ((← controller.journal.read handle.key d) == .unrecorded) "refused Start consumed permission"
  scaler.reopen 19 workerInstance
  try
    check ((← supervisor.worker.start handle) == .started) "admitted actor did not start"
    check (← IO.wait entered.result!) "worker handed off a different dispatch"
    check ((← supervisor.worker.start handle) == .existing) "repeat Start did not observe the original task"
    check ((← controller.readInstance handle.key d (scope.identity handle)) == some workerInstance)
      "admission did not retain the executing instance"
    if assigned : handle.dispatch.claimant = (c.route 19).claimant then
      check (← (supervisorPool.admission.readLaunchable workerInstance ⟨handle, assigned⟩
        (scope.identity handle)).map Option.isSome) "the opened admission port could not read the claim"
    else throw (IO.userError "fixture dispatch did not match the opened claimant")
    check ((← supervisor.read handle.key) == .pending) "entry prematurely resolved the request"
    reject (scaler.reopen 19 other) "replaced the active executing instance"
  finally
    resume.resolve ()
  if interrupt then
    let classify := fun (report : Except IO.Error ByteArray) => pure (report.toOption.map
      (Evidenced.Decision.succeeded (Reference := ByteArray)))
    for expected in [1, 2] do
      let mut interrupted := false
      for _ in [:200] do
        match ← supervisor.worker.complete handle classify with
        | .proposed (.succeeded returned) (.error cause) =>
          check (returned == evidence && cause.toString.contains "unanswered supervisor proposal" &&
            (← cut.get) == expected) s!"wrong completion cut: {cause}"
          interrupted := true
          break
        | .noReply => IO.sleep 10
        | _ => throw (IO.userError "expected unanswered supervisor proposal")
      check interrupted "managed supervisor did not observe the completed action"
      -- Reopen through a separate, unmodified transaction before any retry.
      let fresh ← Managed.reopenScoped tx c 19
      let observer ← fresh.openWorker workerInstance scope
      let independent ← Managed.reopen tx c 19
      let .granted recovered ← Hydra.Controller.WorkerDispatch.recover independent.store
          ⟨handle.key, d.operation, ⟨d.claimant, none, d.descriptor⟩⟩
        | throw (IO.userError "read-only recovery lost the grant")
      check (recovered.handle == handle &&
        (← independent.store.dispatch handle.key) == (if expected == 1 then some d else none))
        "recovered another dispatch or confused the receipt with live work"
      let .refused _ ← Hydra.Controller.WorkerDispatch.recover independent.store
          ⟨handle.key, d.operation, ⟨d.claimant, none, d.descriptor ++ "!"⟩⟩
        | throw (IO.userError "recovery accepted a different descriptor")
      let answer ← observer.read recovered.handle.key
      check (answer == (if expected == 1 then .pending else .terminal (.succeeded evidence)))
        "unanswered operation did not match the independent retained observation"
      check ((← controller.journal.read handle.key d) == .claimed &&
        (← controller.store.held).contains (handle.key, d.assignment) &&
        (← controller.readInstance handle.key d (scope.identity handle)) == some workerInstance)
        "completion cut altered the charge or original occurrence"
    let .proposed (.succeeded _) (.ok .conflict) ← supervisor.worker.complete handle
        (fun _ => pure (some (.succeeded (evidence.push 0))))
      | throw (IO.userError "different completion bytes did not conflict")
    let .proposed (.succeeded replay) (.ok .alreadyCommitted) ← supervisor.worker.complete handle classify
      | throw (IO.userError "unanswered commit did not replay")
    check (replay == evidence && (← supervisor.read handle.key) == .terminal (.succeeded evidence))
      "replay or conflict changed the original success"
  else
    let mut committed := false
    for _ in [:200] do
      match ← supervisor.worker.complete handle (fun report => pure (report.toOption.map .succeeded)) with
      | .proposed (.succeeded returned) (.ok .committed) =>
        check (returned == evidence) "completion changed the joined result"
        committed := true
        break
      | .noReply => IO.sleep 10
      | _ => throw (IO.userError "unexpected managed supervisor completion")
    check committed "managed supervisor did not observe the completed action"
    check ((← supervisor.read handle.key) == .terminal (.succeeded evidence))
      "worker and readback did not share completion history"
  transactionGuard (controller.store.release handle.key d.assignment)
  check ((← supervisor.worker.confirmQuiescence handle) == some .quiescent) "join could not retire exact claim"

  let late := {handle with key := ⟨103, 0⟩}
  reserve late
  check ((← supervisor.worker.bind late) == .bound) "old supervisor could not observe the fresh grant"
  pauseRetirement.set true
  let stale ← IO.asTask (prio := .dedicated) (supervisor.worker.revoke late)
  IO.wait beforeRetirement.result!
  gateFirst.set true
  let replacing ← IO.asTask (prio := .dedicated) (scaler.reopen 19 other)
  try waitWriter tx "warm_workers" finally allowRetirement.resolve ()
  let .error refused ← IO.wait stale | throw (IO.userError "obsolete supervisor retired the fresh grant")
  check (refused.toString.contains "managed supervisor instance is not admitted") "unexpected retirement refusal"
  IO.ofExcept (← IO.wait replacing)
  pauseRetirement.set false
  gateFirst.set false
  check ((← controller.journal.read late.key late.dispatch) == .unrecorded &&
    (← controller.store.held).contains (late.key, late.dispatch.assignment))
    "stale retirement changed the fresh hold"
  check ((← supervisor.read handle.key) == .terminal (.succeeded evidence))
    "replacement removed historical completion readback"
  let .proposed (.succeeded _) (.error staleCompletion) ←
      supervisor.worker.complete handle (fun report => pure (report.toOption.map .succeeded))
    | throw (IO.userError "obsolete supervisor could propose through the native writer")
  check (staleCompletion.toString.contains "managed supervisor instance is not admitted")
    "unexpected obsolete completion refusal"
  let .error staleRelease ← (supervisor.worker.settle handle).toBaseIO
    | throw (IO.userError "obsolete supervisor settled the old joined claim")
  check (staleRelease.toString.contains "managed supervisor instance is not admitted")
    "unexpected obsolete settlement refusal"
  let replacement ← supervisorPool.openWorker other scope
  check ((← replacement.read handle.key) == .terminal (.succeeded evidence))
    "replacement actor lost the original completion bytes"
  check ((← replacement.worker.bind handle) == .bound) "replacement could not attach the retired claim"
  let .settled true ← replacement.worker.settle handle
    | throw (IO.userError "replacement did not release the original joined charge")

  check ((← replacement.worker.bind late) == .bound) "current supervisor could not bind the fresh grant"
  maintenanceFirst.set true
  let retiring ← IO.asTask (prio := .dedicated) (replacement.worker.revoke late)
  waitWriter tx "launches"
  scaler.reopen 19 successor
  check ((← IO.ofExcept (← IO.wait retiring)) == some .quiescent)
    "retirement authorized before replacement was lost"
  maintenanceFirst.set false
  check ((← controller.journal.read late.key late.dispatch) == .retiredUnused &&
    (← controller.store.held).contains (late.key, late.dispatch.assignment))
    "ordered retirement did not preserve the exact held tombstone"

  -- Establish a REPEATABLE READ snapshot before changing this actor.
  -- The signal sequence is visible independently of that snapshot.
  let snapshotTarget := {handle with key := ⟨104, 0⟩}
  reserve snapshotTarget
  discard <| tx "CREATE SEQUENCE public.warm_actor_release" false
  let snapshot : Transaction := fun sql readOnly => do
    if sql.contains "SELECT g.request_id, g.generation, g.assignment, 'retired-unused'" then
      tx s!"
        SET TRANSACTION ISOLATION LEVEL REPEATABLE READ;
        SET LOCAL statement_timeout = '10s';
        DO $snapshot$ BEGIN
          PERFORM 1 FROM hydra_resource_reserved.warm_workers WHERE claimant = 19;
          PERFORM pg_advisory_xact_lock(4719, 19);
          WHILE NOT (SELECT is_called FROM public.warm_actor_release) LOOP
            PERFORM pg_sleep(0.01);
          END LOOP;
        END $snapshot$;
        {sql}" readOnly
    else tx sql readOnly
  let snapshotPool ← Managed.reopenScoped snapshot c 19
  let snapshotWorker ← snapshotPool.openWorker successor scope
  check ((← snapshotWorker.worker.bind snapshotTarget) == .bound) "snapshot supervisor could not bind"
  let outdated ← IO.asTask (prio := .dedicated) (snapshotWorker.worker.revoke snapshotTarget)
  let next ← IO.ofExcept (WorkerInstance.parse "after-snapshot")
  try
    discard <| tx (waitFor "locktype = 'advisory' AND classid = 4719 AND objid = 19 AND objsubid = 2
      AND database = (SELECT oid FROM pg_database WHERE datname = current_database()) AND granted") true
    scaler.reopen 19 next
  finally
    discard <| tx "SELECT nextval('public.warm_actor_release')" false
  let .error outdatedActor ← IO.wait outdated
    | throw (IO.userError "a stale PostgreSQL snapshot authorized retirement")
  check (outdatedActor.toString.contains "could not serialize access due to concurrent update")
    "stale supervisor did not encounter the actor row update"
  check ((← controller.journal.read snapshotTarget.key snapshotTarget.dispatch) == .unrecorded &&
    (← controller.store.held).contains (snapshotTarget.key, snapshotTarget.dispatch.assignment))
    "stale snapshot changed the fresh hold"
  scaler.reopen 20 other
  let peerPool ← Managed.reopenScoped tx c 20
  let peerIdentity := scope.identity peer
  check ((← peerPool.admission.claim other ⟨peer, rfl⟩ peerIdentity) == .acquired)
    "missing mixed-boundary negative control"
  let .error problem ← (supervisor.worker.reconcileManagedPage none 1).toBaseIO
    | throw (IO.userError "mixed boundary page did not fail closed")
  check (problem.toString.contains "execution boundary shared by multiple claimants")
    "unexpected mixed boundary error"
  check ((← controller.journal.read peer.key peer.dispatch) == .claimed &&
    (← controller.store.held).contains (peer.key, peer.dispatch.assignment))
    "mixed boundary visit affected another claimant"

end WarmTest

def main : List String → IO Unit
  | ["managed-lease", psql, dir] => WarmTest.managedLease (transactionOn {cmd := psql}) dir
  | ["managed-intake", psql] => WarmTest.managedIntake (transactionOn {cmd := psql})
  | ["managed-seed", psql, path, peer] => WarmTest.managedSeed (transactionOn {cmd := psql})
      (transactionOn {cmd := psql, args := #["-d", peer]}) path
  | ["managed-recover", psql, path] => WarmTest.managedRecover (transactionOn {cmd := psql}) path
  | ["managed-supervisor", psql, dir] => WarmTest.managedSupervisor (transactionOn {cmd := psql}) dir false
  | ["managed-interrupted", psql, dir] => WarmTest.managedSupervisor (transactionOn {cmd := psql}) dir true
  | ["seed", psql, path, peer] => WarmTest.seed (transactionOn {cmd := psql})
      (transactionOn {cmd := psql, args := #["-d", peer]}) path
  | ["recover", psql, path] => WarmTest.recover (transactionOn {cmd := psql}) path
  | _ => throw (IO.userError "expected seed|recover PSQL HISTORY_FILE [PEER] or managed-supervisor PSQL DIRECTORY")
