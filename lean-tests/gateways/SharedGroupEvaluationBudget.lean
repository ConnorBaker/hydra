import HydraCompletionPostgres.ResourceReserved
import HydraQueuePostgres.GroupEvaluationBudget
import HydraRegistryPostgres.JobsetRunRegistry
import HydraSqlPostgres.Service
import HydraTestSupport.Assertions
import Lean.Data.Json

/-! End-to-end PostgreSQL 18 verification of H15 shared group evaluation
admission budgets across three jobset lanes (`demo/a`, `demo/b`, `demo/c`).

CLI args: `PSQL SERVICES_FILE`
Expected services in `SERVICES_FILE`:
- `managed` (shared managed DB, global limit `cpu = 4`, no fairness cap)
- `managed_fair` (second managed DB, global limit `cpu = 4`, `maxPerLane = 2`)
- `source_a`, `ledger_a` (lane `demo/a`, invocations `1..1000`)
- `source_b`, `ledger_b` (lane `demo/b`, invocations `1001..2000`)
- `source_c`, `ledger_c` (lane `demo/c`, invocations `2001..3000`)
-/

open Lean Hydra Hydra.Completion Hydra.Controller
open Hydra.Controller.GroupEvaluationBudget
open Hydra.Controller.GroupEvaluationBudget.Postgres
open Hydra.Sql.Postgres (ServiceTarget Transaction)
open Hydra.TestSupport (check)

private def cpu (n : Nat) : Array ResourceReservation.Charge := #[⟨"cpu", n⟩]

private def mkDesc (units : Nat) : IO String :=
  IO.ofExcept (ResourceReservation.Binding.encode ⟨"eval-work", cpu units⟩)

private def grantLocal (tx : Transaction) (limits : Array ResourceReservation.Limit)
    (req gen op claimant : UInt64) (units : Nat) : IO Unit := do
  let table := ResourceReservedPostgres.table
  discard <| tx s!"INSERT INTO {table}.recoverable_requests (request_id, generation, state)
    VALUES ({req}, {gen}, 'pending') ON CONFLICT (request_id, generation) DO NOTHING; SELECT 'ok'" false
  let desc ← mkDesc units
  let res ← ResourceReservedPostgres.grant tx limits ⟨req, gen⟩ op ⟨claimant, none, desc⟩
  match res with
  | .grant (.recorded (.granted _)) => pure ()
  | other => throw (IO.userError s!"expected local grant, got {repr other}")

private def grantLocalSuccessor (tx : Transaction) (limits : Array ResourceReservation.Limit)
    (req gen op claimant : UInt64) (units : Nat) : IO Unit := do
  let desc ← mkDesc units
  let res ← ResourceReservedPostgres.grant tx limits ⟨req, gen⟩ op ⟨claimant, some 0, desc⟩
  match res with
  | .grant (.recorded (.granted 1)) => pure ()
  | other => throw (IO.userError s!"expected local assignment-1 grant, got {repr other}")

private def releaseLocal (tx : Transaction) (req gen op : UInt64) : IO Unit := do
  let table := ResourceReservedPostgres.table
  let reply ← tx s!"
    UPDATE {table}.slot_grants SET held = false
    WHERE request_id = {req} AND generation = {gen} AND operation = {op} AND held;
    SELECT 'ok'" false
  check (reply == "ok") s!"failed local release for ({req}, {gen}, {op})"

private def atomicLocalSwap (tx : Transaction) (limits : Array ResourceReservation.Limit)
    (req gen predOp succOp claimant : UInt64) (units : Nat) (lease : Option String := none) : IO Unit := do
  let table := ResourceReservedPostgres.table
  let desc ← mkDesc units
  let demand ← IO.ofExcept (ResourceReservedPostgres.charges limits desc)
  let descSql := Hydra.Sql.Postgres.sqlUtf8Bytes desc
  let reply ← tx s!"
    {ResourceReservedPostgres.lock}
    {lease.elim "" (permitSwap ⟨req, gen⟩ predOp succOp)}
    UPDATE {table}.slot_grants SET held = false
      WHERE request_id = {req} AND generation = {gen} AND operation = {predOp} AND held;
    DO $sw$
    DECLARE res text;
    BEGIN
      res := {table}.record_grant_request({req}, {gen}, {succOp}, {claimant}, '0', {descSql});
      IF res IS DISTINCT FROM '1' THEN
        RAISE EXCEPTION 'expected assignment 1, got %', res;
      END IF;
      INSERT INTO {table}.slot_grants (request_id, generation, operation, held, charges)
        VALUES ({req}, {gen}, {succOp}, true, {demand});
    END $sw$;
    SELECT 'swapped'" false
  check (reply == "swapped") "atomic local swap failed"

private def expectFail (label : String) (action : IO α) : IO Unit := do
  match ← action.toBaseIO with
  | .ok _ => throw (IO.userError s!"expected refusal: {label}")
  | .error _ => pure ()

private def readUsedCpu (snap : Json) : IO Nat := do
  let parsed : Snapshot ← IO.ofExcept (fromJson? snap)
  return chargeFor parsed.usedUnits "cpu"

private def readAvailableCpu (snap : Json) : IO Nat := do
  let parsed : Snapshot ← IO.ofExcept (fromJson? snap)
  return chargeFor parsed.availableUnits "cpu"

private def initLane (sourceTx ledgerTx : Transaction)
    (ranges : Array JobsetRunRegistry.InvocationRange) (owner project jobset : String)
    (limits : Array ResourceReservation.Limit) : IO (String × String × JobsetRunRegistry.Assignment × LaneSpec) := do
  let alloc : JobsetRunRegistry.Assignment :=
    ⟨← IO.ofExcept (JobsetRunRegistry.Allocation.reserve owner ranges), none⟩
  discard <| PostgresJobsetRunRegistry.openAssigned sourceTx alloc
  let store ← ResourceReservedPostgres.openWith ledgerTx "evaluation" limits
  let some lineage := store.authority.lineage | throw (IO.userError s!"missing lineage for {project}/{jobset}")
  let origin := Hydra.Sql.encodeBlob (← IO.getRandomBytes 32)
  let spec : LaneSpec :=
    ⟨project, jobset, lineage.identity, origin, alloc.allocation.first.toUInt64, alloc.allocation.last.toUInt64⟩
  return (lineage.identity, origin, alloc, spec)

private def insertTrigger (sourceTx : Transaction) (project jobset token : String) (inv : UInt64) : IO Unit := do
  let scope := (toJson (project, jobset)).compress
  let tok := Hydra.Sql.Postgres.sqlUtf8Bytes token
  let scopeSql := Hydra.Sql.Postgres.sqlUtf8Bytes scope
  let reply ← sourceTx s!"
    INSERT INTO hydra_jobset_run_registry.runs (invocation, scope, trigger_id, submission, binding, allocated)
    VALUES ({inv}, {scopeSql}, {tok}, {tok}, {tok}, true);
    SELECT 'ok'" false
  check (reply == "ok") s!"failed to insert trigger {inv}"

-- Commit cuts, not simulated timeouts. The fixture writer uses precisely the
-- pool lock and the permission test that precede the production exchange.
private def writerCuts (managed : Sql.Session) (readManaged a b : Transaction) (lane : Sql.Session)
    (hist peer : String) (policy : Policy) (limits : Array ResourceReservation.Limit) : IO Unit := do
  let table := ResourceReservedPostgres.table
  let primary (n : UInt64) : GrantId := ⟨hist, n, 0, 0⟩
  let secondary (n : UInt64) := {primary n with operation := 1}
  let sync : IO Nat := reconcileLane managed a hist
  let stage (n : UInt64) (token : String) (units := 1) : IO Unit := do
    check (← beginTakeoverSwap managed policy (primary n) (secondary n) 1 3 (cpu units) token) "stage refused"
  let grant (n : UInt64) : IO Unit := do
    check (← acquireHold managed policy (primary n) 0 3 (cpu 1)) "primary refused"
    grantLocal a limits n 0 0 3 1
  let cancel (n : UInt64) (token : String) :=
    cancelTakeoverSwap managed (Sql.Transaction.toWrite a) (primary n) (secondary n) token
  let snapshot : IO Snapshot := do IO.ofExcept (fromJson? (← inspect readManaged #[]))
  let charged (label : String) (wantLocal wantGroup : Nat) : IO Unit := do
    let sum (tx : Transaction) := tx s!"SELECT coalesce(sum(charges[1]),0) FROM {table}.slot_grants WHERE held" true
    let actual := (← sum a).toNat! + (← sum b).toNat!
    let shared := chargeFor (← snapshot).usedUnits "cpu"
    IO.println s!"{label}: local={actual} shared={shared} limit=4"
    check (actual == wantLocal && shared == wantGroup) label
  let staged (n : UInt64) (units : Nat) (tokens : Array String) : IO Unit := do
    let rows := (← snapshot).heldGrants
    check (rows.contains ⟨secondary n, 1, 3, cpu units, true, some 0, tokens⟩ &&
      rows.contains ⟨primary n, 0, 3, cpu 1, true, none, #[]⟩) "lost caller, binding or pairing"
  let finished (n : UInt64) (units : Nat) : IO Unit := do
    let rows := (← snapshot).heldGrants
    check (rows.contains ⟨secondary n, 1, 3, cpu units, true, none, #[]⟩ &&
      !rows.any (·.id == primary n)) "missing successor or revived predecessor"
  -- Stale positive rows must not be copied back, even when they would fit.
  for full in [true, false] do
    let n : UInt64 := if full then 20 else 30
    for i in [:4] do grant (n + i.toUInt64)
    releaseLocal a (n+3) 0 0
    let paused : Transaction := fun sql ro => do
      let old ← a sql ro
      check (sql.contains "'localHeld'" && sql.contains "'checks'" && ro) "one lane cut required"
      check ((← sync) == 1) "release other primary"
      stage n "caller"
      atomicLocalSwap a limits n 0 0 1 3 1 (some "caller")
      check ((← completeTakeoverSwapWith managed policy (primary n) (secondary n) 1 3 (cpu 1)) == .active) "expected active successor"
      if full then
        check (← acquireHold managed policy ⟨peer, 1020, 0, 0⟩ 0 3 (cpu 1)) "peer refused"
        grantLocal b limits 1020 0 0 3 1
      return old
    check ((← reconcileLane managed paused hist) == 0) "stale release reported twice"
    let used := if full then 4 else 3
    charged s!"stale repair {n}" used used
    finished n 1
    check (!(← acquireHold managed policy (primary n) 0 3 (cpu 1))) "late acquire resurrected primary"
    if full then
      releaseLocal b 1020 0 0
      discard <| reconcileLane managed b peer
    releaseLocal a n 0 1
    releaseLocal a (n+1) 0 0
    releaseLocal a (n+2) 0 0
    check ((← sync) == 3) "stale fixture cleanup"
    check ((← completeTakeoverSwapWith managed policy (primary n) (secondary n) 1 3 (cpu 1)) == .retired)
      "late completion of retired pair"
    expectFail "changed historical tuple" <|
      completeTakeoverSwapWith managed policy (primary n) (secondary n) 1 99 (cpu 1)
  -- Lost client reply before server commit. One unit models the actual
  -- successor constructor; two units stress the lower-level adapter only.
  for (n, units, other) in [(24, 1, false), (25, 2, false), (26, 2, true)] do
    grant n
    for j in [:4-units] do grant (n*10+j.toUInt64)
    stage n "last" units
    if other then stage n "other" units
    let tokens := if other then #["last", "other"] else #["last"]
    lane.withWrite fun tx => do
      let inside : Transaction := fun sql _ => do tx.execSql sql; return "swapped"
      atomicLocalSwap inside limits n 0 0 1 3 units (some "last")
      expectFail "unresolved transaction" (cancel n "last")
      staged n units tokens
      charged s!"unresolved {n}" (5-units) 4
    check ((← a s!"SELECT held FROM {table}.slot_grants WHERE request_id={n} AND operation=1" true) == "t")
      "late commit missing"
    staged n units tokens
    cancel n "last"
    staged n units tokens
    check (!(← acquireHold managed policy ⟨peer, 1021, 0, 0⟩ 0 3 (cpu 1))) "competing fifth unit"
    charged s!"late commit {n} before repair" 4 4
    discard <| sync
    check ((← sync) == 0) "repeat repair"
    finished n units
    charged s!"late commit {n} replay" 4 4
    releaseLocal a n 0 1
    for j in [:4-units] do releaseLocal a (n*10+j.toUInt64) 0 0
    discard <| sync
  grant 40
  stage 40 "lost"
  stage 40 "survivor"
  expectFail "wrong lane" <| cancelTakeoverSwap managed (Sql.Transaction.toWrite b) (primary 40) (secondary 40) "lost"
  expectFail "crossed predecessor" <| cancelTakeoverSwap managed (Sql.Transaction.toWrite a)
    {primary 40 with ledgerHistory := peer} (secondary 40) "lost"
  expectFail "wrong ledger snapshot" <| reconcileLane managed b hist
  releaseHold managed a (secondary 40) true
  staged 40 1 #["lost", "survivor"]
  -- A client that returns the INSERT result without a commit must not
  -- move managed state. Nor may a lost answer after a committed veto.
  let cut (writer : Transaction) := cancelTakeoverSwap managed (Sql.Transaction.toWrite writer)
    (primary 40) (secondary 40) "lost"
  expectFail "uncommitted veto" <| cut fun sql ro =>
    if sql.contains "INSERT INTO" then pure "fenced" else a sql ro
  expectFail "lost veto reply" <| cut fun sql ro => do
    discard <| a sql ro
    throw (IO.userError "lost veto reply")
  staged 40 1 #["lost", "survivor"]
  cancel 40 "lost"
  cancel 40 "lost"
  staged 40 1 #["survivor"]
  expectFail "immutable veto" <| a s!"DELETE FROM {table}.takeover_vetoes; SELECT 'deleted'" false
  expectFail "delayed revoked submission" <| atomicLocalSwap a limits 40 0 0 1 3 1 (some "lost")
  cancel 40 "survivor"
  expectFail "delayed last submission" <| atomicLocalSwap a limits 40 0 0 1 3 1 (some "survivor")
  stage 40 "fresh"
  atomicLocalSwap a limits 40 0 0 1 3 1 (some "fresh")
  discard <| sync
  finished 40 1
  releaseLocal a 40 0 1
  discard <| sync
  -- A key-scoped release must not silently service an unrelated request.
  grant 44
  grant 45
  releaseLocal a 45 0 0
  releaseHold managed a (primary 44)
  charged "held neighbor untouched" 1 2
  releaseLocal a 44 0 0
  releaseHold managed a (primary 44)
  charged "unrelated release deferred" 0 1
  check ((← snapshot).heldGrants.map (·.id) == #[primary 45]) "wrong single release"
  check ((← sync) == 1) "lane scan skipped remaining release"
  -- Request and operation both match; the generation does not.
  grant 46
  let later := {primary 46 with generation := 1}
  check (← acquireHold managed policy later 0 3 (cpu 1)) "later generation"
  grantLocal a limits 46 1 0 3 1
  releaseLocal a 46 1 0
  releaseLocal a 46 0 0
  reconcileRequest managed a hist ⟨46,0⟩
  check ((← snapshot).heldGrants.map (·.id) == #[later]) "crossed generation release"
  releaseHold managed a later
  charged "released later generation" 0 0
  -- Name equality alone is not coverage. Simulate a crossed local tuple.
  check (← acquireHold managed policy (primary 41) 0 3 (cpu 1)) "crossed primary"
  grantLocal a limits 41 0 0 99 1
  expectFail "wrong active claimant" sync
  releaseLocal a 41 0 0
  discard <| sync
  for n in [42, 43] do check (← acquireHold managed policy (primary n) 0 3 (cpu 1)) "absent ordinary"
  releaseHold managed a (primary 42) true
  charged "key-scoped cleanup" 0 1
  check (← acquireHold managed policy (primary 42) 0 3 (cpu 1)) "unissued retry"
  grantLocal a limits 42 0 0 3 1
  releaseLocal a 42 0 0
  discard <| reconcileLane managed a hist true
  -- An ordinary successor funds both rows. An interrupted grant must not
  -- strand the deterministic takeover key or let a late ordinary writer use it.
  grant 50
  for caller in ["res1", "res2", "res1"] do
    check (← acquireSuccessor managed policy (secondary 50) 3 (cpu 1) caller) "ordinary reservation"
  charged "separate funding" 1 2
  expectFail "mixed unleased caller" (acquireHold managed policy (secondary 50) 1 3 (cpu 1))
  expectFail "premature discounted swap" (stage 50 "discount")
  cancel 50 "res1"
  let some row := (← snapshot).heldGrants.find? (·.id == secondary 50) | throw (IO.userError "missing ordinary")
  check (row.stageTokens == #["res2"] && row.swappingFrom.isNone) "lost ordinary peer"
  cancel 50 "res2"
  stage 50 "discount"
  expectFail "delayed ordinary submission" <| atomicLocalSwap a limits 50 0 0 1 3 1 (some "res1")
  atomicLocalSwap a limits 50 0 0 1 3 1 (some "discount")
  releaseLocal a 50 0 1
  check ((← sync) == 2) "late release of both assignments"
  grant 51
  check (← acquireSuccessor managed policy (secondary 51) 3 (cpu 1) "funded") "separate successor"
  grantLocalSuccessor a limits 51 0 1 3 1
  cancel 51 "funded"
  discard <| sync
  charged "committed ordinary" 2 2
  check ((← snapshot).heldGrants.all (·.stageTokens.isEmpty)) "stale tokens after reservation"
  releaseLocal a 51 0 0
  releaseLocal a 51 0 1
  discard <| sync
  -- Local release after confirmation was sampled does not invalidate the
  -- durable comparison. The stale visit clears metadata, not the debit.
  grant 52
  check (← acquireSuccessor managed policy (secondary 52) 3 (cpu 1) "settling") "funded stage"
  grantLocalSuccessor a limits 52 0 1 3 1
  let settling : Transaction := fun sql ro => do
    let reply ← a sql ro
    releaseLocal a 52 0 1
    return reply
  check ((← reconcileLane managed settling hist) == 0) "stale confirmation released a charge"
  check ((← snapshot).heldGrants.contains ⟨secondary 52, 1, 3, cpu 1, true, none, #[]⟩) "confirmation lost debit"
  check ((← sync) == 1) "fresh release not recovered"
  releaseLocal a 52 0 0
  discard <| sync
  -- Simulate pre-upgrade quiescent cleanup (inactive, no comparison), a
  -- tokenless stage and the last released comparison across a page boundary.
  grant 60
  stage 60 "legacy"
  managed.withWrite fun tx => do
    tx.execSql s!"UPDATE {table}.group_evaluation_grants SET stage_tokens = ARRAY[]::text[] WHERE request_id=60;
      INSERT INTO {table}.group_evaluation_grants
      (ledger_history,request_id,generation,operation,assignment,claimant,demand,held)
      SELECT ledger_history,k,0,0,0,claimant,demand,false FROM {table}.group_evaluation_grants,
        generate_series(600,728) k WHERE request_id=60 AND operation=0"
  expectFail "wrong upgrade pin" (upgradeDrained managed b policy hist)
  check ((← upgradeDrained managed a policy hist) == 130) "legacy page or stage not reclaimed"
  check ((← upgradeDrained managed a policy hist) == 0) "upgrade not idempotent"
  check (!(← acquireHold managed policy (secondary 51) 1 3 (cpu 1))) "upgrade erased retirement"
  check (← acquireHold managed policy (primary 728) 0 3 (cpu 1)) "legacy retry blocked"
  charged "drained upgrade" 1 2
  releaseLocal a 60 0 0
  discard <| reconcileLane managed a hist true
  charged "writer cuts clean" 0 0
  -- Upgrade must not claim success merely because every key matches. Two
  -- independent ledgers can fit locally yet exceed the common global limit.
  for k in [70,71,72,73] do grant k
  grantLocal b limits 1070 0 0 3 1
  managed.withWrite fun tx => do
    tx.execParams s!"INSERT INTO {table}.group_evaluation_grants
      (ledger_history,request_id,generation,operation,assignment,claimant,demand,held)
      SELECT $1,1070,0,0,0,claimant,demand,true FROM {table}.group_evaluation_grants
      WHERE request_id=70 AND operation=0" #[.text peer]
  let over := upgradeDrained managed b policy peer
  charged "pre-upgrade excess" 5 5
  Hydra.TestSupport.rejectWith over (·.toString.contains "hydra_group_budget_saturated") "overfull upgrade passed"
  charged "post-refusal evidence" 5 5
  releaseLocal b 1070 0 0
  check ((← over) == 0) "upgrade after genuine release"
  charged "upgrade rechecked" 4 4
  for k in [70,71,72,73] do releaseLocal a k 0 0
  discard <| sync
  charged "post-upgrade clean" 0 0

-- A replay of setup must not take a grants-table lock ahead of a pool
-- owner. Pause the real owner after its scalar row read, run real provisioning
-- until blocked on it, then resume the owner (including the eventual INSERT).
private def overlap (s : Sql.Session) (replay : IO Unit) (run : Sql.Session → IO Unit) : IO Unit := do
  let job ← IO.mkRef (none : Option (Task (Except IO.Error Unit)))
  let owner : Sql.Session := ⟨fun ro rr act => s.withTx ro rr fun tx => do
    tx.execSql "SET LOCAL statement_timeout = '15s'"
    let query sql ps := do
      let cells ← tx.queryCells sql ps
      if sql.contains "group_evaluation_pool WHERE singleton FOR UPDATE" && (← job.get).isNone then
        let task ← IO.asTask (prio := .dedicated) replay
        job.set (some task)
        tx.execSql "DO $$ BEGIN LOOP
          EXIT WHEN EXISTS (SELECT FROM pg_locks WHERE NOT granted AND locktype='transactionid'
            AND pg_backend_pid()=ANY(pg_blocking_pids(pid)));
          PERFORM pg_sleep(0.01); END LOOP; END $$;"
        check ((← tx.queryScalar "SELECT NOT EXISTS (SELECT FROM pg_locks WHERE granted AND
          relation='hydra_resource_reserved.group_evaluation_grants'::regclass AND
          mode IN ('ShareLock','AccessExclusiveLock') AND pg_backend_pid()=ANY(pg_blocking_pids(pid)))") == "t")
          "setup replay took grants DDL lock before the budget row"
      return cells
    act {tx with queryCells := query}⟩
  let before ← (run owner).toBaseIO
  let some task ← job.get | throw (IO.userError "missing budget pool lock")
  let after ← IO.wait task
  IO.ofExcept before
  IO.ofExcept after

private def legacyLane (managedSess : Sql.Session) (replay : IO Unit) (ledgerC : Transaction) (policy : Policy)
    (histC : String) (limits : Array ResourceReservation.Limit) : IO Unit := do
  -- Neither a veto table nor the managed token column existed on this schema.
  managedSess.withWrite fun tx => tx.execSql s!"ALTER TABLE {ResourceReservedPostgres.table}.group_evaluation_grants DROP COLUMN stage_tokens"
  check ((← ledgerC s!"SELECT to_regclass('{ResourceReservedPostgres.table}.takeover_vetoes') IS NULL" true) == "t")
    "legacy lane already provisioned"
  -- The standalone upgrade must restore the column without help from setup.
  check ((← upgradeDrained managedSess ledgerC policy histC) == 0) "upgrade changed a held primary"
  -- Separately force replay to meet the old-schema upgrade at the lock cut.
  managedSess.withWrite fun tx => tx.execSql s!"ALTER TABLE {ResourceReservedPostgres.table}.group_evaluation_grants DROP COLUMN stage_tokens"
  overlap managedSess replay fun upgrading => do
    check ((← upgradeDrained upgrading ledgerC policy histC) == 0) "upgrade changed a held primary"
  let oldPrimary : GrantId := ⟨histC, 2001, 0, 0⟩
  cancelTakeoverSwap managedSess (Sql.Transaction.toWrite ledgerC) oldPrimary {oldPrimary with operation := 2} "old"
  Hydra.TestSupport.rejectWith (atomicLocalSwap ledgerC limits 2001 0 0 2 3 1 (some "old"))
    (·.toString.contains "revoked or unconfirmed takeover permission") "legacy lane lacks a veto"

private def checkFirstReader (managedRo : Transaction) (specA : LaneSpec)
    (readers : Array (LaneSpec × Transaction × Option Transaction)) (snap1 : Json) : IO Unit := do
  -- Match the whole spec, and never call a later reader for a duplicate spec.
  let calls ← IO.mkRef (0 : Nat)
  let unexpected : Transaction := fun _ _ => do
    calls.modify (· + 1)
    throw (IO.userError "wrong lane reader")
  let near := { specA with lastInvocation := specA.lastInvocation - 1 }
  let shadowed := #[(near, unexpected, some unexpected)] ++ readers ++ #[(specA, unexpected, some unexpected)]
  check ((← inspect managedRo shadowed) == snap1) "first exact reader changed the snapshot"
  check ((← calls.get) == 0) "queried inexact or shadowed reader"
  let failing := #[(specA, unexpected, some unexpected)] ++ readers
  let .error (.userError "wrong lane reader") ← (inspect managedRo failing).toBaseIO
    | throw (IO.userError "failed first exact reader was masked")
  check ((← calls.get) == 1) "expected a single failed reader call"

private def runMain (psql : System.FilePath) (services : String) : IO Unit := do
  let target (name : String) : ServiceTarget := ⟨name, services⟩
  let txOf (name : String) : Transaction := (target name |>.connection psql).transaction
  let sessOf (name : String) : Hydra.Sql.Session := (target name |>.connection psql).session
  let roOf (name : String) : Transaction := fun sql _ => txOf name sql true

  let managed := txOf "managed"
  let managedSess := sessOf "managed"
  let managedRo := roOf "managed"
  let managedFair := txOf "managed_fair"
  let managedFairSess := sessOf "managed_fair"
  let sourceA := txOf "source_a"
  let ledgerA := txOf "ledger_a"
  let sourceB := txOf "source_b"
  let ledgerB := txOf "ledger_b"
  let sourceC := txOf "source_c"
  let ledgerC := txOf "ledger_c"
  let roLedgerA := roOf "ledger_a"
  let roLedgerB := roOf "ledger_b"
  let roLedgerC := roOf "ledger_c"
  let roSourceA := roOf "source_a"
  let roSourceB := roOf "source_b"
  let roSourceC := roOf "source_c"

  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 4⟩]
  let wireHistory := Hydra.Sql.encodeBlob (← IO.getRandomBytes 32)
  let fleetScope := Hydra.Sql.encodeBlob (← IO.getRandomBytes 32)
  let policy : Policy := { pool := "eval-group", resourceLimits := limits, maxPerLane := none }
  let fairPolicy : Policy := { pool := "eval-fair", resourceLimits := limits, maxPerLane := some 2 }

  let ranges : Array JobsetRunRegistry.InvocationRange := #[
    ⟨"lane-a", 1, 1000⟩,
    ⟨"lane-b", 1001, 2000⟩,
    ⟨"lane-c", 2001, 3000⟩
  ]
  let (histA, origA, allocA, specA) ← initLane sourceA ledgerA ranges "lane-a" "demo" "a" limits
  let (histB, origB, allocB, specB) ← initLane sourceB ledgerB ranges "lane-b" "demo" "b" limits
  let (histC, origC, allocC, specC) ← initLane sourceC ledgerC ranges "lane-c" "demo" "c" limits
  discard <| ResourceReservedPostgres.openWith managed "warm" limits
  discard <| ResourceReservedPostgres.openWith managedFair "warm" limits

  for tx in [ledgerA, ledgerB] do
    for _ in [:2] do
      check ((← tx s!"{installVetoes} SELECT 'installed'" false) == "installed") "lane veto schema"

  -- Verify initial pool absence check.
  check (!(← hasGroupPool managed)) "expected no group pool before setup"

  -- Provision pool and enroll lane demo/a.
  setupProvision managedSess wireHistory fleetScope policy "demo" "a" histA origA (some allocA)
  check (← hasGroupPool managed) "expected group pool after setup"
  -- Idempotent replay of setupProvision.
  setupProvision managedSess wireHistory fleetScope policy "demo" "a" histA origA (some allocA)

  -- Enroll demo/b and verify idempotency.
  attachEnroll managed managedSess wireHistory fleetScope (some policy) "demo" "b" histB origB (some allocB)
  attachEnroll managed managedSess wireHistory fleetScope (some policy) "demo" "b" histB origB (some allocB)

  -- Attach 3rd jobset demo/c: confirm 0 new journals/pools and limit remains 4.
  attachEnroll managed managedSess wireHistory fleetScope (some policy) "demo" "c" histC origC (some allocC)
  let poolCount ← managedRo s!"SELECT count(*) FROM {ResourceReservedPostgres.table}.group_evaluation_pool" true
  check (poolCount == "1") s!"expected singleton group pool, got {poolCount}"
  let laneCount ← managedRo s!"SELECT count(*) FROM {ResourceReservedPostgres.table}.group_evaluation_lanes" true
  check (laneCount == "3") s!"expected 3 enrolled lanes, got {laneCount}"

  -- Read-only verification succeeds for all three lanes.
  verifySetupLane managedRo wireHistory fleetScope (some policy) "demo" "a" histA origA (some allocA)
  verifySetupLane managedRo wireHistory fleetScope (some policy) "demo" "b" histB origB (some allocB)
  verifySetupLane managedRo wireHistory fleetScope (some policy) "demo" "c" histC origC (some allocC)

  -- Refusal checks: crossed profiles, overlapping ranges, duplicate identities, mismatched pool binding.
  let freshHist := Hydra.Sql.encodeBlob (← IO.getRandomBytes 16)
  let freshOrig := Hydra.Sql.encodeBlob (← IO.getRandomBytes 32)
  expectFail "overlapping invocation range" <|
    enrollLane managedSess wireHistory fleetScope policy ⟨"demo", "d", freshHist, freshOrig, 500, 1500⟩
  expectFail "duplicate jobset" <|
    enrollLane managedSess wireHistory fleetScope policy ⟨"demo", "a", freshHist, freshOrig, 3001, 4000⟩
  expectFail "duplicate ledger history" <|
    enrollLane managedSess wireHistory fleetScope policy ⟨"demo", "d", histA, freshOrig, 3001, 4000⟩
  expectFail "duplicate evaluation origin" <|
    enrollLane managedSess wireHistory fleetScope policy ⟨"demo", "d", freshHist, origA, 3001, 4000⟩
  expectFail "mismatched pool limit (8 vs 4)" <|
    provisionPool managedSess wireHistory fleetScope { policy with resourceLimits := #[⟨"cpu", 8⟩] }
  expectFail "mismatched wireHistory" <|
    enrollLane managedSess (Hydra.Sql.encodeBlob (← IO.getRandomBytes 32)) fleetScope policy
      ⟨"demo", "d", freshHist, freshOrig, 3001, 4000⟩
  expectFail "mismatched maxPerLane" <|
    verifyEnrolledLane managedRo wireHistory fleetScope { policy with maxPerLane := some 2 } specA
  expectFail "missing policy on attachEnroll" <|
    attachEnroll managed managedSess wireHistory fleetScope none "demo" "d" freshHist freshOrig none
  expectFail "missing policy on verifySetupLane" <|
    verifySetupLane managedRo wireHistory fleetScope none "demo" "a" histA origA (some allocA)

  -- Seed triggers so inspect reports queuedRegistrations accurately.
  for inv in [1, 2, 3, 4, 5, 6] do
    insertTrigger sourceA "demo" "a" s!"tok-a-{inv}" inv.toUInt64
  for inv in [1001, 1002, 1003, 1004] do
    insertTrigger sourceB "demo" "b" s!"tok-b-{inv}" inv.toUInt64
  insertTrigger sourceC "demo" "c" "tok-c-2001" 2001

  let readers : Array (LaneSpec × Transaction × Option Transaction) := #[
    (specA, roLedgerA, some roSourceA),
    (specB, roLedgerB, some roSourceB),
    (specC, roLedgerC, some roSourceC)
  ]

  -- Even a replay meeting enrollment on a schema without stage tokens must
  -- not hold grants DDL locks while waiting for the row.
  managedSess.withWrite fun tx => tx.execSql s!"ALTER TABLE {ResourceReservedPostgres.table}.group_evaluation_grants DROP COLUMN stage_tokens"
  overlap managedSess (provisionPool managedSess wireHistory fleetScope policy) fun held =>
    enrollLane held wireHistory fleetScope policy specA
  -- Admit 4 demo/a producers with b/c idle.
  let replay := provisionPool managedSess wireHistory fleetScope policy
  for inv in [1, 2, 3, 4] do
    let gid : GrantId := ⟨histA, inv.toUInt64, 0, 0⟩
    let first (s : Sql.Session) := do
      check (← acquireHold s policy gid 0 3 (cpu 1)) s!"failed to acquire a/{inv}"
    if inv == 1 then overlap managedSess replay first else first managedSess
    grantLocal ledgerA limits inv.toUInt64 0 0 3 1

  -- Race 2 concurrent reconcilers attempting 5th a AND b/1001 -> BOTH must wait!
  let tA5 ← IO.asTask (prio := .dedicated) (acquireHold (sessOf "managed") policy ⟨histA, 5, 0, 0⟩ 0 3 (cpu 1))
  let tB1 ← IO.asTask (prio := .dedicated) (acquireHold (sessOf "managed") policy ⟨histB, 1001, 0, 0⟩ 0 3 (cpu 1))
  let rA5 ← IO.ofExcept (← IO.wait tA5)
  let rB1 ← IO.ofExcept (← IO.wait tB1)
  check (!rA5 && !rB1) s!"expected saturation for both a/5 ({rA5}) and b/1001 ({rB1})"

  -- Verify inspect snapshot: 4 used, 0 available, a holds 4 with 2 queued, b holds 0 with 4 queued.
  let findRawLane (snap : Json) (jobset : String) : IO Json := do
    let lanes ← IO.ofExcept (snap.getObjValAs? (Array Json) "enrolledLanes")
    let some lane := lanes.find? (fun j => j.getObjValAs? String "jobset" == .ok jobset)
      | throw (IO.userError s!"missing raw lane {jobset}")
    return lane
  let checkRawQueuedNull (snap : Json) (jobset : String) : IO Unit := do
    let lane ← findRawLane snap jobset
    match lane.getObjVal? "queuedRegistrations" with
    | .ok .null => pure ()
    | .ok v => throw (IO.userError s!"expected queuedRegistrations=null for lane {jobset}, got {v.compress}")
    | .error err => throw (IO.userError s!"expected queuedRegistrations=null for lane {jobset}, got error: {err}")
  let snap1 ← inspect managedRo readers
  check ((← readUsedCpu snap1) == 4 && (← readAvailableCpu snap1) == 0) "expected 4/4 used"
  let parsed1 : Snapshot ← IO.ofExcept (fromJson? snap1)
  let some obsA := parsed1.enrolledLanes.find? (·.jobset == "a") | throw (IO.userError "missing lane a")
  let some obsB := parsed1.enrolledLanes.find? (·.jobset == "b") | throw (IO.userError "missing lane b")
  check (obsA.heldCount == 4 && obsA.queuedRegistrations == some 2)
    s!"unexpected lane a obs: held={obsA.heldCount} queued={repr obsA.queuedRegistrations}"
  check (obsB.heldCount == 0 && obsB.queuedRegistrations == some 4)
    s!"unexpected lane b obs: held={obsB.heldCount} queued={repr obsB.queuedRegistrations}"
  checkFirstReader managedRo specA readers snap1
  -- Single-reader inspect must emit explicit JSON null for unobserved peer lanes.
  let snapOnlyA ← inspect managedRo #[(specA, roLedgerA, some roSourceA)]
  let parsedOnlyA : Snapshot ← IO.ofExcept (fromJson? snapOnlyA)
  let some obsOnlyA := parsedOnlyA.enrolledLanes.find? (·.jobset == "a") | throw (IO.userError "missing lane a")
  check (obsOnlyA.queuedRegistrations == some 2) s!"expected lane a queued=some 2, got {repr obsOnlyA.queuedRegistrations}"
  checkRawQueuedNull snapOnlyA "b"
  checkRawQueuedNull snapOnlyA "c"
  let snapOnlyB ← inspect managedRo #[(specB, roLedgerB, some roSourceB)]
  let parsedOnlyB : Snapshot ← IO.ofExcept (fromJson? snapOnlyB)
  let some obsOnlyB := parsedOnlyB.enrolledLanes.find? (·.jobset == "b") | throw (IO.userError "missing lane b")
  check (obsOnlyB.queuedRegistrations == some 4) s!"expected lane b queued=some 4, got {repr obsOnlyB.queuedRegistrations}"
  checkRawQueuedNull snapOnlyB "a"
  checkRawQueuedNull snapOnlyB "c"
  -- Missing registry reader emits explicit JSON null for that lane.
  let snapNoReg ← inspect managedRo #[(specA, roLedgerA, none)]
  checkRawQueuedNull snapNoReg "a"
  -- FromJson LaneObservation rejects missing queuedRegistrations key.
  expectFail "missing queuedRegistrations key" <|
    IO.ofExcept (fromJson? (α := LaneObservation) (Json.mkObj [
      ("project", "demo"), ("jobset", "a"), ("ledgerHistory", histA),
      ("heldCount", 0), ("usedUnits", Json.arr #[])
    ]))

  -- Simulate lost reply after group acquire: release a/1 locally, reconcile, acquire a/5 on managed
  -- without inserting into ledger_a slot_grants.
  releaseLocal ledgerA 1 0 0
  let rel1 ← reconcileLane managedSess roLedgerA histA
  check (rel1 == 1) s!"expected 1 released grant, got {rel1}"
  check (← acquireHold managedSess policy ⟨histA, 5, 0, 0⟩ 0 3 (cpu 1)) "expected a/5 acquire after a/1 release"
  -- Idempotent replay of a/5.
  check (← acquireHold managedSess policy ⟨histA, 5, 0, 0⟩ 0 3 (cpu 1)) "expected idempotent replay of a/5"
  -- Conflicting replay must fail.
  expectFail "conflicting hold replay" <|
    acquireHold managedSess policy ⟨histA, 5, 0, 0⟩ 0 99 (cpu 1)
  -- Default reconcileLane (releaseIfAbsent := false) keeps ungranted a/5 held!
  check ((← reconcileLane managedSess roLedgerA histA) == 0) "expected race-safe reconcile to keep absent a/5 held"
  -- 5th request from either source MUST still wait!
  check (!(← acquireHold managedSess policy ⟨histA, 6, 0, 0⟩ 0 3 (cpu 1))) "expected a/6 saturated"
  check (!(← acquireHold managedSess policy ⟨histB, 1001, 0, 0⟩ 0 3 (cpu 1))) "expected b/1001 saturated"
  -- Explicit quiescent cleanup releases absent a/5.
  check ((← reconcileLane managedSess roLedgerA histA (releaseIfAbsent := true)) == 1) "expected quiescent release of a/5"

  -- releaseHold refuses to release locally-held a/2.
  releaseHold managedSess roLedgerA ⟨histA, 2, 0, 0⟩
  check ((← readUsedCpu (← inspect managedRo readers)) == 3) "expected a/2 still held in group"

  -- Release a/2 locally (lost reply after local release) and recover via reconcileLane.
  releaseLocal ledgerA 2 0 0
  check ((← reconcileLane managedSess roLedgerA histA) == 1) "expected lost-reply release recovery for a/2"
  -- Admit b/1001 -> 3 (a:3,4 + b:1001) -> wait: a holds 3,4 (2), b holds 1001 (1) => 3/4!
  check (← acquireHold managedSess policy ⟨histB, 1001, 0, 0⟩ 0 3 (cpu 1)) "expected b/1001 acquire"
  grantLocal ledgerB limits 1001 0 0 3 1

  -- Release remaining a/3, a/4 and reverse skew: b holds 4, a waits.
  releaseLocal ledgerA 3 0 0
  releaseLocal ledgerA 4 0 0
  check ((← reconcileLane managedSess roLedgerA histA) == 2) "expected a/3,a/4 released"
  for inv in [1002, 1003, 1004] do
    check (← acquireHold managedSess policy ⟨histB, inv.toUInt64, 0, 0⟩ 0 3 (cpu 1)) s!"expected b/{inv}"
    grantLocal ledgerB limits inv.toUInt64 0 0 3 1
  check (!(← acquireHold managedSess policy ⟨histA, 6, 0, 0⟩ 0 3 (cpu 1))) "expected a/6 waiting under b skew"

  -- Race an authorized successor (assignment=1 while assignment=0 stays charged) with new work.
  releaseLocal ledgerB 1003 0 0
  releaseLocal ledgerB 1004 0 0
  check ((← reconcileLane managedSess roLedgerB histB) == 2) "expected b/1003,b/1004 released"
  -- b holds 1001/0 and 1002/0 (2/4). Authorize successor b/1001/1 (3/4).
  check (← acquireHold managedSess policy ⟨histB, 1001, 0, 1⟩ 1 3 (cpu 1)) "expected b/1001/1 successor"
  grantLocalSuccessor ledgerB limits 1001 0 1 3 1
  -- Admit c/2001 (4/4).
  check (← acquireHold managedSess policy ⟨histC, 2001, 0, 0⟩ 0 3 (cpu 1)) "expected c/2001"
  grantLocal ledgerC limits 2001 0 0 3 1
  -- Saturation: neither a/6 nor b/1002/1 can acquire!
  check (!(← acquireHold managedSess policy ⟨histA, 6, 0, 0⟩ 0 3 (cpu 1))) "expected a/6 saturated with successor"
  check (!(← acquireHold managedSess policy ⟨histB, 1002, 0, 1⟩ 1 3 (cpu 1))) "expected b/1002/1 saturated"
  -- Reopen fresh handle check.
  Hydra.Sql.Postgres.closePool
  let snapReopen ← inspect (roOf "managed") readers
  check ((← readUsedCpu snapReopen) == 4 && (← readAvailableCpu snapReopen) == 0)
    "expected 4/4 after reopening handles"

  legacyLane managedSess replay ledgerC policy histC limits

  -- Atomic takeover swap at 4/4 saturation: b/1002 op 0 -> op 1 (cpu:1 -> max(1,1) = 1).
  let predId : GrantId := ⟨histB, 1002, 0, 0⟩
  let succId : GrantId := ⟨histB, 1002, 0, 1⟩
  check (← beginTakeoverSwap managedSess policy predId succId 1 3 (cpu 1) "stage-1") "expected takeover swap staged at 4/4"
  -- Idempotent replay of staged swap.
  check (← beginTakeoverSwap managedSess policy predId succId 1 3 (cpu 1) "stage-1") "expected staged swap replay"
  -- Effective demand MUST stay 4/4 (not 5!).
  let snapSwap ← inspect managedRo readers
  check ((← readUsedCpu snapSwap) == 4 && (← readAvailableCpu snapSwap) == 0)
    "expected effective demand 4/4 during swap"
  -- Cancel when local takeover did NOT commit -> leaves pred held, clears succ.
  cancelTakeoverSwap managedSess (Sql.Transaction.toWrite ledgerB) predId succId "stage-1"
  check ((← readUsedCpu (← inspect managedRo readers)) == 4) "expected 4/4 after swap cancel"
  -- Oversized swap (cpu: 2 replacing cpu: 1 at 4/4) must saturate without changing DB.
  check (!(← beginTakeoverSwap managedSess policy predId succId 1 3 (cpu 2) "stage-oversize")) "expected oversized swap saturated"
  -- Legacy gap recovery 1–3 deliberately bypass permitSwap after the old
  -- cancellation. These are pre-upgrade states, not legal new submissions.
  -- Case 1: restore a missing successor via completeTakeoverSwapWith.
  check (← beginTakeoverSwap managedSess policy predId succId 1 3 (cpu 1) "race1-tok") "expected takeover swap re-staged"
  check (← beginTakeoverSwap managedSess policy predId succId 1 3 (cpu 1) "race1-tok") "expected takeover swap re-staged replay"
  cancelTakeoverSwap managedSess (Sql.Transaction.toWrite ledgerB) predId succId "race1-tok"
  atomicLocalSwap ledgerB limits 1002 0 0 1 3 1
  check ((← completeTakeoverSwapWith managedSess policy predId succId 1 3 (cpu 1)) == .active) "completed swap"
  -- Complete takeover swap with mismatched tuple must fail.
  expectFail "conflicting completeTakeoverSwapWith tuple" <|
    completeTakeoverSwapWith managedSess policy predId succId 1 99 (cpu 1)
  -- Idempotent replay of both completeTakeoverSwapWith and completeTakeoverSwap.
  check ((← completeTakeoverSwapWith managedSess policy predId succId 1 3 (cpu 1)) == .active) "completed swap"
  completeTakeoverSwap managedSess predId succId
  let snapAfterSwap ← inspect managedRo readers
  let parsedAfterSwap : Snapshot ← IO.ofExcept (fromJson? snapAfterSwap)
  check (chargeFor parsedAfterSwap.usedUnits "cpu" == 4 &&
      parsedAfterSwap.heldGrants.all (·.swappingFrom.isNone) &&
      parsedAfterSwap.heldGrants.any (fun e => e.id == succId && e.held) &&
      !parsedAfterSwap.heldGrants.any (fun e => e.id == predId && e.held))
    "expected 4/4 with succId held and no residual swappingFrom after race 1"
  check (!(← acquireHold managedSess policy ⟨histA, 6, 0, 0⟩ 0 3 (cpu 1))) "expected a/6 still saturated after race 1"
  check (!(← acquireHold managedSess policy ⟨histB, 1003, 0, 0⟩ 0 3 (cpu 1))) "expected b/1003 still saturated after race 1"

  -- Legacy gap recovery 2: stage twice, cancel deletes succId, Caller 2
  -- commits locally, recover via reconcileLane (must upsert succId and release predId).
  let cPred : GrantId := ⟨histC, 2001, 0, 0⟩
  let cSucc : GrantId := ⟨histC, 2001, 0, 1⟩
  check (← beginTakeoverSwap managedSess policy cPred cSucc 1 3 (cpu 1) "race2-tok") "expected c/2001 swap staged"
  check (← beginTakeoverSwap managedSess policy cPred cSucc 1 3 (cpu 1) "race2-tok") "expected c/2001 swap staged replay"
  cancelTakeoverSwap managedSess (Sql.Transaction.toWrite ledgerC) cPred cSucc "race2-tok"
  atomicLocalSwap ledgerC limits 2001 0 0 1 3 1
  discard <| reconcileLane managedSess roLedgerC histC
  let parsedRace2 : Snapshot ← IO.ofExcept (fromJson? (← inspect managedRo readers))
  check (chargeFor parsedRace2.usedUnits "cpu" == 4 &&
      parsedRace2.heldGrants.all (·.swappingFrom.isNone) &&
      parsedRace2.heldGrants.any (fun e => e.id == cSucc && e.held) &&
      !parsedRace2.heldGrants.any (fun e => e.id == cPred && e.held))
    "expected 4/4 with cSucc held after reconcileLane race 2"
  check (!(← acquireHold managedSess policy ⟨histA, 6, 0, 0⟩ 0 3 (cpu 1))) "expected a/6 still saturated after race 2"

  -- Legacy gap recovery 3: releaseHold on unheld pred with locally-held
  -- succ on same (req, gen) delegates to reconcileLane and preserves 4/4 coverage.
  releaseLocal ledgerB 1001 0 0
  check ((← reconcileLane managedSess roLedgerB histB) == 1) "expected b/1001/0 released"
  let bPred5 : GrantId := ⟨histB, 1005, 0, 0⟩
  let bSucc5 : GrantId := ⟨histB, 1005, 0, 1⟩
  check (← acquireHold managedSess policy bPred5 0 3 (cpu 1)) "expected b/1005/0 acquire"
  grantLocal ledgerB limits 1005 0 0 3 1
  check (← beginTakeoverSwap managedSess policy bPred5 bSucc5 1 3 (cpu 1) "race3-tok") "expected b/1005 swap staged"
  cancelTakeoverSwap managedSess (Sql.Transaction.toWrite ledgerB) bPred5 bSucc5 "race3-tok"
  atomicLocalSwap ledgerB limits 1005 0 0 1 3 1
  releaseHold managedSess roLedgerB bPred5
  let parsedRace3 : Snapshot ← IO.ofExcept (fromJson? (← inspect managedRo readers))
  check (chargeFor parsedRace3.usedUnits "cpu" == 4 &&
      parsedRace3.heldGrants.all (·.swappingFrom.isNone) &&
      parsedRace3.heldGrants.any (fun e => e.id == bSucc5 && e.held) &&
      !parsedRace3.heldGrants.any (fun e => e.id == bPred5 && e.held))
    "expected 4/4 with bSucc5 held after releaseHold race 3"
  check (!(← acquireHold managedSess policy ⟨histA, 6, 0, 0⟩ 0 3 (cpu 1))) "expected a/6 still saturated after race 3"

  -- Optional per-lane fairness cap (maxPerLane = 2 on global cpu = 4).
  setupProvision managedFairSess wireHistory fleetScope fairPolicy "demo" "a" histA origA (some allocA)
  attachEnroll managedFair managedFairSess wireHistory fleetScope (some fairPolicy) "demo" "b" histB origB (some allocB)
  check (← acquireHold managedFairSess fairPolicy ⟨histA, 1, 0, 0⟩ 0 3 (cpu 1)) "fair a/1"
  check (← acquireHold managedFairSess fairPolicy ⟨histA, 2, 0, 0⟩ 0 3 (cpu 1)) "fair a/2"
  check (!(← acquireHold managedFairSess fairPolicy ⟨histA, 3, 0, 0⟩ 0 3 (cpu 1))) "fair cap blocks a/3"
  check (← acquireHold managedFairSess fairPolicy ⟨histB, 1001, 0, 0⟩ 0 3 (cpu 1)) "fair b/1001"
  check (← acquireHold managedFairSess fairPolicy ⟨histB, 1002, 0, 0⟩ 0 3 (cpu 1)) "fair b/1002"
  check ((← readUsedCpu (← inspect (roOf "managed_fair") #[])) == 4) "fair pool 4/4"

  -- Settle everything on main pool and confirm 0 residual holds.
  releaseLocal ledgerB 1001 0 1
  releaseLocal ledgerB 1002 0 1
  releaseLocal ledgerB 1005 0 1
  releaseLocal ledgerC 2001 0 1
  discard <| reconcileLane managedSess roLedgerA histA
  discard <| reconcileLane managedSess roLedgerB histB
  discard <| reconcileLane managedSess roLedgerC histC
  let snapFinal ← inspect managedRo readers
  let parsedFinal : Snapshot ← IO.ofExcept (fromJson? snapFinal)
  check (chargeFor parsedFinal.usedUnits "cpu" == 0 &&
      chargeFor parsedFinal.availableUnits "cpu" == 4 &&
      parsedFinal.heldGrants.isEmpty)
    s!"expected 0 residual holds, got {snapFinal.compress}"

  -- H15 Concurrent Takeover: two callers stage the same (pred, succ) exchange
  -- with distinct stage tokens at full 4/4 saturation. Caller 1 cancels before
  -- Caller 2 commits locally; succ stays held, competing work is refused, and
  -- Caller 2's crash before completeTakeoverSwapWith recovers cleanly via reconcileLane.
  for inv in [10, 11, 12, 13] do
    let gid : GrantId := ⟨histA, inv.toUInt64, 0, 0⟩
    check (← acquireHold managedSess policy gid 0 3 (cpu 1)) s!"h15 acquire a/{inv}"
    grantLocal ledgerA limits inv.toUInt64 0 0 3 1
  let h15Pred : GrantId := ⟨histA, 10, 0, 0⟩
  let h15Succ : GrantId := ⟨histA, 10, 0, 1⟩
  check (← beginTakeoverSwap managedSess policy h15Pred h15Succ 1 3 (cpu 1) "caller-1") "h15 caller-1 staged"
  check (← beginTakeoverSwap managedSess policy h15Pred h15Succ 1 3 (cpu 1) "caller-2") "h15 caller-2 staged"
  let tokCountBoth ← managedRo s!"SELECT COALESCE(array_length(stage_tokens, 1), 0)::text FROM {ResourceReservedPostgres.table}.group_evaluation_grants WHERE request_id = 10 AND generation = 0 AND operation = 1" true
  check (tokCountBoth == "2") s!"h15 expected 2 distinct stage_tokens, got {tokCountBoth}"
  -- Caller 1 fails locally and cancels its lease before Caller 2 commits locally.
  cancelTakeoverSwap managedSess (Sql.Transaction.toWrite ledgerA) h15Pred h15Succ "caller-1"
  let succStateAfterC1 ← managedRo s!"SELECT json_build_object('held', held, 'swappingFrom', swapping_from, 'tokens', stage_tokens)::text FROM {ResourceReservedPostgres.table}.group_evaluation_grants WHERE request_id = 10 AND generation = 0 AND operation = 1" true
  let succObj ← IO.ofExcept (Json.parse succStateAfterC1)
  check ((succObj.getObjValAs? Bool "held").toOption == some true &&
         (succObj.getObjValAs? Nat "swappingFrom").toOption == some 0 &&
         (succObj.getObjValAs? (Array String) "tokens").toOption == some #["caller-2"])
    s!"h15 expected succ held under caller-2 after caller-1 cancel, got {succStateAfterC1}"
  -- Competing work at 4/4 saturation MUST stay refused!
  check (!(← acquireHold managedSess policy ⟨histA, 14, 0, 0⟩ 0 3 (cpu 1))) "h15 expected a/14 saturated"
  check (!(← acquireHold managedSess policy ⟨histB, 1006, 0, 0⟩ 0 3 (cpu 1))) "h15 expected b/1006 saturated"
  -- Caller 2 commits locally and crashes/restarts before completeTakeoverSwapWith.
  atomicLocalSwap ledgerA limits 10 0 0 1 3 1
  discard <| reconcileLane managedSess roLedgerA histA
  let parsedH15 : Snapshot ← IO.ofExcept (fromJson? (← inspect managedRo readers))
  check (chargeFor parsedH15.usedUnits "cpu" == 4 &&
      chargeFor parsedH15.availableUnits "cpu" == 0 &&
      parsedH15.heldGrants.size == 4 &&
      parsedH15.heldGrants.all (·.swappingFrom.isNone) &&
      parsedH15.heldGrants.any (fun e => e.id == h15Succ && e.held) &&
      !parsedH15.heldGrants.any (fun e => e.id == h15Pred && e.held))
    s!"h15 expected exact 4/4 coverage with h15Succ held after reconcileLane"
  let leftTokens ← managedRo s!"SELECT COALESCE(array_length(stage_tokens, 1), 0)::text FROM {ResourceReservedPostgres.table}.group_evaluation_grants WHERE request_id = 10 AND generation = 0 AND operation = 1" true
  check (leftTokens == "0") s!"h15 expected cleared stage_tokens after reconcileLane, got {leftTokens}"
  check (!(← acquireHold managedSess policy ⟨histA, 14, 0, 0⟩ 0 3 (cpu 1))) "h15 expected a/14 still saturated"
  -- Verify final release when last caller cancels with no local commit.
  let h15Pred2 : GrantId := ⟨histA, 11, 0, 0⟩
  let h15Succ2 : GrantId := ⟨histA, 11, 0, 1⟩
  check (← beginTakeoverSwap managedSess policy h15Pred2 h15Succ2 1 3 (cpu 1) "solo-1") "h15 solo-1 staged"
  check (← beginTakeoverSwap managedSess policy h15Pred2 h15Succ2 1 3 (cpu 1) "solo-2") "h15 solo-2 staged"
  cancelTakeoverSwap managedSess (Sql.Transaction.toWrite ledgerA) h15Pred2 h15Succ2 "solo-1"
  check ((← managedRo s!"SELECT count(*)::text FROM {ResourceReservedPostgres.table}.group_evaluation_grants WHERE request_id = 11 AND generation = 0 AND operation = 1 AND held" true) == "1")
    "h15 expected solo-2 to keep succ2 held"
  cancelTakeoverSwap managedSess (Sql.Transaction.toWrite ledgerA) h15Pred2 h15Succ2 "solo-2"
  check ((← managedRo s!"SELECT count(*)::text FROM {ResourceReservedPostgres.table}.group_evaluation_grants WHERE request_id = 11 AND generation = 0 AND operation = 1" true) == "0")
    "h15 expected succ2 deleted after last stage token cancelled"
  -- Settle H15 grants cleanly.
  releaseLocal ledgerA 10 0 1
  releaseLocal ledgerA 11 0 0
  releaseLocal ledgerA 12 0 0
  releaseLocal ledgerA 13 0 0
  discard <| reconcileLane managedSess roLedgerA histA
  let parsedH15Final : Snapshot ← IO.ofExcept (fromJson? (← inspect managedRo readers))
  check (chargeFor parsedH15Final.usedUnits "cpu" == 0 && parsedH15Final.heldGrants.isEmpty)
    "h15 expected 0 residual holds after cleanup"

  writerCuts managedSess managedRo ledgerA ledgerB (sessOf "ledger_a") histA histB policy limits

  -- Pure Policy.equiv check (limit reordering invariant).
  let p1 : Policy := { pool := "p", resourceLimits := #[⟨"mem", 2⟩, ⟨"cpu", 4⟩], maxPerLane := some 2 }
  let p2 : Policy := { pool := "p", resourceLimits := #[⟨"cpu", 4⟩, ⟨"mem", 2⟩], maxPerLane := some 2 }
  check (p1.equiv p2) "expected Policy.equiv to ignore limit order"
  check (!(p1.equiv { p2 with maxPerLane := none })) "expected Policy.equiv to detect maxPerLane diff"
  IO.println "SharedGroupEvaluationBudget: ok"

def main (args : List String) : IO Unit := do
  let [psql, services] := args
    | throw (IO.userError "usage: SharedGroupEvaluationBudget PSQL SERVICES_FILE")
  try runMain psql services
  finally Hydra.Sql.Postgres.closePool
