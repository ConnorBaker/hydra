import HydraElasticityPostgres.WarmPool
import HydraCompletionApi.ResourceReservation.Json

open Hydra.Completion
open Hydra.Controller.WarmPool
open Hydra.Sql.Postgres (Transaction transactionOn)
open Hydra.Agent (WorkerInstance)

private abbrev Pool := ResourceReservation.Store

private def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def reject (op : IO α) (message : String) : IO Unit := do
  let .error _ ← op.toBaseIO | throw (IO.userError message)

private def config (history : String) : Hydra.Controller.WarmPool.Postgres.Config :=
  ⟨history, "fleet", #[⟨"cpu", 2⟩, ⟨"gpu", 0⟩], String.ofList (List.replicate 64 'a'), #[19, 20]⟩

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

def seed (tx : Transaction) (file : System.FilePath) : IO Unit := do
  let base := config ""
  let pool ← ResourceReservedPostgres.openWith tx base.pool base.limits
  let some pin := pool.authority.lineage | throw (IO.userError "missing named history")
  let c := config pin.identity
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
  reject (ledger.reopen 19 old) "late worker binding overwrote the successor"
  reject (ledger.closeIdle 20 1) "late close accepted"
  reject (ledger.observe 19) "old epoch continued to read"
  demand replacement true (some next) 2

-- Keep a real grant uncommitted until closeIdle is blocked on this writer.
-- A decision using the waiting statement's snapshot would miss the grant.
private def blockedClose (tx : Transaction) (c : Config) (ledger : Ledger) : IO Unit := do
  let waitFor := fun condition => s!"SET LOCAL statement_timeout = '10s';
    DO $$ BEGIN LOOP EXIT WHEN EXISTS (
      SELECT FROM pg_locks WHERE {condition});
      PERFORM pg_sleep(0.01); END LOOP; END $$;"
  let wait := waitFor "NOT granted AND pg_backend_pid() = ANY(pg_blocking_pids(pid))"
  let pause ← IO.mkRef false
  let writer : Transaction := fun sql ro => do
    tx (if ← pause.get then sql ++ ";" ++ wait else sql) ro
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
  let original ← openLedger tx c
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
  check (← original.closeIdle 19 4) "failed a fresh close"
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
  demand active false (some next) 5
  discard <| tx "DELETE FROM hydra_resource_reserved.warm_workers WHERE claimant = 20" false
  reject (active.observe 19) "accepted incomplete roster"
  reject (openLedger tx c) "silently recreated missing gate"

end WarmTest

def main : List String → IO Unit
  | ["seed", psql, path] => WarmTest.seed (transactionOn {cmd := psql}) path
  | ["recover", psql, path] => WarmTest.recover (transactionOn {cmd := psql}) path
  | _ => throw (IO.userError "expected seed|recover PSQL HISTORY_FILE")
