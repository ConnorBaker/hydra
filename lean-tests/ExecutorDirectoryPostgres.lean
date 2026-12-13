import Hydra.Controller.ExecutorDirectory.Postgres

open Hydra.Controller.ExecutorDirectory
open Hydra.Agent (WorkerInstance)
open Hydra.Completion.Postgres (transactionOn Transaction)

private def expect (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def pin : Identity :=
  ⟨"hydra_resource_reserved", String.ofList (List.replicate 64 'a'), String.ofList (List.replicate 64 'b')⟩

private def evaluation := Role.evaluation 18446744073709551615 "journal:'α\n"
private def build := Role.realization 18446744073709551615
private def addr : Address := ⟨"worker.internal", 50072⟩

private def race (left right : IO Bool) : IO Bool := do
  let a ← IO.asTask (prio := .dedicated) left
  let b ← IO.asTask (prio := .dedicated) right
  let x ← IO.ofExcept (← IO.wait a)
  let y ← IO.ofExcept (← IO.wait b)
  expect (x != y) "expected exactly one successful comparison"
  return x

private def seed (psql : System.FilePath) (execute : Transaction) : IO Unit := do
  let .error _ ← (Postgres.openProvider psql pin).toBaseIO
    | throw (IO.userError "opened an unprovisioned directory")
  Postgres.provision execute pin
  let left ← Postgres.openProvider psql pin
  let right ← Postgres.openProvider psql pin
  let first ← IO.ofExcept (WorkerInstance.parse "first")
  let second ← IO.ofExcept (WorkerInstance.parse "second")
  let winner ← race (left.update pin build 0 (.register first addr))
    (right.update pin build 0 (.register second addr))
  let s ← right.read
  expect (s.revision build == 1 && (s.lookup build).any
    (fun e => e.worker == (if winner then first else second) && e.route == addr && !e.draining))
    "competing registration lost its winner"
  expect (← left.update pin evaluation 0 (.register first ⟨"127.0.0.1", 50062⟩))
    "one role interfered with the other"
  let withdrew ← race (left.update pin build 1 .withdraw) (right.update pin build 1 .drain)
  let after ← left.read
  expect (after.revision build == 2 && after.revision evaluation == 1 &&
    (if withdrew then (after.lookup build).isNone else (after.lookup build).any (·.draining)))
    "competing withdrawal or drain changed the wrong role"
  -- Lose the positive reply after commit, then reopen in another process.
  let uncertain ← Postgres.openWith (fun sql readOnly => do
    let reply ← execute sql readOnly
    if reply == "t" then throw (IO.userError "lost reply")
    return reply) pin
  let .error _ ← (uncertain.update pin evaluation 1 .withdraw).toBaseIO
    | throw (IO.userError "could not exercise reply loss")

-- Hold the role table until the actual provider has checked the pin and
-- is waiting to access the role. A rival changing a non-key pin column
-- must lose at NOWAIT. Without FOR SHARE it can replace both rows.
private def checkPinLock (execute : Transaction) (action : IO Bool) : IO Unit := do
  let waitFor (condition : String) := s!"SET LOCAL statement_timeout = '10s'; DO $$ BEGIN LOOP EXIT WHEN EXISTS
    (SELECT FROM pg_locks WHERE relation = 'hydra_executor_directory.roles'::regclass
      AND database = (SELECT oid FROM pg_database WHERE datname = current_database())
      AND {condition}); PERFORM pg_sleep(0.01); END LOOP; END $$;"
  let block := "SET LOCAL lock_timeout = '5s';
    LOCK TABLE hydra_executor_directory.roles IN ACCESS EXCLUSIVE MODE;"
  let wait := waitFor "NOT granted AND pg_backend_pid() = ANY(pg_blocking_pids(pid))"
  let replace := "DO $$ BEGIN
    PERFORM 1 FROM hydra_executor_directory.pin FOR NO KEY UPDATE NOWAIT;
    UPDATE hydra_executor_directory.pin SET history = decode(repeat('d',64),'hex');
    UPDATE hydra_executor_directory.roles SET host = convert_to('other','UTF8') WHERE worker IS NOT NULL;
    EXCEPTION WHEN lock_not_available THEN RETURN; END $$;
    SELECT encode(history,'hex') FROM hydra_executor_directory.pin;"
  let rival ← IO.asTask (prio := .dedicated) (execute (block ++ wait ++ replace) false)
  discard <| execute (waitFor "granted AND mode = 'AccessExclusiveLock'") true
  let observed ← action.toBaseIO
  let history ← IO.ofExcept (← IO.wait rival)
  expect (history == pin.history) "provider allowed the reservation history to change during role access"
  expect (← IO.ofExcept observed) "provider did not access the original route"

private def recover (psql : System.FilePath) (execute : Transaction) : IO Unit := do
  Postgres.provision execute pin
  let stale := { pin with scope := pin.history }
  let .error _ ← (Postgres.provision execute stale).toBaseIO
    | throw (IO.userError "repinned a provisioned directory")
  let p ← Postgres.openProvider psql pin
  let s ← p.read
  expect (s.revision evaluation == 2 && (s.lookup evaluation).isNone && s.revision build == 2)
    "reopening reset a comparison or lost a committed withdrawal"
  let worker ← IO.ofExcept (WorkerInstance.parse "replaced")
  let resume := Change.register worker addr
  expect (!(← p.update stale evaluation 2 resume) && !(← p.update pin evaluation 0 resume) &&
    !(← p.update pin evaluation 2 .drain) && !(← p.update pin evaluation 2 .withdraw))
    "wrong activation, stale comparison or missing role was accepted"
  expect (← p.update pin evaluation 2 resume) "could not replace withdrawn role"
  expect (!(← p.update pin evaluation 1 .withdraw) && (← p.read).revision evaluation == 3)
    "delayed withdrawal removed replacement"
  checkPinLock execute (do return ((← p.read).lookup evaluation).any (·.route == addr))
  checkPinLock execute (p.update pin evaluation 3 .drain)
  expect (((← p.read).lookup evaluation).any (·.draining)) "missing drain after pin comparison"

def main (args : List String) : IO Unit := do
  let [mode, psql] := args | throw (IO.userError "expected mode and psql")
  let execute := transactionOn { cmd := psql }
  match mode with
  | "seed" => seed psql execute
  | "recover" => recover psql execute
  | _ => throw (IO.userError "expected seed or recover")
