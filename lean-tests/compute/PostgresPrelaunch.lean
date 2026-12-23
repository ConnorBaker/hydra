import HydraEvaluationPostgres.Journal
import HydraEvaluationNixCache.Profiles
import HydraEvaluationNixCacheLaws.Profiles

open Hydra.Evaluator Hydra.Evaluator.Journal

private abbrev BytesStore := Store ByteArray ByteArray ByteArray

private def profile : Profiles.Profile :=
  { key := "postgres", source := "source.nix", bindingDescriptor := some ManagedIets.profileDescriptor }

private def executable := "/fixture/iets"
private def token := ByteArray.mk (Array.replicate 32 255)
private def binding := Profiles.journalBinding (profile.binding executable) (some token)
private def outcome := IetsJournal.encodeTerminal (.prelaunchRejected "retired before launch")
private def unused : Attempt := ⟨1, 0⟩
private def running : Attempt := ⟨1, 1⟩
private def ordinary : Attempt := ⟨1, 2⟩
private def lost : Attempt := ⟨1, 3⟩
private def lostStart : Attempt := ⟨1, 4⟩

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def journalTx (psql : System.FilePath) : Hydra.Sql.Postgres.Transaction :=
  Hydra.Sql.Postgres.transactionOnRepeatableRead { cmd := psql.toString }

-- Stop the managed owner precisely after binding, before launching a producer.
private def service (journal : BytesStore) : IO Profiles.Service :=
  Profiles.openService journal executable #[profile] (managedIets := some fun attempt p exe operation =>
    journal.begin attempt (Profiles.journalBinding (p.binding exe) (some operation)))

private def start (worker : Profiles.Service) (attempt : Attempt) : IO Profiles.Admission := do
  let .ok result ← worker.start ⟨attempt, profile.key⟩ (some (profile.binding executable)) (some token)
    | throw (IO.userError "valid attributed Start was refused")
  return result

private def checkPage (journal : BytesStore) (attempt : Attempt) (sealed : Bool) : IO Unit := do
  let .page page ← journal.reader.readPage attempt 0 1 | throw (IO.userError "missing attempt")
  require (page.source == binding && page.reports.isEmpty && page.attempt == attempt &&
    page.terminal == (if sealed then some ⟨0, outcome⟩ else none)) "unexpected binding or terminal"

private def waitBlocked (psql : System.FilePath) (pid : Nat) : IO Unit := do
  for _ in [:100] do
    let blocked ← IO.Process.run { cmd := psql.toString, args := #["-XqAtw", "-c", s!"
      SELECT EXISTS (SELECT FROM pg_stat_activity
        WHERE datname = current_database() AND {pid} = ANY(pg_blocking_pids(pid)))"] }
    if blocked.trimAscii == "t" then return
    IO.sleep 10
  throw (IO.userError "expected a competing transaction blocked on the attempt")

-- Hold the first journal function's transaction open until the other client
-- blocks on that same key. A rollback must let the waiting client win instead.
private def race (psql : System.FilePath) (journal : BytesStore) (worker : Profiles.Service)
    (attempt : Attempt) (retireFirst commit : Bool) : IO Unit := do
  let holder ← IO.Process.spawn {
    cmd := psql.toString, args := #["-XqAtw", "-v", "ON_ERROR_STOP=1"]
    stdin := .piped, stdout := .piped }
  try
    let args := s!"{attempt.invocation}, {attempt.number}, source"
    let call := if retireFirst then s!"prelaunch_attempt({args}, outcome)" else s!"begin_attempt({args})"
    holder.stdin.putStrLn s!"BEGIN ISOLATION LEVEL READ COMMITTED;
      SET LOCAL synchronous_commit = on;
      SELECT pg_backend_pid(), hydra_evaluation_journal.{call}
      FROM hydra_evaluation_journal.attempts WHERE invocation = 1 AND number = 0;"
    holder.stdin.flush
    let [pid, "created"] := (← holder.stdout.getLine).trimAscii.toString.splitOn "|"
      | throw (IO.userError "could not hold an uncommitted attempt")
    let some pid := pid.toNat? | throw (IO.userError "invalid backend pid")
    let contender ← IO.asTask (prio := .dedicated) do
      if retireFirst then
        require ((← start worker attempt) == (if commit then .existing else .admitted))
          "Start disagreed with the prelaunch transaction"
      else
        require ((← PostgresJournal.prelaunchWith (journalTx psql) attempt binding outcome) ==
          (if commit then .occupied else .created)) "prelaunch disagreed with the Start transaction"
    waitBlocked psql pid
    let .unknown ← journal.reader.readPage attempt 0 1
      | throw (IO.userError "uncommitted attempt visible to reader")
    holder.stdin.putStrLn (if commit then "COMMIT;" else "ROLLBACK;")
    holder.stdin.flush
    IO.ofExcept (← IO.wait contender)
    checkPage journal attempt (retireFirst == commit)
  finally
    holder.stdin.putStrLn "\\q"
    holder.stdin.flush
    require ((← holder.wait) == 0) "failed to finish the held transaction"

private def checkHistory (psql : System.FilePath) (journal : BytesStore) (worker : Profiles.Service) :
    IO Unit := do
  let retire := PostgresJournal.prelaunchWith (journalTx psql)
  for attempt in [running, ordinary, unused] do
    require ((← start worker attempt) == .existing) "delayed Start obtained a fresh admission"
    require ((← retire attempt (binding.push 0) outcome) == .conflict) "different source accepted"
    checkPage journal attempt (attempt != running)
  let other := ByteArray.mk (Array.replicate 32 254)
  let .error .bindingConflict ← worker.start ⟨unused, profile.key⟩ (some (profile.binding executable)) (some other)
    | throw (IO.userError "delayed Start accepted another operation token")
  require ((← retire running binding outcome) == .occupied) "unsealed begin retired"
  require ((← retire ordinary binding outcome) == .occupied) "ordinary seal supplied prelaunch provenance"
  require ((← retire ordinary binding ByteArray.empty) == .occupied) "ordinary outcome affected provenance"
  require ((← retire unused binding outcome) == .replayed) "prelaunch provenance lost"
  require ((← retire unused binding (outcome.push 0)) == .conflict) "different outcome replayed"
  require ((← journal.append unused 0 ByteArray.empty) == .closed) "sealed attempt admitted a report"
  for number in [0, 1, 2, 3] do
    let retired := number == 0 || number == 3
    require ((← retire ⟨2, number⟩ binding outcome) == (if retired then .replayed else .occupied))
      "lost the winning transaction's provenance"

private def seed (psql : System.FilePath) : IO Unit := do
  -- A legacy zero-report seal must not acquire prelaunch provenance during migration.
  let _ ← IO.Process.run { cmd := psql.toString, args := #["-Xqw", "-v", "ON_ERROR_STOP=1", "-c", "
    CREATE SCHEMA hydra_evaluation_journal;
    CREATE TABLE hydra_evaluation_journal.attempts (
      invocation numeric(20,0), number numeric(20,0), source bytea NOT NULL,
      next_ordinal numeric NOT NULL DEFAULT 0, outcome bytea, PRIMARY KEY (invocation, number));
    INSERT INTO hydra_evaluation_journal.attempts VALUES (0, 0, '', 0, '');"] }
  let journal ← PostgresJournal.openWith (journalTx psql)
  let worker ← service journal
  let retire := PostgresJournal.prelaunchWith (journalTx psql)
  require ((← retire ⟨0, 0⟩ ByteArray.empty ByteArray.empty) == .occupied) "legacy seal replayed"
  require ((← retire unused binding outcome) == .created) "unused attempt did not retire"
  require ((← start worker running) == .admitted) "ordinary Start failed"
  require ((← start worker ordinary) == .admitted) "second ordinary Start failed"
  require ((← journal.seal ordinary ⟨0, outcome⟩) == .sealed) "ordinary seal failed"
  race psql journal worker ⟨2, 0⟩ true true
  race psql journal worker ⟨2, 1⟩ false true
  race psql journal worker ⟨2, 2⟩ true false
  race psql journal worker ⟨2, 3⟩ false false
  checkHistory psql journal worker

def main (args : List String) : IO Unit := do
  match args with
  | ["seed", psql] => seed psql
  | ["lose-reply", wrapper] =>
    let worker ← service (← PostgresJournal.openWith (journalTx wrapper))
    let admission ← (start worker lostStart).toBaseIO
    require (!admission.isOk) "fixture did not lose the committed Start reply"
    let reply ← (PostgresJournal.prelaunchWith (journalTx wrapper) lost binding outcome).toBaseIO
    require (!reply.isOk) "fixture did not lose the committed prelaunch reply"
  | ["recover", psql] =>
    let journal ← PostgresJournal.openWith (journalTx psql)
    let worker ← service journal
    checkHistory psql journal worker
    checkPage journal lostStart false
    require ((← PostgresJournal.prelaunchWith (journalTx psql) lostStart binding outcome) == .occupied)
      "lost Start receipt permitted retirement"
    require ((← start worker lostStart) == .existing) "lost Start receipt permitted fresh admission"
    checkPage journal lost true
    require ((← start worker lost) == .existing) "reply loss allowed a delayed Start"
    require ((← PostgresJournal.prelaunchWith (journalTx psql) lost binding outcome) == .replayed)
      "could not recover the exact prelaunch receipt"
    require ((← journal.append running 0 ByteArray.empty) == .appended) "running producer lost its attempt"
    require ((← PostgresJournal.prelaunchWith (journalTx psql) running binding outcome) == .occupied) "prefix retired"
    IO.println "PostgreSQL Start and prelaunch preserved the winning binding across reply loss and restart"
  | _ => throw (IO.userError "expected seed|lose-reply|recover and psql")
