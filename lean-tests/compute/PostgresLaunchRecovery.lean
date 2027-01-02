import HydraCompletionPostgres.Evidence
import HydraWorker.ExecutionAuthority.Core
import HydraWorkerRecoveryPostgres.Service
import HydraCompletionPostgres.Reserved
import HydraTestSupport.Assertions

open Hydra.Agent.ExecutionAuthority Hydra.Agent.Recovery Hydra.Completion
open Hydra.TestSupport (requireProp)

private abbrev Attempt := Handle UInt64 UInt64 String
private abbrev Managed := ManagedJournal UInt64 UInt64 String

private abbrev require := @requireProp

private def pool := "hosted:launches"
private def slots : UInt64 := 3
private def descriptor := "exact 'request':\n|\x00"
private def boundary := "shared 'execution':\n|\x00"

private def original : Attempt := ⟨⟨1, 1⟩, ⟨1, 9, 0, descriptor⟩⟩
private def racing : Attempt := ⟨⟨2, 1⟩, original.dispatch⟩
private def abandoned : Attempt := ⟨⟨3, 1⟩, original.dispatch⟩
private def left : Attempt := ⟨⟨4, 1⟩, ⟨11, 41, 0, "left"⟩⟩
private def right : Attempt := ⟨⟨5, 1⟩, ⟨12, 52, 0, "right"⟩⟩

private def identity (attempt : Attempt) : ExecutionIdentity :=
  ⟨boundary, s!"{attempt.key.request}:{attempt.key.generation}:{attempt.dispatch.assignment}"⟩

private def managed (journal : Hydra.Agent.Recovery.Journal UInt64 UInt64 String) : IO Managed :=
  match journal.managed with
  | some managed => pure managed
  | none => throw (IO.userError "expected a managed PostgreSQL journal")

private def grant (store : ReservedStore UInt64 UInt64 String Decision Read) (attempt : Attempt)
    (expected : Option Authorized.Assignment := none) : IO Unit := do
  let dispatch := attempt.dispatch
  store.reserve attempt.key
  require ((← store.grant attempt.key dispatch.operation ⟨dispatch.claimant, expected, dispatch.descriptor⟩) =
    .grant (.recorded (.granted dispatch.assignment))) "expected an exact held grant"

private def race (store : ReservedStore) (journal : Hydra.Agent.Recovery.Journal UInt64 UInt64 String) :
    IO Unit := do
  let journal' ← managed journal
  grant store racing
  let start ← IO.Promise.new (α := Unit)
  let first ← IO.asTask (prio := .dedicated)
    (IO.wait start.result! *> journal'.claim racing (identity racing))
  let second ← IO.asTask (prio := .dedicated)
    (IO.wait start.result! *> journal'.claim racing (identity racing))
  start.resolve ()
  let replies ← (·, ·) <$> IO.ofExcept (← IO.wait first) <*> IO.ofExcept (← IO.wait second)
  require (replies = (.acquired, .alreadyClaimed) ∨ replies = (.alreadyClaimed, .acquired))
    "two independent transactions did not consume the permission exactly once"
  let current ← journal'.retireUnsettled racing (identity racing)
  require (current = false) "background recovery retired a current unrevoked grant"

private def request (a : Attempt) : GrantRecovery.Request UInt64 String :=
  ⟨a.dispatch.claimant, none, a.dispatch.descriptor⟩

private def submit (store : ReservedStore) (a : Attempt) :=
  store.grant a.key a.dispatch.operation (request a)

private def receipt (store : ReservedStore) (a : Attempt) :=
  store.lookupGrantReceipt a.key a.dispatch.operation (request a)

-- An EXCLUSIVE table lock blocks both SELECT FOR UPDATE calls directly.
-- Observe each fresh request at the pool, independently of task scheduling.
private def waitAtPool (psql : System.FilePath) (pid : Nat) (expected : String) : IO Unit := do
  let deadline := (← IO.monoMsNow) + 15000
  repeat
    let blocked ← IO.Process.run { cmd := psql.toString, args := #["-XqAtw", "-c", s!"
      SELECT string_agg(key, ',' ORDER BY key) FROM (
        SELECT CASE WHEN l.mode = 'AccessExclusiveLock' THEN 'open' ELSE
          substring(a.query FROM 'reserve_slot_grant[(][[:space:]]*([0-9]+),') END AS key
          FROM pg_locks l JOIN pg_stat_activity a USING (pid)
         WHERE l.relation = 'hydra_reserved_launch_completion.slot_pool'::regclass
           AND NOT l.granted AND l.mode IN ('RowShareLock', 'AccessExclusiveLock') AND {pid} = ANY(pg_blocking_pids(a.pid))
      ) AS waiting"] }
    if blocked.trimAscii == expected then return
    if (← IO.monoMsNow) ≥ deadline then
      throw (IO.userError s!"expected blocked grant requests {expected}, observed {blocked}")
    IO.sleep 25

private def lastSlot (psql : System.FilePath) (store : ReservedStore) : IO Unit := do
  let openPool := Hydra.Agent.RecoveryPostgres.openWith (.fixedTransaction (Hydra.Sql.Postgres.transactionOn { cmd := psql.toString })) pool slots
  let (peer, _) ← openPool
  store.reserve left.key
  peer.reserve right.key
  let baseline ← store.held
  require (baseline.size = 2 ∧ baseline.contains (original.key, 0) ∧ baseline.contains (racing.key, 0))
    "expected exactly the two original holds"
  let holder ← IO.Process.spawn {
    cmd := psql.toString, args := #["-XqAtw", "-v", "ON_ERROR_STOP=1"]
    stdin := .piped, stdout := .piped }
  let (first, second, opener) ← try
    holder.stdin.putStrLn "BEGIN; LOCK TABLE hydra_reserved_launch_completion.slot_pool IN EXCLUSIVE MODE;
      SELECT pg_backend_pid();"
    holder.stdin.flush
    let some pid := (← holder.stdout.getLine).trimAscii.toString.toNat?
      | throw (IO.userError "could not block the shared slot pool")
    let first ← IO.asTask (prio := .dedicated) (submit store left)
    waitAtPool psql pid "4"
    let second ← IO.asTask (prio := .dedicated) (submit peer right)
    waitAtPool psql pid "4,5"
    for a in [left, right] do
      require ((← store.authority a.key) = .pending none ∧ (← receipt peer a) = none)
        "contender already had an assignment or grant receipt"
    -- A concurrent opener must wait at the pool before CREATE INDEX can
    -- take ShareLock on the tag table. Even an existing index takes that
    -- lock. An early grant probe would also retain a conflicting lock.
    let opener ← IO.asTask (prio := .dedicated) openPool
    waitAtPool psql pid "4,5,open"
    holder.stdin.putStrLn "\\set ON_ERROR_STOP off\nLOCK TABLE hydra_reserved_launch_completion.slot_grants IN ACCESS EXCLUSIVE MODE NOWAIT;\n\\echo :SQLSTATE\n\\set ON_ERROR_STOP on"
    holder.stdin.flush
    require ((← holder.stdout.getLine).trimAscii == "00000") "pool waiter retained the tag table"
    pure (first, second, opener)
  finally
    holder.stdin.putStrLn "ROLLBACK;\n\\q"
    holder.stdin.flush
    require ((← holder.wait) = 0) "could not release the pool barrier"
  discard <| IO.ofExcept (← IO.wait opener)
  let replies ← (·, ·) <$> IO.ofExcept (← IO.wait first) <*> IO.ofExcept (← IO.wait second)
  let (winner, loser) ← match replies with
    | (.grant (.recorded (.granted 0)), .reservationRefused) => pure (left, right)
    | (.reservationRefused, .grant (.recorded (.granted 0))) => pure (right, left)
    | _ => throw (IO.userError "expected one fresh grant and one capacity refusal")
  -- Replaying a tagged comparison need not write a placeholder or lock
  -- the generation. Inspect relation locks inside the grant transaction.
  let probe ← IO.mkRef false
  let replayTx : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    let extra := if ← probe.get then "
      ; DO $$ BEGIN IF EXISTS (SELECT 1 FROM pg_locks WHERE pid = pg_backend_pid()
        AND relation = 'hydra_reserved_launch_completion.recoverable_requests'::regclass AND granted
        AND mode IN ('RowShareLock','RowExclusiveLock')) THEN RAISE EXCEPTION 'replay locked generation'; END IF; END $$" else ""
    Hydra.Sql.Postgres.transactionOn { cmd := psql.toString } (sql ++ extra) ro
  let (reopened, journal) ← Hydra.Agent.RecoveryPostgres.openWith (.fixedTransaction replayTx) pool slots
  let checkAndRetire := fun (a : Attempt) => do
    require ((← receipt peer a) = some (.recorded (.granted 0))) "missing original grant receipt"
    probe.set true
    let replay ← submit reopened a
    probe.set false
    require (replay = .grant (.recorded (.granted 0)) ∧
      (← reopened.dispatch a.key) = some a.dispatch) "exact replay lost the dispatch"
    let held ← peer.held
    require (held.size = 3 ∧ held.contains (a.key, 0) ∧ baseline.all held.contains)
      "the grant changed another hold or exceeded the last slot"
    require ((← journal.retire a) = .unused) "unused winner did not retire"
    require (← store.release a.key 0) "unused winner did not release its slot"
  require ((← receipt store loser) = none ∧ (← submit reopened loser) = .reservationRefused ∧
    (← receipt peer loser) = none ∧
    (← peer.authority loser.key) = .pending none) "capacity refusal changed the losing request"
  checkAndRetire winner
  require ((← submit reopened loser) = .grant (.recorded (.granted 0)))
    "the refused operation could not take the released slot"
  checkAndRetire loser

-- An ordinary evidence pool cannot be promoted or used as a publication authority by a caller.
example (_pool : Postgres.Evidence.Pool) (_managed : Postgres.Evidence.ManagedPool) : True := by
  fail_if_success have : Postgres.Evidence.ManagedPool := _pool
  fail_if_success have : Postgres.Evidence.PublicationAuthority := _pool
  fail_if_success have : Postgres.Evidence.PublicationAuthority := _managed
  fail_if_success
    suffices Postgres.Evidence.ManagedPool from trivial
    constructor
  fail_if_success
    suffices Postgres.Evidence.PublicationAuthority from trivial
    constructor
  trivial

private def fixed (psql : System.FilePath) : Hydra.Agent.RecoveryPostgres.LaunchAuthority :=
  .fixedTransaction (Hydra.Sql.Postgres.transactionOn { cmd := psql.toString })

private def result := "retained native result".toUTF8
private def occurrence : ExecutionIdentity := ⟨"evidence", "first"⟩

private def rejected (action : IO α) (reason : String) : IO Unit := do
  let .error error ← action.toBaseIO | throw (IO.userError s!"expected rejection: {reason}")
  require (error.toString.contains reason) s!"unexpected rejection: {error}"

-- Mutate only the occurrence, not the key. A bare INSERT success is not
-- authority to launch. A retry on the original grant must remain possible.
private def changedOccurrence (psql : System.FilePath) (schema : String) (authority : Managed) : IO Unit := do
  let sql := fun stmt => Hydra.Sql.Postgres.transactionOn { cmd := psql.toString } stmt false
  discard <| sql s!"CREATE FUNCTION {schema}.change_occurrence() RETURNS trigger LANGUAGE plpgsql AS $$
    BEGIN NEW.occurrence := 'other'; RETURN NEW; END; $$;
    CREATE TRIGGER different BEFORE INSERT ON {schema}.launches
      FOR EACH ROW EXECUTE FUNCTION {schema}.change_occurrence()"
  try
    rejected (authority.claim original occurrence) "incorrect launch claim"
    require ((← authority.read original).isNone) "wrong claim was committed"
  finally discard <| sql s!"DROP FUNCTION {schema}.change_occurrence() CASCADE"

private def seedEvidence (psql : System.FilePath) : IO Unit := do
  let (authority, _) ← Postgres.Evidence.openManagedPool (fixed psql) pool 1
  let store := authority.pool.store
  let guard ← managed authority.journal
  let ⟨key, dispatch⟩ := original
  -- An identical scalar grant is already held, but grants and permissions
  -- in that namespace cannot be consumed in this one.
  require ((← guard.claim original occurrence) = .refused) "claimed the scalar grant"
  grant store original
  changedOccurrence psql "hydra_reserved_evidenced" guard
  require ((← guard.claim original occurrence) = .acquired) "missing managed evidenced permission"
  let some live ← authority.readLaunchable original | throw (IO.userError "no current claim")
  require (live.identity = occurrence ∧ live.quiescence.isNone) "wrong launchable occurrence"
  rejected (store.release key dispatch.assignment) "slot settlement requires exact launch closure"
  let .committed ← store.resolve key dispatch.claimant dispatch.assignment (.succeeded result)
    | throw (IO.userError "missing evidenced decision")
  require ((← authority.readLaunchable original).isNone) "terminal claim remained launchable"
  rejected (store.release key dispatch.assignment) "slot settlement requires exact launch closure"

private def recoverEvidence (psql : System.FilePath) : IO Unit := do
  let client := fixed psql
  rejected (Postgres.Evidence.openPool client pool 1) "different pool or routing authority"
  let (authority, _) ← Postgres.Evidence.openManagedPool client pool 1
  let store := authority.pool.store
  let guard ← managed authority.journal
  let ⟨key, dispatch⟩ := original
  let some lineage := store.lineage | throw (IO.userError "missing evidence lineage")
  require (authority.journal.lineage.any fun pin =>
    pin.domain == lineage.domain && pin.identity == lineage.identity) "launch and result histories differ"
  let .terminal (.succeeded bytes) ← store.read key | throw (IO.userError "lost terminal evidence")
  require (bytes == result) "altered terminal evidence"
  let #[attempt] ← guard.unsettled occurrence.boundary | throw (IO.userError "lost held occurrence")
  require (attempt.handle = original ∧ attempt.occurrence = occurrence.occurrence)
    "held occurrence changed on restart"
  require (← guard.retireUnsettled original occurrence) "could not retire terminal claim"
  require (!(← guard.recordQuiet original ⟨identity original, "joined"⟩)) "accepted scalar occurrence"
  rejected (store.release key dispatch.assignment) "slot settlement requires exact launch closure"
  let sql := fun command => Hydra.Sql.Postgres.transactionOn { cmd := psql.toString } command false
  discard <| sql "ALTER TABLE hydra_reserved_evidenced.slot_grants DISABLE TRIGGER require_launch_settlement"
  rejected (store.release key dispatch.assignment) "evidenced ledger changed"
  rejected (Postgres.Evidence.openManagedPool client pool 1) "different pool or routing authority"
  discard <| sql "ALTER TABLE hydra_reserved_evidenced.slot_grants ENABLE TRIGGER require_launch_settlement;
    ALTER TABLE hydra_reserved_evidenced.launches RENAME TO missing"
  rejected (Postgres.Evidence.openManagedPool client pool 1) "different pool or routing authority"
  discard <| sql "ALTER TABLE hydra_reserved_evidenced.missing RENAME TO launches"
  require (← guard.recordQuiet original ⟨occurrence, "joined"⟩) "missing exact quiescence"
  require (← store.release key dispatch.assignment) "could not release the closed grant"
  require (!(← store.release key dispatch.assignment)) "released the same grant twice"

private def seed (executable : System.FilePath) : IO Unit := do
  let (store, journal) ← Hydra.Agent.RecoveryPostgres.openWith (Hydra.Agent.RecoveryPostgres.LaunchAuthority.fixedTransaction (Hydra.Sql.Postgres.transactionOn { cmd := executable.toString })) pool slots
  let plain ← ReservedPostgres.openWith (Hydra.Sql.Postgres.transactionOn { cmd := executable.toString }) pool slots
  grant store original
  seedEvidence executable
  require ((← plain.read original.key) = .unknown) "ordinary reserved store accessed launch history"
  let closed ← (store.release original.key original.dispatch.assignment).toBaseIO
  require (!closed.isOk) "release bypassed durable launch closure"
  require ((← journal.claim original) = .refused)
    "an unmanaged call consumed a permission without a recoverable occurrence"
  let journal' ← managed journal
  changedOccurrence executable "hydra_reserved_launch_completion" journal'
  let wrong := { original.dispatch with descriptor := "other descriptor" }
  require ((← journal'.claim ⟨original.key, wrong⟩ (identity original)) = .refused)
    "mismatched work descriptor acquired the held slot"
  race store journal
  grant store abandoned
  let conflict ← (journal'.claim abandoned (identity racing)).toBaseIO
  require (!conflict.isOk) "another grant acquired the same physical occurrence"
  require ((← journal.read abandoned) = .unrecorded)
    "a failed occurrence claim consumed another slot's permission"
  require ((← journal.retire abandoned) = .unused)
    "unused retirement did not close the launch permission"
  require ((← journal'.claim abandoned (identity abandoned)) = .refused)
    "a delayed claim stepped around the retirement tombstone"
  require (← store.release abandoned.key abandoned.dispatch.assignment) "unused hold did not settle"
  lastSlot executable store

private def loseReply (executable : System.FilePath) : IO Unit := do
  let (_, journal) ← Hydra.Agent.RecoveryPostgres.openWith (Hydra.Agent.RecoveryPostgres.LaunchAuthority.fixedTransaction (Hydra.Sql.Postgres.transactionOn { cmd := executable.toString })) pool slots
  let journal' ← managed journal
  let unobserved ← (journal'.claim original (identity original)).toBaseIO
  require (!unobserved.isOk) "fixture did not lose the committed claim reply"
  let some claim ← journal'.read original
    | throw (IO.userError "claim failed before commit")
  require (claim.identity = identity original ∧ claim.quiescence = none)
    "lost reply did not leave the exact uncertain occurrence"

private def recover (executable : System.FilePath) : IO Unit := do
  recoverEvidence executable
  let (store, journal) ← Hydra.Agent.RecoveryPostgres.openWith (Hydra.Agent.RecoveryPostgres.LaunchAuthority.fixedTransaction (Hydra.Sql.Postgres.transactionOn { cmd := executable.toString })) pool slots
  for a in [left, right] do
    require ((← receipt store a) = some (.recorded (.granted 0)) ∧ (← store.dispatch a.key) = none)
      "restart lost the grant history or revived a settled contender"
  let journal' ← managed journal
  let exact := identity original
  let receipt : Quiescence := ⟨exact, "checked closed and drained:\n|\x00"⟩
  let backend : ManagedExecution UInt64 UInt64 String Unit := {
    scope := boundary
    occurrence := fun attempt => (identity attempt).occurrence
    execute := fun _ _ => throw (IO.userError "a recovering worker launched again")
    quiesce := fun _ _ => throw (IO.userError "a recovering worker repeated retained evidence")
  }
  -- Check the still-current dispatch before any retirement or replacement.
  let recovering ← openManagedWorker store journal backend
  require ((← recovering.bind original) = .bound) "cold worker failed to bind the live claim"
  let some observed ← recovering.observe original | throw (IO.userError "missing recovered claim")
  require (observed.phase = .active ∧ observed.reply.isNone) "replay invented a result or lost the active claim"
  require ((← recovering.start original) = .unavailable) "cold worker could relaunch the claimed occurrence"
  require ((← recovering.settle original) = .busy) "uncertain occurrence settled without evidence"
  require ((← store.held).contains (original.key, original.dispatch.assignment))
    "replay released the original slot"
  require ((← journal'.claim original exact) = .alreadyClaimed)
    "restart or lost reply reissued launch permission"
  let current ← journal'.unsettled boundary
  require (current.size = 2) "unexpected number of held managed occurrences"
  for attempt in [original, racing] do
    require (current.any fun entry => entry.handle == attempt &&
      entry.occurrence == (identity attempt).occurrence)
      "a cold process could not reconstruct an exact held managed occurrence"
  let installed ← journal'.recordQuiet original receipt
  require (installed = false) "evidence was accepted before retirement"
  let replacement : Attempt := {
    original with dispatch := { original.dispatch with operation := 2, assignment := 1 } }
  grant store replacement (some original.dispatch.assignment)
  require (← journal'.retireUnsettled original exact)
    "authority could not retire the superseded exact claim"
  require ((← journal'.claim original exact) = .refused)
    "superseded and retired grant rearmed launch permission"
  let ambiguous ← (store.release original.key original.dispatch.assignment).toBaseIO
  require (!ambiguous.isOk) "retiring an uncertain claim released capacity without evidence"
  let wrong ← journal'.recordQuiet original { receipt with identity := identity racing }
  require (wrong = false) "evidence for another occurrence closed the original claim"
  require (← journal'.recordQuiet original receipt)
    "exact positive evidence was refused"
  let contradictory ← journal'.recordQuiet original { receipt with evidence := "changed" }
  require (contradictory = false) "a different receipt replaced the first settlement evidence"
  let worker ← openManagedWorker store journal backend
  require ((← worker.bind original) = .bound) "cold worker could not recover the exact occurrence"
  require ((← worker.settle original) = .settled true) "retained evidence did not settle the exact hold"
  require ((← worker.settle original) = .settled false) "replayed settlement changed capacity"
  let held ← store.held
  require (held.contains (replacement.key, replacement.dispatch.assignment) &&
    held.contains (racing.key, racing.dispatch.assignment) && held.size = 2)
    "settlement disturbed another assignment"
  IO.println "PostgreSQL launch claims, retirement, and exact settlement survived writer recovery."

def main (args : List String) : IO Unit := do
  let [phase, executable] := args | throw (IO.userError "expected seed|lose-reply|recover PSQL")
  let executable := System.FilePath.mk executable
  match phase with
  | "seed" => seed executable
  | "lose-reply" => loseReply executable
  | "recover" => recover executable
  | _ => throw (IO.userError "unknown PostgreSQL launch fixture phase")
