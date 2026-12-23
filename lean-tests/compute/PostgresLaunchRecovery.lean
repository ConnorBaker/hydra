import HydraCompletionPostgres.Evidence
import HydraWorker.ExecutionAuthority.Core
import HydraWorkerRecoveryPostgres.Service
import HydraCompletionPostgres.Reserved

open Hydra.Agent.ExecutionAuthority Hydra.Agent.Recovery Hydra.Completion

private abbrev Attempt := Handle UInt64 UInt64 String
private abbrev Managed := ManagedJournal UInt64 UInt64 String

private def require (condition : Prop) [Decidable condition] (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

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
    (IO.wait start.result! *> journal'.claim racing.key racing.dispatch (identity racing))
  let second ← IO.asTask (prio := .dedicated)
    (IO.wait start.result! *> journal'.claim racing.key racing.dispatch (identity racing))
  start.resolve ()
  let replies ← (·, ·) <$> IO.ofExcept (← IO.wait first) <*> IO.ofExcept (← IO.wait second)
  require (replies = (.acquired, .alreadyClaimed) ∨ replies = (.alreadyClaimed, .acquired))
    "two independent transactions did not consume the permission exactly once"
  let current ← journal'.retireUnsettled racing.key racing.dispatch (identity racing)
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
        SELECT substring(a.query FROM 'reserve_slot_grant[(][[:space:]]*([0-9]+),') AS key
          FROM pg_locks l JOIN pg_stat_activity a USING (pid)
         WHERE l.relation = 'hydra_reserved_launch_completion.slot_pool'::regclass
           AND NOT l.granted AND l.mode = 'RowShareLock' AND {pid} = ANY(pg_blocking_pids(a.pid))
      ) AS waiting"] }
    if blocked.trimAscii == expected then return
    if (← IO.monoMsNow) ≥ deadline then
      throw (IO.userError s!"expected blocked grant requests {expected}, observed {blocked}")
    IO.sleep 25

private def lastSlot (psql : System.FilePath) (store : ReservedStore) : IO Unit := do
  let (peer, _) ← Hydra.Agent.RecoveryPostgres.openWith (Hydra.Agent.RecoveryPostgres.LaunchAuthority.fixedTransaction (Hydra.Sql.Postgres.transactionOn { cmd := psql.toString })) pool slots
  store.reserve left.key
  peer.reserve right.key
  let baseline ← store.held
  require (baseline.size = 2 ∧ baseline.contains (original.key, 0) ∧ baseline.contains (racing.key, 0))
    "expected exactly the two original holds"
  let holder ← IO.Process.spawn {
    cmd := psql.toString, args := #["-XqAtw", "-v", "ON_ERROR_STOP=1"]
    stdin := .piped, stdout := .piped }
  let (first, second) ← try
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
    pure (first, second)
  finally
    holder.stdin.putStrLn "ROLLBACK;\n\\q"
    holder.stdin.flush
    require ((← holder.wait) = 0) "could not release the pool barrier"
  let replies ← (·, ·) <$> IO.ofExcept (← IO.wait first) <*> IO.ofExcept (← IO.wait second)
  let (winner, loser) ← match replies with
    | (.grant (.recorded (.granted 0)), .reservationRefused) => pure (left, right)
    | (.reservationRefused, .grant (.recorded (.granted 0))) => pure (right, left)
    | _ => throw (IO.userError "expected one fresh grant and one capacity refusal")
  let (reopened, journal) ← Hydra.Agent.RecoveryPostgres.openWith (Hydra.Agent.RecoveryPostgres.LaunchAuthority.fixedTransaction (Hydra.Sql.Postgres.transactionOn { cmd := psql.toString })) pool slots
  let checkAndRetire := fun (a : Attempt) => do
    require ((← receipt peer a) = some (.recorded (.granted 0))) "missing original grant receipt"
    require ((← submit reopened a) = .grant (.recorded (.granted 0)) ∧
      (← reopened.dispatch a.key) = some a.dispatch) "exact replay lost the dispatch"
    let held ← peer.held
    require (held.size = 3 ∧ held.contains (a.key, 0) ∧ baseline.all held.contains)
      "the grant changed another hold or exceeded the last slot"
    require ((← journal.retire a.key a.dispatch) = .unused) "unused winner did not retire"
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

private def seedEvidence (psql : System.FilePath) : IO Unit := do
  let (authority, _) ← Postgres.Evidence.openManagedPool (fixed psql) pool 1
  let store := authority.pool.store
  let guard ← managed authority.journal
  let ⟨key, dispatch⟩ := original
  -- An identical scalar grant is already held, but grants and permissions
  -- in that namespace cannot be consumed in this one.
  require ((← guard.claim key dispatch occurrence) = .refused) "claimed the scalar grant"
  grant store original
  require ((← guard.claim key dispatch occurrence) = .acquired) "missing managed evidenced permission"
  let some live ← authority.readLaunchable key dispatch | throw (IO.userError "no current claim")
  require (live.identity = occurrence ∧ live.quiescence.isNone) "wrong launchable occurrence"
  rejected (store.release key dispatch.assignment) "slot settlement requires exact launch closure"
  let .committed ← store.resolve key dispatch.claimant dispatch.assignment (.succeeded result)
    | throw (IO.userError "missing evidenced decision")
  require ((← authority.readLaunchable key dispatch).isNone) "terminal claim remained launchable"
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
  require (attempt.key = key ∧ attempt.dispatch = dispatch ∧ attempt.occurrence = occurrence.occurrence)
    "held occurrence changed on restart"
  require (← guard.retireUnsettled key dispatch occurrence) "could not retire terminal claim"
  require (!(← guard.recordQuiet key dispatch ⟨identity original, "joined"⟩)) "accepted scalar occurrence"
  rejected (store.release key dispatch.assignment) "slot settlement requires exact launch closure"
  let sql := fun command => Hydra.Sql.Postgres.transactionOn { cmd := psql.toString } command false
  discard <| sql "ALTER TABLE hydra_reserved_evidenced.slot_grants DISABLE TRIGGER require_launch_settlement"
  rejected (store.release key dispatch.assignment) "evidenced ledger changed"
  rejected (Postgres.Evidence.openManagedPool client pool 1) "different pool or routing authority"
  discard <| sql "ALTER TABLE hydra_reserved_evidenced.slot_grants ENABLE TRIGGER require_launch_settlement;
    ALTER TABLE hydra_reserved_evidenced.launches RENAME TO missing"
  rejected (Postgres.Evidence.openManagedPool client pool 1) "different pool or routing authority"
  discard <| sql "ALTER TABLE hydra_reserved_evidenced.missing RENAME TO launches"
  require (← guard.recordQuiet key dispatch ⟨occurrence, "joined"⟩) "missing exact quiescence"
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
  require ((← journal.claim original.key original.dispatch) = .refused)
    "an unmanaged call consumed a permission without a recoverable occurrence"
  let journal' ← managed journal
  let wrong := { original.dispatch with descriptor := "other descriptor" }
  require ((← journal'.claim original.key wrong (identity original)) = .refused)
    "mismatched work descriptor acquired the held slot"
  race store journal
  grant store abandoned
  let conflict ← (journal'.claim abandoned.key abandoned.dispatch (identity racing)).toBaseIO
  require (!conflict.isOk) "another grant acquired the same physical occurrence"
  require ((← journal.read abandoned.key abandoned.dispatch) = .unrecorded)
    "a failed occurrence claim consumed another slot's permission"
  require ((← journal.retire abandoned.key abandoned.dispatch) = .unused)
    "unused retirement did not close the launch permission"
  require ((← journal'.claim abandoned.key abandoned.dispatch (identity abandoned)) = .refused)
    "a delayed claim stepped around the retirement tombstone"
  require (← store.release abandoned.key abandoned.dispatch.assignment) "unused hold did not settle"
  lastSlot executable store

private def loseReply (executable : System.FilePath) : IO Unit := do
  let (_, journal) ← Hydra.Agent.RecoveryPostgres.openWith (Hydra.Agent.RecoveryPostgres.LaunchAuthority.fixedTransaction (Hydra.Sql.Postgres.transactionOn { cmd := executable.toString })) pool slots
  let journal' ← managed journal
  let unobserved ← (journal'.claim original.key original.dispatch (identity original)).toBaseIO
  require (!unobserved.isOk) "fixture did not lose the committed claim reply"
  let some claim ← journal'.read original.key original.dispatch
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
  require ((← journal'.claim original.key original.dispatch exact) = .alreadyClaimed)
    "restart or lost reply reissued launch permission"
  let current ← journal'.unsettled boundary
  require (current.size = 2) "unexpected number of held managed occurrences"
  for attempt in [original, racing] do
    require (current.any fun entry => entry.key == attempt.key && entry.dispatch == attempt.dispatch &&
      entry.occurrence == (identity attempt).occurrence)
      "a cold process could not reconstruct an exact held managed occurrence"
  let installed ← journal'.recordQuiet original.key original.dispatch receipt
  require (installed = false) "evidence was accepted before retirement"
  let replacement : Attempt := {
    original with dispatch := { original.dispatch with operation := 2, assignment := 1 } }
  grant store replacement (some original.dispatch.assignment)
  require (← journal'.retireUnsettled original.key original.dispatch exact)
    "authority could not retire the superseded exact claim"
  require ((← journal'.claim original.key original.dispatch exact) = .refused)
    "superseded and retired grant rearmed launch permission"
  let ambiguous ← (store.release original.key original.dispatch.assignment).toBaseIO
  require (!ambiguous.isOk) "retiring an uncertain claim released capacity without evidence"
  let wrong ← journal'.recordQuiet original.key original.dispatch { receipt with identity := identity racing }
  require (wrong = false) "evidence for another occurrence closed the original claim"
  require (← journal'.recordQuiet original.key original.dispatch receipt)
    "exact positive evidence was refused"
  let contradictory ← journal'.recordQuiet original.key original.dispatch { receipt with evidence := "changed" }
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
