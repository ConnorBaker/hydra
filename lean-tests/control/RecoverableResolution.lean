import HydraCompletionPostgres.Store
import HydraCompletionSQLite.History
import HydraCompletionSQLite.Reserved
import HydraCompletionSQLite.Store
import HydraCompletionLaws.Execution.CompletionContext
import HydraAdmissionLaws.Registry.DecisionRecovery
import HydraCompletionPostgresLaws.Store
import HydraCompletionSQLiteLaws.Store
import HydraFoundationProof.WP

open Hydra.Completion
open Hydra.WP (World)

private def key : Key := ⟨18446744073709551615, 4294967297⟩
private def adjacent : Key := ⟨key.request, key.generation + 1⟩

-- First-divergence checking inspired by Bernardo Meurer Costa and the Rio Build
-- contributors (lovesegfault/rio-build 59e832144, rio-scheduler/src/db/tests/mbt_fence.rs).
-- Use Hydra's own journal; a correct reply can still hide the wrong durable effect.
private def prepare (store peer : RecoverableStore) : IO Unit := do
  let mut model : GrantRecovery.State UInt64 UInt64 String Outcome := .empty
  let mut position := 0
  for k in [key, adjacent] do
    let steps : List (Journal.Command UInt64 UInt64 String × Journal.Reply) := [
      (.resolve k 7 1 .succeeded, .resolve .unknown), (.reserve k, .reserved),
      (.resolve k 7 1 .succeeded, .resolve .stale),
      (.grant k 1 ⟨7, none, "build"⟩, .grant (.recorded (.granted 0))),
      (.grant k 2 ⟨7, some 0, "build"⟩, .grant (.recorded (.granted 1))),
      (.resolve k 7 0 .succeeded, .resolve .stale), (.resolve k 8 1 .succeeded, .resolve .stale),
      (.grant k 1 ⟨7, none, "build"⟩, .grant (.recorded (.granted 0))),
      (.grant k 2 ⟨7, some 0, "other"⟩, .grant .conflict)]
    for (cmd, expected) in steps do
      position := position + 1
      let (reply, next) := cmd.run model
      let actual ← match cmd with
        | .reserve id => store.reserve id *> pure Journal.Reply.reserved
        | .grant id op req => Journal.Reply.grant <$> store.grant id op req
        | .resolve id who n d => Journal.Reply.resolve <$> store.resolve id who n d
      unless reply == expected && actual == expected do
        throw (IO.userError s!"step {position}: expected {repr expected}, model {repr reply}, store {repr actual}")
      for probe in [key, adjacent] do
        let status ← peer.read probe
        let dispatch ← peer.dispatch probe
        unless status = next.read probe ∧ dispatch = next.pendingDispatch probe do
          throw (IO.userError s!"diverged at step {position}, generation {probe.generation}")
      model := next

private def race (one two : RecoverableStore) : IO Unit := do
  let start ← IO.Promise.new (α := Unit)
  let attempt := fun (store : RecoverableStore) => IO.asTask (prio := .dedicated) do
    IO.wait start.result!
    let reply ← store.resolve key 7 1 .succeeded
    if reply == .committed then throw (IO.userError "lost committed reply")
    return reply
  let left ← attempt one
  let right ← attempt two
  start.resolve ()
  match ← IO.wait left, ← IO.wait right with
  | .error (.userError "lost committed reply"), .ok .alreadyCommitted
  | .ok .alreadyCommitted, .error (.userError "lost committed reply") => pure ()
  | _, _ => throw (IO.userError "expected one lost commit and one exact replay")

-- Both coordinators legitimately saw no assignment. The requests differ
-- only in operation. Keep each observed winner outside the tested histories.
private def contested : Key := ⟨key.request, adjacent.generation + 1⟩
private def offer : GrantRecovery.Request UInt64 String := ⟨7, none, "build"⟩

private def hiddenKey : Key := ⟨key.request, contested.generation + 1⟩
private def overtaken : Key := ⟨key.request, hiddenKey.generation + 1⟩
private def replacement : GrantRecovery.Request UInt64 String := ⟨8, some 0, "replacement"⟩

-- Compare while the runner is still outstanding. Move only the comparison
-- across the resolve call, keeping the poll and proposed outcome fixed.
private def runReplacement (store peer : RecoverableStore) : IO Unit := do
  for k in [hiddenKey, overtaken] do
    store.reserve k
    let .recorded (.granted 0) ← store.grant k 1 offer | throw (IO.userError "initial grant")
  let work := fun (handle : Hydra.Agent.Control.DispatchHandle) =>
    pure (some handle.descriptor)
  let classify := fun (_ : Hydra.Agent.Control.DispatchHandle) (value : String) =>
    pure (if value = offer.descriptor then some Outcome.succeeded else none)
  let interrupted := Hydra.Controller.DecisionRecovery.Guarded.interruptAfterCommit
    store peer 2 replacement (IO.userError "lost after refused replacement")
  let ⟨.resolutionAttempted ⟨1, 7, 0, "build"⟩ "build"
      (.error (.userError "lost after refused replacement")), .succeeded⟩ ←
      Hydra.Controller.Recoverable.runClassified interrupted hiddenKey work classify
    | throw (IO.userError "did not lose the classified commit after replacement refusal")
  let ⟨.resolutionAttempted ⟨1, 7, 0, "build"⟩ "build" (.ok .stale), .succeeded⟩ ←
      Hydra.Controller.Recoverable.runClassified interrupted overtaken work (fun handle e => do
        let outcome ← classify handle e
        let .recorded (.granted 1) ← peer.grant handle.key 2 replacement
          | throw (IO.userError "replacement failed before commit")
        return outcome)
    | throw (IO.userError "replaced proposal was not stale")

private def recoverReplacement (store : RecoverableStore) : IO Unit := do
  let .terminal .succeeded ← store.read hiddenKey | throw (IO.userError "lost hidden decision")
  -- Exact replay could recreate a missing rejection on a terminal generation.
  let .conflict ← store.grant hiddenKey 2 { replacement with descriptor := "other" }
    | throw (IO.userError "lost replacement refusal")
  let .recorded .rejected ← store.grant hiddenKey 2 replacement
    | throw (IO.userError "replacement refusal changed")
  let .alreadyCommitted ← store.resolve hiddenKey 7 0 .succeeded
    | throw (IO.userError "hidden decision did not replay")
  let .pending ← store.read overtaken | throw (IO.userError "stale proposal changed decision")
  let some ⟨2, 8, 1, "replacement"⟩ ← store.dispatch overtaken
    | throw (IO.userError "lost earlier replacement")

private def compete (one two : RecoverableStore) (observed : System.FilePath) : IO Unit := do
  one.reserve contested
  for store in [one, two] do
    let .none ← store.dispatch contested | throw (IO.userError "expected an unassigned generation")
  let start ← IO.Promise.new (α := Unit)
  let attempt := fun (store : RecoverableStore) (op : UInt64) => IO.asTask (prio := .dedicated) do
    IO.wait start.result!
    store.grant contested op offer
  let left ← attempt one 3
  let right ← attempt two 4
  start.resolve ()
  let winner ← match ← IO.wait left, ← IO.wait right with
    | .ok (.recorded (.granted 0)), .ok (.recorded .rejected) => pure 3
    | .ok (.recorded .rejected), .ok (.recorded (.granted 0)) => pure 4
    | _, _ => throw (IO.userError "expected one grant and one recorded refusal")
  let some dispatch ← two.dispatch contested | throw (IO.userError "no winning dispatch")
  unless dispatch = ⟨winner, offer.claimant, 0, offer.descriptor⟩ do
    throw (IO.userError "dispatch did not identify the winning operation")
  let .committed ← one.resolve contested offer.claimant 0 .failed
    | throw (IO.userError "winning assignment could not commit")
  IO.FS.writeFile observed (toString winner)

-- Copy the closed rollback-journal database before either operation has
-- run. Each branch keeps a legitimate local history with its own winner.
private def earlyFork (exe db : String) : IO Unit := do
  let original ← SQLite.openRecoverableStore exe (db ++ ".original")
  original.reserve contested
  IO.FS.writeBinFile (db ++ ".copy") (← IO.FS.readBinFile (db ++ ".original"))
  let copy ← SQLite.openRecoverableStore exe (db ++ ".copy")
  let choose := fun (store : RecoverableStore) (first second : UInt64) => do
    let .recorded (.granted 0) ← store.grant contested first offer
      | throw (IO.userError "first operation was refused")
    let .recorded .rejected ← store.grant contested second offer
      | throw (IO.userError "second operation won")
    let some dispatch ← store.dispatch contested | throw (IO.userError "missing dispatch")
    unless dispatch = ⟨first, 7, 0, "build"⟩ do throw (IO.userError "wrong winning operation")
  choose original 3 4
  choose copy 4 3
  let resolve := fun (store : RecoverableStore) => store.resolve contested 7 0 .failed
  let .committed ← resolve original | throw (IO.userError "original commit")
  let .alreadyCommitted ← resolve original | throw (IO.userError "original replay")
  let .committed ← resolve copy | throw (IO.userError "copy reused the original decision")
  for branch in [original, copy] do
    let .terminal .failed ← branch.read contested | throw (IO.userError "terminal mismatch")
    let .alreadyCommitted ← resolve branch | throw (IO.userError "local replay")
    let .stale ← branch.resolve contested 7 1 .failed | throw (IO.userError "changed assignment")
  let .recorded (.granted 0) ← original.grant contested 3 offer
    | throw (IO.userError "original lost first grant")
  let .conflict ← copy.grant contested 3 { offer with descriptor := "other" }
    | throw (IO.userError "copy forgot the rejected operation")
  let .recorded .rejected ← copy.grant contested 3 offer
    | throw (IO.userError "copy lost competing grant")

private def checkCompetition (store : RecoverableStore) (observed : System.FilePath) : IO Unit := do
  let (winner, loser) ← match ← IO.FS.readFile observed with
    | "3" => pure (3, 4)
    | "4" => pure (4, 3)
    | _ => throw (IO.userError "invalid saved operation")
  let .terminal .failed ← store.read contested | throw (IO.userError "lost competing grant decision")
  -- An exact retry alone could recreate a missing rejection on a terminal
  -- generation. A changed request must conflict before any exact replay.
  let .conflict ← store.grant contested loser { offer with descriptor := "other" }
    | throw (IO.userError "losing operation did not retain its original comparison")
  let .recorded .rejected ← store.grant contested loser offer
    | throw (IO.userError "losing receipt changed")
  let .recorded (.granted 0) ← store.grant contested winner offer
    | throw (IO.userError "winning receipt changed")
  let .alreadyCommitted ← store.resolve contested offer.claimant 0 .failed
    | throw (IO.userError "winning decision did not replay")
  let .none ← store.dispatch contested | throw (IO.userError "grant replay revived terminal work")

private def recover (store : RecoverableStore) (observed : System.FilePath) : IO Unit := do
  recoverReplacement store
  checkCompetition store observed
  let .terminal .succeeded ← store.read key | throw (IO.userError "lost decision")
  let .pending ← store.read adjacent | throw (IO.userError "changed adjacent generation")
  let .stale ← store.resolve key 7 0 .succeeded | throw (IO.userError "replayed superseded grant")
  let .alreadyCommitted ← store.resolve key 7 1 .succeeded | throw (IO.userError "lost replay")
  let .stale ← store.resolve key 8 1 .succeeded | throw (IO.userError "changed claimant")
  let .stale ← store.resolve key 8 1 .cancelled | throw (IO.userError "changed claimant and decision")
  let .stale ← store.resolve key 7 0 .cancelled | throw (IO.userError "changed assignment and decision")
  let .conflict ← store.resolve key 7 1 .cancelled | throw (IO.userError "changed outcome")
  let .committed ← store.resolve adjacent 7 1 .cancelled | throw (IO.userError "adjacent decision")
  let .terminal .succeeded ← store.read key | throw (IO.userError "decision overwritten")

-- The SELECT emits the same token on either side of COMMIT. Stop the
-- CLI successfully before the final marker. Use a separate file for the
-- raw exchange so observing it cannot change the checked retry.
private def cutSQLite (exe db : String) : IO Unit := do
  let batch := SQLite.resolutionBatch key 7 1 .succeeded
  let [body, ""] := batch.splitOn "COMMIT;" | throw (IO.userError "unexpected resolution batch")
  for committed in [false, true] do
    let sql := (if committed then batch else body) ++ "\n.quit\n"
    let path := s!"{db}.cut-{committed}"
    prepare (← SQLite.openRecoverableStore exe path) (← SQLite.openRecoverableStore exe path)
    let copy := path ++ ".raw"
    IO.FS.writeBinFile copy (← IO.FS.readBinFile path)
    let "committed" ← Hydra.Sql.SQLite.linesInput exe copy sql
      | throw (IO.userError "interrupted resolution did not expose the precommit token")
    let .error e ← (Hydra.Sql.SQLite.queryLines exe path sql).toBaseIO
      | throw (IO.userError "accepted a resolution without the completion marker")
    unless e.toString == "SQLite batch missing completion marker" do throw e
    -- The generic runner also switches to stdin above 64 KiB. A precommit
    -- token in that transport must not escape as a receipt either. Force
    -- the CLI via the non-FFI command path even in the native fixture.
    let large := s!"-- {String.ofList (List.replicate 65536 'x')}\n{sql}"
    let cli := path ++ ".cli"
    discard <| IO.Process.run { cmd := "ln", args := #["-s", (← IO.FS.realPath exe).toString, cli] }
    let .error e ← (Hydra.Sql.SQLite.query cli path large).toBaseIO
      | throw (IO.userError "accepted a large SQLite batch without confirmation")
    unless e.toString == "SQLite batch missing completion marker" do throw e
    let .error e ← (Hydra.Sql.SQLite.queryStrict exe path sql "strict").toBaseIO
      | throw (IO.userError "accepted strict stdin without confirmation")
    unless e.toString == "strict\nSQLite batch missing completion marker" do throw e
    let store ← SQLite.openRecoverableStore exe path
    if committed then
      let .terminal .succeeded ← store.read key | throw (IO.userError "lost the committed decision")
      let .alreadyCommitted ← store.resolve key 7 1 .succeeded | throw (IO.userError "lost replay")
    else
      let .pending ← store.read key | throw (IO.userError "failed to roll back the interrupted write")
      let .committed ← store.resolve key 7 1 .succeeded | throw (IO.userError "failed to retry")
    let .stale ← store.resolve key 7 0 .failed | throw (IO.userError "accepted superseded assignment")
    let .conflict ← store.resolve key 7 1 .failed | throw (IO.userError "changed decision")
    let .pending ← store.read adjacent | throw (IO.userError "changed adjacent generation")
    let some ⟨2, 7, 1, "build"⟩ ← store.dispatch adjacent
      | throw (IO.userError "cut changed adjacent dispatch")

private def checkSQLite (exe db : String) (store : RecoverableStore) : IO Unit := do
  let sql := fun statement => discard (SQLiteHistory.query exe db statement)
  let table := "hydra_recoverable_requests"
  for trigger in [
      s!"BEFORE UPDATE OF state ON {table} BEGIN SELECT RAISE(IGNORE); END",
      s!"AFTER UPDATE OF state ON {table} BEGIN UPDATE {table} SET state = 'failed'; END",
      s!"AFTER UPDATE OF state ON {table} BEGIN
           UPDATE hydra_recoverable_grants SET operation = '3' WHERE operation = '2';
           UPDATE {table} SET winning_operation = '3'; END"] do
    sql s!"CREATE TRIGGER alter_resolution {trigger};"
    let .error _ ← (store.resolve key 7 1 .succeeded).toBaseIO
      | throw (IO.userError "accepted suppressed or substituted SQLite resolution")
    sql "DROP TRIGGER alter_resolution;"
    for k in [key, adjacent] do
      let some ⟨2, 7, 1, "build"⟩ ← store.dispatch k | throw (IO.userError "failed rollback")
  let pool ← ReservedSQLite.openEvidenceStore exe db "receipt" 1
  pool.reserve key
  let .grant (.recorded (.granted 0)) ← pool.grant key 1 ⟨7, none, "build"⟩
    | throw (IO.userError "reserved grant")
  let ref := ByteArray.mk (Array.replicate 16384 255)
  let resolve := pool.resolve key 7 0 (.succeeded ref)
  sql "CREATE TRIGGER alter_reference AFTER UPDATE OF state ON hydra_reserved_evidenced_requests
       BEGIN UPDATE hydra_reserved_evidenced_requests SET success_reference = X''; END;"
  let .error _ ← resolve.toBaseIO | throw (IO.userError "accepted substituted reference")
  sql "DROP TRIGGER alter_reference;"
  let .pending ← pool.read key | throw (IO.userError "evidence update did not roll back")
  let .committed ← resolve | throw (IO.userError "evidenced commit")
  unless (← pool.read key) = .terminal (.succeeded ref) do throw (IO.userError "evidence readback")
  let .alreadyCommitted ← resolve | throw (IO.userError "evidenced replay")
  let .conflict ← pool.resolve key 7 0 (.succeeded ByteArray.empty)
    | throw (IO.userError "changed evidence")
  unless (← pool.held) == #[(key, 0)] do throw (IO.userError "lost hold")

-- Each fresh write must abort on suppression or substitution. The retry
-- changes the descriptor to expose any receipt that escaped rollback.
private def interrupted (store : RecoverableStore) (basic : Store)
    (sql : String → IO Unit) (sqlite : Bool) : IO Unit := do
  let requests := if sqlite then "hydra_recoverable_requests" else "hydra_completion.recoverable_requests"
  let grants := if sqlite then "hydra_recoverable_grants" else "hydra_completion.recoverable_grants"
  let decisions := if sqlite then "hydra_completion" else "hydra_completion.requests"
  let blocked {α} (event table field value : String) (action : IO α) := do
    for substitute in [false, true] do
      if sqlite then
        let trigger := if substitute then
          s!"AFTER {event} ON {table} BEGIN UPDATE {table} SET {field} = {value}
             WHERE rowid = NEW.rowid; END;"
        else s!"BEFORE {event} ON {table} BEGIN SELECT RAISE(IGNORE); END;"
        sql s!"CREATE TRIGGER interrupt_completion {trigger}"
      else
        let body := if substitute then s!"NEW.{field} := {value}; RETURN NEW;" else "RETURN NULL;"
        sql s!"CREATE FUNCTION hydra_completion.interrupt_completion() RETURNS trigger LANGUAGE plpgsql
          AS $$ BEGIN {body} END $$;
          CREATE TRIGGER interrupt_completion BEFORE {event} ON {table}
            FOR EACH ROW EXECUTE FUNCTION hydra_completion.interrupt_completion();"
      let result ← action.toBaseIO
      if sqlite then sql "DROP TRIGGER interrupt_completion;"
      else sql s!"DROP TRIGGER interrupt_completion ON {table};
        DROP FUNCTION hydra_completion.interrupt_completion();"
      let .error _ := result | throw (IO.userError s!"accepted interrupted {event} on {table}")
  let k : Key := ⟨8123, 5⟩
  blocked "INSERT" decisions "state" "'failed'" (basic.reserve k)
  let .unknown ← basic.read k | throw (IO.userError "basic reservation escaped rollback")
  basic.reserve k
  blocked "UPDATE" decisions "state" "'failed'" (basic.resolve k .succeeded)
  let .pending ← basic.read k | throw (IO.userError "basic decision escaped rollback")
  let .committed ← basic.resolve k .succeeded | throw (IO.userError "basic retry")
  basic.reserve k
  let .terminal .succeeded ← basic.read k | throw (IO.userError "basic replay lost decision")
  blocked "INSERT" requests "state" "'pending'" (store.grant k 1 offer)
  let .unknown ← store.read k | throw (IO.userError "grant created a reservation")
  blocked "INSERT" requests "state" "'unknown'" (store.reserve k)
  let .unknown ← store.read k | throw (IO.userError "reservation escaped rollback")
  let .recorded .rejected ← store.grant k 1 offer | throw (IO.userError "pre-reservation rejection")
  blocked "UPDATE OF state" requests "state" "'unknown'" (store.reserve k)
  store.reserve k
  let .recorded .rejected ← store.grant k 1 offer | throw (IO.userError "forgot rejection")
  blocked "INSERT" grants "claimant" "19" (store.grant k 2 offer)
  blocked "UPDATE OF winning_operation" requests "winning_operation" "17" (store.grant k 2 offer)
  let .none ← store.dispatch k | throw (IO.userError "dispatch escaped rollback")
  let .recorded (.granted 0) ← store.grant k 2 {offer with descriptor := "retry"}
    | throw (IO.userError "grant receipt escaped rollback")
  let .recorded (.granted 1) ← store.grant k 3 {offer with expected := some 0}
    | throw (IO.userError "replacement failed")
  let .recorded (.granted 0) ← store.grant k 2 {offer with descriptor := "retry"}
    | throw (IO.userError "lost historical grant")
  let some ⟨3, 7, 1, "build"⟩ ← store.dispatch k | throw (IO.userError "replay changed winner")

open Hydra.BackendSubstitution.CompletionContext (interrupt retryAfterRestart Restart Reopened PeerRestart)

-- The transaction evidence is supplied by the provider. No Store answers
-- are assumed here. Preserve the initialized file on each SQLite open.
private def coldAnswers (engine : Hydra.Persistence.Sql.Engine) (retained : History)
    (k : Key) (d other : Outcome) (u v : World)
    (readQuery : IO String) (resolveQuery : Outcome → IO String) : Prop :=
  let act := Hydra.Persistence.Sql.basic engine
  let again := act retained (.resolve k d)
  let changed := act again.2 (.resolve k other)
  ∃ a b c r next,
    readQuery u = .ok (Sql.observationToken (retained.read k)) a ∧
    again.1 = .resolved r ∧ resolveQuery d a = .ok (Sql.resolutionToken r) b ∧
    changed.1 = .resolved next ∧ resolveQuery other b = .ok (Sql.resolutionToken next) c ∧
    readQuery c = .ok (Sql.observationToken (changed.2.read k)) v

private theorem decodeCold {engine : Hydra.Persistence.Sql.Engine} {retained : History}
    {k : Key} {d other : Outcome} {u v : World}
    {readQuery : IO String} {resolveQuery : Outcome → IO String} {reopened : Store}
    (read : reopened.read k = (readQuery >>= Sql.parseObservation))
    (resolve : ∀ outcome, reopened.resolve k outcome = (resolveQuery outcome >>= Sql.parseResolveResult))
    (tokens : coldAnswers engine retained k d other u v readQuery resolveQuery) :
    Reopened engine reopened retained k d other u v := by
  obtain ⟨a, b, c, r, next, seen, one, repeated, two, changed, final⟩ := tokens
  exact ⟨a, b, c, r, next, Sql.read_token read seen, one, Sql.resolve_token (resolve d) repeated,
    two, Sql.resolve_token (resolve other) changed, Sql.read_token read final⟩

private def answers (engine : Hydra.Persistence.Sql.Engine) (initial : History)
    (k : Key) (d other : Outcome) (applied : Bool) (s u v : World)
    (firstQuery readQuery : IO String) (resolveQuery : Outcome → IO String) : Prop :=
  let act := Hydra.Persistence.Sql.basic engine
  let first := act initial (.resolve k d)
  let retained := if applied then first.2 else initial
  (applied = true → ∃ t result, first.1 = .resolved result ∧
    firstQuery s = .ok (Sql.resolutionToken result) t) ∧
  coldAnswers engine retained k d other u v readQuery resolveQuery

private theorem decodeRestart {engine : Hydra.Persistence.Sql.Engine} {initial : History}
    {k : Key} {d other : Outcome} {applied : Bool} {s u v : World}
    {firstQuery readQuery : IO String} {resolveQuery : Outcome → IO String}
    {original reopened : Store}
    (first : original.resolve k d = (firstQuery >>= Sql.parseResolveResult))
    (read : reopened.read k = (readQuery >>= Sql.parseObservation))
    (resolve : ∀ outcome, reopened.resolve k outcome = (resolveQuery outcome >>= Sql.parseResolveResult))
    (tokens : answers engine initial k d other applied s u v firstQuery readQuery resolveQuery) :
    Restart engine original reopened initial k d other applied s u v := by
  obtain ⟨before, cold⟩ := tokens
  refine ⟨?_, decodeCold read resolve cold⟩
  intro committed
  obtain ⟨t, result, eq, transaction⟩ := before committed
  exact ⟨t, result, eq, Sql.resolve_token first transaction⟩

-- Check the complete path from each pair of real opens to Restart.paired.
example {exe file : System.FilePath} {a b c e s u v : World} {original reopened : Store}
    {initial : History} {k : Key} {d other : Outcome} {applied : Bool}
    (opened : SQLite.openStore exe file a = .ok original b)
    (again : SQLite.openStore exe file c = .ok reopened e)
    (tokens : ∀ old path,
      Hydra.Sql.SQLite.initializeStoreLines exe file SQLite.basicSchema a = .ok old b →
      Hydra.Sql.SQLite.initializeStoreLines exe file SQLite.basicSchema c = .ok path e →
      answers .sqlite initial k d other applied s u v
        (Hydra.Sql.SQLite.queryLines exe old (SQLite.basicResolution k d))
        (Hydra.Sql.SQLite.query exe path (SQLite.readStatement k))
        (fun o => Hydra.Sql.SQLite.queryLines exe path (SQLite.basicResolution k o))) :
    Restart .sqlite original reopened initial k d other applied s u v := by
  obtain ⟨old, init, _, first⟩ := SQLite.basic_queries opened
  obtain ⟨path, restored, read, resolve⟩ := SQLite.basic_queries again
  exact decodeRestart (first k d) (read k) (resolve k) (tokens old path init restored)

example {exe : System.FilePath} {a b c e s u v : World} {original reopened : Store}
    {initial : History} {k : Key} {d other : Outcome} {applied : Bool}
    (opened : Postgres.openStoreWith (Hydra.Sql.Postgres.transactionOn { cmd := exe.toString } · false) a = .ok original b)
    (again : Postgres.openStoreWith (Hydra.Sql.Postgres.transactionOn { cmd := exe.toString } · false) c = .ok reopened e)
    (tokens :
      let query := fun sql => Hydra.Sql.Postgres.transactionOn { cmd := exe.toString } sql false
      answers .postgres initial k d other applied s u v
        (query (Postgres.basicResolution k d)) (query (Postgres.readStatement k))
        (fun o => query (Postgres.basicResolution k o))) :
    Restart .postgres original reopened initial k d other applied s u v := by
  obtain ⟨read, resolve⟩ := Postgres.basic_queries again
  exact decodeRestart ((Postgres.basic_queries opened).2 k d) (read k) (resolve k) tokens

-- Before reopen, the peer uses a separate handle into this same history.
-- Its token describes the comparison after the original possible commit.
private def peerAnswers (engine : Hydra.Persistence.Sql.Engine) (initial : History)
    (k : Key) (d other : Outcome) (applied : Bool) (proposal : Option Outcome) (s t w u v : World)
    (firstQuery : IO String) (peerQuery : Outcome → IO String)
    (readQuery : IO String) (resolveQuery : Outcome → IO String) : Prop :=
  let act := Hydra.Persistence.Sql.basic engine
  let first := act initial (.resolve k d)
  let prior := if applied then first.2 else initial
  let retained := match proposal with
    | none => prior
    | some p => (act prior (.resolve k p)).2
  (if applied then ∃ r, first.1 = .resolved r ∧ firstQuery s = .ok (Sql.resolutionToken r) t else s = t) ∧
  (match proposal with
   | none => t = w
   | some p => ∃ r, (act prior (.resolve k p)).1 = .resolved r ∧
       peerQuery p t = .ok (Sql.resolutionToken r) w) ∧
  coldAnswers engine retained k d other u v readQuery resolveQuery

private theorem decodePeer {engine : Hydra.Persistence.Sql.Engine} {initial : History}
    {k : Key} {d other : Outcome} {applied : Bool} {proposal : Option Outcome} {s t w u v : World}
    {firstQuery readQuery : IO String} {peerQuery resolveQuery : Outcome → IO String}
    {original peer reopened : Store}
    (first : original.resolve k d = (firstQuery >>= Sql.parseResolveResult))
    (second : ∀ p, peer.resolve k p = (peerQuery p >>= Sql.parseResolveResult))
    (read : reopened.read k = (readQuery >>= Sql.parseObservation))
    (resolve : ∀ outcome, reopened.resolve k outcome = (resolveQuery outcome >>= Sql.parseResolveResult))
    (tokens : peerAnswers engine initial k d other applied proposal s t w u v
      firstQuery peerQuery readQuery resolveQuery) :
    PeerRestart engine original peer reopened initial k d other applied proposal s t w u v := by
  obtain ⟨before, between, cold⟩ := tokens
  refine ⟨?_, ?_, decodeCold read resolve cold⟩
  · split
    · rename_i active
      rw [ite_eq_left active] at before
      obtain ⟨r, eq, sent⟩ := before
      exact ⟨r, eq, Sql.resolve_token first sent⟩
    · rename_i inactive
      rw [ite_eq_right inactive] at before
      exact before
  · cases proposal with
    | none => exact between
    | some p =>
      obtain ⟨r, eq, sent⟩ := between
      exact ⟨r, eq, Sql.resolve_token (second p) sent⟩

example {exe file : System.FilePath} {a b c e f g s t w u v : World} {original peer reopened : Store}
    {initial : History} {k : Key} {d other : Outcome} {applied : Bool} {proposal : Option Outcome}
    (opened : SQLite.openStore exe file a = .ok original b)
    (another : SQLite.openStore exe file c = .ok peer e)
    (again : SQLite.openStore exe file f = .ok reopened g)
    (tokens : ∀ old shared path,
      Hydra.Sql.SQLite.initializeStoreLines exe file SQLite.basicSchema a = .ok old b →
      Hydra.Sql.SQLite.initializeStoreLines exe file SQLite.basicSchema c = .ok shared e →
      Hydra.Sql.SQLite.initializeStoreLines exe file SQLite.basicSchema f = .ok path g →
      peerAnswers .sqlite initial k d other applied proposal s t w u v
        (Hydra.Sql.SQLite.queryLines exe old (SQLite.basicResolution k d))
        (fun p => Hydra.Sql.SQLite.queryLines exe shared (SQLite.basicResolution k p))
        (Hydra.Sql.SQLite.query exe path (SQLite.readStatement k))
        (fun o => Hydra.Sql.SQLite.queryLines exe path (SQLite.basicResolution k o))) :
    PeerRestart .sqlite original peer reopened initial k d other applied proposal s t w u v := by
  obtain ⟨old, init, _, first⟩ := SQLite.basic_queries opened
  obtain ⟨shared, connected, _, second⟩ := SQLite.basic_queries another
  obtain ⟨path, restored, read, resolve⟩ := SQLite.basic_queries again
  exact decodePeer (first k d) (second k) (read k) (resolve k)
    (tokens old shared path init connected restored)

example {exe : System.FilePath} {a b c e f g s t w u v : World} {original peer reopened : Store}
    {initial : History} {k : Key} {d other : Outcome} {applied : Bool} {proposal : Option Outcome}
    (opened : Postgres.openStoreWith (Hydra.Sql.Postgres.transactionOn { cmd := exe.toString } · false) a = .ok original b)
    (another : Postgres.openStoreWith (Hydra.Sql.Postgres.transactionOn { cmd := exe.toString } · false) c = .ok peer e)
    (again : Postgres.openStoreWith (Hydra.Sql.Postgres.transactionOn { cmd := exe.toString } · false) f = .ok reopened g)
    (tokens :
      let query := fun sql => Hydra.Sql.Postgres.transactionOn { cmd := exe.toString } sql false
      let resolve := fun o => query (Postgres.basicResolution k o)
      peerAnswers .postgres initial k d other applied proposal s t w u v
        (resolve d) resolve (query (Postgres.readStatement k)) resolve) :
    PeerRestart .postgres original peer reopened initial k d other applied proposal s t w u v := by
  obtain ⟨read, resolve⟩ := Postgres.basic_queries again
  exact decodePeer ((Postgres.basic_queries opened).2 k d) ((Postgres.basic_queries another).2 k)
    (read k) (resolve k) tokens

private def generation (n : UInt64) : Key := ⟨8124, n⟩

-- One generation per comparison. Leave generation 4 untouched as a
-- collateral-write control. Each side runs on its own original database.
private structure Rival where
  applied : Bool
  proposal : Outcome
  receipt : ResolveResult
  winner : Outcome

private def pairs : List (UInt64 × Rival × Rival) := [
  -- Same decision, different committing calls.
  (5, ⟨true, .succeeded, .alreadyCommitted, .succeeded⟩, ⟨false, .succeeded, .committed, .succeeded⟩),
  -- Both peers win after an unsent proposal.
  (6, ⟨false, .failed, .committed, .failed⟩, ⟨false, .failed, .committed, .failed⟩),
  -- Both original retries conflict. Only one changed proposal replays.
  (7, ⟨false, .failed, .committed, .failed⟩, ⟨false, .cancelled, .committed, .cancelled⟩),
  -- A competing proposal cannot replace a hidden original commit.
  (8, ⟨true, .failed, .conflict, .succeeded⟩, ⟨true, .cancelled, .conflict, .succeeded⟩)]

private def seedPeers (store peer : Store) (selectSide : Rival → Rival → Rival) : IO Unit := do
  for (n, left, right) in pairs do
    let k := generation n
    let test := selectSide left right
    let .unknown ← store.read k | throw (IO.userError "peer generation already in use")
    store.reserve k
    let .pending ← peer.read k | throw (IO.userError "peer missed reservation")
    let .error (.userError "unavailable resolution") ←
        (interrupt store k .succeeded test.applied (IO.userError "unavailable resolution")).toBaseIO
      | throw (IO.userError "expected an interrupted resolution")
    unless (← peer.resolve k test.proposal) == test.receipt do
      throw (IO.userError s!"wrong peer comparison for generation {n}")

private def comparePeers (sqlite postgres : Store) : IO Unit := do
  let observe := fun (store : Store) (n : UInt64) (test : Rival) => do
    let actual ← retryAfterRestart store (generation n) .succeeded .failed
    let expected : Observation × ResolveResult × ResolveResult × Observation := match test.winner with
      | .succeeded => (.terminal .succeeded, .alreadyCommitted, .conflict, .terminal .succeeded)
      | .failed => (.terminal .failed, .conflict, .alreadyCommitted, .terminal .failed)
      | .cancelled => (.terminal .cancelled, .conflict, .conflict, .terminal .cancelled)
    let decision := PeerRestart.retained .succeeded test.applied (some test.proposal)
    unless actual == expected && actual == PeerRestart.answers .succeeded .failed decision do
      throw (IO.userError s!"wrong observations after peer resolution for generation {n}")
    return actual
  for (n, left, right) in pairs do
    let first ← observe sqlite n left
    let second ← observe postgres n right
    unless (first == second) == (left.winner == right.winner) do
      throw (IO.userError s!"provider comparison lost the retained decision for generation {n}")

private def seedBasic (store peer : Store) : IO Unit := do
  for n in [1, 2, 3] do
    let k := generation n
    let .unknown ← store.read k | throw (IO.userError "basic generation already in use")
    store.reserve k
    let .pending ← peer.read k | throw (IO.userError "reservation not visible")
    let .error (.userError "unavailable resolution") ←
        (interrupt store k .succeeded (n == 1) (IO.userError "unavailable resolution")).toBaseIO
      | throw (IO.userError "did not lose the resolution reply")
  -- An identical decision from a peer can conceal the absence of a first
  -- effect. The cold answer alone cannot identify the committing call.
  let .committed ← peer.resolve (generation 3) .succeeded
    | throw (IO.userError "peer did not commit on the untouched generation")

private def compareBasic (sqlite postgres : Store) : IO Unit := do
  for n in [1, 2, 3] do
    let k := generation n
    let first ← retryAfterRestart sqlite k .succeeded .failed
    let second ← retryAfterRestart postgres k .succeeded .failed
    unless first == second do throw (IO.userError "backend changed the restart observations")
    let before : Observation := if n == 2 then .pending else .terminal .succeeded
    let receipt := if n == 2 then ResolveResult.committed else .alreadyCommitted
    let decision := PeerRestart.retained .succeeded (n == 1) (if n == 3 then some .succeeded else none)
    unless first == (before, receipt, .conflict, .terminal .succeeded) &&
        first == PeerRestart.answers .succeeded .failed decision do
      throw (IO.userError s!"unexpected completion history for generation {n}")
  comparePeers sqlite postgres
  for store in [sqlite, postgres] do
    let .unknown ← store.read (generation 4) | throw (IO.userError "unexpected collateral write")
  IO.println "SQLite and PostgreSQL retry observations distinguished retained decisions after peer comparisons"

def main (args : List String) : IO Unit := do
  let [phase, psql, exe, db] := args | throw (IO.userError "expected phase psql sqlite file")
  let sqlite := SQLite.openRecoverableStore exe db
  let postgres := Postgres.openRecoverableWith (Hydra.Sql.Postgres.transactionOn { cmd := psql })
  match phase with
  | "seed" =>
    seedBasic (← SQLite.openStore exe db) (← SQLite.openStore exe db)
    seedBasic (← Postgres.openStoreWith (Hydra.Sql.Postgres.transactionOn { cmd := psql } · false))
      (← Postgres.openStoreWith (Hydra.Sql.Postgres.transactionOn { cmd := psql } · false))
    seedPeers (← SQLite.openStore exe db) (← SQLite.openStore exe db) (fun a _ => a)
    seedPeers (← Postgres.openStoreWith (Hydra.Sql.Postgres.transactionOn { cmd := psql } · false))
      (← Postgres.openStoreWith (Hydra.Sql.Postgres.transactionOn { cmd := psql } · false)) (fun _ b => b)
    let localStore ← sqlite
    earlyFork exe db
    cutSQLite exe db
    interrupted localStore (← SQLite.openStore exe db)
      (fun statement => discard (SQLiteHistory.query exe db statement)) true
    prepare localStore (← sqlite)
    checkSQLite exe db localStore
    compete localStore (← sqlite) (db ++ ".sqlite-winner")
    runReplacement localStore (← sqlite)
    race localStore (← sqlite)
    let remote ← postgres
    interrupted remote (← Postgres.openStoreWith (Hydra.Sql.Postgres.transactionOn { cmd := psql } · false))
      (fun statement => discard (Hydra.Sql.Postgres.transactionOn { cmd := psql } statement false)) false
    prepare remote (← postgres)
    compete remote (← postgres) (db ++ ".postgres-winner")
    runReplacement remote (← postgres)
    race remote (← postgres)
  | "recover" =>
    compareBasic (← SQLite.openStore exe db) (← Postgres.openStoreWith (Hydra.Sql.Postgres.transactionOn { cmd := psql } · false))
    recover (← sqlite) (db ++ ".sqlite-winner")
    recover (← postgres) (db ++ ".postgres-winner")
  | _ => throw (IO.userError "expected seed or recover")
