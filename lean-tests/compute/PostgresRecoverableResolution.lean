import HydraCompletionPostgres.Evidence

/-! A suppressed or rewritten decision must fail at the resolver, roll back,
then allow the original proposal to commit and replay. -/

open Hydra.Completion Hydra.Sql.Postgres

private def interrupted {S D : Type} (tx : Transaction) (table : String) (changes : List String)
    (reopen : IO S) (resolve : S → IO Authorized.ResolveResult) (read : S → IO (Observation D)) : IO Unit := do
  for change in none :: changes.map some do
    let (body, code) := match change with
      | none => ("RETURN NULL;", "P0002") -- INTO STRICT: no row
      | some field => (s!"NEW.{field}; RETURN NEW;", "P0001") -- mismatched row
    discard <| tx s!"
      CREATE FUNCTION {table}_alter() RETURNS trigger LANGUAGE plpgsql AS $$BEGIN {body} END;$$;
      CREATE TRIGGER alter_decision BEFORE UPDATE OF state ON {table}
        FOR EACH ROW EXECUTE FUNCTION {table}_alter()" false
    try
      let store ← reopen
      let .error err ← (resolve store).toBaseIO | throw (IO.userError s!"{table} accepted {body}")
      unless err.toString.contains code do throw err
      let .pending ← read store | throw (IO.userError s!"{table} did not roll back {body}")
    finally
      discard <| tx s!"DROP TRIGGER alter_decision ON {table}; DROP FUNCTION {table}_alter()" false

private def recover {D : Type} [DecidableEq D] (resolve : D → IO Authorized.ResolveResult)
    (read : IO (Observation D)) (original changed : D) : IO Unit := do
  let .committed ← resolve original | throw (IO.userError "commit")
  unless (← read) = .terminal original do throw (IO.userError "terminal state")
  let .alreadyCommitted ← resolve original | throw (IO.userError "replay")
  let .conflict ← resolve changed | throw (IO.userError "changed decision")

private def k : Key := ⟨18446744073709551615, 4294967296⟩

private def guarded (tx : Transaction) : IO Unit := do
  let store ← Postgres.openGuardedWith tx
  let .unknown ← store.resolve k 0 .succeeded | throw (IO.userError "missing generation")
  store.reserve k
  let .stale ← store.resolve k 0 .succeeded | throw (IO.userError "unassigned generation")
  let some 0 ← store.assign k none | throw (IO.userError "assignment")
  let .stale ← store.resolve k 1 .succeeded | throw (IO.userError "wrong assignment")
  let neighbor : Key := ⟨k.request, k.generation + 1⟩
  store.reserve neighbor
  let some 0 ← store.assign neighbor none | throw (IO.userError "neighbor assignment")
  interrupted tx "hydra_completion.authorized_requests"
    ["state := 'failed'", "assignment := 1", "request_id := 1", "generation := 1"]
    (Postgres.openGuardedWith tx) (·.resolve k 0 .succeeded) (·.read k)
  recover (store.resolve k 0) (store.read k) .succeeded .failed
  let peer ← Postgres.openGuardedWith tx
  for outcome in [.succeeded, .failed] do
    let .stale ← peer.resolve k 1 outcome | throw (IO.userError "stale replay")
  let .alreadyCommitted ← peer.resolve k 0 .succeeded | throw (IO.userError "lost decision on reopen")
  let some 1 ← peer.assign neighbor (some 0) | throw (IO.userError "changed neighbor")
  let .committed ← peer.resolve neighbor 1 .failed | throw (IO.userError "replacement decision")

private def ordinary (tx : Transaction) : IO Unit := do
  let store ← Postgres.openRecoverableWith tx
  let .unknown ← store.resolve k 7 0 .succeeded | throw (IO.userError "missing generation")
  store.reserve k
  let .stale ← store.resolve k 7 0 .succeeded | throw (IO.userError "unassigned generation")
  let .recorded (.granted 0) ← store.grant k 1 ⟨7, none, "build"⟩ | throw (IO.userError "grant")
  let .stale ← store.resolve k 8 0 .succeeded | throw (IO.userError "wrong claimant")
  interrupted tx "hydra_completion.recoverable_requests" ["state := 'failed'", "winning_operation := 2"]
    (Postgres.openRecoverableWith tx) (·.resolve k 7 0 .succeeded) (·.read k)
  recover (store.resolve k 7 0) (store.read k) .succeeded .failed

private def evidenced (tx : Transaction) : IO Unit := do
  let (pool, _) ← Postgres.Evidence.openPool (.fixedTransaction tx) "decision" 1
  let store := pool.store
  let key : Key := ⟨1, 2⟩
  store.reserve key
  let .grant (.recorded (.granted 0)) ← store.grant key 1 ⟨7, none, "build"⟩
    | throw (IO.userError "evidenced grant")
  let original := Evidenced.Decision.succeeded "original".toUTF8
  interrupted tx "hydra_reserved_evidenced.recoverable_requests" ["success_reference := decode('00','hex')"]
    (pure store) (·.resolve key 7 0 original) (·.read key)
  recover (store.resolve key 7 0) (store.read key) original (.succeeded "changed".toUTF8)

def main (args : List String) : IO Unit := do
  let [psql] := args | throw (IO.userError "expected psql")
  let tx := transactionOn {cmd := psql, args := #["--set", "VERBOSITY=verbose"]}
  guarded tx
  ordinary tx
  evidenced tx
