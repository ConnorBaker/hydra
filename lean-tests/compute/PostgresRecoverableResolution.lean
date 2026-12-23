import HydraCompletionPostgres.Evidence

/-! An existing trigger can suppress an update or replace its proposed
decision. Neither case should produce a committed reply. -/

open Hydra.Completion

private def install (psql : String) (schema body : String) : IO Unit := do
  discard <| Hydra.Sql.Postgres.transactionOn {cmd := psql} s!"
    CREATE FUNCTION {schema}.alter_decision() RETURNS trigger LANGUAGE plpgsql
      AS $$BEGIN {body} END;$$;
    CREATE TRIGGER alter_decision BEFORE UPDATE OF state ON {schema}.recoverable_requests
      FOR EACH ROW EXECUTE FUNCTION {schema}.alter_decision()" false

private def remove (psql schema : String) : IO Unit := do
  discard <| Hydra.Sql.Postgres.transactionOn {cmd := psql} s!"
    DROP TRIGGER alter_decision ON {schema}.recoverable_requests;
    DROP FUNCTION {schema}.alter_decision()" false

private def ordinary (psql : String) : IO Unit := do
  let k : Key := ⟨18446744073709551615, 4294967296⟩
  let store ← Postgres.openRecoverableWith (Hydra.Sql.Postgres.transactionOn { cmd := psql })
  let .unknown ← store.resolve k 7 0 .succeeded | throw (IO.userError "missing generation")
  store.reserve k
  let .stale ← store.resolve k 7 0 .succeeded | throw (IO.userError "unassigned generation")
  let .recorded (.granted 0) ← store.grant k 1 ⟨7, none, "build"⟩ | throw (IO.userError "grant")
  let .stale ← store.resolve k 8 0 .succeeded | throw (IO.userError "wrong claimant")
  for body in ["RETURN NULL;", "NEW.state := 'failed'; RETURN NEW;",
      "NEW.winning_operation := 2; RETURN NEW;"] do
    install psql "hydra_completion" body
    let reopened ← Postgres.openRecoverableWith (Hydra.Sql.Postgres.transactionOn { cmd := psql })
    let .error _ ← (reopened.resolve k 7 0 .succeeded).toBaseIO
      | throw (IO.userError "unexpected reply after suppressed or rewritten resolution")
    let .pending ← reopened.read k | throw (IO.userError "resolution did not roll back")
    remove psql "hydra_completion"
  let .committed ← store.resolve k 7 0 .succeeded | throw (IO.userError "commit")
  let .terminal .succeeded ← store.read k | throw (IO.userError "terminal state")
  let .alreadyCommitted ← store.resolve k 7 0 .succeeded | throw (IO.userError "replay")
  let .conflict ← store.resolve k 7 0 .failed | throw (IO.userError "changed decision")

private def evidenced (psql : String) : IO Unit := do
  let (pool, _) ← Postgres.Evidence.openPool (.fixedTransaction (Hydra.Sql.Postgres.transactionOn {cmd := psql})) "decision" 1
  let store := pool.store
  let k : Key := ⟨1, 2⟩
  store.reserve k
  let .grant (.recorded (.granted 0)) ← store.grant k 1 ⟨7, none, "build"⟩
    | throw (IO.userError "evidenced grant")
  let resolve := store.resolve k 7 0 (.succeeded "original".toUTF8)
  install psql "hydra_reserved_evidenced" "NEW.success_reference := decode('00','hex'); RETURN NEW;"
  let .error _ ← resolve.toBaseIO | throw (IO.userError "accepted substituted evidence")
  let .pending ← store.read k | throw (IO.userError "evidenced resolution did not roll back")
  remove psql "hydra_reserved_evidenced"
  let .committed ← resolve | throw (IO.userError "evidenced commit")
  let .alreadyCommitted ← resolve | throw (IO.userError "evidenced replay")
  let .conflict ← store.resolve k 7 0 (.succeeded "changed".toUTF8)
    | throw (IO.userError "changed evidence")

def main (args : List String) : IO Unit := do
  let [psql] := args | throw (IO.userError "expected psql")
  ordinary psql
  evidenced psql
