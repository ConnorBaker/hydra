module

public import HydraCompletionPostgres.Store
public import HydraCompletionLaws.RecoverableRows
import all HydraCompletionPostgres.Store
import all HydraSqlPostgres.Transaction
import all HydraSql.Batch
import all HydraCompletionSql.Codec
import all Init.System.IO
import all Init.System.ST

/-!
# Ordinary recoverable resolution at the PostgreSQL client boundary

Trace a call on the opened store through the process arguments, exit
checks and result parser. The result describes what Lean heard from the
configured executable. It cannot establish the selected writer, schema
semantics, assignment comparison, commit, row effects or durability.
-/

namespace Hydra.Completion.Postgres

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Exact ordinary reply text after trimming surrounding ASCII whitespace. -/
public def resolutionToken : Authorized.ResolveResult → String
  | .committed => "committed"
  | .alreadyCommitted => "already-committed"
  | .conflict => "conflict"
  | .stale => "stale"
  | .unknown => "unknown"

private theorem pure_ok {α : Type} (x : α) (s : Token) :
    (pure x : IO α) s = .ok x s := rfl

private theorem throw_error {α : Type} (e : IO.Error) (s : Token) :
    (throw e : IO α) s = .error e s := rfl

private theorem parse_iff (text : String) (s t : Token) (answer : Authorized.ResolveResult) :
    Sql.parseAuthorizedResolveResult text s = .ok answer t ↔
      text = resolutionToken answer ∧ s = t := by
  unfold Sql.parseAuthorizedResolveResult
  split <;> cases answer <;> simp_all [resolutionToken, pure_ok, throw_error]

private def resolutionOutcome : Outcome → String
  | .succeeded => "succeeded"
  | .failed => "failed"
  | .cancelled => "cancelled"

/-- The expected ordinary read-write invocation, including the complete
generation key and claimant supplied by the caller. -/
public def resolutionClient (exe : System.FilePath) (key : Key) (who : UInt64)
    (a : Authorized.Assignment) (d : Outcome) : IO.Process.SpawnArgs :=
  let command := s!"SELECT hydra_completion.resolve_recoverable_request(
    {key.request}, {key.generation}, {who}, '{a}', '{resolutionOutcome d}')"
  { cmd := exe.toString
    args := #["--no-psqlrc", "--no-password", "--quiet", "--no-align", "--tuples-only",
      "--set", "ON_ERROR_STOP=1",
      "--command", "SET client_min_messages = warning",
      "--command", "BEGIN ISOLATION LEVEL READ COMMITTED READ WRITE",
      "--command", "SET LOCAL search_path = pg_catalog, pg_temp; SET LOCAL synchronous_commit = on",
      "--command", command,
      "--command", "COMMIT"] }

private theorem command_eq (exe : System.FilePath) (k : Key) (who : UInt64)
    (a : Authorized.Assignment) (d : Outcome) :
    resolveRecoverable .ordinary (defaultTransaction exe) k who a d =
      (Hydra.Sql.runConfigured (resolutionClient exe k who a d) true >>= Sql.parseAuthorizedResolveResult) := by
  have outcome : resolutionOutcome d = Sql.outcomeName d := by cases d <;> rfl
  unfold resolutionClient
  rw [outcome]
  rfl

private theorem bind_eq {α β : Type} (x : IO α) (f : α → IO β) : (x >>= f) = EST.bind x f := rfl

private theorem run_iff (args : IO.Process.SpawnArgs) (s t : Token) (answer : Authorized.ResolveResult) :
    (Hydra.Sql.runConfigured args true >>= Sql.parseAuthorizedResolveResult) s = .ok answer t ↔
      ∃ out, IO.Process.output args none s = .ok out t ∧ out.exitCode = 0 ∧
      out.stderr.trimAscii.isEmpty = true ∧ out.stdout.trimAscii.toString = resolutionToken answer := by
  rw [bind_eq]
  unfold Hydra.Sql.runConfigured Hydra.Sql.runBatch
  simp only [bind_eq, EST.bind]
  cases h : IO.Process.output args none s with
  | error => simp
  | ok out u =>
    by_cases good : out.exitCode = 0 <;> cases silent : out.stderr.trimAscii.isEmpty <;>
      simp [good, silent, throw_error, pure_ok, parse_iff, EST.bind, and_comm]

variable {exe : System.FilePath} {store : RecoverableStore} {start opened : Token}

/-- Once opening succeeds, every returned answer, including a refusal,
requires precisely a successful process call with the expected arguments,
zero exit, no diagnostic beyond ASCII whitespace and the exact trimmed
reply token. The resolve can occur later than the opening call. -/
public theorem resolve_returned_iff (init : openRecoverableStore exe start = .ok store opened)
    (k : Key) (who : UInt64) (a : Authorized.Assignment) (d : Outcome)
    (s t : Token) (answer : Authorized.ResolveResult) :
    store.resolve k who a d s = .ok answer t ↔
      ∃ out, IO.Process.output (resolutionClient exe k who a d) none s = .ok out t ∧
      out.exitCode = 0 ∧ out.stderr.trimAscii.isEmpty = true ∧
      out.stdout.trimAscii.toString = resolutionToken answer := by
  unfold openRecoverableStore at init
  rw [bind_eq] at init
  unfold EST.bind at init
  split at init
  · simp only [pure_ok] at init
    cases init
    change resolveRecoverable .ordinary (defaultTransaction exe) k who a d s = _ ↔ _
    rw [command_eq]
    exact run_iff ..
  · contradiction

/-- Connect the client call to the sequential decision. The writer must
supply the decoded decision's token and its actual projected successor.
The latter is a separate premise even for a clean committed reply. -/
public theorem resolve_of_decoded_transaction (init : openRecoverableStore exe start = .ok store opened)
    {state : GrantRecovery.State UInt64 UInt64 String}
    (steps : Relation.ReflTransGen GrantRecovery.State.Step .empty state)
    (k : Key) (who : UInt64) (a : Authorized.Assignment) (d : Outcome)
    (s t : Token) (out : IO.Process.Output) (after : GrantRecovery.Projection UInt64 UInt64 String)
    (call : IO.Process.output (resolutionClient exe k who a d) none s = .ok out t)
    (exit : out.exitCode = 0) (silent : out.stderr.trimAscii.isEmpty = true)
    (token : out.stdout.trimAscii.toString =
      resolutionToken ((GrantRecovery.project state).postgresResolve k who a d).1)
    (write : after = ((GrantRecovery.project state).postgresResolve k who a d).2) :
    store.resolve k who a d s = .ok (state.resolve k who a d).1 t ∧
      after = GrantRecovery.project (state.resolve k who a d).2 := by
  rw [GrantRecovery.postgres_resolve_refines steps] at token write
  exact ⟨(resolve_returned_iff init k who a d s t _).mpr ⟨out, call, exit, silent, token⟩, write⟩

end Hydra.Completion.Postgres
