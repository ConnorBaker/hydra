module

public import HydraCompletionPostgres.Store
public import HydraCompletionSql.Codec
public import HydraCompletionLaws.RecoverableRows
import all HydraCompletionPostgres.Store
import all HydraSqlPostgres.Transaction
import all HydraSql.Batch
import all HydraCompletionSql.Codec
import HydraFoundationProof.WP
public import HydraCompletionPostgresLaws.Store
public import HydraCompletionSqlLaws.Codec

/-!
# Ordinary recoverable resolution at the PostgreSQL client boundary

Trace a call on the opened store through the process arguments, exit
checks and result parser. The result describes what Lean heard from the
configured executable. It cannot establish the selected writer, schema
semantics, assignment comparison, commit, row effects or durability.
-/

namespace Hydra.Completion.Postgres

open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Exact ordinary reply text after trimming surrounding ASCII whitespace. -/
public def resolutionToken : Authorized.ResolveResult → String
  | .committed => "committed"
  | .alreadyCommitted => "already-committed"
  | .conflict => "conflict"
  | .stale => "stale"
  | .unknown => "unknown"

section
set_option experimental.vcgen true

private theorem pure_ok {α : Type} (x : α) (s : Token) :
    (pure x : IO α) s = .ok x s := by
  apply Triple.ok_of; vcgen

private theorem throw_error {α : Type} (e : IO.Error) (s : Token) :
    (throw e : IO α) s = .error e s := by
  apply Triple.error_of; vcgen

private theorem parse_iff (text : String) (s t : Token) (answer : Authorized.ResolveResult) :
    Sql.parseAuthorizedResolveResult text s = .ok answer t ↔
      text = resolutionToken answer ∧ s = t := by
  unfold Sql.parseAuthorizedResolveResult
  apply Triple.iff_ok
  vcgen <;> cases answer <;> simp_all [resolutionToken]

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

private theorem run_iff (args : IO.Process.SpawnArgs) (s t : Token) (answer : Authorized.ResolveResult) :
    (Hydra.Sql.runConfigured args true >>= Sql.parseAuthorizedResolveResult) s = .ok answer t ↔
      ∃ out, IO.Process.output args none s = .ok out t ∧ out.exitCode = 0 ∧
      out.stderr.trimAscii.isEmpty = true ∧ out.stdout.trimAscii.toString = resolutionToken answer := by
  unfold Hydra.Sql.runConfigured Hydra.Sql.runBatch
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen; try grind
    · subst_vars
      rename_i hparse
      rw [parse_iff] at hparse
      obtain ⟨htok, rfl⟩ := hparse
      exact ⟨result, ‹_›, by simp_all, by simp_all, htok⟩
  · rintro ⟨out, hcall, he, hs, ht⟩
    rw [EIO.bind_of_ok _ (by
      rw [EIO.bind_of_ok _ hcall]
      simp only [he, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      exact pure_ok _ _)]
    exact (parse_iff _ _ _ _).mpr ⟨ht, rfl⟩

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
  have hresolve : store.resolve = resolveRecoverable .ordinary (defaultTransaction exe) := by
    apply Triple.of_ok init
    unfold openRecoverableStore
    vcgen
    subst_vars
    rfl
  rw [hresolve]
  change resolveRecoverable .ordinary (defaultTransaction exe) k who a d s = _ ↔ _
  rw [command_eq]
  exact run_iff ..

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

open GrantRecovery

/-- Ordinary reply text from the locked request and the joined grant.
A null or missing assignment cannot authorize a terminal retry. -/
@[expose] public def lockedReply (status : Observation) (winner : Option (UInt64 × Receipt))
    (who : UInt64) (a : Authorized.Assignment) (d : Outcome) : String :=
  if status = .unknown then "unknown"
  else if winner ≠ some (who, .granted a) then "stale"
  else if status = .terminal d then "already-committed"
  else if status ≠ .pending then "conflict"
  else "committed"

private theorem locked_terminal (who caller : UInt64) (a stamp : Authorized.Assignment)
    (d decision : Outcome) :
    lockedReply (.terminal d) (some (who, .granted a)) caller stamp decision =
      resolutionToken (retryResult who a d caller stamp decision) := by
  by_cases worker : caller = who <;> by_cases grant : stamp = a <;> by_cases same : decision = d <;>
    simp_all [lockedReply, retryResult, resolutionToken, eq_comm]

/-- Given an earlier guarded write, the actual read-write client on a later
served snapshot returns the terminal comparison and both decoded orders leave
that snapshot unchanged. The provider must connect this invocation to the
locked row and winner at that cut. The first reply need never have arrived. -/
public theorem resolve_after_write (init : openRecoverableStore exe start = .ok store opened)
    {before later : GrantRecovery.State UInt64 UInt64 String}
    (steps : Relation.ReflTransGen GrantRecovery.State.Step .empty before)
    {after : Projection UInt64 UInt64 String} {k : Key} {who : UInt64}
    {a : Authorized.Assignment} {d : Outcome}
    (write : (project before).GuardedWrite after k who a d)
    (history : Relation.ReflTransGen GrantRecovery.State.Step (before.resolve k who a d).2 later)
    (caller : UInt64) (stamp : Authorized.Assignment) (decision : Outcome)
    (s t : Token) (out : IO.Process.Output)
    (call : IO.Process.output (resolutionClient exe k caller stamp decision) none s = .ok out t)
    (exit : out.exitCode = 0) (silent : out.stderr.trimAscii.isEmpty = true)
    (read : out.stdout.trimAscii.toString =
      lockedReply ((project later).status k) ((project later).winner k) caller stamp decision) :
    let answer := retryResult who a d caller stamp decision
    store.resolve k caller stamp decision s = .ok answer t ∧
    (project later).postgresResolve k caller stamp decision = (answer, project later) ∧
    (project later).sqliteResolve k caller stamp decision = (answer, project later) := by
  obtain ⟨_, status, won, pg, sq⟩ := retry_after_write steps write history caller stamp decision
  rw [status, won, locked_terminal] at read
  exact ⟨(resolve_returned_iff init _ _ _ _ _ _ _).mpr ⟨out, call, exit, silent, read⟩, pg, sq⟩

/-- The ordinary decoder shared by the two SQL clients. The transaction
must report the comparison of the actual joined fields at this later cut. -/
public theorem decode_after_write {before later : GrantRecovery.State UInt64 UInt64 String}
    (steps : Relation.ReflTransGen GrantRecovery.State.Step .empty before)
    {after : Projection UInt64 UInt64 String} {k : Key} {who : UInt64}
    {a : Authorized.Assignment} {d : Outcome}
    (write : (project before).GuardedWrite after k who a d)
    (history : Relation.ReflTransGen GrantRecovery.State.Step (before.resolve k who a d).2 later)
    (caller : UInt64) (stamp : Authorized.Assignment) (decision : Outcome)
    (s t : Token) (execute : IO String)
    (read : execute s = .ok
      (lockedReply ((project later).status k) ((project later).winner k) caller stamp decision) t) :
    (execute >>= Sql.parseAuthorizedResolveResult) s =
      .ok (retryResult who a d caller stamp decision) t := by
  obtain ⟨_, status, won, _⟩ := retry_after_write steps write history caller stamp decision
  rw [status, won, locked_terminal] at read
  rw [EIO.bind_of_ok _ read]
  exact (parse_iff _ _ _ _).mpr ⟨rfl, rfl⟩

end

end Hydra.Completion.Postgres
