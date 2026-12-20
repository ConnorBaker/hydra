module

public import HydraRegistryStorage.RealizationRegistration
public import HydraRegistrySQLite.RealizationRegistration
import all HydraRegistrySQLite.RealizationRegistration
import HydraSqlSQLite.Client
public import HydraFoundationProof.WP

namespace Hydra.Controller.RealizationInventory

open Hydra.Completion (Key)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Controller.RegistrationSql
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.WP

local notation "Port" => Registry Attempt (List String) String ByteArray
variable {s t u v : World} {initial last : UInt64} {port : Port}
    {rows : Array (RealizationHandoff.SelectedIntent × Key)}

/-- SQLite biases the request identifiers into its signed integer range. -/
public def sqliteKey : String → IO UInt64 := SQLiteRealizationRegistration.decodeRequest

/-- The SQLite inventory client requires an existing database file. -/
@[expose] public def sqliteClient (exe db : System.FilePath) : IO.Process.SpawnArgs :=
  { cmd := exe.toString
    args := #["-batch", "-bail", "-init", "/dev/null", "-noheader", "-list", "-cmd", ".timeout 5000",
      "-ifexists", "--", db.toString] }

/-- The SQLite SELECT returns the signed request after the evidence. -/
@[expose] public def sqliteInput := "PRAGMA synchronous = EXTRA;\n" ++ ("
    SELECT invocation || ':' || attempt_number || ':' || lower(hex(job_name)) || ':'
      || lower(hex(selection)) || ':' || ordinal || ':' || lower(hex(evidence)) || ':' || request_id" ++
    " FROM hydra_realization_intents" ++ " ORDER BY request_id;") ++ "\n"

/-- The observer uses the file path resolved when opening the registry.
Continued ownership of that file by this history is a deployment premise. -/
public theorem sqlite_read {exe db : System.FilePath}
    (opened : SQLiteRealizationRegistration.openRegistration exe db initial last s = .ok port t)
    (read : port.observe u = .ok rows v) :
    ∃ path z out w,
      (if db.isAbsolute then pure db else do pure ((← IO.currentDir) / db) : IO System.FilePath) s =
        .ok path z ∧
      IO.Process.output (sqliteClient exe path) (some sqliteInput) u = .ok out w ∧
      out.exitCode = 0 ∧ out.stderr.trimAscii.isEmpty = true ∧
      decodeInventory sqliteKey out.stdout.trimAscii.toString w = .ok rows v := by
  unfold SQLiteRealizationRegistration.openRegistration Hydra.Sql.SQLite.absoluteDatabasePath at opened
  dsimp only at opened
  split at opened
  case isTrue =>
    obtain ⟨_, _, ht, _⟩ := EIO.bind_ok opened
    exact False.elim (EIO.throw_ok_absurd ht)
  split at opened
  case' isTrue abs => rw [ite_eq_left abs]
  case' isFalse abs => rw [ite_eq_right abs]
  all_goals
    obtain ⟨path, z, dir, opened⟩ := EIO.bind_ok opened
    obtain ⟨_, _, _, opened⟩ := EIO.bind_ok opened
    split at opened
    case isFalse =>
      obtain ⟨_, _, ht, _⟩ := EIO.bind_ok opened
      exact False.elim (EIO.throw_ok_absurd ht)
    obtain ⟨ho, rfl⟩ := EIO.pure_ok opened
    cases ho
    obtain ⟨answer, w, query, decode⟩ := EIO.bind_ok read
    unfold SQLiteRealizationRegistration.query Hydra.Sql.SQLite.queryStrict
      Hydra.Sql.SQLite.runStrictInput at query
    obtain ⟨out, _, call, ok⟩ := EIO.bind_ok query
    change IO.Process.output (sqliteClient exe path) (some sqliteInput) u = .ok out _ at call
    split at ok
    case isFalse =>
      obtain ⟨_, _, ht, _⟩ := EIO.bind_ok ok
      exact False.elim (EIO.throw_ok_absurd ht)
    rename_i good
    obtain ⟨hok, rfl⟩ := EIO.pure_ok ok
    cases hok
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    exact ⟨path, z, out, _, dir, call, good.1, good.2, decode⟩

end Hydra.Controller.RealizationInventory
