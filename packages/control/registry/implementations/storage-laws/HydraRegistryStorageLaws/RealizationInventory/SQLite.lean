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
open Hydra.WP Std.WP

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
  have ⟨path, z, hpath, hport⟩ : ∃ path z,
      Hydra.Sql.SQLite.absoluteDatabasePath db s = .ok path z ∧
      port = {
        ensure := SQLiteRealizationRegistration.ensure exe path ""
        ensureBatch? := some (SQLiteRealizationRegistration.ensureBatch exe path "")
        observe := SQLiteRealizationRegistration.readRows exe path " ORDER BY request_id;"
      } := by
    apply Triple.of_ok opened
    unfold SQLiteRealizationRegistration.openRegistration
    set_option experimental.vcgen true in
    vcgen
    subst_vars
    exact ⟨_, _, by assumption, rfl⟩
  subst hport
  apply Triple.of_ok read
  simp only [SQLiteRealizationRegistration.readRows, SQLiteRealizationRegistration.query,
    Hydra.Sql.SQLite.queryStrict, Hydra.Sql.SQLite.runStrictInput,
    SQLiteRealizationRegistration.selectionRows, SQLiteRealizationRegistration.selectionColumns,
    SQLiteRealizationRegistration.decodeSelections, sqliteKey, sqliteInput]
  set_option experimental.vcgen true in
  vcgen
  subst_vars
  unfold Hydra.Sql.SQLite.absoluteDatabasePath at hpath
  exact ⟨path, z, _, _, hpath, by assumption, by simp_all, by simp_all, by assumption⟩

end Hydra.Controller.RealizationInventory
