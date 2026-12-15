module

public import HydraRegistryStorage.RealizationRegistration
public import HydraRegistrySQLite.RealizationRegistration
import all HydraRegistrySQLite.RealizationRegistration
import HydraFoundation.EST
import all Init.System.ST
import all Init.System.IO

namespace Hydra.Controller.RealizationInventory

open Hydra.Completion (Key)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Controller.RegistrationSql
open Hydra.Controller.RealizationHandoff (Registry)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Port" => Registry Attempt (List String) String ByteArray
variable {s t u v : Token} {initial last : UInt64} {port : Port}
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
  unfold SQLiteRealizationRegistration.openRegistration at opened
  dsimp only at opened
  split at opened
  case isTrue => cases opened
  split at opened
  case' isTrue abs => rw [ite_eq_left abs]
  case' isFalse abs =>
    rw [ite_eq_right abs]
    have resolvePath {α β : Type} (f : System.FilePath → IO α) (g : α → IO β) :
        (IO.currentDir >>= fun dir => f dir >>= g) = ((IO.currentDir >>= f) >>= g) := by
      funext z
      change EST.bind IO.currentDir (fun dir => EST.bind (f dir) g) z =
        EST.bind (EST.bind IO.currentDir f) g z
      unfold EST.bind
      cases IO.currentDir z <;> rfl
    rw [resolvePath] at opened
  all_goals
    obtain ⟨path, z, dir, opened⟩ := Hydra.EST.bind_ok.mp opened
    obtain ⟨_, _, _, opened⟩ := Hydra.EST.bind_ok.mp opened
    split at opened
    case isFalse => cases opened
    cases opened
    obtain ⟨answer, w, query, decode⟩ := Hydra.EST.bind_ok.mp read
    unfold SQLiteRealizationRegistration.query at query
    obtain ⟨out, _, call, ok⟩ := Hydra.EST.bind_ok.mp query
    split at ok
    case isFalse => cases ok
    rename_i good
    cases ok
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    exact ⟨path, z, out, _, dir, call, good.1, good.2, decode⟩

end Hydra.Controller.RealizationInventory
