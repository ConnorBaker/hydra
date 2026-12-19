module

public import HydraRegistryStorage.RealizationRegistration
public import HydraRegistrySQLite.RealizationRegistration
import all HydraRegistrySQLite.RealizationRegistration
import HydraSqlSQLite.Client
import HydraFoundationProof.WP

namespace Hydra.Controller.RealizationInventory

open Hydra.Completion (Key)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Controller.RegistrationSql
open Hydra.Controller.RealizationHandoff (Registry)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Port" => Registry Attempt (List String) String ByteArray
variable {s t u v : Token} {initial last : UInt64} {port : Port}
    {rows : Array (RealizationHandoff.SelectedIntent × Key)}

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Hydra.WP.World} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u =>
      rw [Hydra.WP.EIO.bind_of_ok _ hx] at h
      exact ⟨a, u, rfl, h⟩
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ hx] at h
      cases h
  · rintro ⟨a, u, hx, hk⟩
    exact (Hydra.WP.EIO.bind_of_ok _ hx).trans hk

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

private theorem eio_throw_ne_ok {ε α : Type} {e : ε} {a : α} {s t : Hydra.WP.World}
    (h : (throw e : EIO ε α) s = .ok a t) : False := by
  apply Hydra.WP.Triple.of_ok h
  vcgen

end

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
    obtain ⟨_, _, ht, _⟩ := io_bind_ok.mp opened
    exact False.elim (eio_throw_ne_ok ht)
  split at opened
  case' isTrue abs => rw [ite_eq_left abs]
  case' isFalse abs => rw [ite_eq_right abs]
  all_goals
    obtain ⟨path, z, dir, opened⟩ := io_bind_ok.mp opened
    obtain ⟨_, _, _, opened⟩ := io_bind_ok.mp opened
    split at opened
    case isFalse =>
      obtain ⟨_, _, ht, _⟩ := io_bind_ok.mp opened
      exact False.elim (eio_throw_ne_ok ht)
    obtain ⟨ho, rfl⟩ := eio_pure_ok opened
    cases ho
    obtain ⟨answer, w, query, decode⟩ := io_bind_ok.mp read
    unfold SQLiteRealizationRegistration.query Hydra.Sql.SQLite.queryStrict
      Hydra.Sql.SQLite.runStrictInput at query
    obtain ⟨out, _, call, ok⟩ := io_bind_ok.mp query
    change IO.Process.output (sqliteClient exe path) (some sqliteInput) u = .ok out _ at call
    split at ok
    case isFalse =>
      obtain ⟨_, _, ht, _⟩ := io_bind_ok.mp ok
      exact False.elim (eio_throw_ne_ok ht)
    rename_i good
    obtain ⟨hok, rfl⟩ := eio_pure_ok ok
    cases hok
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    exact ⟨path, z, out, _, dir, call, good.1, good.2, decode⟩

end Hydra.Controller.RealizationInventory
