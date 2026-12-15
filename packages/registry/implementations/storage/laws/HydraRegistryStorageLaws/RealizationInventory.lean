module

public import HydraRegistryLaws.RealizationInventory
public import HydraRegistryStorage.RealizationRegistration
public import HydraRegistrySQLite.RealizationRegistration
public import HydraRegistryPostgres.RealizationRegistration
import all HydraRegistryStorage.RealizationRegistration
import all HydraRegistrySQLite.RealizationRegistration
import all HydraRegistryPostgres.RealizationRegistration
import HydraFoundation.EST
import Lean.Data.Json
import all Init.System.ST
import all Init.System.IO

/-! Invert the actual SQL observers before using their storage premises.
A returned query does not show which committed history supplied its bytes.
The caller establishes the selected authority, field encodings and
linearization of registrations. -/

namespace Hydra.Controller.RealizationInventory

open Hydra.Completion (Key)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Controller.ReportMaterialization
open Hydra.Controller.RegistrationSql
open Hydra.Controller.RealizationHandoff (Registry)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Port" => Registry Attempt (List String) String ByteArray
variable {s t u v : Token} {initial last : UInt64} {port : Port} {rows : Array Row}

/-- The PostgreSQL observation is one read-only call on the supplied
transaction port, followed by the unsigned request decoder. -/
public theorem postgres_read {execute : Hydra.Sql.Postgres.Transaction}
    (opened : PostgresRealizationRegistration.openWith execute initial last s = .ok port t)
    (read : port.observe u = .ok rows v) :
    ∃ answer w, execute "SELECT concat(invocation, ':', attempt, ':', encode(name, 'hex'), ':',
      encode(selection, 'hex'), ':', ordinal, ':', encode(evidence, 'hex'), ':', request_id)
    FROM hydra_realization_registration.bindings ORDER BY request_id;" true u = .ok answer w ∧
      decodeInventory decodeUInt64 answer w = .ok rows v := by
  unfold PostgresRealizationRegistration.openWith at opened
  dsimp only at opened
  split at opened
  case isFalse => cases opened
  obtain ⟨_, _, _, opened⟩ := Hydra.EST.bind_ok.mp opened
  split at opened
  case isFalse => cases opened
  cases opened
  simpa only [PostgresRealizationRegistration.selections, String.reduceAppend] using
    Hydra.EST.bind_ok.mp read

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
    rw [← bind_assoc IO.currentDir] at opened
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

/-- A field of the committed SQL projection decodes without changing the
world token. The caller relates stored values to serialized fields. -/
@[expose] public def Field {α : Type} (action : IO α) (value : α) : Prop :=
  ∀ s, action s = .ok value s

/-- The seven projected fields corresponding to a protected binding.
The name is segmented, and the evidence is the original byte sequence.
The two providers use different request decoders. -/
public def Projects (decodeKey : String → IO UInt64) (line : String) (row : Row) : Prop :=
  ∃ invocation number name selection ordinal evidence request text,
    line.splitOn ":" = [invocation, number, name, selection, ordinal, evidence, request] ∧
    Field (decodeUInt64 invocation) row.1.origin.attempt.invocation ∧
    Field (decodeUInt64 number) row.1.origin.attempt.number ∧
    Field (decodeText name) text ∧
    Field (IO.ofExcept (Lean.Json.parse text >>= Lean.fromJson?)) row.1.origin.name ∧
    Field (decodeText selection) row.1.origin.selection ∧
    Field (decodeNat ordinal) row.1.ordinal ∧
    Field (decodeHex evidence) row.1.evidence ∧
    Field (decodeKey request) row.2.request ∧ row.2.generation = 0

/-- Each emitted line projects a committed positive transition of one
protected registration history. Empty output has no lines. The same line
can appear more than once and registrations can be absent. -/
@[expose] public def Projected (decodeKey : String → IO UInt64) (answer : String)
    (start : Model) (calls : List (Nat × RealizationHandoff.SelectedIntent)) : Prop :=
  answer.isEmpty = false → ∀ line ∈ answer.splitOn "\n", ∃ row : Row,
    Projects decodeKey line row ∧ Registered start calls row

private theorem consume {α β : Type} {x : IO α} {a : α} {k : α → IO β} {b : β}
    (field : Field x a) (done : (x >>= k) s = .ok b t) : k a s = .ok b t := by
  exact (Hydra.EST.bind_of_ok k (field s)).symm.trans done

/-- A successful decode of such a projection reflects bindings in the
replayed registry. No equality between raw SQL encodings is inferred. -/
public theorem reflected {answer : String} {decodeKey : String → IO UInt64}
    {start : Model} {calls : List (Nat × RealizationHandoff.SelectedIntent)}
    (read : decodeInventory decodeKey answer s = .ok rows t)
    (source : Projected decodeKey answer start calls) : Reflects (Runtime.history start calls) rows := by
  unfold decodeInventory at read
  split at read
  · cases read
    simp [Reflects]
  rename_i nonempty
  have pairs := mapped read
  rw [List.toList_toArray] at pairs
  intro row member
  obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp member
  have index : i < rows.toList.length := by simpa using h
  have earlier := pairs.length_eq.symm ▸ index
  obtain ⟨u, v, done⟩ := pairs.get earlier index
  obtain ⟨expected, projected, stored⟩ :=
    source (by simpa using nonempty) _ (List.get_mem _ (⟨i, earlier⟩ : Fin (answer.splitOn "\n").length))
  obtain ⟨_, _, _, _, _, _, _, _, fields, invo, number, json, name, sel, ordinal, evidence, key, gen⟩ := projected
  rw [fields] at done
  dsimp only at done
  have done := consume invo done
  have done := consume number done
  have done := consume json done
  have done := consume name done
  have done := consume sel done
  have done := consume ordinal done
  have done := consume evidence done
  have done := consume key done
  have eq : rows[i] = expected := by
    rw [List.get_eq_getElem, Array.getElem_toList] at done
    injection done with eq _
    rw [← eq]
    simp [← gen]
  rw [eq]
  exact stored.retained

end Hydra.Controller.RealizationInventory
