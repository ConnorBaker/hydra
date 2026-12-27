module

public import HydraStore.DerivationReplica
import HydraFoundation.Distinct
import HydraSqlSQLite.Client
import HydraSqlApi.Batch
import HydraSqlApi.Reply
import Lean.Data.Json.Parser

/-! A protected authority for the exact derivation closure accepted before
an outage. The caller supplies an unambiguous attribution from its accepted
report and protects the SQLite file from replacement and out-of-band writes. -/

namespace Hydra.Store.DerivationReplica.SQLite

open Lean Hydra.Evaluator PublicationEvidence
open Hydra.Sql (SqlParam)

private def jsonBytes [ToJson α] (value : α) : ByteArray :=
  (toJson value).compress.toUTF8

private def schema : String := r#"
  CREATE TABLE IF NOT EXISTS hydra_derivation_origin_policy (
    singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
    binding BLOB NOT NULL
  ) STRICT;
  CREATE TABLE IF NOT EXISTS hydra_derivation_origin_witnesses (
    witness_key BLOB PRIMARY KEY NOT NULL,
    attribution BLOB NOT NULL,
    selection BLOB NOT NULL,
    metadata BLOB NOT NULL
  ) STRICT;
"#

/-- One local registry bound to its provisioned origin endpoint. -/
public structure Registry where
  private mk ::
  private sqlite : System.FilePath
  private database : System.FilePath
  private origin : Endpoint

/-- Check the provisioned origin binding. Initialize a new registry only
when the provisioning caller requests it. Recovery requires the existing
SQLite file and binding. -/
public def openRegistry (sqlite database : System.FilePath) (origin : Endpoint)
    (provision := false) : IO Registry := do
  unless sqlite.isAbsolute && origin.scope.storeDir.isAbsolute &&
      !origin.scope.destination.isEmpty && !origin.client.store.isEmpty do
    throw (IO.userError "a replica registry requires an explicit SQLite tool and provisioned origin")
  let database ← Hydra.Sql.SQLite.absoluteDatabasePath database
  let registry : Registry := ⟨sqlite, database, origin⟩
  let binding := jsonBytes #[origin.scope.destination, origin.scope.storeDir.toString, origin.client.store]
  let sess := Hydra.Sql.SQLite.session sqlite database (create := provision)
  let checkSql := "SELECT COALESCE((SELECT CASE WHEN binding = ?1 THEN 'ready' ELSE 'different' END
      FROM hydra_derivation_origin_policy WHERE singleton = 1), 'missing');"
  let answer ← if provision then
    -- Run journal_mode outside BEGIN IMMEDIATE so WAL -> DELETE transitions are legal.
    let mode ← Hydra.Sql.SQLite.query sqlite database "PRAGMA journal_mode = DELETE;" (create := true)
    unless mode.trimAscii.toString == "delete" do
      throw (IO.userError "the replica registry does not use DELETE journal mode")
    sess.withWrite fun tx => do
      tx.execSql schema
      tx.execParams
        "INSERT INTO hydra_derivation_origin_policy VALUES (1, ?1) ON CONFLICT DO NOTHING;"
        #[.bytes binding]
      tx.queryScalar checkSql #[.bytes binding]
  else
    sess.withRead fun tx => tx.queryScalar checkSql #[.bytes binding]
  unless answer == "ready" do
    throw (IO.userError "the replica registry does not use the provisioned origin binding")
  return registry

private def selectionBytes (job : Iets.Job) (name : String) : ByteArray :=
  (Json.mkObj [("derivation", toJson job.drvPath), ("outputs", toJson job.outputs),
    ("name", toJson name)]).compress.toUTF8

private theorem string_lt_trans {a b c : String} (hab : a < b) (hbc : b < c) : a < c :=
  List.lt_trans hab hbc

private theorem string_lt_irrefl (a : String) : ¬ (a < a) :=
  List.lt_irrefl _

private def decodeTable (raw : String) : Except String Table := do
  let text ← Sql.decodeTextBlob "invalid origin metadata bytes" raw
  let rows : Array (String × Metadata) ← fromJson? (← Json.parse text)
  let _ ← StrictSortedBy.checkArray (Prod.fst : String × Metadata → String)
    string_lt_trans string_lt_irrefl
    "the origin metadata contains duplicated or unordered rows" rows
  let table : Table := rows.foldl (fun table (path, metadata) => table.insert path metadata) {}
  unless table.toArray == rows do
    throw "the origin metadata contains duplicated or unordered rows"
  return table

private def Registry.endpoint (registry : Registry) (key : String) : Endpoint :=
  { registry.origin with scope := { registry.origin.scope with observation := key } }

/-- Read the witness for the exact citation and selection. A different
attribution, selection, or corrupt table blocks recovery. The lookup uses
only the protected registry. -/
public def Registry.load (registry : Registry) (key : String) (attribution : ByteArray)
    {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    (selected : DerivationEvidence.Request storeDir job name) : IO (Option (Origin selected)) := do
  unless !key.isEmpty && !attribution.isEmpty && registry.origin.scope.storeDir == storeDir do
    throw (IO.userError "a derivation witness requires exact attribution in the provisioned namespace")
  let encoded := selectionBytes job name
  let sess := Hydra.Sql.SQLite.session registry.sqlite registry.database
  let answer ← sess.withRead fun tx =>
    tx.queryScalar
      "SELECT COALESCE((SELECT CASE
        WHEN attribution = ?1 AND selection = ?2
        THEN lower(hex(metadata)) ELSE 'conflict' END
        FROM hydra_derivation_origin_witnesses WHERE witness_key = ?3), 'missing');"
      #[.bytes attribution, .bytes encoded, .bytes key.toUTF8]
  if answer == "missing" then return none
  if answer == "conflict" then
    throw (IO.userError "the derivation witness belongs to a different accepted report or output")
  let table ← IO.ofExcept ((decodeTable answer).mapError IO.userError)
  let origin ← IO.ofExcept
    ((Origin.restore (registry.endpoint key).scope registry.origin.client.store table).mapError IO.userError)
  return some origin

/-- Capture the configured primary on first recording and insert the exact
metadata with its citation. A retry reads the original witness. Concurrent
preparations must agree with the first committed record. -/
public def Registry.record (registry : Registry) (key : String) (attribution : ByteArray)
    (nix : System.FilePath) {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    (selected : DerivationEvidence.Request storeDir job name) : IO (Origin selected) := do
  if let some original ← registry.load key attribution selected then return original
  let witness ← observe nix (registry.endpoint key) selected
  let selection := selectionBytes job name
  let metadata := jsonBytes witness.table.toArray
  let keyParam := SqlParam.bytes key.toUTF8
  let citedParam := SqlParam.bytes attribution
  let selectionParam := SqlParam.bytes selection
  let metadataParam := SqlParam.bytes metadata
  let sess := Hydra.Sql.SQLite.session registry.sqlite registry.database
  let answer ← sess.withWrite fun tx => do
    tx.execParams
      "INSERT INTO hydra_derivation_origin_witnesses VALUES (?1, ?2, ?3, ?4) ON CONFLICT DO NOTHING;"
      #[keyParam, citedParam, selectionParam, metadataParam]
    tx.queryScalar
      "SELECT CASE WHEN attribution = ?1 AND selection = ?2 AND metadata = ?3
        THEN 'recorded' ELSE 'different' END
        FROM hydra_derivation_origin_witnesses WHERE witness_key = ?4;"
      #[citedParam, selectionParam, metadataParam, keyParam]
  unless answer == "recorded" do
    throw (IO.userError "a concurrent observation retained a different derivation witness")
  return witness

end Hydra.Store.DerivationReplica.SQLite
