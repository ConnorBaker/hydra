module

public import HydraStore.DerivationReplica
import HydraSqlSQLite.Client
import HydraSqlApi.Batch
import HydraSqlApi.Reply
import Lean.Data.Json.Parser

/-! A protected authority for the exact derivation closure accepted before
an outage. The caller supplies an unambiguous attribution from its accepted
report and protects the SQLite file from replacement and out-of-band writes. -/

namespace Hydra.Store.DerivationReplica.SQLite

open Lean Hydra.Evaluator PublicationEvidence

private abbrev blob (bytes : ByteArray) : String :=
  Hydra.Sql.SQLite.sqlBlob bytes

private def jsonBlob [ToJson α] (value : α) : String :=
  blob (toJson value).compress.toUTF8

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

private def Registry.query (registry : Registry) (sql : String) (create := false) : IO String :=
  Hydra.Sql.SQLite.query registry.sqlite registry.database sql create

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
  let binding := jsonBlob #[origin.scope.destination, origin.scope.storeDir.toString, origin.client.store]
  let check := s!"
    SELECT COALESCE((SELECT CASE WHEN binding = {binding} THEN 'ready' ELSE 'different' END
      FROM hydra_derivation_origin_policy WHERE singleton = 1), 'missing');"
  let answer ← if provision then
    registry.query (s!"
      PRAGMA journal_mode = DELETE;
      BEGIN IMMEDIATE;
      {schema}
      INSERT INTO hydra_derivation_origin_policy VALUES (1, {binding})
        ON CONFLICT DO NOTHING;
      {check}
      COMMIT;") (create := true)
  else
    registry.query ("PRAGMA query_only = ON;\n" ++ check)
  unless answer == (if provision then "delete\nready" else "ready") do
    throw (IO.userError "the replica registry does not use the provisioned origin binding")
  return registry

private def selectionBlob (job : Iets.Job) (name : String) : String :=
  blob (Json.mkObj [("derivation", toJson job.drvPath), ("outputs", toJson job.outputs),
    ("name", toJson name)]).compress.toUTF8

private def conditions (key : String) : String :=
  s!"witness_key = {blob key.toUTF8}"

-- Local strict-order check; integration can swap to `StrictSortedBy` from `HydraFoundation.Distinct` (C14-A).
private def isStrictSortedBy {α β : Type} [Ord β] (key : α → β) (xs : Array α) : Bool :=
  let rec go (i : Nat) : Bool :=
    if h : i + 1 < xs.size then
      compare (key xs[i]) (key xs[i + 1]) == .lt && go (i + 1)
    else true
  go 0

private def decodeTable (raw : String) : Except String Table := do
  let text ← Sql.decodeTextBlob "invalid origin metadata bytes" raw
  let rows : Array (String × Metadata) ← fromJson? (← Json.parse text)
  unless isStrictSortedBy Prod.fst rows do
    throw "the origin metadata contains duplicated or unordered rows"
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
  let encoded := selectionBlob job name
  let answer ← registry.query s!"
    PRAGMA query_only = ON;
    SELECT COALESCE((SELECT CASE
      WHEN attribution = {blob attribution} AND selection = {encoded}
      THEN lower(hex(metadata)) ELSE 'conflict' END
      FROM hydra_derivation_origin_witnesses WHERE {conditions key}), 'missing');"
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
  let cited := blob attribution
  let selection := selectionBlob job name
  let metadata := jsonBlob witness.table.toArray
  let answer ← registry.query s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_derivation_origin_witnesses
      VALUES ({blob key.toUTF8}, {cited}, {selection}, {metadata})
      ON CONFLICT DO NOTHING;
    SELECT CASE WHEN attribution = {cited} AND selection = {selection} AND metadata = {metadata}
      THEN 'recorded' ELSE 'different' END
      FROM hydra_derivation_origin_witnesses WHERE {conditions key};
    COMMIT;"
  unless answer == "recorded" do
    throw (IO.userError "a concurrent observation retained a different derivation witness")
  return witness

end Hydra.Store.DerivationReplica.SQLite
