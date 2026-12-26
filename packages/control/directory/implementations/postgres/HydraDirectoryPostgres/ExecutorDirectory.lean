module

public import HydraDirectoryApi.ExecutorDirectory
public import HydraSqlPostgres.Transaction
import HydraWorker.ReservationScope.Core
import HydraSqlApi.Identifier
import HydraSqlApi.Reply

/-! Persistent executor routes for a named reservation history. Provision a
dedicated directory once. Every operation checks the pin in its transaction.
Applications must use one protected history and retain all revisions across
writer changes and recovery. The directory has no grant or launch authority. -/

namespace Hydra.Controller.ExecutorDirectory

namespace Postgres

open Hydra.Sql.Postgres (Transaction transactionOn)
open Hydra.Agent (WorkerInstance)
open Hydra.Agent.ReservationScope (valid)

private def schema := r#"
SELECT pg_advisory_xact_lock(hashtext('hydra_executor_directory.schema'));
CREATE SCHEMA IF NOT EXISTS hydra_executor_directory;
CREATE TABLE IF NOT EXISTS hydra_executor_directory.pin (
  singleton boolean PRIMARY KEY CHECK (singleton),
  history bytea NOT NULL CHECK (octet_length(history) = 32),
  activation bytea NOT NULL CHECK (octet_length(activation) = 32)
);
CREATE TABLE IF NOT EXISTS hydra_executor_directory.roles (
  claimant numeric(20,0) NOT NULL CHECK (claimant BETWEEN 0 AND 18446744073709551615),
  journal bytea NOT NULL,
  revision numeric NOT NULL CHECK (revision > 0 AND revision < 'Infinity'::numeric AND scale(revision) = 0),
  worker bytea,
  host bytea,
  port integer CHECK (port BETWEEN 1 AND 65535),
  draining boolean NOT NULL,
  PRIMARY KEY (claimant, journal),
  CHECK ((worker IS NULL AND host IS NULL AND port IS NULL AND NOT draining) OR
         (worker IS NOT NULL AND host IS NOT NULL AND port IS NOT NULL))
);
"#

/-- SQL predicate matching the singleton `hydra_executor_directory.pin` row
against `id`'s validated 32-byte history and activation scope. -/
public def pinMatchSql (id : Identity) : Except String String := do
  unless id.domain == "hydra_resource_reserved" do
    throw "expected a named reservation history and activation"
  let hist ← Hydra.Sql.Postgres.PgHex.parse id.history (some 32)
  let scope ← Hydra.Sql.Postgres.PgHex.parse id.scope (some 32)
  return s!"history = {hist.sqlBytea} AND activation = {scope.sqlBytea}"

private def checkPin (id : Identity) : IO String := do
  let pred ← IO.ofExcept <| (pinMatchSql id).mapError fun _ =>
    "expected a named reservation history and activation"
  return s!"DO $$ BEGIN
    PERFORM 1 FROM hydra_executor_directory.pin
      WHERE {pred} FOR SHARE;
    IF NOT FOUND THEN RAISE EXCEPTION 'Wrong executor directory history or activation'; END IF;
    END $$;"

/-- Initialize a dedicated directory for one named ledger. Repeating
provisioning with the same pin preserves all roles and withdrawn revisions. -/
public def provision (execute : Transaction) (id : Identity) : IO Unit := do
  let verify ← checkPin id
  let hist ← IO.ofExcept (Hydra.Sql.Postgres.PgHex.parse id.history (some 32))
  let scope ← IO.ofExcept (Hydra.Sql.Postgres.PgHex.parse id.scope (some 32))
  let insert := s!"INSERT INTO hydra_executor_directory.pin VALUES
    (true, {hist.sqlBytea}, {scope.sqlBytea}) ON CONFLICT DO NOTHING;"
  unless (← execute (schema ++ insert ++ verify) false).isEmpty do
    throw (IO.userError "unexpected executor directory provisioning result")

/-- Validated executor service endpoint with a nonblank, printable host and nonzero 16-bit port. -/
public structure ServiceAddress where
  private mk ::
  /-- Nonblank host name or address accepted by the caller's transport. -/
  host : String
  /-- Service port in the range `1..65535`. -/
  port : Nat
  /-- Proof that `host` is nonblank and contains no whitespace or control characters. -/
  hostValid : (!host.isEmpty && !host.toList.any (fun c => c.isWhitespace || c.toNat < 32 || c.toNat == 127)) = true
  /-- Proof that `port` is strictly positive. -/
  portPos : 0 < port
  /-- Proof that `port` fits in `UInt16`. -/
  portBound : port < UInt16.size
  deriving DecidableEq

/-- Validate an `Address` into a proof-carrying `ServiceAddress`. -/
public def ServiceAddress.ofAddress? (address : Address) : Option ServiceAddress :=
  if hHost : (!address.host.isEmpty &&
      !address.host.toList.any (fun c => c.isWhitespace || c.toNat < 32 || c.toNat == 127)) = true then
    if hPos : 0 < address.port then
      if hBound : address.port < UInt16.size then
        some ⟨address.host, address.port, hHost, hPos, hBound⟩
      else none
    else none
  else none

/-- Project a validated `ServiceAddress` back to an `Address`. -/
@[expose] public def ServiceAddress.toAddress (address : ServiceAddress) : Address :=
  ⟨address.host, address.port⟩

private abbrev parseBoolIO (trueTok falseTok message reply : String) : IO Bool :=
  if reply == trueTok then pure true
  else if reply == falseTok then pure false
  else throw (IO.userError message)

private def blob (text : String) : String :=
  (Hydra.Sql.Postgres.PgHex.ofUtf8 text).sqlBytea

-- The empty byte string is reserved for realization.
private def key : Role → IO (UInt64 × String)
  | .realization claimant => pure (claimant, "")
  | .evaluation claimant journal => do
    if journal.trimAscii.isEmpty then throw (IO.userError "expected a journal authority")
    return (claimant, journal)

private def write (execute : Transaction) (verify : String) (role : Role) (expected : Nat)
    (change : Change Address) : IO Bool := do
  let (claimant, journal) ← key role
  let prior := s!"claimant = {claimant} AND journal = {blob journal} AND revision = {expected}"
  let command ← match change with
    | .register worker address => do
      let some validAddr := ServiceAddress.ofAddress? address
        | throw (IO.userError "expected a host and a nonzero service port")
      if expected == 0 then
        pure s!"INSERT INTO hydra_executor_directory.roles
          VALUES ({claimant}, {blob journal}, 1, {blob worker.text}, {blob validAddr.host}, {validAddr.port}, false)
          ON CONFLICT DO NOTHING"
      else
        pure s!"UPDATE hydra_executor_directory.roles SET revision = revision + 1,
          worker = {blob worker.text}, host = {blob validAddr.host}, port = {validAddr.port}, draining = false
          WHERE {prior}"
    | .drain => pure s!"UPDATE hydra_executor_directory.roles SET revision = revision + 1,
        draining = true WHERE {prior} AND worker IS NOT NULL"
    | .withdraw => pure s!"UPDATE hydra_executor_directory.roles SET revision = revision + 1,
        worker = NULL, host = NULL, port = NULL, draining = false WHERE {prior} AND worker IS NOT NULL"
  parseBoolIO "t" "f" "unexpected executor directory comparison result"
    (← execute (verify ++ s!"WITH changed AS ({command} RETURNING 1) SELECT EXISTS (SELECT FROM changed)") false)

private def invalid := IO.userError "invalid executor directory row"

private def text (encoded : String) : IO String :=
  Hydra.Sql.decodeTextBlobIO "invalid executor directory row" encoded

private def read (execute : Transaction) (id : Identity) (verify : String) : IO (Snapshot Address) := do
  let rows ← execute (verify ++ "
    SELECT concat_ws(':', claimant, encode(journal,'hex'), revision,
      COALESCE(encode(worker,'hex'), ''), COALESCE(encode(host,'hex'), ''),
      COALESCE(port,0), draining::int) FROM hydra_executor_directory.roles;") false
  if rows.isEmpty then return .empty id
  let mut entries : Std.HashMap Role (Nat × Option (Entry Address)) := {}
  for row in rows.splitOn "\n" do
    let [claim, journal, rev, worker, host, port, drain] := row.splitOn ":" | throw invalid
    let claimant ← Hydra.Sql.decodeUInt64 claim
    let rawRev ← Hydra.Sql.parseNatIO "invalid executor directory row" rev
    let revision : { r : Nat // 0 < r } ←
      if h : 0 < rawRev then pure ⟨rawRev, h⟩ else throw invalid
    let role ← if journal.isEmpty then pure (.realization claimant : Role)
      else pure (.evaluation claimant (← text journal))
    let port ← Hydra.Sql.parseNatIO "invalid executor directory row" port
    let draining ← parseBoolIO "1" "0" "invalid executor directory row" drain
    let entry ← if worker.isEmpty then do
        unless port == 0 && host.isEmpty && !draining do throw invalid
        pure none
      else do
        let worker ← IO.ofExcept (WorkerInstance.parse (← text worker))
        let some validAddr := ServiceAddress.ofAddress? ⟨← text host, port⟩ | throw invalid
        pure (some (⟨worker, validAddr.toAddress, draining⟩ : Entry Address))
    if entries.contains role then throw invalid
    entries := entries.insert role (revision.val, entry)
  return ⟨id, entries⟩

/-- Open a provisioned directory using committed snapshots on the fenced
writer. Even reads take a shared row lock on the pin. A failed write
observation can mean that the comparison committed.
Reread the role before deciding whether another change is appropriate. -/
public def openWith (execute : Transaction) (id : Identity) : IO (Provider Address) := do
  let verify ← checkPin id
  unless (← execute verify false).isEmpty do throw (IO.userError "unexpected directory pin result")
  return {
    read := read execute id verify
    update := fun wanted role revision change =>
      if wanted = id then write execute verify role revision change else pure false }

/-- Use the PostgreSQL writer selected by the deployment’s libpq settings. -/
public def openProvider (psql : System.FilePath) (id : Identity) : IO (Provider Address) :=
  openWith (transactionOn { cmd := psql.toString }) id

end Postgres
end Hydra.Controller.ExecutorDirectory
