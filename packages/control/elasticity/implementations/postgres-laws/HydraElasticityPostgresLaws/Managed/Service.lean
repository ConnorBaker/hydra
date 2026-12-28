module

public import HydraSqlPostgres.Service
public import HydraElasticityPostgres.Managed
public import HydraSqlApi.Batch
import all HydraSqlApi.Batch
import all HydraElasticityPostgres.Managed
public import HydraFoundationProof.WP
import all HydraSqlPostgres.Service

/-! PostgreSQL service interpretation for managed warm fleets. Guarding a
query against a replica cannot establish TLS identity, WAL continuity, or
exclusion of another primary. No interpretation may infer those from an
executable name or a successful connection. -/
namespace Hydra.Controller.WarmPool.Postgres.Service

open Hydra.Sql.Postgres Hydra.WP Std.WP

/-- A successful scaler query, including inspection, submitted the primary
guard in the *same* transaction. This is a statement about submission. -/
public theorem guarded {svc : Service} {msg sql ro s reply t}
    (ok : svc.primaryTransaction msg sql ro s = .ok reply t) :
    svc.transaction (primaryWriteGuard msg ++ "\n" ++ sql) ro s = .ok reply t := by
  apply Triple.of_ok ok
  unfold Service.primaryTransaction
  set_option experimental.vcgen true in vcgen
  grind

/-- A subprocess receives the explicit service and file, not ambient routing.
This does not attest how an arbitrary wrapper uses these arguments. -/
public theorem selected {svc : Service} {s args t} (ok : svc.client s = .ok args t) :
    args.cmd = svc.psql.toString ∧ args.args = #["--dbname", s!"service={svc.name}"] ∧
    args.inheritEnv = false ∧
    args.env = #[("PGSERVICEFILE", some svc.serviceFile.toString), ("PGCONNECT_TIMEOUT", some "5")] := by
  apply Triple.of_ok ok
  unfold Service.client
  set_option experimental.vcgen true in vcgen
  all_goals subst_vars; rfl

/-- Neither client is a retry after an uncertain write on the other. Preserve
the actual result, including exceptions, on the selected route. -/
public theorem branch {svc : Service} {s checked chosen : World} {native : Bool}
    (validated : svc.validate s = .ok () checked)
    (decision : useFfiClient svc.psql checked = .ok native chosen) (sql : String) (ro : Bool) :
    svc.transaction sql ro s =
      if native then pooledTransaction svc.serviceFile svc.name false sql ro chosen
      else (do transactionOn (← svc.client) sql ro) chosen := by
  unfold Service.transaction runTransaction
  erw [EIO.bind_of_ok _ validated, EIO.bind_of_ok _ decision]
  cases native <;> rfl

/-- **Open** per protected remote deployment: `peer` must independently attest
an authenticated session for this exact target and invocation, including on
pooled reuse; `writer` ties the endpoint to the authorized writable epoch.
Both facts refer to the same wire transaction. Discharge separately for the
stock libpq client and a configured subprocess; plaintext local sockets are
not evidence for a TLS-enabled site. -/
public def RemotePrimary (svc : Service) (peer writer : Service → String → Bool → World → World → Prop) : Prop :=
  ∀ sql ro start reply done, svc.primaryTransaction "expected a writable primary" sql ro start = .ok reply done →
    let sent := primaryWriteGuard "expected a writable primary" ++ "\n" ++ sql
    peer svc sent ro start done ∧ writer svc sent ro start done

/-- Even on refusal, the observation port requests a guarded repeatable,
read-only transaction, not a write-capable connection with a convention.
In PostgreSQL `row_security=off` requests refusal rather than silent filtering. -/
public theorem observation (svc : Service) (sql : String) :
    svc.observation.query sql = svc.repeatableReadTransaction ("SET LOCAL statement_timeout = 10000;
    SET LOCAL row_security = off;
    DO $observer$ BEGIN IF pg_is_in_recovery() OR current_setting('transaction_read_only') <> 'on'
      THEN RAISE EXCEPTION 'expected read-only primary observation'; END IF; END $observer$; " ++ sql) true := by
  unfold Hydra.Sql.Tx.query Hydra.Sql.Postgres.Service.observation Hydra.Sql.ReadOnlyTx.ofReader; rfl

/-- Recover the first query of the actual storage inspection without restating
its generated SQL or assuming that any returned row is valid. -/
public def InspectionSql (i : Managed.Installation) (sql : String) : Prop :=
  ∃ decode : String → IO (Array Observation), ∀ tx : Transaction,
    i.inspect tx = (tx sql true >>= decode)

private theorem initial {α : Type} (sql : String) (k : String → IO α) :
    ∃ query, ∃ decode : String → IO α, ∀ tx : Transaction, (tx sql true >>= k) = (tx query true >>= decode) :=
  ⟨sql, k, fun _ => rfl⟩

public theorem inspectionSql (i : Managed.Installation) : ∃ sql, InspectionSql i sql := by
  unfold InspectionSql Managed.Installation.inspect
  exact initial _ _

/-- **Open**, positive transport control for a prepared `--inspect` invocation
against the TLS fixture's *empty* database. `attributed` must connect this exact
error to a server diagnostic on the authenticated connection. A rejected
connection, synthetic wrapper message or unrelated `pg_stat_ssl` row is not
such evidence. Supply the actual entry world of the scaler's storage call. -/
public def ReachedSql (svc : Service) (fleet : Config) (start : World)
    (peer : Service → String → Bool → World → World → Prop)
    (attributed : Service → String → World → IO.Error → World → Prop) : Prop :=
  ∃ i u sql err t, Managed.installation fleet start = .ok i u ∧ InspectionSql i sql ∧
    svc.primaryTransaction "expected a writable primary" sql true u = .error err t ∧
    let sent := primaryWriteGuard "expected a writable primary" ++ "\n" ++ sql
    peer svc sent true u t ∧ attributed svc sent u err t

/-- The actual driver propagates that refusal to the storage caller.
It cannot silently substitute a successful empty fleet. -/
public theorem ReachedSql.refuses {svc fleet start peer attributed}
    (h : ReachedSql svc fleet start peer attributed) :
    ∃ sql u err t, (Managed.storage svc.primaryTransaction fleet).inspect start = .error err t ∧
      peer svc sql true u t ∧ attributed svc sql u err t := by
  obtain ⟨i, u, sql, err, t, installed, ⟨decode, inspect⟩, refused, auth, fault⟩ := h
  refine ⟨_, u, err, t, ?_, auth, fault⟩
  dsimp only [Managed.storage]
  erw [EIO.bind_of_ok _ installed, inspect, EIO.bind_of_error _ refused]

end Hydra.Controller.WarmPool.Postgres.Service
