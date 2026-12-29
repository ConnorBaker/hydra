-- Internal include: one binding query for the observer view and the
-- on-demand application login. Never install an intermediate schema to read it.
SET LOCAL hydra_fleet_observer.kind = :'fleet_kind';
DO $kind$
DECLARE
  registry boolean := to_regnamespace('hydra_jobset_run_registry') IS NOT NULL;
  reservations boolean := to_regnamespace('hydra_resource_reserved') IS NOT NULL;
  journal boolean := to_regnamespace('hydra_evaluation_journal') IS NOT NULL;
BEGIN
  IF pg_is_in_recovery() OR current_setting('hydra_fleet_observer.kind') IS DISTINCT FROM
      (CASE WHEN journal AND NOT registry AND NOT reservations THEN 'journal'
            WHEN NOT journal AND registry AND NOT reservations THEN 'source'
            WHEN NOT journal AND NOT registry AND reservations THEN 'ledger'
            WHEN NOT journal AND registry AND reservations THEN 'managed' END) THEN
    RAISE EXCEPTION 'wrong fleet database kind or not a writer';
  END IF;
END $kind$;

SELECT :'fleet_kind' = 'source' AS source, :'fleet_kind' = 'ledger' AS ledger,
       :'fleet_kind' = 'managed' AS managed, :'fleet_kind' = 'journal' AS journal,
       :'fleet_kind' IN ('source','managed') AS registry,
       :'fleet_kind' IN ('ledger','managed') AS reservations
\gset fleet_

\if :fleet_install
\set fleet_cursor true
CREATE VIEW hydra_fleet_observer.installation WITH (security_barrier) AS
\endif
WITH
\if :fleet_registry
origin AS (
  SELECT singleton, ledger, jsonb_build_object(
    'evaluationOrigin', encode(evaluation, 'hex'), 'realizationOrigin', encode(realization, 'hex'),
    'ledgerHistory', encode(ledger, 'hex')) AS fields
  FROM hydra_jobset_run_registry.queue_origin
),
\endif
\if :fleet_reservations
pool AS (
  SELECT singleton, lineage, binding, jsonb_build_object(
    'lineage', encode(uuid_send(lineage), 'hex'), 'pool', encode(binding, 'hex'),
    'binding', convert_from(binding, 'UTF8')::jsonb) AS fields
  FROM hydra_resource_reserved.pool
),
\endif
-- Check the entire product. A second, unmatched cursor is not a singleton.
pins AS (
\if :fleet_source
  SELECT o.singleton AND a.singleton AS valid,
         o.fields || jsonb_build_object('allocation', convert_from(a.manifest, 'UTF8')::jsonb,
           'first', a.lower_bound, 'last', a.upper_bound) AS fields
  FROM origin o CROSS JOIN hydra_jobset_run_registry.allocation a
\elif :fleet_journal
  SELECT singleton AS valid, jsonb_build_object('authority', convert_from(identity, 'UTF8'),
    'target', convert_from(target, 'UTF8')::jsonb, 'epoch', epoch) AS fields
  FROM hydra_evaluation_journal.authority
\elif :fleet_ledger
  SELECT p.singleton AND r.singleton AND (p.lineage, p.binding) = (r.lineage, r.binding)
\if :fleet_cursor
           AND (p.lineage, p.binding) = (c.lineage, c.binding) AND c.id = sha256(c.scope)
\endif
           AS valid,
         p.fields || jsonb_build_object('policy', convert_from(r.policy, 'UTF8')::jsonb)
\if :fleet_cursor
           || jsonb_build_object('scope', encode(c.scope, 'hex'))
\endif
           AS fields
  FROM pool p CROSS JOIN hydra_resource_reserved.report_policy r
\if :fleet_cursor
       CROSS JOIN hydra_resource_reserved.trigger_cursor c
\endif
\elif :fleet_managed
  SELECT o.singleton AND p.singleton AND f.singleton AND d.singleton
           AND (p.lineage, p.binding) = (f.lineage, f.binding)
           AND o.ledger = uuid_send(p.lineage)
           AND (d.history, d.activation) = (f.wire_history, f.scope)
           AND cardinality(f.claimants) > 0 AND f.claimants = w.roster AS valid,
         o.fields || p.fields || jsonb_build_object(
           'fleetHistory', encode(uuid_send(f.lineage), 'hex'),
           'fleetBinding', convert_from(f.binding, 'UTF8')::jsonb,
           'wireHistory', encode(f.wire_history, 'hex'), 'scope', encode(f.scope, 'hex'),
           'scalerElection', EXISTS (
             SELECT FROM pg_trigger t JOIN pg_proc fn ON fn.oid = t.tgfoid
             WHERE t.tgrelid = 'hydra_resource_reserved.warm_fleet'::regclass
               AND t.tgname = 'elected_epoch' AND t.tgenabled IN ('O','A')
               AND fn.pronamespace = 'hydra_resource_reserved'::regnamespace
               AND fn.proname = 'require_election' AND fn.pronargs = 0),
           'workers', w.roster::text[], 'claimants', f.claimants::text[],
           'history', encode(d.history, 'hex'), 'activation', encode(d.activation, 'hex')) AS fields
  FROM origin o CROSS JOIN pool p
       CROSS JOIN hydra_resource_reserved.warm_fleet f CROSS JOIN hydra_executor_directory.pin d
       CROSS JOIN (SELECT array_agg(claimant ORDER BY claimant) AS roster
                   FROM hydra_resource_reserved.warm_workers) w
\endif
)
SELECT
\if :fleet_install
  jsonb_build_object('kind', :'fleet_kind', 'db', current_database(),
    'oid', (SELECT oid::bigint FROM pg_database WHERE datname = current_database()),
    'sysId', (SELECT id FROM hydra_fleet_observer._cluster)) ||
\endif
  (jsonb_agg(fields) -> 0) AS evidence
FROM pins HAVING count(*) = 1 AND bool_and(valid)
\if :fleet_install
;
\else
\gset fleet_
\endif
