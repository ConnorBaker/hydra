-- Standalone psql -XqAtw -f; see README.md. No provisioning, grants or listener.
\set ON_ERROR_STOP on
BEGIN ISOLATION LEVEL REPEATABLE READ READ ONLY;
SET LOCAL search_path = pg_catalog, pg_temp;
SET LOCAL statement_timeout = '10s';
SET LOCAL row_security = off;

-- Every guard uses \gset: zero or multiple rows abort, never mean "empty".
SELECT :'fleet_check' = 'fresh' AS fresh, :'fleet_check' = 'unused' AS unused,
       :'fleet_check' = 'roster' AS cursor,
       :'fleet_kind' = 'ledger' AND :'fleet_check' <> 'binding' AS check_roster
WHERE NOT pg_is_in_recovery() AND current_database()::text COLLATE "C" = :'fleet_database'
  AND current_user = session_user AND session_user::text COLLATE "C" = :'fleet_login'
  AND :'fleet_kind' IN ('source','ledger','managed','journal')
  AND (:'fleet_check' IN ('fresh','binding','unused') OR
       (:'fleet_kind' = 'ledger' AND :'fleet_check' IN ('roster','unrostered')))
\gset fleet_

\if :fleet_fresh
SELECT jsonb_build_object('fresh', true) AS evidence
WHERE NOT EXISTS (SELECT FROM pg_namespace WHERE starts_with(nspname, 'hydra_'))
\gset fleet_
\else
\set fleet_install false
\ir fleet-binding.sql
\if :fleet_check_roster
-- Include both tables created by the first successor step, even on a partial restore.
SELECT true AS roster_checked FROM pg_class
WHERE relnamespace = 'hydra_resource_reserved'::regnamespace
  AND relname IN ('report_successors','predecessor_retirements','successor_selection',
                  'successor_delivery','trigger_cursor')
HAVING CASE WHEN :'fleet_check' = 'roster'
            THEN count(*) = 5 AND bool_and(relkind = 'r' AND relpersistence = 'p')
            ELSE count(*) = 0 END
\gset fleet_
\endif
\if :fleet_unused
SELECT true AS empty WHERE NOT EXISTS (
\if :fleet_journal
  SELECT FROM hydra_evaluation_journal.attempts
\elif :fleet_source
  SELECT FROM hydra_jobset_run_registry.runs
\else
  -- A registration or proposal may survive without a reservation.
  SELECT FROM hydra_resource_reserved.recoverable_requests
  UNION ALL SELECT FROM hydra_resource_reserved.proposal_enrollment
  UNION ALL SELECT FROM hydra_grant_proposals.calls
\if :fleet_managed
  UNION ALL SELECT FROM hydra_realization_registration.bindings
\endif
\endif
) \gset fleet_
\endif
\endif
COMMIT;
\echo :fleet_evidence
