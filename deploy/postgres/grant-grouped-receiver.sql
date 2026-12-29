-- Run in each of the five application databases as its trusted owner.
-- Never grant on the observer's internal views, even if new schemas appear.
\set ON_ERROR_STOP on
SELECT current_database() AS target WHERE current_database() IN
  ('source_a','source_b','ledger_a','ledger_b','managed') AND NOT pg_is_in_recovery() \gset
GRANT CONNECT ON DATABASE :"target" TO hydra_receiver;
SELECT format('GRANT USAGE ON SCHEMA %I TO hydra_receiver; GRANT SELECT ON ALL TABLES IN SCHEMA %I TO hydra_receiver', nspname, nspname)
FROM pg_namespace WHERE nspname IN ('hydra_jobset_run_registry','hydra_realization_registration',
  'hydra_resource_reserved','hydra_grant_proposals','hydra_executor_directory') \gexec
