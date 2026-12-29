-- One fresh fleet. Keep this session lock from inspection through the last
-- CREATE DATABASE. The first reconnect releases it; no cross-DB rollback.
\set ON_ERROR_STOP on
SELECT pg_advisory_lock(71564371);
SELECT current_database() <> 'postgres' OR current_user <> 'hydra_admin' OR session_user <> current_user
  OR pg_is_in_recovery()
  OR EXISTS (SELECT FROM pg_database WHERE datname IN
    ('source_a','source_b','ledger_a','ledger_b','managed','journal_a','journal_b'))
  OR EXISTS (SELECT FROM pg_roles WHERE rolname IN
    ('hydra_control','hydra_worker','hydra_managed_owner','hydra_eval_a','hydra_eval_b','hydra_observer','hydra_capacity'))
  AS occupied \gset
\if :occupied
  \echo occupied
  \quit
\endif
\getenv control_pw HYDRA_CONTROL_PASSWORD
\getenv worker_pw HYDRA_WORKER_PASSWORD
\getenv eval_a_pw HYDRA_EVAL_A_PASSWORD
\getenv eval_b_pw HYDRA_EVAL_B_PASSWORD
CREATE ROLE hydra_managed_owner NOLOGIN;
CREATE ROLE hydra_control LOGIN PASSWORD :'control_pw';
CREATE ROLE hydra_worker LOGIN PASSWORD :'worker_pw';
CREATE ROLE hydra_eval_a LOGIN PASSWORD :'eval_a_pw';
CREATE ROLE hydra_eval_b LOGIN PASSWORD :'eval_b_pw';
GRANT hydra_managed_owner TO hydra_control, hydra_worker;
GRANT hydra_control, hydra_worker, hydra_managed_owner, hydra_eval_a, hydra_eval_b TO hydra_admin WITH INHERIT TRUE, SET TRUE;
SELECT format('CREATE DATABASE %I OWNER %I', db, owner),
       format('REVOKE ALL ON DATABASE %I FROM PUBLIC', db)
FROM (VALUES
  ('source_a', 'hydra_control'),
  ('ledger_a', 'hydra_control'),
  ('source_b', 'hydra_control'),
  ('ledger_b', 'hydra_control'),
  ('managed', 'hydra_managed_owner'),
  ('journal_a', 'hydra_eval_a'),
  ('journal_b', 'hydra_eval_b')
) AS t(db, owner)
\gexec
\connect managed
ALTER DEFAULT PRIVILEGES FOR ROLE hydra_control, hydra_worker GRANT ALL ON SCHEMAS TO hydra_managed_owner;
ALTER DEFAULT PRIVILEGES FOR ROLE hydra_control, hydra_worker GRANT ALL ON TABLES TO hydra_managed_owner;
ALTER DEFAULT PRIVILEGES FOR ROLE hydra_control, hydra_worker GRANT ALL ON SEQUENCES TO hydra_managed_owner;
ALTER DEFAULT PRIVILEGES FOR ROLE hydra_control, hydra_worker GRANT ALL ON FUNCTIONS TO hydra_managed_owner;
\connect postgres
REVOKE INHERIT OPTION FOR hydra_control, hydra_worker, hydra_managed_owner, hydra_eval_a, hydra_eval_b FROM hydra_admin;
REVOKE SET OPTION FOR hydra_control, hydra_worker, hydra_managed_owner, hydra_eval_a, hydra_eval_b FROM hydra_admin;
\echo initialized
