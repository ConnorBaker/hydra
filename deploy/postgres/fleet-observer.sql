-- Run once as the application schema owner, with psql -X -1. See README.md.
\set ON_ERROR_STOP on
SET LOCAL search_path = pg_catalog, pg_temp;
SET LOCAL hydra_fleet_observer.reader = :'fleet_observer';

DO $check$
DECLARE
  reader pg_roles;
BEGIN
  SELECT * INTO reader FROM pg_roles
    WHERE rolname::text COLLATE "C" = current_setting('hydra_fleet_observer.reader');
  IF NOT FOUND OR NOT reader.rolcanlogin OR reader.rolname IN (current_user, session_user)
    OR reader.rolsuper OR reader.rolbypassrls OR reader.rolcreaterole
    OR reader.rolcreatedb OR reader.rolreplication
    OR EXISTS (SELECT FROM pg_auth_members WHERE member = reader.oid)
    OR has_database_privilege(reader.oid, current_database(), 'CREATE')
    OR EXISTS (SELECT FROM pg_database WHERE datdba = reader.oid)
  THEN RAISE EXCEPTION 'expected a separate, ordinary fleet observer login without memberships';
  END IF;
  -- A grant cannot make an already powerful login into a read-only observer.
  IF EXISTS (
    SELECT FROM pg_namespace n LEFT JOIN pg_class c ON c.relnamespace = n.oid
    WHERE starts_with(n.nspname, 'hydra_') AND (
      NOT pg_has_role(n.nspowner, 'USAGE') OR has_schema_privilege(reader.oid, n.oid, 'USAGE,CREATE')
      OR c.relowner = reader.oid OR c.relrowsecurity
      OR (c.relkind IN ('r','p','v','m','f') AND (
        has_any_column_privilege(reader.oid, c.oid, 'SELECT,INSERT,UPDATE,REFERENCES')
        OR has_table_privilege(reader.oid, c.oid, 'DELETE,TRUNCATE,TRIGGER,MAINTAIN')))
      OR (c.relkind = 'S' AND has_sequence_privilege(reader.oid, c.oid, 'USAGE,SELECT,UPDATE'))
    )
  ) THEN RAISE EXCEPTION 'require trusted Hydra schemas without row filters or observer privileges';
  END IF;
END $check$;

SELECT has_function_privilege(:'fleet_observer', 'pg_catalog.pg_control_system()', 'EXECUTE') AS live_id
\gset fleet_

CREATE SCHEMA hydra_fleet_observer;
REVOKE ALL ON SCHEMA hydra_fleet_observer FROM PUBLIC;

-- Views check function privileges as the caller. Do not grant the reader
-- access to pg_control_system or create a callable definer-rights helper.
\if :fleet_live_id
CREATE VIEW hydra_fleet_observer._cluster WITH (security_barrier) AS
  SELECT system_identifier::text AS id FROM pg_control_system();
\else
SELECT system_identifier::text AS installed_id FROM pg_control_system() \gset
CREATE VIEW hydra_fleet_observer._cluster WITH (security_barrier) AS
  SELECT :'installed_id'::text AS id;
\endif

\set fleet_install true
\ir fleet-binding.sql
-- Force validation before any grants. \gset rejects an empty binding.
SELECT true AS fleet_bound FROM hydra_fleet_observer.installation WHERE evidence IS NOT NULL \gset

-- A missing binding must not masquerade as empty progress or zero balances.
-- Append-only witnesses. Terminal states and releases add facts, not
-- replacements for the original reservation, attempt, grant or claim.
-- Explicit hex keeps every byte column independent of bytea_output.
\if :fleet_reservations
CREATE VIEW hydra_fleet_observer.balances WITH (security_barrier) AS
  SELECT jsonb_build_object(
    'unfinished', (SELECT count(*) FROM hydra_resource_reserved.recoverable_requests
                   WHERE state NOT IN ('succeeded', 'failed', 'cancelled')),
    'held', count(*) FILTER (WHERE s.held),
    'unpaired', count(*) FILTER (WHERE g.operation IS NULL OR s.operation IS NULL)) AS evidence
  FROM hydra_resource_reserved.recoverable_grants g
       FULL JOIN hydra_resource_reserved.slot_grants s USING (request_id, generation, operation)
  HAVING EXISTS (SELECT FROM hydra_fleet_observer.installation);

CREATE VIEW hydra_fleet_observer._reservations (fact) WITH (security_barrier) AS
  SELECT jsonb_build_array('reserved', request_id, generation)
    FROM hydra_resource_reserved.recoverable_requests WHERE state <> 'unknown'
  UNION ALL
  SELECT jsonb_build_array('enrollment', scope, request_id, generation, operation, encode(evidence, 'hex'))
    FROM hydra_resource_reserved.proposal_enrollment
  UNION ALL
  SELECT jsonb_build_array('proposal-scope', id, encode(name, 'hex'))
    FROM hydra_grant_proposals.scopes s WHERE EXISTS
      (SELECT FROM hydra_grant_proposals.calls c WHERE c.scope=s.id) OR EXISTS
      (SELECT FROM hydra_resource_reserved.proposal_enrollment e WHERE e.scope=s.id)
  UNION ALL
  SELECT jsonb_build_array('proposal', scope, request_id, generation, operation,
           claimant, expected, encode(descriptor, 'hex')) FROM hydra_grant_proposals.calls
  UNION ALL
  SELECT jsonb_build_array('receipt', scope, request_id, generation, operation, receipt)
    FROM hydra_grant_proposals.calls WHERE receipt IS NOT NULL
  UNION ALL
  SELECT CASE WHEN :'fleet_kind' = 'ledger' THEN
           jsonb_build_array('evaluation', request_id, generation, operation, assignment,
             claimant, expected, encode(descriptor, 'hex'), charges)
         ELSE
           jsonb_build_array('grant', request_id, generation, operation, claimant, expected,
             encode(descriptor, 'hex'), assignment, charges)
         END
    FROM hydra_resource_reserved.recoverable_grants
         JOIN hydra_resource_reserved.slot_grants USING (request_id, generation, operation)
  UNION ALL
  SELECT jsonb_build_array('released', request_id, generation, operation)
    FROM hydra_resource_reserved.slot_grants WHERE NOT held;
\else
CREATE VIEW hydra_fleet_observer.balances WITH (security_barrier) AS
  SELECT '{}'::jsonb AS evidence FROM hydra_fleet_observer.installation;
\endif

\if :fleet_source
CREATE VIEW hydra_fleet_observer._facts (fact) WITH (security_barrier) AS
  SELECT jsonb_build_array('run', invocation, encode(scope, 'hex'), encode(trigger_id, 'hex'),
           encode(submission, 'hex'), encode(binding, 'hex'))
    FROM hydra_jobset_run_registry.runs;
\elif :fleet_journal
CREATE VIEW hydra_fleet_observer._facts (fact) WITH (security_barrier) AS
  SELECT jsonb_build_array('attempt', invocation, number, encode(source, 'hex'), prelaunch)
    FROM hydra_evaluation_journal.attempts
  UNION ALL
  SELECT jsonb_build_array('outcome', invocation, number, next_ordinal, encode(outcome, 'hex'))
    FROM hydra_evaluation_journal.attempts WHERE outcome IS NOT NULL
  UNION ALL
  SELECT jsonb_build_array('journal', invocation, number, ordinal, encode(report, 'hex'))
    FROM hydra_evaluation_journal.reports;
\elif :fleet_ledger
CREATE VIEW hydra_fleet_observer._facts (fact) WITH (security_barrier) AS
  SELECT fact FROM hydra_fleet_observer._reservations
  UNION ALL
  SELECT jsonb_build_array('report', request_id, generation, operation, ordinal,
           encode(name, 'hex'), encode(report, 'hex')) FROM hydra_resource_reserved.report_rows
  UNION ALL
  SELECT jsonb_build_array('terminal', request_id, generation, operation, total, encode(outcome, 'hex'))
    FROM hydra_resource_reserved.report_cursor WHERE total IS NOT NULL
  UNION ALL
  SELECT jsonb_build_array('successor', request_id, generation, predecessor, successor, encode(evidence, 'hex'))
    FROM hydra_resource_reserved.report_successors
  UNION ALL
  SELECT jsonb_build_array('retirement', request_id, generation, predecessor, successor,
           mode, encode(evidence, 'hex')) FROM hydra_resource_reserved.predecessor_retirements
  UNION ALL
  SELECT jsonb_build_array('ticket', request_id, generation, encode(ticket, 'hex'))
    FROM hydra_resource_reserved.successor_selection
  UNION ALL
  SELECT jsonb_build_array('delivery', request_id, generation, child)
    FROM hydra_resource_reserved.successor_delivery
  UNION ALL
  SELECT jsonb_build_array('result', request_id, generation, winning_operation, state)
    FROM hydra_resource_reserved.recoverable_requests WHERE state IN ('succeeded','failed','cancelled');
\elif :fleet_managed
CREATE VIEW hydra_fleet_observer._facts (fact) WITH (security_barrier) AS
  SELECT fact FROM hydra_fleet_observer._reservations
  UNION ALL
  SELECT jsonb_build_array('child', request_id, invocation, attempt, ordinal, encode(name, 'hex'),
           encode(selection, 'hex'), encode(evidence, 'hex')) FROM hydra_realization_registration.bindings
  UNION ALL
  SELECT jsonb_build_array('claim', request_id, generation, assignment, encode(boundary, 'hex'),
           encode(occurrence, 'hex'), encode(instance, 'hex'))
    FROM hydra_resource_reserved.launches WHERE boundary IS NOT NULL
  UNION ALL
  SELECT jsonb_build_array('retirement', request_id, generation, assignment, state)
    FROM hydra_resource_reserved.launches WHERE state <> 'claimed'
  UNION ALL
  SELECT jsonb_build_array('quiet', request_id, generation, assignment, encode(quiet_evidence, 'hex'))
    FROM hydra_resource_reserved.launches WHERE quiet_evidence IS NOT NULL
  UNION ALL
  SELECT jsonb_build_array('result', request_id, generation, winning_operation, state,
           encode(success_reference, 'hex')) FROM hydra_resource_reserved.recoverable_requests
    WHERE state IN ('succeeded','failed','cancelled');
\endif

-- A route can change at a higher revision, including on withdrawal.
\if :fleet_managed
CREATE VIEW hydra_fleet_observer._directory WITH (security_barrier) AS
  SELECT coalesce(jsonb_object_agg_unique(
    encode(sha256(convert_to(jsonb_build_array(claimant, encode(journal, 'hex'))::text, 'UTF8')), 'hex'),
    jsonb_build_array(revision::text, encode(sha256(convert_to(jsonb_build_array(
      encode(worker, 'hex'), encode(host, 'hex'), port, draining)::text, 'UTF8')), 'hex'))),
    '{}'::jsonb) AS routes FROM hydra_executor_directory.roles;
\else
CREATE VIEW hydra_fleet_observer._directory WITH (security_barrier) AS SELECT '{}'::jsonb AS routes;
\endif

CREATE VIEW hydra_fleet_observer.progress WITH (security_barrier) AS
  SELECT jsonb_build_object('directory', (SELECT routes FROM hydra_fleet_observer._directory),
           'facts', coalesce(jsonb_agg(digest ORDER BY digest COLLATE "C"), '[]'::jsonb)) AS evidence
    FROM (SELECT encode(sha256(convert_to(fact::text, 'UTF8')), 'hex') AS digest
          FROM hydra_fleet_observer._facts) witnesses
  HAVING EXISTS (SELECT FROM hydra_fleet_observer.installation);

\ir fleet-delivery.sql

-- The four projections share a single statement snapshot in this database.
-- Only the provisioned login, on a primary, in a read-only transaction.
CREATE VIEW hydra_fleet_observer.snapshot WITH (security_barrier) AS
  SELECT jsonb_build_object('installation', i.evidence, 'progress', p.evidence,
           'balances', b.evidence, 'delivery', d.evidence) AS evidence
    FROM hydra_fleet_observer.installation i CROSS JOIN hydra_fleet_observer.progress p
    CROSS JOIN hydra_fleet_observer.balances b CROSS JOIN hydra_fleet_observer._delivery d
    WHERE NOT pg_is_in_recovery() AND current_setting('transaction_read_only') = 'on'
      AND current_user::text = :'fleet_observer';

-- A dedicated managed database may grant new application objects to its
-- NOLOGIN owner by default. Keep those privileges off this schema only.
\if :fleet_managed
SELECT (SELECT r.rolname FROM pg_database d JOIN pg_roles r ON r.oid=d.datdba
  WHERE d.datname=current_database() AND NOT r.rolcanlogin AND r.rolname <> current_user) AS owner
\gset fleet_
\if :{?fleet_owner}
REVOKE ALL ON SCHEMA hydra_fleet_observer FROM :"fleet_owner";
REVOKE ALL ON ALL TABLES IN SCHEMA hydra_fleet_observer FROM :"fleet_owner";
\endif
\endif

-- Default ACLs can include arbitrary third parties or WITH GRANT OPTION.
-- Refuse a non-private installation rather than amending global defaults.
REVOKE ALL ON ALL TABLES IN SCHEMA hydra_fleet_observer FROM PUBLIC;
DO $private$
BEGIN
  IF EXISTS (SELECT FROM pg_namespace n, aclexplode(n.nspacl) a
             WHERE n.nspname = 'hydra_fleet_observer' AND a.grantee <> n.nspowner)
    OR EXISTS (SELECT FROM pg_class c, aclexplode(c.relacl) a
               WHERE c.relnamespace = 'hydra_fleet_observer'::regnamespace AND a.grantee <> c.relowner)
  THEN RAISE EXCEPTION 'non-private default privileges for fleet observer';
  END IF;
END $private$;
GRANT USAGE ON SCHEMA hydra_fleet_observer TO :"fleet_observer";
GRANT SELECT ON hydra_fleet_observer.installation, hydra_fleet_observer.progress,
                hydra_fleet_observer.balances, hydra_fleet_observer.snapshot TO :"fleet_observer";
