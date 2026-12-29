"""Narrow PostgreSQL fixture for the owner/observer contract; no live databases.

Pass deploy/postgres/fleet-observer.sql as the only argument. Requires initdb,
pg_ctl and psql on PATH. Tables include only columns read by the views; omit
foreign keys intentionally to simulate one-sided restores.
"""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ORIGIN = """
CREATE SCHEMA hydra_jobset_run_registry;
CREATE TABLE hydra_jobset_run_registry.queue_origin
  (singleton boolean, evaluation bytea, realization bytea, ledger bytea);
INSERT INTO hydra_jobset_run_registry.queue_origin VALUES (true, 'eval', 'real', 'history');
"""
RESERVATIONS = """
CREATE SCHEMA hydra_resource_reserved;
SET search_path = hydra_resource_reserved;
CREATE TABLE pool (singleton boolean, lineage uuid, binding bytea);
INSERT INTO pool VALUES (true, gen_random_uuid(), '["pool", []]');
CREATE TABLE recoverable_requests (request_id numeric, generation numeric, state text, winning_operation numeric);
CREATE TABLE recoverable_grants (request_id numeric, generation numeric, operation numeric,
  assignment numeric, claimant numeric, expected text, descriptor bytea);
CREATE TABLE slot_grants (request_id numeric, generation numeric, operation numeric, held boolean, charges bigint[]);
CREATE TABLE proposal_enrollment (scope bigint, request_id numeric, generation numeric, operation numeric, evidence bytea);
CREATE SCHEMA hydra_grant_proposals;
CREATE TABLE hydra_grant_proposals.scopes (id bigint PRIMARY KEY, name bytea);
INSERT INTO hydra_grant_proposals.scopes VALUES (1, 'caller');
CREATE TABLE hydra_grant_proposals.calls (scope bigint, request_id numeric, generation numeric, operation numeric,
  claimant numeric, expected text, descriptor bytea, receipt text);
"""
SCHEMAS = {
    'source': ORIGIN + """
        SET search_path = hydra_jobset_run_registry;
        CREATE TABLE allocation (singleton boolean, manifest bytea, lower_bound bigint, upper_bound bigint);
        INSERT INTO allocation VALUES (true, '[1,2]', 1, 9007199254740993);
        CREATE SEQUENCE invocations;
        CREATE TABLE runs (invocation bigint PRIMARY KEY, scope bytea, trigger_id bytea, submission bytea, binding bytea);
    """,
    'journal': """
        CREATE SCHEMA hydra_evaluation_journal;
        SET search_path = hydra_evaluation_journal;
        CREATE TABLE authority (singleton boolean, identity bytea, target bytea, epoch numeric);
        INSERT INTO authority VALUES (true, 'authority-a', '["journal_a","service.file"]', 3);
        CREATE TABLE attempts (invocation numeric, number numeric, source bytea, prelaunch boolean,
                               next_ordinal numeric, outcome bytea);
        CREATE TABLE reports (invocation numeric, number numeric, ordinal numeric, report bytea);
    """,
    'ledger': RESERVATIONS + """
        CREATE TABLE report_policy AS SELECT *, '["rule"]'::bytea AS policy FROM pool;
        CREATE TABLE trigger_cursor (lineage uuid, binding bytea, scope bytea,
          id bytea GENERATED ALWAYS AS (sha256(scope)) STORED, revision bigint, marker bytea);
        INSERT INTO trigger_cursor SELECT lineage, binding, 'roster' FROM pool;
        CREATE TABLE report_rows (request_id numeric, generation numeric, operation numeric,
                                  ordinal numeric, name bytea, report bytea);
        CREATE TABLE report_cursor (request_id numeric, generation numeric, operation numeric, total numeric, outcome bytea,
                               frontier numeric, pending bytea);
        CREATE TABLE report_successors (request_id numeric, generation numeric, predecessor numeric,
                                        successor numeric, evidence bytea);
        CREATE TABLE takeover_vetoes (request_id numeric, generation numeric, predecessor numeric, successor numeric, token bytea);
        CREATE TABLE predecessor_retirements (LIKE report_successors, mode text);
        CREATE TABLE successor_selection (request_id numeric, generation numeric, ticket bytea);
        CREATE TABLE successor_delivery (request_id numeric, generation numeric, child numeric);
    """,
    'managed': ORIGIN + RESERVATIONS + """
        ALTER TABLE recoverable_requests ADD COLUMN success_reference bytea;
        UPDATE hydra_jobset_run_registry.queue_origin SET ledger = uuid_send(lineage) FROM pool;
        CREATE TABLE warm_fleet AS SELECT *, 'wire'::bytea wire_history, 'scope'::bytea scope,
                                     ARRAY[2,10]::numeric[] claimants FROM pool;
        CREATE TABLE warm_workers (claimant numeric);
        INSERT INTO warm_workers VALUES (10), (2);
        CREATE FUNCTION require_election() RETURNS trigger LANGUAGE plpgsql AS $$BEGIN RETURN NEW; END$$;
        CREATE TRIGGER elected_epoch BEFORE UPDATE ON warm_fleet FOR EACH ROW EXECUTE FUNCTION require_election();
        CREATE TABLE launches (request_id numeric, generation numeric, assignment numeric, boundary bytea,
                               occurrence bytea, instance bytea, state text, quiet_evidence bytea);
        CREATE SCHEMA hydra_realization_registration;
        CREATE TABLE hydra_realization_registration.bindings (request_id numeric, invocation numeric,
            attempt numeric, ordinal text, name bytea, selection bytea, evidence bytea);
        CREATE SCHEMA hydra_executor_directory;
        CREATE TABLE hydra_executor_directory.pin (singleton boolean, history bytea, activation bytea);
        INSERT INTO hydra_executor_directory.pin VALUES (true, 'wire', 'scope');
        CREATE TABLE hydra_executor_directory.roles (claimant numeric, journal bytea, revision numeric,
            worker bytea, host bytea, port integer, draining boolean);
    """,
}


def digest(*fact):
    return hashlib.sha256(json.dumps(fact).encode()).hexdigest()


def hexof(text):
    return text.encode().hex()


def exercise(execute, installer):
    def sql(statement, *, user='installer', database='postgres', error=None, extra=()):
        result = execute('psql', '-XAtqw', '-U', user, '-d', database, '-v', 'ON_ERROR_STOP=1',
                         '-c', statement, *extra, check=False, capture_output=True)
        if error is True:
            assert result.returncode and not result.stdout, result
        elif error:
            assert result.returncode and error in result.stderr, result
        else:
            assert not result.returncode, result.stderr
        return result.stdout.strip()

    sql('''CREATE ROLE installer LOGIN; CREATE ROLE reader LOGIN; CREATE ROLE outsider LOGIN;
           CREATE ROLE elevated LOGIN CREATEDB; CREATE ROLE member LOGIN NOINHERIT;
           CREATE ROLE nolog; GRANT installer TO member;
           CREATE ROLE "read'er" LOGIN;''', user='admin')
    for kind, schema in SCHEMAS.items():
        db = 'contract_' + kind
        sql(f'CREATE DATABASE {db} OWNER installer', user='admin')

        def query(statement, **kwargs):
            return sql(statement, database=db, **kwargs)

        reader = "read'er" if kind == 'journal' else 'reader'

        def inspect(check, *, name=db, target=kind, user='installer', login=None, fail=False):
            output = query('SET default_transaction_read_only = on', user=user, error=fail, extra=(
                '-v', f'fleet_login={login or user}', '-v', f'fleet_database={name}', '-v', f'fleet_kind={target}', '-v', f'fleet_check={check}',
                '-f', installer.with_name('fleet-inspect.sql')))
            if not fail:
                fields = json.loads(output)
                assert isinstance(fields, dict), fields
                return fields

        def install(role=reader, target=kind, error=None):
            query('SET search_path = public', error=error, extra=(
                '-1', '-v', f'fleet_kind={target}', '-v', f'fleet_observer={role}', '-f', installer))
            if error:
                assert query("SELECT to_regnamespace('hydra_fleet_observer') IS NULL") == 't'

        def view(name):
            return query(f"SET bytea_output = 'escape'; SET transaction_read_only = on; "
                         f"SELECT evidence FROM hydra_fleet_observer.{name}", user=reader)

        def progress():
            return json.loads(view('progress'))

        def balances(unfinished, held, unpaired):
            assert json.loads(view('balances')) == dict(unfinished=unfinished, held=held, unpaired=unpaired)

        assert inspect('fresh') == {'fresh': True}
        inspect('fresh', name='postgres', fail=True)
        inspect('fresh', login='outsider', fail=True)
        inspect('binding', fail=True)
        query('CREATE SCHEMA hydra_unrelated')
        inspect('fresh', fail=True)
        query('DROP SCHEMA hydra_unrelated')
        query(schema)
        inspect('fresh', fail=True)
        inspect('invalid', fail=True)
        inspect('binding', name='postgres', fail=True)
        inspect('binding', target='managed' if kind != 'managed' else 'source', fail=True)
        binding = inspect('binding')
        def no_work():
            # Stop before a reservation, with just one earlier commitment.
            cases = {'hydra_resource_reserved.proposal_enrollment': "1,1,0,1,'proof'",
                     'hydra_grant_proposals.calls': "1,1,0,1,2,NULL,'private',NULL"}
            if kind == 'managed':
                cases['hydra_realization_registration.bindings'] = "1,1,0,'0','job','ticket','proof'"
            for table, row in cases.items():
                query(f'INSERT INTO {table} VALUES ({row})')
                inspect('unused', fail=True)
                query(f'DELETE FROM {table}')
            assert inspect('unused') == binding

        if kind == 'ledger':
            # Hide the roster, then restore one table at a time before granting any views.
            tables = ('takeover_vetoes', 'predecessor_retirements', 'report_successors', 'trigger_cursor',
                      'successor_selection', 'successor_delivery')
            for table in tables:
                query(f'ALTER TABLE hydra_resource_reserved.{table} SET SCHEMA public')
            assert inspect('unrostered') == inspect('binding') == binding
            # A five-table legacy roster does not have the current veto guard.
            query('ALTER TABLE public.takeover_vetoes SET SCHEMA hydra_resource_reserved')
            inspect('unrostered', fail=True)
            inspect('unused', fail=True)
            inspect('roster', fail=True)
            query('ALTER TABLE hydra_resource_reserved.takeover_vetoes SET SCHEMA public')
            no_work()
            inspect('roster', fail=True)
            query("INSERT INTO hydra_resource_reserved.recoverable_requests VALUES (1,0,'failed',NULL)")
            inspect('unused', fail=True)
            query('DELETE FROM hydra_resource_reserved.recoverable_requests')
            for table in tables:
                query(f'ALTER TABLE public.{table} SET SCHEMA hydra_resource_reserved')
                inspect('unrostered', fail=True)
                inspect('unused', fail=True)
                if table != tables[-1]:
                    inspect('roster', fail=True)
            assert inspect('roster') == binding | {'scope': hexof('roster')}
            query('ALTER TABLE hydra_resource_reserved.takeover_vetoes SET SCHEMA public')
            inspect('roster', fail=True)
            assert inspect('binding') == binding
            query('ALTER TABLE public.takeover_vetoes SET SCHEMA hydra_resource_reserved')
        else:
            assert inspect('unused') == binding
            inspect('unrostered', fail=True)
            inspect('roster', fail=True)
        if kind == 'managed':
            no_work()
            # A shared charge is a managed commitment even with no local realization.
            query('CREATE TABLE hydra_resource_reserved.group_evaluation_pool (singleton boolean)')
            inspect('unused', fail=True)
            query('''CREATE TABLE hydra_resource_reserved.group_evaluation_lanes (ledger_history text);
                     CREATE TABLE hydra_resource_reserved.group_evaluation_grants (held boolean)''')
            assert inspect('unused') == binding
            grants = 'hydra_resource_reserved.group_evaluation_grants'
            query(f'INSERT INTO {grants} VALUES (true)')
            inspect('unused', fail=True)
            query(f'UPDATE {grants} SET held = false')
            inspect('unused', fail=True)
            assert inspect('binding') == binding
            query(f'DELETE FROM {grants}')
            query(f'ALTER TABLE {grants} ENABLE ROW LEVEL SECURITY; ALTER TABLE {grants} FORCE ROW LEVEL SECURITY')
            inspect('unused', fail=True)
            query(f'ALTER TABLE {grants} NO FORCE ROW LEVEL SECURITY; ALTER TABLE {grants} DISABLE ROW LEVEL SECURITY')
            assert inspect('unused') == binding
        if kind == 'journal':
            query('GRANT USAGE ON SCHEMA hydra_evaluation_journal TO outsider; '
                  'GRANT SELECT ON hydra_evaluation_journal.authority TO outsider')
            assert inspect('binding', user='outsider') == binding
            inspect('unused', user='outsider', fail=True)  # Cannot see attempts.
            query('REVOKE ALL ON hydra_evaluation_journal.authority FROM outsider; '
                  'REVOKE ALL ON SCHEMA hydra_evaluation_journal FROM outsider')
        assert query("SELECT to_regnamespace('hydra_fleet_observer') IS NULL") == 't'
        install(target='managed' if kind != 'managed' else 'source', error='wrong fleet database kind')
        if kind == 'journal':
            query('REVOKE EXECUTE ON FUNCTION pg_control_system() FROM PUBLIC; '
                  'GRANT EXECUTE ON FUNCTION pg_control_system() TO installer', user='admin')
            for role in ('installer', 'elevated', 'member', 'nolog', 'absent', 'admin'):
                install(role=role, error='ordinary fleet observer')
            query('GRANT SELECT ON hydra_evaluation_journal.reports TO PUBLIC')
            install(error='observer privileges')
            query('REVOKE SELECT ON hydra_evaluation_journal.reports FROM PUBLIC; '
                  'ALTER DEFAULT PRIVILEGES GRANT SELECT ON TABLES TO outsider')
            install(error='non-private default privileges')
            query('ALTER DEFAULT PRIVILEGES REVOKE SELECT ON TABLES FROM outsider')
        if kind == 'ledger':
            query("INSERT INTO hydra_resource_reserved.trigger_cursor VALUES (gen_random_uuid(), 'x', 'extra')")
            inspect('roster', fail=True)
            install(error='no rows returned')
            query("DELETE FROM hydra_resource_reserved.trigger_cursor WHERE scope = 'extra'")
        install()
        meta = json.loads(view('installation'))
        excluded = {'kind', 'db', 'oid', 'sysId'}
        if kind == 'ledger':
            excluded.add('scope')
        assert binding == {k: v for k, v in meta.items() if k not in excluded}
        inspect('binding', user=reader, fail=True)
        assert meta['kind'] == kind and meta['db'] == db
        assert meta['oid'] == int(query('SELECT oid FROM pg_database WHERE datname = current_database()'))
        assert meta['sysId'] == query('SELECT system_identifier FROM pg_control_system()')
        assert progress() == dict(facts=[], directory={})
        assert query("""SELECT array_agg(relname ORDER BY relname) FROM pg_class
            WHERE relnamespace = 'hydra_fleet_observer'::regnamespace AND has_table_privilege(oid, 'SELECT')
              AND NOT has_table_privilege(oid, 'INSERT,UPDATE,DELETE') AND 'security_barrier=true' = ANY(reloptions)
        """, user=reader) == '{balances,installation,progress,snapshot}'
        for user, relation in ((reader, '_facts'), ('outsider', 'installation')):
            query('SELECT * FROM hydra_fleet_observer.' + relation, user=user, error='permission denied')
        query('CREATE TABLE hydra_fleet_observer.write_attempt (a int)', user=reader, error='permission denied')
        assert query("""SELECT bool_and(NOT has_table_privilege(oid, 'SELECT')) FROM pg_class
            WHERE relnamespace = 'hydra_fleet_observer'::regnamespace AND starts_with(relname, '_')
        """, user=reader) == 't'
        if kind in ('journal', 'source'):
            assert json.loads(view('balances')) == {}
        if kind == 'source':
            assert meta['last'] == 9007199254740993 and meta['allocation'] == [1, 2]
            query("INSERT INTO hydra_jobset_run_registry.runs VALUES (1,'scope','trigger','body','binding')")
            inspect('unused', fail=True)
            assert inspect('binding') == binding
            runs = 'ALTER TABLE hydra_jobset_run_registry.runs '
            query(runs + 'ENABLE ROW LEVEL SECURITY; ' + runs + 'FORCE ROW LEVEL SECURITY')
            inspect('unused', fail=True)  # A policy hiding every row must not prove emptiness.
            query(runs + 'NO FORCE ROW LEVEL SECURITY; ' + runs + 'DISABLE ROW LEVEL SECURITY')
            query('SELECT * FROM hydra_jobset_run_registry.runs', user=reader, error='permission denied')
            assert progress()['facts'] == [digest('run', 1, *map(hexof, ['scope', 'trigger', 'body', 'binding']))]
            query('DELETE FROM hydra_jobset_run_registry.allocation')
            inspect('binding', fail=True)
            assert not any(view(v) for v in ('installation', 'balances', 'progress'))
            continue
        if kind == 'journal':
            query('SELECT * FROM pg_control_system()', user=reader, error='permission denied')
            assert meta['authority'] == 'authority-a' and meta['target'] == ['journal_a', 'service.file']
            query("INSERT INTO hydra_evaluation_journal.attempts VALUES (1,0,'source',false,0,NULL)")
            inspect('unused', fail=True)
            assert inspect('binding') == binding
            original = set(progress()['facts'])
            query("INSERT INTO hydra_evaluation_journal.reports VALUES (1,0,0,'report'); "
                  "UPDATE hydra_evaluation_journal.attempts SET next_ordinal=1, outcome='done'")
            assert len(original) == 1 and original < set(progress()['facts']) and len(progress()['facts']) == 3
            continue

        def change(sql):
            query('SET search_path = hydra_resource_reserved; ' + sql)

        balances(0, 0, 0)
        change("""INSERT INTO recoverable_requests VALUES (1,0,'pending',1),(2,0,'unknown',NULL);
                  INSERT INTO recoverable_grants VALUES (1,0,1,0,2,NULL,'descriptor'),(1,0,2,NULL,2,NULL,'extra');
                  INSERT INTO slot_grants VALUES (1,0,1,true,'{0}'),(1,1,2,true,'{0}');""")
        inspect('unused', fail=True)
        assert inspect('binding') == binding
        balances(2, 2, 2)  # Equal counts, but different generations for the second pair.
        change("DELETE FROM recoverable_grants WHERE operation=2")
        balances(2, 2, 1)
        change("INSERT INTO recoverable_grants VALUES (1,0,2,NULL,2,NULL,'extra'); "
               "DELETE FROM slot_grants WHERE generation=1")
        balances(2, 1, 1)
        change("DELETE FROM recoverable_grants WHERE operation=2; DELETE FROM recoverable_requests WHERE request_id=2")
        balances(1, 1, 0)
        change("INSERT INTO proposal_enrollment VALUES (1,1,0,1,'proof')")
        for preparing in (False, True):
            if preparing:
                change("INSERT INTO hydra_grant_proposals.calls VALUES (1,1,0,1,2,NULL,'private',NULL)")
            proposed = set(progress()['facts'])
            assert digest('proposal-scope', 1, hexof('caller')) in proposed
            change("UPDATE hydra_grant_proposals.scopes SET name='foreign'")
            assert not proposed <= set(progress()['facts'])
            change("UPDATE hydra_grant_proposals.scopes SET name='caller'")
        assert digest('proposal', 1, 1, 0, 1, 2, None, hexof('private')) in proposed
        change("UPDATE hydra_grant_proposals.calls SET receipt='durable'")
        assert set(progress()['facts']) == proposed | {digest('receipt', 1, 1, 0, 1, 'durable')}
        if kind == 'ledger':
            assert meta['scope'] == hexof('roster')
            change("UPDATE trigger_cursor SET revision=1,marker='cursor'")
            assert json.loads(view('installation')) == meta
            change("""INSERT INTO report_rows VALUES (1,0,1,0,'name','private');
                      INSERT INTO report_cursor VALUES (1,0,1,1,'sealed');
                      INSERT INTO report_successors VALUES (1,0,1,2,'transfer');
                      INSERT INTO successor_selection VALUES (1,0,'ticket');
                      INSERT INTO successor_delivery VALUES (1,0,4)""")
            assert digest('report', 1, 0, 1, 0, hexof('name'), hexof('private')) in progress()['facts']
            change("INSERT INTO predecessor_retirements VALUES (1,0,1,2,'proof','journal-quiescent')")
            assert digest('retirement', 1, 0, 1, 2, 'journal-quiescent', hexof('proof')) in progress()['facts']
        else:
            assert meta['scalerElection'] and meta['workers'] == meta['claimants'] == ['2', '10']
            change('ALTER TABLE warm_fleet DISABLE TRIGGER elected_epoch')
            assert not json.loads(view('installation'))['scalerElection']
            change("INSERT INTO hydra_executor_directory.roles VALUES (2,'journal',123456789012345678901,"
                   "'worker','host',80,false)")
            assert progress()['directory'] == {digest(2, hexof('journal')):
                ['123456789012345678901', digest(hexof('worker'), hexof('host'), 80, False)]}
            change("INSERT INTO launches VALUES (1,0,0,'boundary','occurrence','worker','claimed',NULL)")
            claimed = set(progress()['facts'])
            change("UPDATE launches SET state='retired-claimed', quiet_evidence='proof'")
            assert set(progress()['facts']) == claimed | {
                digest('retirement', 1, 0, 0, 'retired-claimed'), digest('quiet', 1, 0, 0, hexof('proof'))}
            change("UPDATE hydra_executor_directory.roles SET worker=NULL,host=NULL,port=NULL,revision=revision+1")
            assert progress()['directory'] == {digest(2, hexof('journal')):
                ['123456789012345678902', digest(None, None, None, False)]}
        facts = set(progress()['facts'])
        change("UPDATE recoverable_requests SET state='failed'; UPDATE slot_grants SET held=false")
        balances(0, 0, 0)
        assert facts < set(progress()['facts'])
        change('UPDATE slot_grants SET held=true')
        assert digest('released', 1, 0, 1) not in progress()['facts']
        balances(0, 1, 0)
        if kind == 'ledger':
            change("UPDATE trigger_cursor SET lineage=gen_random_uuid()")
            inspect('roster', fail=True)
        else:
            verify_winner(change, view)
            change('DELETE FROM warm_workers WHERE claimant=10')
            inspect('binding', fail=True)
        assert not any(view(v) for v in ('installation', 'balances', 'progress'))


def verify_winner(change, view):
    # An actual V2 result cites the exact winning descriptor; an earlier
    # unused assignment on a different placement still needs authorization.
    path = '/nix/store/' + '1' * 32 + '-out'
    result = dict(derivationPath=path + '.drv', outputName='out', targetStore='local',
                  storeDir='/nix/store', path=path, narHash='opaque', narSize=10)
    work = {k: result[k] for k in ('derivationPath', 'outputName', 'targetStore', 'storeDir')}
    work.update(outputPath=path, profile='ci', originStore='local')
    spec = 'hydra-realization:1:' + json.dumps(work)
    placements = [dict(claimant=str(i), operation=str(i), targetStore='local', profile='ci',
                       demand=[dict(name='cpu', units=1)])
                  for i in (2, 10)]
    descriptor = json.dumps(dict(work=spec, demand=placements[0]['demand']))
    binding = dict(request='1', generation='0', operation='10', claimant='10', assignment=1, descriptor=descriptor)
    success = dict(version=2, binding=binding, result=result, closureSha256='a' * 64)
    job = dict(output='out', name=['selected'], originStore='local', storeDir='/nix/store', placements=placements)
    policy = ['managed-first-report-group-v2', [None, [None, job]]]
    page = dict(drvPath=result['derivationPath'], outputs={'out': path})
    citation = dict(managedEvaluation=[hexof(json.dumps(policy)), ['7', '0']],
                    firstEvaluation=['4', ['evaluation', json.dumps(page)]],
                    headlessReport=dict(name=job['name'], invocation='7', assignment='0', attempt='0', operation='3',
                                        ordinal='0', output='out', outputs=[['out', path]], derivation=page['drvPath']))

    def blob(obj):
        return "decode('" + hexof(json.dumps(obj)) + "','hex')"

    change(f"""UPDATE recoverable_requests SET state='succeeded',winning_operation=10,success_reference={blob(success)};
        INSERT INTO hydra_realization_registration.bindings VALUES(1,7,0,'0',{blob(job['name'])},'out',{blob(citation)});
        UPDATE recoverable_grants SET operation=2, descriptor={blob(json.loads(descriptor))};
        INSERT INTO recoverable_grants VALUES (1,0,10,1,10,'0',{blob(json.loads(descriptor))});
        UPDATE slot_grants SET operation=2,held=false;
        INSERT INTO slot_grants VALUES (1,0,10,false,'{{1}}');
        UPDATE launches SET state='retired-unused', instance=NULL, quiet_evidence=NULL;
        INSERT INTO launches VALUES (1,0,1,'action','occurrence','worker','retired-claimed','whole-action-joined');""")

    def delivery():
        return json.loads(view('snapshot'))['delivery']
    valid = delivery()
    assert valid['invalid'] == 0 and len(valid['tokens']) == 1, valid
    for field, bad in [('claimant', 99), ('operation', 88)]:
        change(f'UPDATE recoverable_grants SET {field}={bad} WHERE assignment=0')
        assert delivery() == valid | dict(invalid=1)
        change(f'UPDATE recoverable_grants SET {field}=2 WHERE assignment=0')
    assert delivery() == valid

    # Replan: this grant has its own profile and a different, unsorted policy
    # vector. The canonical binding must still select the very same output.
    def pin_policy():
        citation['managedEvaluation'][0] = hexof(json.dumps(policy))
        change(f"UPDATE hydra_realization_registration.bindings SET evidence={blob(citation)}")

    def assign(profile='earlier', demand=None, **fields):
        launch = 'hydra-realization:1:' + json.dumps(dict(work, profile=profile, **fields))
        earlier = dict(work=launch, demand=placements[0]['demand'][::-1] if demand is None else demand)
        change(f"UPDATE recoverable_grants SET descriptor={blob(earlier)} WHERE assignment=0")
        return delivery()

    placements[0]['profile'] = 'earlier'
    pin_policy()
    assert delivery()['invalid'] == 1  # crossed with winner profile
    assert assign()['invalid'] == 0
    placements[0]['demand'].append(dict(name='cache', units=0))
    pin_policy()
    assert delivery()['invalid'] == 1  # absent is not explicit zero
    replanned = assign()
    assert replanned['invalid'] == 0 and len(replanned['tokens']) == 1
    for crossed in [assign(profile='ci'), assign(demand=placements[0]['demand']), assign(outputPath=path + '-other'),
                    assign(outputName='dev'), assign(derivationPath=path + '-other.drv'), assign(targetStore='other')]:
        assert crossed == replanned | dict(invalid=1)
    assert assign() == replanned
    placements[1]['profile'] = 'earlier'
    pin_policy()
    assert delivery()['invalid'] == 1
    placements[1]['profile'] = 'ci'
    placements.append(placements[0])
    pin_policy()
    assert delivery()['invalid'] == 1
    placements.pop()
    pin_policy()
    assert delivery() == replanned

    def invalid():
        assert delivery()['invalid'] == 1

    # Test a missing binding against an otherwise valid assignment chain.
    change('DELETE FROM hydra_realization_registration.bindings')
    invalid()
    change(f"INSERT INTO hydra_realization_registration.bindings VALUES(1,7,0,'0',{blob(job['name'])},'out',{blob(citation)})")
    assert delivery() == replanned
    change("UPDATE recoverable_grants SET expected='9' WHERE assignment=1")
    invalid()
    change("UPDATE recoverable_grants SET expected='0' WHERE assignment=1; "
           "UPDATE launches SET state='retired-claimed', instance='prior' WHERE assignment=0")
    invalid()  # no evidence of quiescence
    change("UPDATE launches SET quiet_evidence='host-terminated:a:b:prior:c' WHERE assignment=0")
    assert delivery() == replanned
    change("UPDATE launches SET quiet_evidence='host-terminated:a:b:other:c' WHERE assignment=0")
    invalid()
    change("UPDATE launches SET quiet_evidence='whole-action-joined' WHERE assignment=0")
    assert delivery() == replanned
    change('DELETE FROM launches WHERE assignment=0')
    invalid()
    # With only the winner left, a duplicate policy match would give the
    # expected count despite a gap at assignment zero.
    change('DELETE FROM recoverable_grants WHERE assignment=0')
    placements.append(placements[1])
    pin_policy()
    invalid()
    print('Verified assignment profiles, canonical demand, selected work, retirement, continuity and unique placement')


def main(installer):
    with tempfile.TemporaryDirectory() as directory:
        env = {k: v for k, v in os.environ.items() if not k.startswith('PG')}
        env.update(PGHOST=directory, LC_ALL='C')

        def execute(*args, check=True, **kwargs):
            return subprocess.run(args, cwd=directory, env=env, check=check, text=True, timeout=30, **kwargs)

        execute('initdb', '-U', 'admin', '-D', 'data', '-N', '-A', 'trust', '--no-locale', '-E', 'UTF8',
                stdout=subprocess.DEVNULL)
        execute('pg_ctl', '-D', 'data', '-w', '-l', 'pg.log', '-o',
                "-c listen_addresses='' -k .. -c shared_buffers=16MB -c max_parallel_workers=0", 'start')
        try:
            exercise(execute, installer)
        finally:
            execute('pg_ctl', '-D', 'data', '-w', '-m', 'fast', 'stop')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
