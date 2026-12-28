"""After the cold burst: read-only observers refuse filtered or blocked evidence."""
import configparser
import json
import os
from pathlib import Path
import subprocess
import sys

psql, scheduler, directory = map(Path, sys.argv[1:])
config = json.loads((directory / 'schedule.json').read_text())
queue = config['managedWarmQueue']
member = queue['rule']['placements'][0]['claimant']
managed = queue['destination']['ledger']
profile = configparser.ConfigParser(interpolation=None)
profile.read(managed['serviceFile'])
reader = 'assignment_viewer'
file = directory / 'inspection.conf'
admin = [psql, '-XAtqw', '-v', 'ON_ERROR_STOP=1']


def sql(command, service='managed', user=None):
    return subprocess.check_output([*admin, '-d', profile[service]['dbname'],
                                    *(['-U', user] if user else []), '-c', command], text=True, timeout=15).strip()


# This reader can inspect scheduler tables but cannot update any row. It is
# intentionally *not* the redacted fleet observer, which cannot see tables.
sql(f'CREATE ROLE {reader} LOGIN')
for service in ['source', 'ledger', 'managed']:
    schemas = sql("SELECT string_agg(quote_ident(nspname), ',') FROM pg_namespace WHERE starts_with(nspname,'hydra_')", service)
    sql(f'GRANT USAGE ON SCHEMA {schemas} TO {reader}; GRANT SELECT ON ALL TABLES IN SCHEMA {schemas} TO {reader}', service)
    profile[service]['user'] = reader
with file.open('w') as stream:
    profile.write(stream, space_around_delimiters=False)
for which in ('evaluator', 'destination'):
    for service in ('ledger', 'registry'):
        queue[which][service]['serviceFile'] = str(file)
path = directory / 'single.json'
path.write_text(json.dumps(config))
hosts = directory / 'hosts.json'
hosts.write_text(json.dumps(dict(postgres=managed, scope=queue['scope'], wireHistory=queue['wireHistory'],
    pool=queue['destination']['pool'], history=queue['destination']['ledgerHistory'],
    resourceLimits=queue['destination']['resourceLimits'], claimants=[p['claimant'] for p in queue['rule']['placements']],
    members=[dict(claimant=member, host='127.0.0.1', port=1, timeoutMs=50)])))
assignment = [scheduler, 'inspect-assignment-managed-warm-group', path, 'burst-1', '--single-selection']
capacity = [scheduler, 'inspect-managed-host-group', hosts]


def read(command, *, fallback=False, error=None):
    env = dict(os.environ)
    if fallback:
        env['HYDRA_SQL_DISABLE_FFI'] = '1'
    result = subprocess.run(command, text=True, capture_output=True, timeout=25, env=env)
    if error:
        assert result.returncode and not result.stdout and error in result.stderr, result
        return
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)


first = read(assignment)
assert first == read(assignment, fallback=True)
initial = read(capacity)['demand']
assert initial == read(capacity, fallback=True)['demand']
assert initial['routes'] == [] and initial['pending'] == initial['charged'] == 2
requests = 'hydra_resource_reserved.recoverable_requests'
routes = 'hydra_executor_directory.roles'
# The policy deliberately leaves the inspected request visible but hides its peer.
sql(f'ALTER TABLE {requests} ENABLE ROW LEVEL SECURITY; CREATE POLICY partial ON {requests} '
    f"FOR SELECT TO {reader} USING (request_id={int(first['request'])})")
try:
    assert sql(f'SELECT count(*) FROM {requests}', user=reader) == '1'
    for fallback in (False, True):
        for cmd in (capacity, assignment):
            read(cmd, fallback=fallback, error='row-level security')
finally:
    sql(f'DROP POLICY partial ON {requests}; ALTER TABLE {requests} DISABLE ROW LEVEL SECURITY')

# The writer acknowledges acquisition before the read, not after an arbitrary sleep.
with subprocess.Popen([*admin, '-d', profile['managed']['dbname']], stdin=subprocess.PIPE,
                      stdout=subprocess.PIPE, text=True) as owner:
    def transact(stmt):
        owner.stdin.write(stmt + ';\n\\echo done\n')
        owner.stdin.flush()
        assert owner.stdout.readline().strip() == 'done'

    transact('BEGIN; LOCK TABLE hydra_resource_reserved.launches IN ACCESS EXCLUSIVE MODE')
    for fallback in (False, True):
        read(assignment, fallback=fallback, error='statement timeout')
    transact('ROLLBACK')
    assert read(assignment) == first
    # The change is atomic and the read must not take the writer's row locks.
    transact(f"BEGIN; INSERT INTO {requests} (request_id,generation,state) VALUES ({int(first['request'])},1,'pending'); "
             f"INSERT INTO {routes} (claimant,journal,revision,draining) VALUES (47,''::bytea,1,false)")
    assert read(capacity)['demand'] == initial
    transact('COMMIT')
    assert read(capacity)['demand'] == initial | dict(pending=3, routes=[['47', '1', None, None, None, False]])
    refusal = subprocess.run(assignment, text=True, capture_output=True, timeout=25)
    assert refusal.returncode and not refusal.stdout
    transact(f"BEGIN; DELETE FROM {requests} WHERE generation=1; DELETE FROM {routes} WHERE claimant=47; COMMIT")
    owner.stdin.close()
    assert owner.wait(timeout=5) == 0
assert read(assignment) == first and read(capacity)['demand'] == initial
print('InspectionGuards: filtered reads, blocked requests and both sides of a commit verified')
