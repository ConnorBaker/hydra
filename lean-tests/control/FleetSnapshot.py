"""Exercise the packaged observer on the populated shared cold-burst fixture."""
import configparser
import json
import os
from pathlib import Path
import subprocess
import sys


pg, setup, reconciler, evaluator, sql, directory = map(Path, sys.argv[1:])
reader = 'fleet_reader'
config = configparser.ConfigParser(interpolation=None)
config.read(directory.with_suffix('.conf'))
config['journal_a'] = dict(config['journal'])
del config['journal']
config['journal_b'] = dict(config['journal_a'], dbname='fleet_spare_journal')
services = directory / 'observer.conf'


def run(*args, refuse=False, **kwargs):
    result = subprocess.run(args, timeout=35, text=True, capture_output=True, **kwargs)
    if refuse:
        assert result.returncode != 0 and not result.stdout, result
    else:
        assert result.returncode == 0, result.stderr
    return result.stdout.strip()


def save():
    with services.open('w') as f:
        config.write(f, space_around_delimiters=False)


def query(db, *args, **kwargs):
    return run(pg / 'psql', '-XAtqw', '-d', config[db]['dbname'], '-v', 'ON_ERROR_STOP=1', *args, **kwargs)


def inspect(**kwargs):
    save()
    return run(setup, '--inspect-fleet', services, **kwargs)


save()
run(pg / 'createdb', config['journal_b']['dbname'])
spare = json.loads((directory / 'eval-init.json').read_text())
spare['postgresJournal'].update(service='journal_b', serviceFile=str(services))
path = directory / 'journal-b.json'
path.write_text(json.dumps(spare))
run(evaluator, '--provision-journal', path)
query('managed', '-c', f'CREATE ROLE {reader} LOGIN')
for lane in 'ab':
    item = json.loads((directory / f'receipt-{lane}.json').read_text())
    item['managedSuccessor'] = dict(authority='hydra-journal-v1:' + 'b' * 64, host='127.0.0.1',
                                    port=20061, maxConcurrent=2)
    path = directory / f'observer-{lane}.json'
    path.write_text(json.dumps(item))
    for mode in ('--install-managed-successors', '--install-managed-successor-selection'):
        run(reconciler, mode, path)

for name in config.sections():
    kind = name.split('_')[0]
    query(name, '-1', '-v', f'fleet_kind={kind}', '-v', f'fleet_observer={reader}', '-f', sql)
    config[name]['user'] = reader
    query(name, '-U', reader, '-c', 'SELECT * FROM hydra_fleet_observer._delivery_rows', refuse=True)
    assert query(name, '-U', reader, '-c', 'SELECT count(*) FROM hydra_fleet_observer.snapshot') == '0'

raw = inspect()
assert raw == inspect(env=dict(os.environ, HYDRA_SQL_DISABLE_FFI='1'))
report = json.loads(raw)
assert set(report) == set(config.sections()) and len(report) == 7
assert not any(text in raw for text in ('shared-a', 'shared-b', 'selected.drv', 'release.nix.report'))
for name, row in report.items():
    pins = row['installation']
    assert pins['db'] == config[name]['dbname'] and int(pins['sysId']) and pins['oid'] > 0
    assert pins['kind'] == name.split('_')[0]
    charges = {'ledger_a': 1, 'ledger_b': 1, 'managed': 2}.get(name, 0)
    assert row['balances'] == (dict(unfinished=charges, held=charges, unpaired=0) if charges else {})
    assert row['delivery']['format'] == 7 and isinstance(row['delivery']['tokens'], list)
    if name != 'journal_b':
        assert row['progress']['facts']
assert report['managed']['delivery']['invalid'] == 2
assert report['managed']['installation']['workers'] == ['19', '20']
assert report['journal_a']['installation']['authority'] != report['journal_b']['installation']['authority']
assert not report['journal_b']['delivery']['tokens']
for lane in 'ab':
    src, ledger = report['source_' + lane], report['ledger_' + lane]
    assert src['installation']['ledgerHistory'] == ledger['installation']['lineage']
    assert src['delivery']['tokens'][0][:2] == ledger['delivery']['tokens'][0][:2]
    token, = ledger['delivery']['tokens']
    assert any(token[0] == child[0] and token[2] == child[2]
               for child in report['managed']['delivery']['tokens'])

for name in ('source_a', 'journal_a', 'managed'):
    original = config[name]['dbname']
    config[name]['dbname'] = config['journal_b']['dbname']
    inspect(refuse=True)
    config[name]['dbname'] = original
a, b = config['ledger_a']['dbname'], config['ledger_b']['dbname']
config['ledger_a']['dbname'], config['ledger_b']['dbname'] = b, a
inspect(refuse=True)
config['ledger_a']['dbname'], config['ledger_b']['dbname'] = a, b
saved = dict(config['managed'])
del config['managed']
inspect(refuse=True)
config['managed'] = saved
config['managed']['user'] = os.environ['PGUSER']
inspect(refuse=True)
config['managed']['user'] = reader
query('managed', '-c', f'REVOKE SELECT ON hydra_fleet_observer.snapshot FROM {reader}')
inspect(refuse=True)
query('managed', '-c', f'GRANT SELECT ON hydra_fleet_observer.snapshot TO {reader}')
assert inspect() == raw
print('FleetSnapshot: seven services, held demand, independent journals, redacted tokens and both transports verified')
