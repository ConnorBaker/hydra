"""Run the release driver against two tiny inputs and perturb a single invocation."""

import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from types import SimpleNamespace


RELEASE = """
{ system, supportedSystems, nixpkgs }:
assert supportedSystems == [ system ];
let make = name: derivation { inherit name system; builder = "/bin/sh"; };
in {
  hello.${system} = make "hello";
  coreutils.${system} = make "coreutils";
  ivm.${system} = make "ivm";
  tarball = make "tarball";
  AAAAAASomeThingsFailToEvaluate = throw "expected diagnostic";
  "a.b" = make "literal-${nixpkgs.shortRev}";
  a.b = make "nested";
}
"""

# Keep a lock through each real invocation. In the timeout case GNU time
# can exit on TERM while the writer still owns both the lock and stdout.
PROBE = """
import fcntl, json, os, signal, subprocess, sys, time
from pathlib import Path
root = Path(__file__).parent
with (root / 'events').open('a+') as events:
    fcntl.flock(events, fcntl.LOCK_EX | fcntl.LOCK_NB)
    events.seek(0)
    second = len(events.readlines()) == 1
    print(json.dumps([Path(__file__).name, os.environ['TMPDIR'], os.environ['XDG_CACHE_HOME'],
                      sys.argv[1:]]), file=events, flush=True)
    rows = subprocess.check_output([tool, *sys.argv[1:]]).splitlines()
    if second and mode == 'partial':
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
        sys.stdout.buffer.write(rows[0] + b'\\n{"attrPath":')
        sys.stdout.buffer.flush()
        time.sleep(20)
    for raw in rows:
        row = json.loads(raw)
        if second and mode == 'mismatch' and row['attrPath'] == ['a.b']:
            row['outputs']['out'] = None
        print(json.dumps(row))
"""


def read(path):
    return json.loads(path.read_text())


def check_costs(directory, config, release, driver):
    costs = read(directory / 'comparison/costs.json')
    assert costs['revision'] == config['revisions'][release]['rev']
    runs = costs['runs']
    for name, measured in runs.items():
        status = read(directory / name / 'status.json')
        meter = status['usage']
        assert measured == dict(wallSeconds=status['elapsed'], maxRssKiB=meter['maxRssKiB'],
                                cpuSeconds=meter['userSeconds'] + meter['systemSeconds'])
    assert [p['order'] for p in costs['pairs']] == [
        ['1-iets', '2-nix-eval-jobs'], ['3-nix-eval-jobs', '4-iets']]
    for pair in costs['pairs']:
        a, b = sorted(pair['order'], key=lambda name: name.endswith('nix-eval-jobs'))
        for key in ('wallSeconds', 'cpuSeconds', 'maxRssKiB'):
            assert pair['ietsMinusNixEvalJobs'][key] == runs[a][key] - runs[b][key]

    measure = runpy.run_path(driver)['matched_costs']
    args = SimpleNamespace(workers=1, max_memory_size=256, timeout=10)
    status = directory / '1-iets/status.json'
    saved = status.read_bytes()

    def changed(**fields):
        status.write_text(json.dumps({**json.loads(saved), **fields}))
        return measure(directory, config, config['revisions'][release], args)

    try:
        assert changed(position=4) is None
        assert changed(exit=124, complete=False) is None
        argv = read(status)['argv']
        argv[argv.index('--workers') + 1] = '2'
        assert changed(argv=argv) is None
        unmetered = changed(usage=None)
        assert unmetered['pairs'][0]['ietsMinusNixEvalJobs']['cpuSeconds'] is None
        assert unmetered['pairs'][0]['ietsMinusNixEvalJobs']['maxRssKiB'] is None
        zero = changed(usage=dict(userSeconds=0, systemSeconds=0))
        assert zero['runs']['1-iets']['cpuSeconds'] == 0
    finally:
        status.write_bytes(saved)


def check(root, mode, expected):
    driver, comparator, iets, nej, meter, timeout = sys.argv[1:]
    root.mkdir()
    config = dict(comparator=comparator, time=meter, timeout=timeout, revisions={})
    for provider, key, tool in [('iets', 'iets', iets), ('nix-eval-jobs', 'nixEvalJobs', nej)]:
        probe = root / provider
        probe.write_text(f'#!{sys.executable} -I\ntool = {tool!r}\nmode = {mode!r}\n' + PROBE)
        probe.chmod(0o700)
        config[key] = str(probe)
    releases = ['earlier', 'later'] if mode == 'clean' else ['earlier']
    for i, release in enumerate(releases, 1):
        source = root / release
        expr = source / 'pkgs/top-level/release.nix'
        expr.parent.mkdir(parents=True)
        expr.write_text(RELEASE)
        rev = str(i) * 40
        config['revisions'][release] = dict(source=str(source), rev=rev, shortRev=rev[:12])
    pin = root / 'config.json'
    pin.write_text(json.dumps(config))
    output = root / 'result'
    limit = '5' if mode == 'partial' else '10'
    command = [sys.executable, '-I', driver, '--config', pin, '--output', output,
               '--workers', '1', '--max-memory-size', '256', '--timeout', limit,
               '--release', 'both' if mode == 'clean' else 'earlier']
    assert subprocess.run(command).returncode == expected
    assert read(output / 'results.json') == dict.fromkeys(releases, expected)
    events = root / 'events'
    observed = events.read_text()
    if mode == 'clean':
        assert subprocess.run(command, capture_output=True).returncode != 0
        assert events.read_text() == observed
    calls = list(map(json.loads, observed.splitlines()))
    assert len(calls) == len(releases) * 4
    assert len({path for _, tmp, cache, _ in calls for path in (tmp, cache)}) == len(calls) * 2
    literals = set()
    for i, release in enumerate(releases):
        directory = output / release
        summary = read(directory / 'comparison/summary.json')
        assert not summary['invalid'] and len(summary['pairs']) == 6
        assert summary['mismatch'] == (mode == 'mismatch')
        assert summary['incomplete'] == (mode == 'partial')
        if mode == 'clean':
            check_costs(directory, config, release, driver)
            if release == 'later':
                delta = summary['revisionChanges']
                assert delta['common'] == 7
                change, = delta['changes']
                assert change['attrPath'] == ['a.b'] and change['outputNames'] == ['out']
                assert change['fields'] == ['drvPath', 'outputs']
        else:
            assert read(directory / 'comparison/costs.json') is None
        for pos, name in enumerate(['iets', 'nix-eval-jobs', 'nix-eval-jobs', 'iets'], 1):
            provider, _, _, args = calls[4 * i + pos - 1]
            assert provider == name
            assert args[-1] == str(root / release / 'pkgs/top-level/release.nix')
            run = directory / f'{pos}-{name}'
            status = read(run / 'status.json')
            assert status['argv'][1:] == args and status['position'] == pos
            assert status['revision'] == config['revisions'][release]['rev']
            assert args[args.index('--workers') + 1] == '1'
            assert args[args.index('--max-memory-size') + 1] == '256'
            assert limit + 's' in status['command']
            info = summary['runs'][run.name]
            if mode == 'partial' and pos == 2:
                assert status['exit'] == 124
                missing = [pair['counts'].get('unobserved', 0) for pair in summary['pairs']]
                assert sorted(missing) == [0, 0, 0, 6, 6, 6]
                assert not info['complete'] and info['keys'] == 1 and info['counts']['partialTail'] == 1
            else:
                assert info['complete'] and info['keys'] == 7
        if mode == 'mismatch':
            differences = (directory / 'comparison/differences.jsonl').read_text().splitlines()
            changes = [d['attrPath'] for d in map(json.loads, differences) if 'outputs' in d['fields']]
            assert changes == [['a.b']] * 3
        rows = (directory / '1-iets/reports.jsonl').read_text().splitlines()
        jobs = {tuple(row['attrPath']): row for row in map(json.loads, rows)}
        assert jobs[('a.b',)]['drvPath'] != jobs[('a', 'b')]['drvPath']
        literals.add(jobs[('a.b',)]['drvPath'])
    assert len(literals) == len(releases)


with tempfile.TemporaryDirectory() as tmp:
    for mode, expected in [('clean', 0), ('partial', 2), ('mismatch', 1)]:
        check(Path(tmp) / mode, mode, expected)
