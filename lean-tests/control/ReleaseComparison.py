"""Run the release driver against two tiny inputs and perturb a single invocation."""

import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from types import SimpleNamespace


RELEASE = """
{ system, supportedSystems, nixpkgs }:
assert supportedSystems == [ system ];
assert builtins.getEnv "SHELL" == @shell@;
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
    if mode == 'visibility':
        by_name = {tuple(r["attrPath"]):r for r in map(json.loads, rows)}
        unknown = by_name.pop(("a", "b"))
        unknown["outputs"]["out"] = None
        other = by_name.pop(("ivm", "x86_64-linux"))
        other["system"] = "aarch64-linux"
        diagnostic = by_name.pop(("AAAAAASomeThingsFailToEvaluate",))
        core = by_name.pop(("coreutils", "x86_64-linux"))
        greeting = by_name.pop(("hello", "x86_64-linux"))
        for row in (diagnostic, unknown, other):
            print(json.dumps(row))
        sys.stdout.write(json.dumps(core))
        sys.stdout.flush()
        time.sleep(0.20)
        print(flush=True)
        time.sleep(0.20)
        print(json.dumps(greeting), flush=True)
        time.sleep(0.20)
        rows = [json.dumps(r) for r in by_name.values()]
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


def check_costs(directory, config, release, driver, controls_only):
    costs = read(directory / 'comparison/costs.json')
    assert costs['revision'] == config['revisions'][release]['rev']
    assert costs['shell'] == config['shell']
    assert costs['scope'] == ('controls' if controls_only else 'full')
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
    args = SimpleNamespace(workers=1, max_memory_size=256, timeout=10, controls_only=controls_only)
    status = directory / '1-iets/status.json'
    saved = status.read_bytes()

    def changed(**fields):
        status.write_text(json.dumps({**json.loads(saved), **fields}))
        return measure(directory, config, config['revisions'][release], args)

    try:
        assert changed(position=4) is None
        assert changed(shell='/unrelated/shell') is None
        legacy = json.loads(saved)
        del legacy['shell']
        status.write_text(json.dumps(legacy))
        assert measure(directory, config, config['revisions'][release], args) is None
        old_config = config.copy()
        del old_config['shell']
        assert measure(directory, old_config, config['revisions'][release], args) is None
        assert changed(scope='full' if controls_only else 'controls') is None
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
    # Only the path is observed. Use a known executable distinct from the ambient SHELL.
    config = dict(comparator=comparator, time=meter, timeout=timeout, shell=sys.executable,
                  releaseJobs=["hello"], revisions={})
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
        expr.write_text(RELEASE.replace('@shell@', json.dumps(config['shell'])))
        rev = str(i) * 40
        config['revisions'][release] = dict(source=str(source), rev=rev, shortRev=rev[:12])
    pin = root / 'config.json'
    pin.write_text(json.dumps(config))
    output = root / 'result'
    limit = '5' if mode == 'partial' else '10'
    command = [sys.executable, '-I', driver, '--config', pin, '--output', output,
               '--workers', '1', '--max-memory-size', '256', '--timeout', limit,
               '--release', 'both' if mode == 'clean' else 'earlier']
    if mode == 'controls':
        command.append('--controls-only')
    assert subprocess.run(command, env=dict(os.environ, SHELL='/ambient/shell')).returncode == expected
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
        assert summary['scope'] == ('controls' if mode == 'controls' else 'full')
        assert summary['releaseTargets'] == [['hello', 'x86_64-linux']]
        assert not summary['invalid'] and len(summary['pairs']) == 6
        assert summary['mismatch'] == (mode == 'mismatch')
        assert summary['incomplete'] == (mode == 'partial')
        if mode == 'visibility':
            for info in summary['runs'].values():
                first, fixed = (info['visibility'][key] for key in ('firstKnownOut', 'hello'))
                assert first['line'] == 4 and first['attrPath'] == ['coreutils', 'x86_64-linux']
                assert fixed['line'] == 5 and fixed['attrPath'] == ['hello', 'x86_64-linux']
                selected = info['visibility']['firstSelectedOut']
                assert selected['line'] == fixed['line'] and selected['sha256'] == fixed['sha256']
                if first['sizeWindowSeconds'] is not None:
                    lo, hi = first['sizeWindowSeconds']
                    assert 0.2 <= hi and 0 <= lo <= hi
                if fixed['sizeWindowSeconds'] is not None:
                    assert first['sizeWindowSeconds'] is not None
                    left, right = fixed['sizeWindowSeconds']
                    assert lo <= left <= right and hi <= right and 0.4 <= right
        elif mode in ('clean', 'controls'):
            check_costs(directory, config, release, driver, mode == 'controls')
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
            assert ('--select' in args) == (mode == 'controls')
            assert args[-1] == str(root / release / 'pkgs/top-level/release.nix')
            run = directory / f'{pos}-{name}'
            status = read(run / 'status.json')
            assert status['argv'][1:] == args and status['position'] == pos
            assert status['revision'] == config['revisions'][release]['rev']
            assert status['shell'] == config['shell']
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
                assert info['complete'] and info['keys'] == (5 if mode == 'controls' else 7)
        if mode == 'mismatch':
            differences = (directory / 'comparison/differences.jsonl').read_text().splitlines()
            changes = [d['attrPath'] for d in map(json.loads, differences) if 'outputs' in d['fields']]
            assert changes == [['a.b']] * 3
        rows = (directory / '1-iets/reports.jsonl').read_text().splitlines()
        jobs = {tuple(row['attrPath']): row for row in map(json.loads, rows)}
        if mode == 'controls':
            assert ('a.b',) not in jobs and ('a', 'b') not in jobs
            # Agreement on an unfiltered stream cannot establish the selection.
            for run in summary['runs']:
                with (directory / run / 'reports.jsonl').open('a') as stream:
                    print(json.dumps(dict(jobs[('tarball',)], attrPath=['unexpected'])), file=stream)
            assert subprocess.run([sys.executable, '-I', comparator, directory]).returncode == 1
            return
        assert jobs[('a.b',)]['drvPath'] != jobs[('a', 'b')]['drvPath']
        literals.add(jobs[('a.b',)]['drvPath'])
    assert len(literals) == len(releases)


def test_size_windows():
    observe = runpy.run_path(sys.argv[2])['add_windows']
    def sample(windows, elapsed=3):
        data = {key: dict(endBytes=key, sizeWindowSeconds=None) for key in (5, 6, 7)}
        observe(data, windows, 7, elapsed)
        return [row['sizeWindowSeconds'] for row in data.values()]

    assert sample([[4, 0, 1], [6, 0.9, 2]]) == [[0.9, 2], [0.9, 2], None]
    for bad in ([[5, 0, 1], [8, 1, 2]], [[5, 0, 2], [6, 1, 1]], [[5, 0, 1], [4, 1, 2]],
                [[5, 2, 1]], [[5, 0, float('inf')]], None):
        assert sample(bad) == [None] * 3
    assert sample([[6, 0, 1]], float('inf')) == [None] * 3


def test_selected():
    comparator = runpy.run_path(sys.argv[2])
    read_run = comparator['read_run']
    system = 'x86_64-linux'
    target = ('a.b', system)
    row = dict(attrPath=target, system=system, drvPath='/nix/store/test.drv', outputs={'out': '/nix/store/test'})
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp) / '1-iets'
        directory.mkdir()
        def observe(rows, samples, complete=True, newline=True):
            data = b'\n'.join(json.dumps(r).encode() for r in rows) + (b'\n' if newline else b'')
            (directory / 'reports.jsonl').write_bytes(data)
            status = dict(provider='iets', complete=complete, exit=0 if complete else 124,
                          revision='a', elapsed=10, sizeWindows=samples(len(data)))
            (directory / 'status.json').write_text(json.dumps(status))
            return read_run(directory, lambda **entry: None, {target})[1]['visibility']['firstSelectedOut']

        def sample(n):
            return [[n, 2, 3]]

        assert observe([dict(row, attrPath=['a', 'b', system])], sample) is None
        assert observe([dict(row, outputs={'out': None})], sample) is None
        assert observe([dict(row, system='aarch64-linux')], sample) is None
        assert observe([row], sample, newline=False) is None
        assert observe([row], sample, complete=False)['remainingRunSeconds'] is None
        controls = [dict(row, attrPath=name) for name in comparator['JOBS']]
        controls.append(dict(attrPath=comparator['FAILURE'], error='expected', fatal=False))
        rows = [*controls, row]
        assert observe(rows, sample)['remainingRunSeconds'] == [7, 8]
        assert observe(rows, lambda n: [[n, 10, 10]])['remainingRunSeconds'] == [0, 0]
        assert observe(rows, lambda n: [[1, 0, 4], [2, 1, 5], [n, 4, 6]])['remainingRunSeconds'] == [4, 6]
        for bad in (lambda n: None, lambda n: [[n - 1, 2, 3]], lambda n: [[n, 4, 3]], lambda n: [[n, 1, 11]],
                    lambda n: [[1, 0, 4], [2, 1, 5], [n, 2, 6]]):
            assert observe(rows, bad)['remainingRunSeconds'] is None


test_size_windows()
test_selected()
with tempfile.TemporaryDirectory() as tmp:
    for mode, expected in [('clean', 0), ('partial', 2), ('mismatch', 1), ('visibility', 0), ('controls', 0)]:
        check(Path(tmp) / mode, mode, expected)
