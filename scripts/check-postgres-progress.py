"""Reproduce the SQL schedules in docs/plans/postgres-progress.md, not a live incident.

Run from the repository root inside the Lean shell. Only the private cluster is
used. --draft applies the saved patches to temporary copies of matching fork
sources; --web also invokes the actual DBIx helper. See the register for dependencies.
"""

import argparse
import contextlib
import json
import os
from pathlib import Path
import re
from select import select
import shutil
import subprocess
import tempfile


@contextlib.contextmanager
def cluster():
    # No ambient PG*, client startup files, TCP listener or user-supplied DSN.
    parent = Path('.lake/tmp').resolve()
    parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=parent, prefix='pg-') as directory:
        data = Path(directory) / 'data'
        env = dict(PATH=os.environ['PATH'], HOME=directory, LC_ALL='C',
                   PGHOST=str(data), PGDATABASE='postgres', PGUSER='probe', PGCONNECT_TIMEOUT='5')
        subprocess.run(['initdb', '-D', data, '-U', 'probe', '--no-locale', '-E', 'UTF8',
                        '--auth-local=trust', '--auth-host=reject'], check=True, env=env,
                       stdout=subprocess.DEVNULL, timeout=45)
        with (data / 'postgresql.conf').open('a') as conf:
            conf.write("listen_addresses = ''\nunix_socket_directories = '.'\n")
        ctl = ['pg_ctl', '-D', data, '-w', '-t', '30']
        try:
            subprocess.run([*ctl, 'start', '-l', data / 'server.log'], check=True, env=env, timeout=40)
            yield env
        finally:
            if (data / 'postmaster.pid').exists():
                subprocess.run([*ctl, 'stop', '-m', 'immediate'], check=True, env=env, timeout=40)


PSQL = ['psql', '-XAtqw', '-v', 'ON_ERROR_STOP=1', '-v', 'VERBOSITY=verbose']


def query(env, sql):
    return subprocess.check_output([*PSQL, '-c', sql], env=env, text=True, timeout=25).strip()


@contextlib.contextmanager
def client(env, name):
    with subprocess.Popen(PSQL, env=dict(env, PGAPPNAME=name), text=True,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
        try:
            yield p
        finally:
            if p.poll() is None:
                p.kill()


def send(p, sql):
    p.stdin.write(sql + '\n')
    p.stdin.flush()


def begin(p, sql):
    send(p, "BEGIN; SET LOCAL statement_timeout='15s'; SET LOCAL deadlock_timeout='100ms';"
         + sql + ' SELECT pg_backend_pid();')
    if not select([p.stdout], [], [], 20)[0]:
        raise TimeoutError('missing initial PostgreSQL reply')
    line = p.stdout.readline()
    if not line:
        raise RuntimeError(p.stderr.read())
    return int(line)


def outcome(p):
    p.stdin.close()
    status = p.wait(timeout=22)
    error = p.stderr.read()
    if status:
        assert re.search(r'ERROR:\s+40P01:', error), error
    return status != 0


# Extract the SQL, not an approximation of the WHERE conditions. Keep the
# clean schema triggers enabled (unlike the Rust replica-role test helper).
def statement(file, pattern, root=Path('.')):
    text = (root / 'subprojects' / file).read_text()
    sql, = re.findall(pattern, text)
    return sql + ';'


def wait_for(env, blocker, waiter):
    query(env, f"""SET statement_timeout='10s'; DO $$ BEGIN
        WHILE NOT {blocker}=ANY(pg_blocking_pids({waiter})) LOOP PERFORM pg_sleep(0.01); END LOOP;
        END $$;""")


def progress(env, draft=None):
    update = statement('crates/db/src/connection/steps.rs', r'"(UPDATE buildsteps SET busy = \$1[^"]+)"',
                       draft or Path('.'))
    prepare = 'PREPARE progress(integer,integer,integer) AS ' + update
    query(env, "DELETE FROM buildsteps; INSERT INTO BuildSteps(build,stepnr,type,drvpath,busy) VALUES(1,1,0,'a',10)")

    def report(value):
        return query(env, prepare +
                     f'EXECUTE progress({value},1,1); SELECT busy FROM buildsteps WHERE build=1 AND stepnr=1')

    final = '30' if draft else '20'
    assert report(30) == '30' and report(20) == final
    assert query(env, 'SELECT count(*) FROM pg_stat_activity WHERE cardinality(pg_blocking_pids(pid))>0') == '0'
    # At READ COMMITTED the late writer must recheck after it has waited.
    query(env, 'UPDATE buildsteps SET busy=10 WHERE build=1 AND stepnr=1')
    with client(env, 'building') as a, client(env, 'late') as b:
        aid = begin(a, prepare + 'EXECUTE progress(30,1,1);')
        bid = begin(b, prepare)
        send(b, 'EXECUTE progress(20,1,1); COMMIT;')
        wait_for(env, aid, bid)
        send(a, 'COMMIT;')
        assert not outcome(a) and not outcome(b)
    assert query(env, 'SELECT busy FROM buildsteps WHERE build=1 AND stepnr=1') == final
    query(env, 'UPDATE buildsteps SET status=0,busy=0,stoptime=10 WHERE build=1 AND stepnr=1')
    assert report(20) == '0'
    print('R3:', 'draft' if draft else 'original',
          f'30 then delayed 20, with and without a wait: {final}; terminal 0 rejects it')


def repoint(target='new2'):
    source = 'hydra-evaluator/src/queries.rs'
    prelock = statement(source, r'"(SELECT id FROM builds WHERE id = ANY\(\$1\) ORDER BY id FOR UPDATE)"')
    reset = statement(source, r'r#"\s*(UPDATE builds\s+SET drvpath = t[.]drv,[^"]+?)"#')
    return ('PREPARE targets(integer[]) AS ' + prelock + 'EXECUTE targets(ARRAY[2,3]);'
            + 'PREPARE reset(integer[],text[]) AS ' + reset + f"EXECUTE reset(ARRAY[2,3],ARRAY['{target}','new3']);")


def completion(failure):
    # Anchor at both Rust delimiters. A new trailing condition must never
    # silently disappear when the diagnostic is used against a proposed fix.
    source = 'crates/db/src/connection/builds.rs'
    sqls = re.findall(r'r#"\s*(UPDATE builds SET\s+finished = 1,[^"]+)"#',
                      (Path('subprojects') / source).read_text())
    sql, = [s for s in sqls if ('closureSize' not in s) == failure]
    assert sql.strip().endswith('id = $1 AND finished = 0'), 'review changed finish guards'
    if failure:
        types, args = 'integer,integer,bigint,bigint,integer', '1,1,2,0'
    else:
        types, args = 'integer,integer,bigint,bigint,bigint,bigint,text,integer', '0,1,2,0,0,NULL,0'
    prepare = f'PREPARE finish({types}) AS {sql};'
    return prepare, f'EXECUTE finish(1,{args});', f'EXECUTE finish(2,{args});'


def state(env):
    text = query(env, "SELECT json_agg(json_build_array(id,drvpath,finished,buildstatus) ORDER BY id) FROM builds")
    rows = json.loads(text)
    assert int(query(env, 'SELECT count FROM nrbuilds')) == sum(row[2] for row in rows)
    return rows


def completion_locks(draft):
    pre = statement('crates/db/src/connection/builds.rs',
                    r'"(SELECT id FROM builds WHERE id = ANY\(\$1\) ORDER BY id FOR NO KEY UPDATE)"', draft)
    return 'PREPARE locked(integer[]) AS ' + pre


def schedule(env, case, failure, ordered, *, propagated=False, draft=None, flag=1):
    # Delete (not TRUNCATE) so the counter trigger also sees the reset. Insert
    # 2 before 1 to make the otherwise legal reverse scan reproducible for R2.
    query(env, f"""DELETE FROM builds;
        INSERT INTO builds(id,finished,timestamp,jobset_id,job,drvpath,system,iscurrent)
        VALUES (2,0,1,1,'b','a','test',{1-flag}),(1,0,1,1,'a','a','test',{1-flag})""")
    assert query(env, 'SELECT count FROM nrbuilds') == '0'
    prepare, first, second = completion(failure)
    # PERFORM consumes the entire ordered selection before the first mutation.
    lock = 'DO $$ BEGIN PERFORM id FROM builds WHERE id IN (1,2) ORDER BY id FOR NO KEY UPDATE; END $$;'
    if draft:
        assert ordered
        if case == 'R2':
            # Isolate the evaluator fix: do NOT prelock either party here.
            lock = ''
        else:
            # Consume the rowset before proceeding. Suppress its output, not errors or the PID marker.
            lock = completion_locks(draft) + '\n\\o /dev/null\nEXECUTE locked(ARRAY[2,1]);\n\\o\n'
    if case == 'R4':
        # An unfinished inherited build and a finished one change derivations.
        # Only the latter decrements the finished counter. The evaluator
        # already locks both rows in id order, but then needs the counter.
        query(env, """INSERT INTO builds(id,finished,timestamp,jobset_id,job,drvpath,system,buildstatus,starttime,stoptime)
                    VALUES (3,1,1,1,'c','c','test',0,1,2)""")
        other = repoint()
        if ordered:
            prepare += lock
        if propagated:
            # The regular failure path can already hold KEY SHARE on 2 via
            # buildsteps.build. This is a lock control, not a full step insert.
            assert failure and not ordered
            prepare += "INSERT INTO buildsteps(build,stepnr,type,drvpath,busy,status,propagatedfrom) VALUES(2,1,0,'a',0,1,1);"
    elif case == 'R1':
        # Single-build DBIx cancellation restricted to the unfinished row.
        other = 'UPDATE builds SET finished=1,iscachedbuild=0,buildstatus=4,starttime=2,stoptime=2 WHERE id=2 AND finished=0;'
        if ordered:
            prepare += lock
    else:
        update = statement('hydra-evaluator/src/queries.rs', r'"(UPDATE builds SET iscurrent = \$1[^"]+)"')
        if draft:
            update = statement('hydra-evaluator/src/queries.rs', r'r#"\s*(UPDATE builds SET iscurrent = \$1[^"]+)"#', draft)
        other = 'PREPARE touch(integer,integer[]) AS ' + update
        flags = 'SET enable_indexscan=off; SET enable_bitmapscan=off; SET synchronize_seqscans=off;'
        execute = f'EXECUTE touch({flag},ARRAY[1,2]);'
        plan = query(env, flags + other + 'EXPLAIN (FORMAT JSON) ' + execute)
        inputs = json.loads(plan)[0]['Plan']['Plans']
        assert any(node['Node Type'] == 'Seq Scan' for node in inputs), plan
        if draft:
            assert any(n.get('Parent Relationship') == 'InitPlan' and n['Node Type'] == 'LockRows' for n in inputs)
        assert query(env, 'SELECT id FROM builds ORDER BY ctid') == '2\n1'
        other = flags + other + (lock if ordered else '') + execute
    with client(env, 'finish') as a, client(env, case) as b:
        aid = begin(a, prepare + first)
        bid = begin(b, '')
        send(b, other + 'COMMIT;')
        # Observe the first wait before allowing A to request the second row.
        # This is a database barrier, not a sleep-based guess about the plan.
        wait_for(env, aid, bid)
        send(a, second + 'COMMIT;')
        aborted_a, aborted_b = outcome(a), outcome(b)
        assert aborted_a + aborted_b == int(not ordered and not propagated)
    pairing = 'FK insertion' if propagated else 'ordered' if ordered else 'original SQL'
    victim = '40P01 in finish' if aborted_a else '40P01 in peer' if aborted_b else 'wait only'
    if draft:
        pairing = 'draft SQL'
    print(case + (' clear' if not flag else ''), 'failure suffix' if failure else 'success', pairing, victim, end='; ')
    code = int(failure)
    finished = [1, 'a', 1, code]
    if case == 'R4':
        # Do not replay the staged subset over a changed derivation. The loser
        # must re-establish eligibility from a new, complete transaction.
        initial = [1, 'a', 0, None]
        if aborted_b:
            assert state(env) == [finished, [2, 'a', 1, code], [3, 'c', 1, 0]]
        else:
            assert state(env) == [initial if aborted_a else finished,
                                  [2, 'new2', 0, None], [3, 'new3', 0, None]]
        print('no replay; bindings, outcomes and counter agree')
        return
    if aborted_a:
        query(env, prepare + first + second)
    if aborted_b and case == 'R2':
        query(env, other)
    if case == 'R2':
        assert query(env, f'SELECT count(*) FROM builds WHERE iscurrent={flag}') == '2'
    assert state(env) == [finished, [2, 'a', 1, 4 if case == 'R1' and aborted_a else code]]
    replay = 'finish' if aborted_a else 'current flags' if aborted_b and case == 'R2' else 'none'
    print('replay:', replay, 'finished=2')


def repoint_first(env, failure, draft):
    # Independent guard test: completion captured for 'a' arrives after a
    # committed repoint. Row ordering alone cannot identify the derivation.
    query(env, "UPDATE builds SET drvpath='a',finished=0,buildstatus=NULL WHERE id=2;")
    prepare, _, second = completion(failure)
    query(env, repoint())
    assert state(env)[1] == [2, 'new2', 0, None]
    guarded = prepare.removesuffix(';') + " AND drvpath = 'a';"
    # psql -c sends each string as one transaction. Include the real ordered
    # selection before the decision on the patched path, even on a stale call.
    locks = completion_locks(draft) + 'EXECUTE locked(ARRAY[2,1]);' if draft else ''
    query(env, locks + guarded + second)
    assert state(env)[1] == [2, 'new2', 0, None]
    query(env, locks + prepare + second)
    assert state(env)[1] == [2, 'new2', 1, int(failure)]
    print('R5: old', 'failure' if failure else 'success', 'by ID marks new2 finished; old-path guard refused')
    if draft:
        query(env, repoint('a'))
        assert state(env)[1] == [2, 'a', 0, None]
        query(env, locks + guarded + second)
        assert state(env)[1] == [2, 'a', 1, int(failure)]
        print('R5: draft prelock plus path guard accepts an old outcome after A to B to A')


# Use the original application selection shapes, not a reconstruction of
# the generated UPDATE. The joined evaluation case loses an outer predicate.
CANCEL = r'''
use strict;
use warnings;
use Hydra::Schema;
use Hydra::Helper::Nix qw(cancelBuilds);
my $db = Hydra::Schema->connect('dbi:Pg:dbname=postgres;host=' . $ENV{PGHOST}, 'probe', undef,
                               { AutoCommit => 1, RaiseError => 1, PrintError => 0 });
my $kind = shift;
my $dbh = $db->storage->dbh;
$dbh->do("SET enable_bitmapscan=off; SET enable_indexscan=off; SET synchronize_seqscans=off;
          SET statement_timeout='15s'; SET deadlock_timeout='100ms'");
my $all = $db->resultset('Builds');
my $rows = $kind eq 'one' ? $all->search_rs({id => 1})
         : $kind eq 'eval' ? $db->resultset('JobsetEvals')->find(10)->builds->search_rs({})
         : $kind eq 'admin' ? $all->search_rs({id => {-in => \ "select id from Builds where id in
             ((select id from Builds where finished = 0) except (select build from JobsetEvalMembers
              where eval in (select max(id) from JobsetEvals where hasNewBuilds = 1 group by jobset_id)))"}})
         : die 'unexpected caller';
$| = 1;
print $dbh->selectrow_array('SELECT pg_backend_pid()'), "\n";
print cancelBuilds($db, $rows), "\n";
'''


def cancellations(env, draft):
    query(env, """INSERT INTO jobsetevals(id,jobset_id,timestamp,checkouttime,evaltime,hasnewbuilds,hash)
                VALUES(10,1,0,0,0,1,'a'),(11,1,0,0,0,1,'b')""")
    for version, root in [('old', Path('.')), ('draft', draft)]:
        for caller in ('one', 'eval', 'admin'):
            for status in (0, 1):
                cancel_cut(env, root, version, caller, status)
            if caller != 'one':
                cancel_cut(env, root, version, caller, None)


def cancel_cut(env, root, version, caller, status):
    bulk = status is None
    query(env, """DELETE FROM builds;
        INSERT INTO builds(id,finished,timestamp,jobset_id,job,drvpath,system)
        VALUES(2,0,1,1,'b','a','test'),(1,0,1,1,'a','a','test'),(3,0,1,1,'c','a','test');
        INSERT INTO jobsetevalmembers(eval,build,isnew) VALUES(10,1,1),(10,2,1),(11,3,1)""")
    if not bulk:
        query(env, 'DELETE FROM builds WHERE id=2')
    # Only the patched helper is taken from the temporary Perl tree. The
    # schema and other modules always come from the matching fork sources.
    libs = [str(root / 'subprojects/hydra/lib'), 'subprojects/hydra/lib', os.environ['PERL5LIB']]
    local = dict(env, HYDRA_DATA=env['HOME'], PERL5LIB=os.pathsep.join(libs))
    prepare, first, second = completion(status == 1)
    with client(env, 'finish') as runner:
        gate = 'DO $$ BEGIN PERFORM id FROM builds WHERE id=1 FOR NO KEY UPDATE; END $$;'
        aid = begin(runner, prepare + (gate if bulk else first))
        with subprocess.Popen(['perl', '-e', CANCEL, caller], env=local, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as web:
            try:
                if not select([web.stdout], [], [], 20)[0]:
                    raise TimeoutError('missing DBIx PID')
                line = web.stdout.readline()
                if not line:
                    raise RuntimeError(web.communicate(timeout=10)[1])
                wait_for(env, aid, int(line))
                if bulk:
                    free = query(env, 'SELECT id FROM builds WHERE id=2 FOR NO KEY UPDATE SKIP LOCKED')
                    assert free == ('2' if version == 'draft' else '')
                send(runner, (second if bulk else '') + ' COMMIT;')
                lost = outcome(runner)
                reply, error = web.communicate(timeout=22)
            finally:
                if web.poll() is None:
                    web.kill()
    if web.returncode:
        assert web.returncode > 0 and 'deadlock detected' in error, error
    assert int(lost) + int(bool(web.returncode)) == int(bulk and version == 'old')
    actual = [(key, done, code) for key, _, done, code in state(env)]
    assert actual[-1] == (3, 0, None)
    if bulk:
        expected = [(1, 0 if web.returncode else 1, None if web.returncode else 4),
                    (2, 1, 4 if lost else 0)]
        assert actual[:-1] == expected, actual
        if not web.returncode:
            assert int(reply) == (2 if lost else 1)
        print('R1 bulk', version, caller, 'deadlock' if lost or web.returncode else 'wait only')
    else:
        expected = 4 if version == 'old' and caller == 'eval' else status
        assert actual[:-1] == [(1, 1, expected)], actual
        assert int(reply) == int(version == 'old')
        print('R7', version, caller, 'committed', status, 'reported', int(reply), 'stored', expected)


@contextlib.contextmanager
def drafts():
    # These preimages match the upstream pin. No network, Git worktree, live DB
    # or write to the original tree. Apply every patch, including the SQLx cache.
    parent = Path('.lake/tmp').resolve()
    patch_dir = Path('docs/plans/upstream-postgres').resolve()
    with tempfile.TemporaryDirectory(dir=parent, prefix='draft-') as scratch:
        root = Path(scratch)
        for path in ['crates/db/src/connection/builds.rs', 'crates/db/src/connection/steps.rs',
                     'hydra-evaluator/src/queries.rs', 'hydra-queue-runner/src/state/mod.rs',
                     'hydra/lib/Hydra/Helper/Nix.pm']:
            source = Path('subprojects') / path
            (root / source).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, root / source)
        shutil.copytree('.sqlx', root / '.sqlx')
        # Ignore enclosing repositories and user configuration.
        for name in ['01-finish', '02-current', '03-phase', '04-pool', '05-cancel']:
            subprocess.run(['git', 'apply', '--whitespace=error', patch_dir / (name + '.patch')],
                           cwd=root, check=True, timeout=30,
                           env=dict(PATH=os.environ['PATH'], HOME=scratch, GIT_CONFIG_NOSYSTEM='1',
                                    GIT_CEILING_DIRECTORIES=str(parent)))
        assert (root / 'subprojects/hydra/lib/Hydra/Helper/Nix.pm').read_bytes() != Path(
            'subprojects/hydra/lib/Hydra/Helper/Nix.pm').read_bytes()
        yield root


def main():
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--draft', action='store_true', help='compare proposed upstream SQL')
    parser.add_argument('--web', action='store_true', help='include the legacy DBIx helper (implies --draft)')
    args = parser.parse_args()
    with cluster() as env, (drafts() if args.draft or args.web else contextlib.nullcontext()) as draft:
        print(query(env, 'SHOW server_version'))
        subprocess.run([*PSQL, '-f', 'subprojects/hydra/sql/hydra.sql'], env=env, check=True,
                       stdout=subprocess.DEVNULL, timeout=30)
        query(env, """INSERT INTO Users(userName,emailAddress,password) VALUES('local','a@example.invalid','unused');
            INSERT INTO Projects(name,displayName,owner) VALUES('p','p','local');
            INSERT INTO Jobsets(name,project,emailOverride,nixExprInput,nixExprPath) VALUES('q','p','','x','x');
            INSERT INTO Builds(finished,timestamp,jobset_id,job,drvpath,system) VALUES (0,1,1,'a','a','test')""")
        progress(env)
        if draft:
            progress(env, draft)
        for failure in (False, True):
            for case in ('R1', 'R2', 'R4'):
                for ordered in (True, False):
                    schedule(env, case, failure, ordered)
                if draft:
                    schedule(env, case, failure, True, draft=draft)
                    if case == 'R2':
                        schedule(env, case, failure, False, flag=0)
                        schedule(env, case, failure, True, draft=draft, flag=0)
        schedule(env, 'R4', True, False, propagated=True)
        repoint_first(env, False, draft)
        repoint_first(env, True, draft)
        if args.web:
            cancellations(env, draft)


if __name__ == '__main__':
    main()
