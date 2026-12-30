"""Reproduce the SQL schedules in docs/plans/postgres-progress.md, not a live incident.

Run from the repository root inside the Lean shell. Only the private cluster is
used. A fix upstream should change the expected outcomes, not remove the gates.
"""

import contextlib
import json
import os
from pathlib import Path
import re
from select import select
import subprocess
import tempfile


@contextlib.contextmanager
def cluster():
    # No ambient PG*, client startup files, TCP listener or user-supplied DSN.
    parent = Path('.lake/tmp').resolve()
    parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=parent, prefix='locks-') as directory:
        data = Path(directory) / 'data'
        env = dict(PATH=os.environ['PATH'], HOME=directory, LC_ALL='C',
                   PGHOST=str(data), PGDATABASE='postgres', PGUSER='probe', PGCONNECT_TIMEOUT='5')
        subprocess.run(['initdb', '-D', data, '-U', 'probe', '--no-locale', '-E', 'UTF8',
                        '--auth-local=trust', '--auth-host=reject'], check=True, env=env,
                       stdout=subprocess.DEVNULL)
        with (data / 'postgresql.conf').open('a') as conf:
            conf.write("listen_addresses = ''\nunix_socket_directories = '.'\n")
        ctl = ['pg_ctl', '-D', data, '-w', '-t', '30']
        try:
            subprocess.run([*ctl, 'start', '-l', data / 'server.log'], check=True, env=env)
            yield env
        finally:
            if (data / 'postmaster.pid').exists():
                subprocess.run([*ctl, 'stop', '-m', 'immediate'], check=True, env=env)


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
def statement(file, pattern):
    text = (Path('subprojects') / file).read_text()
    sql, = re.findall(pattern, text)
    return sql + ';'


def progress(env):
    update = statement('crates/db/src/connection/steps.rs', r'"(UPDATE buildsteps SET busy = \$1[^"]+)"')
    query(env, "INSERT INTO BuildSteps(build,stepnr,type,drvpath,busy) VALUES(1,1,0,'a',10)")

    def report(value):
        return query(env, 'PREPARE progress(integer,integer,integer) AS ' + update +
                     f'EXECUTE progress({value},1,1); SELECT busy FROM buildsteps WHERE build=1 AND stepnr=1')

    assert report(30) == '30' and report(20) == '20'
    assert query(env, 'SELECT count(*) FROM pg_stat_activity WHERE cardinality(pg_blocking_pids(pid))>0') == '0'
    query(env, 'UPDATE buildsteps SET status=0,busy=0,stoptime=10 WHERE build=1 AND stepnr=1')
    assert report(20) == '0'
    print('R3: delayed 20 regresses 30 with no blocker; terminal 0 rejects it')


def repoint():
    source = 'hydra-evaluator/src/queries.rs'
    prelock = statement(source, r'"(SELECT id FROM builds WHERE id = ANY\(\$1\) ORDER BY id FOR UPDATE)"')
    reset = statement(source, r'r#"\s*(UPDATE builds\s+SET drvpath = t[.]drv,[^"]+?)"#')
    return ('PREPARE targets(integer[]) AS ' + prelock + 'EXECUTE targets(ARRAY[2,3]);'
            + 'PREPARE reset(integer[],text[]) AS ' + reset + "EXECUTE reset(ARRAY[2,3],ARRAY['new2','new3']);")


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


def schedule(env, case, failure, ordered, *, propagated=False):
    # Delete (not TRUNCATE) so the counter trigger also sees the reset. Insert
    # 2 before 1 to make the otherwise legal reverse scan reproducible for R2.
    query(env, """DELETE FROM builds;
        INSERT INTO builds(id,finished,timestamp,jobset_id,job,drvpath,system)
        VALUES (2,0,1,1,'b','a','test'),(1,0,1,1,'a','a','test')""")
    assert query(env, 'SELECT count FROM nrbuilds') == '0'
    prepare, first, second = completion(failure)
    # PERFORM consumes the entire ordered selection before the first mutation.
    lock = 'DO $$ BEGIN PERFORM id FROM builds WHERE id IN (1,2) ORDER BY id FOR NO KEY UPDATE; END $$;'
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
        other = 'PREPARE touch(integer,integer[]) AS ' + update
        flags = 'SET enable_indexscan=off; SET enable_bitmapscan=off; SET synchronize_seqscans=off;'
        execute = 'EXECUTE touch(1,ARRAY[1,2]);'
        plan = query(env, flags + other + 'EXPLAIN (FORMAT JSON) ' + execute)
        assert json.loads(plan)[0]['Plan']['Plans'][0]['Node Type'] == 'Seq Scan'
        assert query(env, 'SELECT id FROM builds ORDER BY ctid') == '2\n1'
        other = flags + other + (lock if ordered else '') + execute
    with client(env, 'finish') as a, client(env, case) as b:
        aid = begin(a, prepare + first)
        bid = begin(b, '')
        send(b, other + 'COMMIT;')
        # Observe the first wait before allowing A to request the second row.
        # This is a database barrier, not a sleep-based guess about the plan.
        query(env, f"""SET statement_timeout='10s'; DO $$ BEGIN
            WHILE NOT {aid}=ANY(pg_blocking_pids({bid})) LOOP PERFORM pg_sleep(0.01); END LOOP;
            END $$;""")
        send(a, second + 'COMMIT;')
        aborted_a, aborted_b = outcome(a), outcome(b)
        assert aborted_a + aborted_b == int(not ordered and not propagated)
    pairing = 'FK insertion' if propagated else 'ordered' if ordered else 'original SQL'
    victim = '40P01 in finish' if aborted_a else '40P01 in peer' if aborted_b else 'wait only'
    print(case, 'failure suffix' if failure else 'success', pairing, victim, end='; ')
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
        assert query(env, 'SELECT count(*) FROM builds WHERE iscurrent=1') == '2'
    assert state(env) == [finished, [2, 'a', 1, 4 if case == 'R1' and aborted_a else code]]
    replay = 'finish' if aborted_a else 'current flags' if aborted_b and case == 'R2' else 'none'
    print('replay:', replay, 'finished=2')


def repoint_first(env):
    # Independent guard test: completion captured for 'a' arrives after a
    # committed repoint. Row ordering alone cannot identify the derivation.
    query(env, "UPDATE builds SET drvpath='a',finished=0,buildstatus=NULL WHERE id=2;")
    prepare, _, second = completion(False)
    query(env, repoint())
    assert state(env)[1] == [2, 'new2', 0, None]
    guarded = prepare.removesuffix(';') + " AND drvpath = 'a';"
    query(env, guarded + second)
    assert state(env)[1] == [2, 'new2', 0, None]
    query(env, prepare + second)
    assert state(env)[1] == [2, 'new2', 1, 0]
    print('R5: old finish by ID marks new2 successful; old-path guard refused')


def main():
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    with cluster() as env:
        print(query(env, 'SHOW server_version'))
        subprocess.run([*PSQL, '-f', 'subprojects/hydra/sql/hydra.sql'], env=env, check=True,
                       stdout=subprocess.DEVNULL, timeout=30)
        query(env, """INSERT INTO Users(userName,emailAddress,password) VALUES('local','a@example.invalid','unused');
            INSERT INTO Projects(name,displayName,owner) VALUES('p','p','local');
            INSERT INTO Jobsets(name,project,emailOverride,nixExprInput,nixExprPath) VALUES('q','p','','x','x');
            INSERT INTO Builds(finished,timestamp,jobset_id,job,drvpath,system) VALUES (0,1,1,'a','a','test')""")
        progress(env)
        for failure in (False, True):
            for case in ('R1', 'R2', 'R4'):
                for ordered in (True, False):
                    schedule(env, case, failure, ordered)
        schedule(env, 'R4', True, False, propagated=True)
        repoint_first(env)


if __name__ == '__main__':
    main()
