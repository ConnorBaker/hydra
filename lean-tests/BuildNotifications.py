"""Recover a terminal build from SQLite after the completion reply is lost."""

from contextlib import ExitStack, closing
import json
import os
from pathlib import Path
import runpy
import shlex
import socket
import sqlite3
import subprocess
import sys


def fixture(helpers, gateway, evaluator, sqlite, nix, nix_store, bash, system, directory):
    common = runpy.run_path(helpers)
    stop, wait_for, allocate_port = common["stop"], common["wait_for"], common["allocate_port"]
    work = Path(directory).resolve(strict=True)
    root = work / "store"
    store = f"local?store={root}&state={work / 'state'}&log={work / 'log'}"
    env = os.environ | {
        "HYDRA_WEB_SQLITE": sqlite,
        "NIX_CONF_DIR": str(work / "nix-conf"), "NIX_USER_CONF_FILES": "",
        "NIX_CONFIG": ("experimental-features = nix-command\nplugin-files =\nbuilders =\n"
                       "max-jobs = 1\nbuild-users-group =\nsandbox = false\nsubstitute = false\n"),
    }

    def tool(*args):
        return subprocess.check_output(args, env=env, timeout=15, text=True).strip()

    source = work / "job.nix"
    source.write_text(f"""
      derivation {{
        name = "hydra-build-notification";
        system = {json.dumps(system)};
        builder = {json.dumps(bash)};
        args = [ "-c" "printf realized > $out" ];
      }}
    """)
    drv = tool(Path(nix).with_name("nix-instantiate"), "--store", store, source)
    output = tool(nix_store, "--store", store, "--query", "--outputs", drv)
    report = {"attrPath": ["job"], "drvPath": drv, "outputs": {"out": output}}
    producer = work / "report-producer"
    producer.write_text(f"#!{bash}\nprintf '%s\\n' {shlex.quote(json.dumps(report))}\n")
    producer.chmod(0o700)

    # The first run loses the write before commit. The second loses only
    # the reply. Both realize the same output, but only one owes a notice.
    pending = work / "pending"
    lost = work / "lost"
    wrapper = work / "sqlite"
    wrapper.write_text(f"""#!{bash}
set -eu
if [[ "$*" == *"UPDATE hydra_authorized_requests SET state"* ]]; then
  if [[ "$*" == *"request_id = '0'"* ]]; then
    printf pending > {shlex.quote(str(pending))}
    exit 1
  fi
  result=$({shlex.quote(sqlite)} "$@")
  if [[ "$result" == committed ]]; then
    printf lost > {shlex.quote(str(lost))}
    exit 1
  fi
  printf '%s\\n' "$result"
else
  exec {shlex.quote(sqlite)} "$@"
fi
""")
    wrapper.chmod(0o700)
    database = work / "gateway.sqlite"
    evaluation = allocate_port()
    config = {
        "tools": {"iets": str(producer), "nix": nix, "nixStore": nix_store,
                  "store": store, "storeDir": str(root)},
        "jobsets": [{"project": "demo", "name": "native", "source": str(source),
                     "selections": [{"name": ["job"], "output": "out"}]}],
        "remote": {
            "registry": {"backend": "sqlite", "database": str(database), "executable": str(wrapper)},
            "evaluator": {"authority": "fixture", "host": "127.0.0.1", "port": evaluation, "iets": str(producer)},
            "profiles": [{"project": "demo", "jobset": "native", "profile": "jobs"}],
        },
    }

    def rows(path, sql):
        with closing(sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)) as db:
            return db.execute(sql).fetchall()

    with ExitStack() as stack:
        def start(name, program=gateway, settings=config, port=None):
            file = work / f"{name}.json"
            file.write_text(json.dumps(settings))
            port = port or allocate_port()
            address = str(port) if program == gateway else f"127.0.0.1:{port}"
            log = work / f"{name}.log"
            with log.open("w") as writer:
                process = subprocess.Popen([program, file, address], env=env, stdout=writer, stderr=subprocess.STDOUT)
            stack.callback(stop, process)

            def ready():
                if process.poll() is not None:
                    raise RuntimeError(log.read_text())
                with socket.create_connection(("127.0.0.1", port), timeout=0.2):
                    return True

            wait_for(ready, name)
            return port, process

        _, listener = start("evaluator", evaluator, {
            "sqlite": sqlite, "iets": str(producer), "journal": str(work / "evaluation.sqlite"),
            "profiles": [{"key": "jobs", "source": str(source)}],
        }, evaluation)
        port, initial = start("initial")
        assert common["request"](port, "lost-write")["accepted"]
        wait_for(pending.exists, "completion write cut")
        assert Path(output).read_text() == "realized"
        assert common["request"](port, "lost-reply")["accepted"]
        wait_for(lost.exists, "completion reply cut")
        stop(initial)
        stop(listener)
        decisions = "SELECT request_id, generation, state FROM hydra_authorized_requests ORDER BY request_id"
        expected = [("0", "0", "pending"), ("1", "0", "succeeded")]
        assert rows(database, decisions) == expected

        # Introduce the opt-in only on a replacement. No producer or fresh
        # trigger can provide the decision to the notification loop.
        def provision(path):
            identity = tool(gateway, "--provision-notifications", path)
            with closing(sqlite3.connect(path)) as db:
                db.executescript("""
                    CREATE TABLE admissions(id BLOB);
                    CREATE TRIGGER deposit AFTER INSERT ON hydra_notifications
                      BEGIN INSERT INTO admissions VALUES(NEW.id); END;
                """)
            return {"database": str(path), "identity": identity}

        sender, left, right = (work / name for name in ("sender", "left", "right"))
        a = {"name": "A", "generation": 1}
        b = {"name": "B", "generation": 2}
        publisher, first_inbox, second_inbox = map(provision, (sender, left, right))
        assert len({j["identity"] for j in (publisher, first_inbox, second_inbox)}) == 3
        config["remote"]["notifications"] = {
            "sender": publisher,
            "subscribers": [a | {"inbox": first_inbox}, b | {"inbox": second_inbox}],
        }

        def journal(path):
            return [tuple(json.loads(v) if v is not None else None for v in row)
                    for row in rows(path, "SELECT id, destination, payload, receipt FROM hydra_notifications")]

        def sent():
            return sorted(journal(sender), key=lambda row: row[1]["name"])

        def receipts():
            return rows(sender, "SELECT count(receipt) FROM hydra_notifications")[0][0]

        offline = left.rename(work / "offline")
        _, partial = start("partial")
        wait_for(lambda: receipts() == 1 and len(journal(sender)) == 2, "independent receipt")
        stop(partial)
        assert not left.exists() and not journal(offline)
        first, second = sent()
        (history,), = rows(database, "SELECT lower(hex(history)) FROM hydra_web_notifications WHERE singleton = 1")
        event, destination = first[0]
        assert destination == a and len(bytes.fromhex(event["history"])) == 32
        assert event == {
            "history": history, "kind": "build-decision", "project": "demo", "jobset": "native",
            "invocation": 2, "attempt": 0, "request": 1, "generation": 0,
        }
        payload = {"job": ["job"], "output": "out", "decision": "success"}

        def entry(subscriber, acknowledged=False):
            key = [event, subscriber]
            receipt = [key, [subscriber, payload]] if acknowledged else None
            return key, subscriber, payload, receipt

        assert first == entry(a) and second == entry(b, True)
        assert journal(right) == [entry(b)]

        # Stop between inbox admission and the corresponding sender write.
        # The next gateway must confirm the same admission after replay.
        offline.rename(left)
        with closing(sqlite3.connect(sender)) as db:
            db.execute("""CREATE TRIGGER cut BEFORE UPDATE OF receipt ON hydra_notifications
                          BEGIN SELECT RAISE(ABORT, 'sender interrupted'); END""")
        config["remote"]["notifications"]["wakeOnChange"] = True
        _, interrupted = start("interrupted")
        wait_for(lambda: journal(left) == [entry(a)], "left inbox deposit")
        wait_for(lambda: "sender interrupted" in (work / "interrupted.log").read_text(),
                 "sender write refused")
        stop(interrupted)
        assert sent() == [first, second]
        with closing(sqlite3.connect(sender)) as db:
            db.execute("DROP TRIGGER cut")
        # The subscriber file returns without a new sender write. The regular
        # poll must recover the original occurrence without a new decision.
        left.rename(offline)
        _, replacement = start("replacement")
        wait_for(lambda: "notifications: A:" in (work / "replacement.log").read_text(),
                 "unavailable subscriber")
        assert sent() == [first, second] and not left.exists()
        offline.rename(left)
        wait_for(lambda: receipts() == 2, "recovered sender receipt")
        stop(replacement)
        assert sent() == [entry(a, True), second]
        assert rows(database, decisions) == expected
        for path, subscriber in [(left, a), (right, b)]:
            assert journal(path) == [entry(subscriber)], "inbox admission must leave downstream work pending"
            assert rows(path, "SELECT count(*) FROM admissions") == [(1,)]
        assert rows(sender, "SELECT count(*) FROM admissions") == [(2,)]

        # Keep the roster and request numbers identical. Only one completion
        # read crosses to a different publisher, between two reads of ours.
        foreign = work / "foreign.sqlite"
        remote = config["remote"]
        remote["notifications"]["wakeOnChange"] = False
        alternate = remote["registry"] | {"database": str(foreign), "executable": sqlite}
        _, other = start("foreign", settings=config | {"remote": remote | {"registry": alternate}})
        stop(other)
        namespace = "SELECT history, binding FROM hydra_web_notifications"
        (ours, binding), = rows(database, namespace)
        (theirs, same), = rows(foreign, namespace)
        assert ours != theirs and binding == same
        with closing(sqlite3.connect(foreign)) as db, db:
            db.execute("""INSERT INTO hydra_authorized_requests(request_id, generation, state, assignment)
                          VALUES ('0', '0', 'succeeded', '0')""")

        assert rows(foreign, decisions) == [("0", "0", "succeeded")]

        redirect = work / "redirect"
        redirect.write_text(f"""#!{bash}
set -eu
original={shlex.quote(str(database))}
other={shlex.quote(str(foreign))}
target="SELECT state FROM hydra_authorized_requests WHERE request_id = '0'"
if [[ "$*" == *"$target"* ]]; then
  exec {shlex.quote(sqlite)} "${{@/"$original"/"$other"}}"
elif [[ " $* " == *" -readonly "* ]]; then
  sql=
  IFS= read -r -d '' sql || :
  if [[ "$sql" == *"$target"* ]]; then
    exec {shlex.quote(sqlite)} "${{@/"$original"/"$other"}}" <<< "$sql"
  fi
  exec {shlex.quote(sqlite)} "$@" <<< "$sql"
fi
exec {shlex.quote(sqlite)} "$@"
""")
        redirect.chmod(0o700)
        remote["registry"]["executable"] = str(redirect)
        _, switched = start("switched")
        log = work / "switched.log"
        wait_for(lambda: "notification_source" in log.read_text() or len(sent()) > 2, "foreign completion read")
        stop(switched)
        assert sent() == [entry(a, True), second], sent()
        assert "notification_source" in log.read_text()
        assert journal(left) == [entry(a)] and journal(right) == [entry(b)]
        assert rows(database, decisions) == expected

        # The real decision must still be able to take the same key.
        with closing(sqlite3.connect(database)) as db, db:
            assert db.execute("""UPDATE hydra_authorized_requests SET state = 'failed'
                                 WHERE request_id = '0' AND generation = '0'
                                   AND state = 'pending' AND assignment = '0'""").rowcount == 1
        assert rows(database, decisions) == [("0", "0", "failed"), expected[1]]
        remote["registry"]["executable"] = sqlite
        # Interrupt projection before A has a sender entry for request 0.
        # B can finish, leaving no pending rows even though A is still owed.
        with closing(sqlite3.connect(sender)) as db:
            db.execute("""CREATE TRIGGER missing BEFORE INSERT ON hydra_notifications
                          WHEN json_extract(CAST(NEW.destination AS TEXT), '$.name') = 'A'
                            AND json_extract(CAST(NEW.id AS TEXT), '$[0].request') = 0
                          BEGIN SELECT RAISE(ABORT, 'projection interrupted'); END""")
        _, split = start("split")
        wait_for(lambda: receipts() == 3 and "projection interrupted" in (work / "split.log").read_text(),
                 "partial projection")
        stop(split)
        assert len(sent()) == receipts() == 3
        assert journal(left) == [entry(a)] and len(journal(right)) == 2
        with closing(sqlite3.connect(sender)) as db:
            db.execute("DROP TRIGGER missing")

        remote["notifications"]["wakeOnChange"] = True
        _, restored = start("restored")
        wait_for(lambda: receipts() == 4, "real decision after source recovery")
        stop(restored)
        event = event | {"invocation": 1, "request": 0}
        payload = payload | {"decision": "failure"}
        for path, subscriber in [(left, a), (right, b)]:
            assert entry(subscriber, True) in sent()
            assert entry(subscriber) in journal(path)
            assert rows(path, "SELECT count(*) FROM admissions") == [(2,)]


if __name__ == "__main__":
    fixture(*sys.argv[1:])
