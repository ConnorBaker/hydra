import contextlib
import errno
import json
import os
from pathlib import Path
import signal
import socket
import subprocess
import sys
import time
from urllib.request import Request, urlopen


def release(gate):
    fd = os.open(gate, os.O_WRONLY | os.O_NONBLOCK)
    try:
        os.write(fd, b"release\n")
    finally:
        os.close(fd)


def unblock(gate):
    def ready():
        try:
            release(gate)
            return True
        except OSError as cause:
            if cause.errno == errno.ENXIO:
                return False
            raise

    await_observation(ready, f"producer gate {gate.name}")


def await_observation(check, label, timeout=14):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if check():
            return
        time.sleep(0.1)
    raise RuntimeError(f"fixture timed out: {label}")


def await_server(process, port):
    def listening():
        if process.poll() is not None:
            raise RuntimeError("fixture service exited before listening")
        try:
            with socket.create_connection(("127.0.0.1", port), timeout=0.25):
                return True
        except OSError:
            return False

    await_observation(listening, "service listener")


def allocate_port():
    with socket.socket() as address:
        address.bind(("127.0.0.1", 0))
        return address.getsockname()[1]


def stop(process):
    if process.poll() is not None:
        return
    process.terminate()
    try:
        process.wait(timeout=3)
    except subprocess.TimeoutExpired:
        process.kill()
        process.wait(timeout=3)


def gateway_scenario(gateway, work, evaluator_port, sqlite, producer, launches):
    config = work / "gateway.json"
    names = ["first", "second"]
    settings = {
        "tools": {"iets": str(producer), "nix": str(producer), "nixStore": str(producer),
                  "store": "daemon", "storeDir": "/nix/store"},
        "jobsets": [{"project": "demo", "name": name, "enabled": True, "source": name,
                     "evaluationArgs": [], "selections": [{"name": ["unselected"], "output": "out"}]}
                    for name in names],
        "remote": {"evaluator": {"authority": "fixture-evaluator-journal", "host": "127.0.0.1",
                                  "port": evaluator_port, "iets": str(producer)},
                   "profiles": [{"project": "demo", "jobset": name, "profile": name} for name in names],
                   "registry": {"backend": "sqlite", "database": str(work / "gateway.sqlite"),
                                "executable": sqlite},
                   "evaluationAdmission": {"pool": "shared", "slots": 1}},
    }
    config.write_text(json.dumps(settings))
    processes = []

    def launch(label):
        port = allocate_port()
        with (work / f"{label}.log").open("w") as log:
            process = subprocess.Popen([gateway, config, str(port)], stdout=log, stderr=subprocess.STDOUT)
        processes.append(process)
        await_server(process, port)
        return port, process

    def request(port, name, token=None):
        url = f"http://127.0.0.1:{port}/api/v1/jobsets/demo/{name}"
        data = None if token is None else json.dumps({"triggerId": token, "force": False}).encode()
        if data is not None:
            url += "/trigger"
        with urlopen(Request(url, data, {"Content-Type": "application/json"}), timeout=4) as response:
            return json.load(response)

    def started():
        return [line.split()[0] for line in launches.read_text().splitlines()]

    def has_waiting(port):
        run = request(port, "second")["jobset"]["latest"]
        return run and "Waiting for an evaluator slot" in (run.get("message") or "")

    def held():
        return subprocess.check_output(
            [sqlite, "-readonly", "-cmd", ".timeout 2000", work / "gateway.sqlite",
             "SELECT request_id FROM hydra_scoped_reserved_evaluation_grants WHERE slot_held = 1"],
            timeout=3, text=True).splitlines()

    try:
        first, interrupted = launch("gateway-first")
        second, _ = launch("gateway-second")
        request(first, "first", "first-request")
        await_observation(lambda: "first" in started(), "first gated producer")
        request(second, "second", "second-request")
        await_observation(lambda: has_waiting(second), "second gateway observed reservation refusal")
        assert started() == ["ci-fixture", "first"], "the second gateway overbooked the evaluator"
        interrupted.kill()
        interrupted.wait(timeout=3)
        replacement, _ = launch("gateway-replacement")
        await_observation(lambda: has_waiting(replacement), "cold gateway observed the same charged slot")
        unblock(work / "first")
        await_observation(lambda: "second" in started(), "automatic admission after the first producer exited")
        assert started() == ["ci-fixture", "first", "second"], "controller recovery launched a producer twice"
        incompatible = work / "incompatible.json"
        settings["remote"]["evaluationAdmission"]["slots"] = 2
        incompatible.write_text(json.dumps(settings))
        wrong = subprocess.run([gateway, incompatible, str(allocate_port())], capture_output=True,
                               text=True, timeout=8)
        assert wrong.returncode != 0 and "cannot change its evaluator admission policy" in wrong.stderr, wrong
        unblock(work / "second")
        await_observation(lambda: not held(), "release of each exact producer hold")

        (work / "detach-first").touch()
        failed = request(replacement, "first", "failed-wrapper")
        await_observation((work / "descendant-started").exists, "detached fixture descendant")

        def recorded_failure():
            run = request(replacement, "first")["jobset"]["latest"]
            return run.get("id") == failed["runId"] and run["status"] == "failed" and (
                "Iets exited with code 79" in (run["evaluation"].get("message") or ""))

        await_observation(recorded_failure, "visible exactly attributed failure of the wrapper")
        request(second, "second", "queued-behind-failed-wrapper")
        await_observation(lambda: has_waiting(second), "slot remains charged after a detached wrapper fails")
        assert held() == [str(failed["runId"])], "terminal failure incorrectly settled the grant"
        assert not (work / "descendant-exited").exists(), "detached work exited before observing capacity"
        assert started() == ["ci-fixture", "first", "second", "first"], "capacity allowed a second producer"
        unblock(work / "detached")
        await_observation((work / "descendant-exited").exists, "cleanup of the detached fixture descendant")
    finally:
        for name in [*names, "detached"]:
            with contextlib.suppress(OSError):
                release(work / name)
        for process in processes:
            stop(process)

    print("two gateways share producer capacity and preserve a failed wrapper's charged hold")


def shard_scripts(work, sqlite):
    def script(name, program):
        target = work / name
        target.write_text(f"#!{sys.executable}\n" + program)
        target.chmod(0o700)
        return str(target)

    producer = script("gated-iets", f"""import fcntl, sys, time
from pathlib import Path
work = Path({str(work)!r})
chunk = sys.argv[sys.argv.index('--chunk') + 1]
with (work / 'launches').open('a+') as log:
    fcntl.flock(log, fcntl.LOCK_EX)
    log.seek(0)
    ordinal = len(log.readlines()) + 1
    print(chunk, file=log, flush=True)
deadline = time.monotonic() + 55
while not (work / f'release-{{ordinal}}').exists():
    if time.monotonic() >= deadline:
        raise SystemExit('producer gate did not open')
    time.sleep(0.05)
""")
    prefix = "web-shard.terminal.".encode().hex()
    paused_sqlite = script("sqlite-cut", f"""import os, sys, time
from pathlib import Path
work = Path({str(work)!r})
if (work / 'arm-cut').exists() and {prefix!r} in sys.argv[-1]:
    (work / 'before-child-settlement').touch()
    while (work / 'arm-cut').exists():
        time.sleep(0.05)
os.execv({sqlite!r}, [{sqlite!r}, *sys.argv[1:]])
""")
    return producer, paused_sqlite, prefix


def sharded_scenario(gateway, evaluator, work, sqlite):
    work.mkdir()
    source = "/nix/store/00000000000000000000000000000000-quota-input"
    context = "two gated producers"
    launches = work / "launches"
    database = work / "gateway.sqlite"
    armed = work / "arm-cut"
    cut = work / "before-child-settlement"
    producer, paused_sqlite, prefix = shard_scripts(work, sqlite)

    def read(sql):
        result = subprocess.run([sqlite, "-readonly", "-cmd", ".timeout 2000", database, sql], timeout=3,
                                capture_output=True, text=True)
        return result.stdout.strip() if result.returncode == 0 else None

    def physical_starts():
        return launches.read_text().splitlines() if launches.exists() else []

    workers = [{"authority": f"journal-{chunk}", "host": "127.0.0.1", "port": allocate_port(),
                "originStore": "daemon", "profile": f"chunk-{chunk}"} for chunk in range(2)]
    processes = []

    def launch(program, settings, address, label, port):
        config = work / f"{label}.json"
        config.write_text(json.dumps(settings))
        with (work / f"{label}.log").open("w") as log:
            process = subprocess.Popen([program, config, str(address)], stdout=log, stderr=subprocess.STDOUT,
                                       start_new_session=True)
        processes.append(process)
        await_server(process, port)
        return process

    names = ["one", "two"]
    plan = {"snapshot": source, "context": context, "iets": producer,
            "depth": 1, "parallelism": 2, "workers": workers}
    gateway_config = {
        "tools": {"iets": producer, "nix": producer, "nixStore": producer, "store": "daemon",
                  "storeDir": "/nix/store"},
        "jobsets": [{"project": "sharded", "name": name, "enabled": True, "source": source, "evaluationArgs": [],
                     "selections": [{"name": ["required"], "output": "out"}]} for name in names],
        "remote": {"shards": [{"project": "sharded", "jobset": name, "plan": plan} for name in names],
                   "evaluationAdmission": {"pool": "remote-producers", "slots": 1},
                   "registry": {"backend": "sqlite", "database": str(database), "executable": paused_sqlite}},
    }

    def request(name, token=None):
        url = f"http://127.0.0.1:{gateway_port}/api/v1/jobsets/sharded/{name}"
        data = None if token is None else json.dumps({"triggerId": token, "force": False}).encode()
        if data is not None:
            url += "/trigger"
        with urlopen(Request(url, data, {"Content-Type": "application/json"}), timeout=4) as response:
            return json.load(response)

    try:
        for chunk, worker in enumerate(workers):
            profile = {
                "key": worker["profile"], "source": source,
                "evaluationArgs": ["--pure-eval", "--option", "allow-import-from-derivation", "false",
                                   "--max-jobs", "0", "--chunks", "2", "--chunk", str(chunk), "--chunk-depth", "1"],
                "bindingDescriptor": {"version": 2, "snapshot": list(source.encode()),
                                      "context": list(context.encode()), "authority": worker["authority"],
                                      "originStore": worker["originStore"], "chunk": chunk, "count": 2, "depth": 1},
            }
            launch(evaluator, {"iets": producer, "sqlite": sqlite, "profiles": [profile],
                   "journal": str(work / f"journal-{chunk}.sqlite")},
                   f"127.0.0.1:{worker['port']}", f"evaluator-{chunk}", worker["port"])
        gateway_port = allocate_port()
        original = launch(gateway, gateway_config, gateway_port, "original", gateway_port)
        first = request("one", "first")
        await_observation(lambda: len(physical_starts()) == 1, "first sharded producer")
        second = request("two", "second")
        assert first["runId"] != second["runId"], (first, second)
        requests = "hydra_scoped_reserved_evaluation_requests"
        grants = "hydra_scoped_reserved_evaluation_grants"
        await_observation(lambda: read(f"SELECT count(*) FROM {requests}") == "4",
                          "capacity competition across both retained jobsets")
        assert len(physical_starts()) == 1, "the one-slot pool overbooked a physical shard"
        armed.touch()
        (work / "release-1").touch()
        await_observation(cut.exists, "cut after shard hold release and before child settlement")
        invocation = first["runId"]
        child = 1 + int(physical_starts()[0])
        assert read(f"SELECT slot_held FROM {grants} WHERE request_id = '{invocation}' "
                    f"AND generation = '{child}'") == "0"
        assert read("SELECT count(*) FROM hydra_shard_receipts WHERE "
                    f"lower(hex(operation)) LIKE '{prefix}%'") == "0"
        os.killpg(original.pid, signal.SIGKILL)
        original.wait(timeout=3)
        armed.unlink()
        launch(gateway, gateway_config, gateway_port, "replacement", gateway_port)
        for ordinal in range(2, 5):
            await_observation(lambda: len(physical_starts()) >= ordinal, f"producer {ordinal} after restart")
            assert len(physical_starts()) == ordinal, "multiple gated producers consumed the same capacity"
            assert read(f"SELECT count(*) FROM {grants} WHERE slot_held = 1") == "1"
            (work / f"release-{ordinal}").touch()
        await_observation(lambda: all(request(name)["jobset"]["latest"]["evaluation"]["status"] == "failed"
                                      for name in names), "both parents account for their missing selected job")
        assert read(f"SELECT count(*) FROM {grants} WHERE slot_held = 1") == "0"
        assert sorted(physical_starts()) == ["0", "0", "1", "1"], "recovery relaunched one producer"
    finally:
        armed.unlink(missing_ok=True)
        for ordinal in range(1, 5):
            (work / f"release-{ordinal}").touch()
        for process in reversed(processes):
            stop(process)

    print("sharded evaluation quota, cross-jobset identities, and release-before-settlement recovery passed")


def main(lean, test, evaluator, sqlite, bash, location, gateway=None):
    work = Path(location).resolve(strict=True)
    gate = work / "ci-fixture"
    named_gate = work / "named-fixture"
    launches = work / "launches"
    for name in ("ci-fixture", "named-fixture", "first", "second", "detached"):
        os.mkfifo(work / name)
    producer = work / "producer"
    producer.write_text(
        f"#!{bash}\n"
        'source=${!#}\n'
        'if [[ $source == detached ]]; then\n'
        '  exec 3<> "$HYDRA_FIXTURE_GATES/detached"\n'
        '  : > "$HYDRA_FIXTURE_GATES/descendant-started"\n'
        '  IFS= read -r -t 45 _ <&3\n'
        '  : > "$HYDRA_FIXTURE_GATES/descendant-exited"\n'
        '  exit 0\n'
        'fi\n'
        'printf "%s %s\\n" "$source" "$$" >> "$HYDRA_FIXTURE_LAUNCHES"\n'
        'printf "%s\\n" \'{"attrPath":["ready"],"drvPath":"ready.drv","outputs":{"out":null}}\'\n'
        'if [[ $source == first && -e "$HYDRA_FIXTURE_GATES/detach-first" ]]; then\n'
        '  "$0" detached </dev/null >/dev/null 2>&1 &\n'
        '  exit 79\n'
        'fi\n'
        'exec 3<> "$HYDRA_FIXTURE_GATES/$source"\n'
        'IFS= read -r -t 45 _ <&3\n'
    )
    producer.chmod(0o700)
    config = work / "evaluator.json"
    config.write_text(json.dumps({
        "sqlite": sqlite,
        "iets": str(producer),
        "journal": str(work / "reports.sqlite"),
        "profiles": [{"key": "pinned", "source": "ci-fixture"},
                     {"key": "named", "source": "named-fixture"},
                     {"key": "first", "source": "first"}, {"key": "second", "source": "second"}],
    }))
    port = allocate_port()
    env = os.environ | {"HYDRA_FIXTURE_GATES": str(work), "HYDRA_FIXTURE_LAUNCHES": str(launches)}
    with (work / "evaluator.log").open("w") as log:
        process = subprocess.Popen([evaluator, config, f"127.0.0.1:{port}"], stdout=log,
                                   stderr=subprocess.STDOUT, env=env)

        def phase(name):
            subprocess.run([lean, "-DwarningAsError=true", "--run", test, name, sqlite,
                            str(work), str(port), str(producer)], check=True, timeout=30)

        try:
            await_server(process, port)
            phase("start")
            phase("reopen")
            unblock(gate)
            phase("settle")
            phase("replace")
            assert len(launches.read_text().splitlines()) == 1, "Start ran the producer more than once"
            if gateway is not None:
                gateway_scenario(gateway, work, port, sqlite, producer, launches)
                sharded_scenario(gateway, evaluator, work / "sharded", sqlite)
            phase("named-start")
            phase("named-reopen")
            unblock(named_gate)
            phase("named-settle")
            started = [line.split()[0] for line in launches.read_text().splitlines()]
            assert started.count("named-fixture") == 1, "named capacity recovery started a second producer"
        finally:
            for producer_gate in (gate, named_gate):
                with contextlib.suppress(OSError):
                    release(producer_gate)
            stop(process)

    print("scalar and named remote evaluation grants, report delivery, quiescence, and exact recovery passed")


if __name__ == "__main__":
    main(*sys.argv[1:])
