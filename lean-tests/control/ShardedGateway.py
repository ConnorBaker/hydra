"""Exercise a durable HTTP jobset with two real Iets RPC services."""

from contextlib import ExitStack, closing
import json
import os
from pathlib import Path
import socket
import sqlite3
import subprocess
import sys
import tempfile
import time
import urllib.request


def wait_for(observe, description, seconds=30):
    deadline = time.monotonic() + seconds
    while time.monotonic() < deadline:
        try:
            if result := observe():
                return result
        except (OSError, KeyError, TypeError):
            pass
        time.sleep(0.15)
    raise AssertionError(description)


def query(port, token=None, *, suffix=""):
    url = f"http://127.0.0.1:{port}/api/v1/jobsets/probe/shards{suffix}"
    data = None
    if token is not None:
        url += "/trigger"
        data = json.dumps({"force": False, "triggerId": token}).encode()
    request = urllib.request.Request(url, data=data, headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(request, timeout=3) as response:
        return json.load(response)


def stop(process):
    if process.poll() is None:
        process.terminate()
        try:
            process.wait(4)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait(4)


def ports():
    with ExitStack() as sockets:
        reserved = [sockets.enter_context(socket.socket()) for _ in range(3)]
        for candidate in reserved:
            candidate.bind(("127.0.0.1", 0))
        return [candidate.getsockname()[1] for candidate in reserved]


def listening(port):
    with socket.create_connection(("127.0.0.1", port), timeout=1):
        return True


def fixture(gateway, evaluator, iets, sqlite, nix, nix_store, bash, system, mode="ordinary"):
    assert mode in ("ordinary", "mixed", "replacement", "protected"), mode
    protected = mode == "protected"
    mixed = mode == "mixed" or protected
    row_limit = 1000
    work = Path(tempfile.mkdtemp(prefix="hydra-web-shards-", dir=os.environ["TMPDIR"])).resolve()
    print(f"Web shard state {work}", flush=True)
    origin_roots = [work / f"origin-{index}" for index in range(2)]
    origin_stores = [f"local?root={directory}" for directory in origin_roots]
    worker_root = work / "realizer"
    worker_store = f"local?root={worker_root}"
    wrong_store = f"local?root={work / 'empty-default'}"
    gate = work / "release"
    launches = work / "launches"
    environment = os.environ | {
        "NIX_CONFIG": "experimental-features = nix-command\nplugin-files =\nsubstitute = false\nsandbox = false\n",
        "NIX_CONF_DIR": str(work / "nix-conf"),
        "IETS_NIX_FALLBACK": "never",
        "IETS_CACHE": "false",
        "XDG_CACHE_HOME": str(work / "cache"),
        "NIX_USER_CONF_FILES": "",
    }
    secret = subprocess.check_output([nix, "key", "generate-secret", "--key-name", "hydra-shards-fixture"],
                                     env=environment, timeout=10)
    key_file = work / "fixture.key"
    key_file.write_bytes(secret)
    key_file.chmod(0o600)
    public = subprocess.check_output([nix, "key", "convert-secret-to-public"], input=secret,
                                     env=environment, timeout=10).decode().strip()
    environment["NIX_CONFIG"] += f"extra-trusted-public-keys = {public}\n"
    # Gate the schedule of the right producer without changing the fixed
    # source, Iets arguments, or results computed by the pinned evaluator.
    producer = work / "gated-iets"
    producer.write_text(
        f"#!{sys.executable}\n"
        "import os, sys, time\n"
        "from pathlib import Path\n"
        "chunk = sys.argv[sys.argv.index('--chunk') + 1]\n"
        f"with open({str(launches)!r}, 'a') as log:\n"
        "    print(chunk, file=log, flush=True)\n"
        "if chunk == '1':\n"
        "    deadline = time.monotonic() + 65\n"
        f"    while not Path({str(gate)!r}).is_file() and time.monotonic() < deadline:\n"
        "        time.sleep(0.05)\n"
        f"os.execv({iets!r}, [{iets!r}, *sys.argv[1:]])\n"
    )
    producer.chmod(0o700)
    expression = work / "jobs.nix"
    extra_job = '' if mixed else 'left.extra = job "unselected";'
    if protected:
        extra_job = 'right.unrelated = throw "named diagnostic";'
    expression.write_text(f"""let job = label: derivation {{
      name = "hydra-web-shard-" + label;
      system = "{system}";
      builder = builtins.appendContext "{bash}" {{ "{Path(bash).parents[1]}" = {{ path = true; }}; }};
      inherit label;
      args = [ "-c" ''printf '%s' "$label" > "$out"'' ];
    }};
    in {{ left.job = job "left"; right.job = job "right"; {extra_job} }}
    """)
    sources = []
    # The raw evaluator opens its store-resident source through the host
    # filesystem. The origins still have separate DBs and separate objects.
    for origin in ["daemon", *origin_stores]:
        sources.append(subprocess.check_output(
            [nix, "store", "add-file", "--store", origin, expression],
            env=environment, text=True, timeout=30,
        ).strip())
        if origin != "daemon":
            # The VM's pinned input closure may come from the test image
            # without a signature. Trust only this fixture provisioning copy.
            subprocess.run([nix, "copy", "--no-check-sigs", "--from", "daemon", "--to", origin, Path(bash).parents[1]],
                           env=environment, check=True, timeout=30)
            subprocess.run([nix, "store", "sign", "--recursive", "--key-file", key_file, "--store", origin,
                            Path(bash).parents[1]], env=environment, check=True, timeout=30)
    source = sources[0]
    assert all(path == source for path in sources), sources
    left_port, right_port, gateway_port = ports()
    args = ["--workers", "1", "--force-recurse"]
    context = "pinned-iets-and-nix"
    workers = [
        {"authority": f"journal-{i}", "host": "127.0.0.1", "port": port,
         "originStore": origin_stores[i], "profile": f"chunk-{i}"}
        for i, port in enumerate((left_port, right_port))
    ]
    with ExitStack() as cleanup:
        def start(program, configuration, address, label, origin_socket=None):
            target = work / f"{label}.json"
            target.write_text(json.dumps(configuration))
            with (work / f"{label}.log").open("w") as log:
                process = subprocess.Popen(
                    [program, target, str(address)], env=environment | (
                        {"NIX_DAEMON_SOCKET_PATH": str(origin_socket)} if origin_socket else {}),
                    stdout=log, stderr=subprocess.STDOUT,
                )
            cleanup.callback(stop, process)
            return process

        evaluator_processes = []
        evaluator_configs = []
        for index, worker in enumerate(workers):
            daemon_socket = work / f"store-{index}.sock"
            with (work / f"daemon-{index}.log").open("w") as daemon_log:
                daemon = subprocess.Popen(
                    [nix, "daemon", "--store", worker["originStore"], "--socket-path", daemon_socket],
                    env=environment, stdout=daemon_log, stderr=subprocess.STDOUT,
                )
            cleanup.callback(stop, daemon)
            wait_for(daemon_socket.is_socket, f"origin {index} daemon did not open")
            profile = {
                "key": worker["profile"],
                "source": source,
                "evaluationArgs": args + [
                    "--pure-eval", "--option", "allow-import-from-derivation", "false",
                    "--max-jobs", "0",
                ],
                "bindingDescriptor": {
                    "version": 2, "snapshot": list(source.encode()), "context": list(context.encode()),
                    "authority": worker["authority"], "originStore": worker["originStore"],
                    "chunk": index, "count": 2, "depth": 1,
                },
            }
            if mixed:
                profile["bindingDescriptor"]["branchInventory"] = {"version": 1, "rowLimit": row_limit}
            else:
                profile["evaluationArgs"] += ["--chunks", "2", "--chunk", str(index), "--chunk-depth", "1"]
            worker_config = {"iets": str(producer), "sqlite": sqlite, "journal": str(work / f"journal-{index}.sqlite"),
                             "profiles": [profile]}
            if protected:
                provision = work / f"provision-{index}.json"
                provision.write_text(json.dumps(worker_config))
                authority = subprocess.check_output(
                    [evaluator, "--provision-journal", provision], env=environment, text=True, timeout=10).strip()
                worker_config["prelaunchAuthority"] = authority
                worker["authority"] = authority
                profile["bindingDescriptor"]["authority"] = authority
            evaluator_configs.append(worker_config)
            evaluator_processes.append(
                start(evaluator, worker_config, f"127.0.0.1:{worker['port']}", f"evaluator-{index}", daemon_socket)
            )
        cleanup.callback(gate.touch)
        gateway_config = {
            "tools": {"iets": str(producer), "nix": nix, "nixStore": nix_store,
                      "store": wrong_store, "storeDir": "/nix/store"},
            "jobsets": [{"project": "probe", "name": "shards", "source": source, "evaluationArgs": args,
                         "selections": [{"name": [name, "job"], "output": "out"} for name in ("left", "right")]}],
            "workers": [{"name": "realizer", "store": worker_store, "systems": [system], "slots": 1}],
            "remote": {
                "shards": [{"project": "probe", "jobset": "shards",
                            "plan": {"snapshot": source, "context": context, "iets": str(producer),
                                     "depth": 1, "parallelism": 2, "workers": workers}}],
                "registry": {"backend": "sqlite", "database": str(work / "gateway.sqlite"), "executable": sqlite},
                "reservations": {"pool": "shard-fixture", "slots": 1},
            },
        }
        if mixed:
            gateway_config["remote"]["shards"][0]["plan"]["inventoryRowLimit"] = row_limit
            gateway_config["remote"]["evaluationAdmission"] = {"pool": "mixed-evaluator-fixture", "slots": 2}
        else:
            gateway_config["remote"]["shardReplayReports"] = 0
        original = start(gateway, gateway_config, gateway_port, "gateway-first")
        wait_for(lambda: query(gateway_port), "gateway did not open")
        initial = query(gateway_port, "one")
        assert initial["accepted"] and not initial["replayed"], initial

        def latest():
            return query(gateway_port)["jobset"]["latest"]

        def early():
            result = latest()
            left = next((build for build in result["builds"] if build["selection"]["name"] == ["left", "job"]), {})
            if (
                left.get("status") == "succeeded"
                and left.get("outputPath")
                and left.get("worker")
                and not gate.exists()
            ):
                assert result["evaluation"]["status"] == "pending", result
                assert left.get("worker") == "realizer", left
                assert (worker_root / left["outputPath"].lstrip("/")).read_text() == "left", left
                derivation = left["derivationPath"].lstrip("/")
                assert (origin_roots[0] / derivation).is_file(), left
                assert not (origin_roots[1] / derivation).exists(), left
                return left

        try:
            first_left = wait_for(early, "left shard did not realize from its own origin while right shard was gated")
        except AssertionError:
            print(json.dumps(latest()), flush=True)
            raise
        def rows(database, sql):
            output = subprocess.check_output(
                [sqlite, "-batch", "-noheader", "-cmd", ".timeout 5000", str(database), sql],
                text=True, timeout=10,
            )
            return [json.loads(line) for line in output.splitlines() if line.strip()]

        def retained_left():
            with closing(sqlite3.connect(work / "gateway.sqlite")) as db:
                run, = db.execute("SELECT invocation, scope, trigger, submission, binding FROM hydra_jobset_runs")
                intent, = db.execute("SELECT request_id, invocation, attempt_number, ordinal, evidence "
                                     "FROM hydra_realization_intents WHERE job_name = ? AND selection = ?",
                                     (b'["left","job"]', b"out"))
                citation, = db.execute("SELECT report FROM hydra_shard_reports WHERE name = ?", (b'["left","job"]',))
            assert run[:4] == (initial["runId"], b'["probe","shards"]', b"one", b"false")
            assert intent[1:3] == (str(run[0]), "0") and intent[4] == citation[0]
            report = json.loads(citation[0])
            assert str(report["ordinal"]) == intent[3]
            assert json.loads(report["fact"])["drvPath"] == first_left["derivationPath"]
            return run, intent

        retained = retained_left()
        run, intent = retained
        binding = json.loads(run[4])["producer"]
        historical = f"/runs/{binding['historyEpoch']}/{run[0]}"
        identity = json.loads(json.loads(intent[4])["assignment"]["worker"])
        assert identity["invocation"] == str(run[0]) and identity["attempt"] == "1"
        assert identity["authority"] == workers[0]["authority"] and identity["originStore"] == origin_stores[0]
        reports = "SELECT CAST(report AS TEXT) FROM hydra_shard_reports"
        if mixed:
            [early_citation] = rows(work / "gateway.sqlite", reports)
            assert early_citation["name"] == ["left", "job"] and early_citation["ordinal"] > 0, early_citation
            [first_row] = rows(work / "journal-0.sqlite",
                               "SELECT CAST(report AS TEXT) FROM hydra_eval_reports WHERE ordinal = 0")
            assert first_row["kind"] == "branchInventory", first_row
        wait_for(lambda: sorted(launches.read_text().splitlines()) == ["0", "1"], "both shards did not start")
        if protected:
            # Observe the retained registry under SQLite's read-only flag.
            # The workers still serve the original protected journals.
            readonly = work / "readonly-sqlite"
            readonly.write_text(
                f"#!{sys.executable}\n"
                "import os, sys\n"
                "assert '-readonly' in sys.argv and '-ifexists' in sys.argv\n"
                f"os.execv({sqlite!r}, [{sqlite!r}, *sys.argv[1:]])\n"
            )
            readonly.chmod(0o700)
            audit_config = work / "audit.json"

            def audit(available, **updates):
                remote = gateway_config["remote"] | updates
                remote["registry"] = remote["registry"] | {"executable": str(readonly)}
                audit_config.write_text(json.dumps(gateway_config | {"remote": remote}))
                result = subprocess.run(
                    [gateway, "--audit-shard-inventory", audit_config, "probe", "shards", "one"],
                    env=environment, capture_output=True, timeout=30,
                )
                if available:
                    assert result.returncode == 0, result.stderr
                    assert json.loads(result.stdout) == {
                        "runId": run[0], "reports": {"chunks": 2, "jobs": 2, "diagnostics": 1},
                    }
                else:
                    assert result.returncode != 0 and not result.stdout, result
                assert retained_left() == retained
                assert sorted(launches.read_text().splitlines()) == ["0", "1"]

            audit(False)
            gate.touch()
            wait_for(lambda: latest()["status"] == "succeeded", "protected finite request did not seal")
            stop(original)
            before = (work / "gateway.sqlite").read_bytes()
            audit(True)
            # Require the ordinary trigger registry, even on an otherwise
            # identical copy containing the original seal.
            copy = work / "copy.sqlite"
            copy.write_bytes(before)
            registry = gateway_config["remote"]["registry"] | {"database": str(copy)}
            audit(True, registry=registry)
            with closing(sqlite3.connect(copy)) as db:
                db.execute("INSERT INTO hydra_jobset_allocation VALUES (1, 1, 10, X'01', 0)")
                db.commit()
            audit(False, registry=registry)
            audit(False, shardReplayReports=1)
            stop(evaluator_processes[0])
            audit(False)
            assert (work / "gateway.sqlite").read_bytes() == before, "audit changed the parent registry"
            print("Read-only partition audit checked protected mixed reports without changing early work")
            return
        stop(original)
        wait_for(lambda: rows(work / "journal-0.sqlite",
                              "SELECT count(*) FROM hydra_eval_attempts WHERE outcome IS NOT NULL") == [1],
                 "the left journal did not finish before its listener moved")
        stop(evaluator_processes[0])
        moved_port = next(port for port in ports() if port != left_port)
        workers[0]["port"] = moved_port
        gateway_config["remote"]["shards"][0]["plan"]["parallelism"] = 1
        empty_path = work / "empty-relocation.sqlite"
        empty_config = evaluator_configs[0] | {"journal": str(empty_path)}
        empty_listener = start(evaluator, empty_config, f"127.0.0.1:{moved_port}", "evaluator-empty-route",
                               work / "store-0.sock")
        wait_for(lambda: listening(moved_port), "the empty replacement listener did not open")
        replacement = start(gateway, gateway_config, gateway_port, "gateway-replacement")
        wait_for(lambda: query(gateway_port), "replacement gateway did not open")
        recovered_left = wait_for(early, "replacement gateway lost the committed left realization")
        assert recovered_left["worker"] == first_left["worker"], recovered_left
        assert recovered_left["outputPath"] == first_left["outputPath"], recovered_left
        assert recovered_left.get("publication") is None, recovered_left
        gate.touch()
        wait_for(lambda: rows(work / "gateway.sqlite", """
            SELECT count(*) FROM hydra_shard_obligations
            WHERE shard = X'223122' AND terminal IS NOT NULL
        """) == [1], "the right producer did not settle while the moved listener was empty")
        wait_for(lambda: any(build["selection"]["name"] == ["right", "job"] and build["status"] == "succeeded"
                             for build in latest()["builds"]),
                 "right realization did not finish while the moved listener was empty")
        assert latest()["evaluation"]["status"] == "pending", latest()
        assert rows(empty_path, "SELECT count(*) FROM hydra_eval_attempts") == [0]
        assert sorted(launches.read_text().splitlines()) == ["0", "1"], "relocation restarted the original attempt"
        stop(replacement)
        stop(empty_listener)
        # A copy can have the same attempt, profile, reports and terminal
        # count while naming a different operation. Change just one byte.
        crossed = work / "crossed.sqlite"
        with (closing(sqlite3.connect(work / "journal-0.sqlite")) as old,
              closing(sqlite3.connect(crossed)) as copy):
            old.backup(copy)
            (original_source,), = copy.execute("SELECT source FROM hydra_eval_attempts")
            assert original_source.hex() == identity["binding"]
            prefix = b"\0hydra.jobset-operation.v1"
            assert original_source.startswith(prefix + bytes(binding["operation"]))
            changed = bytearray(original_source)
            changed[len(prefix)] ^= 1
            copy.execute("UPDATE hydra_eval_attempts SET source = ?", (changed,))
            copy.commit()
        # Each opening probe reads a header and one physical report.
        # A full read would also return at least one more row. Wait for a
        # retry so the first probe has been processed before checking HTTP.
        reads = work / "crossed-reads"
        traced = work / "traced-sqlite"
        traced.write_text(
            f"#!{sys.executable}\n"
            "import subprocess, sys\n"
            f"result = subprocess.run([{sqlite!r}, *sys.argv[1:]], stdout=subprocess.PIPE)\n"
            f"if not result.returncode and b'sealed:{changed.hex()}:' in result.stdout:\n"
            "    payload = result.stdout.splitlines()\n"
            "    assert payload.pop() == b'hydra-batch-finished'\n"
            f"    with open({str(reads)!r}, 'a') as log: print(len(payload), file=log)\n"
            "sys.stdout.buffer.write(result.stdout)\n"
            "sys.exit(result.returncode)\n"
        )
        traced.chmod(0o700)
        crossed_config = evaluator_configs[0] | {"journal": str(crossed), "sqlite": str(traced)}
        listener = start(evaluator, crossed_config, f"127.0.0.1:{moved_port}", "evaluator-crossed",
                         work / "store-0.sock")
        wait_for(lambda: listening(moved_port), "the crossed listener did not open")
        suspect = start(gateway, gateway_config, gateway_port, "gateway-crossed")
        wait_for(lambda: len(reads.read_text().splitlines()) >= 2, "crossed journal was never probed twice")
        pending = query(gateway_port, suffix=historical)["run"]
        assert pending["id"] == run[0] and pending["evaluation"]["status"] == "pending", pending
        left, = [build for build in pending["builds"] if build["selection"]["name"] == ["left", "job"]]
        assert left["status"] == "succeeded" and left["outputPath"] == first_left["outputPath"], left
        stop(suspect)
        stop(listener)
        assert set(reads.read_text().splitlines()) == {"2"}, "read beyond the crossed opening"
        assert rows(work / "gateway.sqlite", "SELECT count(*) FROM hydra_shard_seals") == [0]
        assert rows(work / "gateway.sqlite", """
            SELECT count(*) FROM hydra_shard_obligations WHERE shard = X'223022' AND terminal IS NULL
        """) == [1]
        assert retained_left() == retained
        assert sorted(launches.read_text().splitlines()) == ["0", "1"]

        if mode == "replacement":
            # The original process and its journal stay offline. Provision
            # a distinct authority for a new attempt on the same scope.
            (work / "journal-0.sqlite").rename(work / "unavailable.sqlite")
            target_db = work / "successor.sqlite"
            successor = evaluator_configs[0] | {"journal": str(target_db)}
            provision = work / "provision.json"
            provision.write_text(json.dumps(successor))
            authority = subprocess.check_output(
                [evaluator, "--provision-journal", provision], env=environment, text=True, timeout=10).strip()
            assert authority and authority != identity["authority"]
            successor["prelaunchAuthority"] = authority
            successor["profiles"][0]["bindingDescriptor"]["authority"] = authority
            workers[0]["authority"] = authority
            gateway_config["remote"]["shards"][0]["replacements"] = [{
                "invocation": run[0], "chunk": 0, "expectedEpoch": 1,
                "previous": identity["authority"], "target": workers[0],
            }]
            gateway_config["remote"]["shardReplayReports"] = 32
            active = start(evaluator, successor, f"127.0.0.1:{moved_port}", "evaluator-successor",
                           work / "store-0.sock")
            wait_for(lambda: listening(moved_port), "the new protected evaluator did not open")
            replacement = start(gateway, gateway_config, gateway_port, "gateway-successor")
            wait_for(lambda: latest()["status"] == "succeeded", "new authority did not finish the same parent")
            result = query(gateway_port, suffix=historical)["run"]
            assert result["id"] == run[0] and result["evaluation"]["status"] == "succeeded", result
            stop(replacement)
            stop(active)
            stop(evaluator_processes[1])
            start(gateway, gateway_config, gateway_port, "gateway-sealed")
            wait_for(lambda: query(gateway_port), "sealed gateway did not reopen")
            sealed = query(gateway_port, suffix=historical)["run"]
            assert sealed["id"] == run[0] and sealed["status"] == "succeeded", sealed
            left, = [build for build in sealed["builds"] if build["selection"]["name"] == ["left", "job"]]
            assert left["outputPath"] == first_left["outputPath"] and left["worker"] == first_left["worker"]
            replay = query(gateway_port, "one")
            assert replay["replayed"] and replay["runId"] == run[0], replay
            assert retained_left() == retained and not (work / "journal-0.sqlite").exists()
            with closing(sqlite3.connect(target_db)) as db:
                attempt, = db.execute("SELECT invocation, number, source, outcome FROM hydra_eval_attempts")
            assert attempt[:2] == (str(run[0]), "3") and attempt[3] == b'"completed"'
            with closing(sqlite3.connect(work / "gateway.sqlite")) as db:
                (epoch, assigned, terminal), = db.execute(
                    "SELECT epoch, worker, terminal FROM hydra_shard_obligations WHERE shard = ?", (b'"0"',))
            assert epoch == "2" and terminal is not None
            target = json.loads(json.loads(assigned))
            assert target == identity | {"attempt": "3", "authority": authority, "binding": attempt[2].hex()}
            assert attempt[2].startswith(prefix + bytes(binding["operation"]))
            assert sorted(launches.read_text().splitlines()) == ["0", "0", "1"]
            print("A new protected shard attempt completed the original trigger without changing early work")
            return

        start(evaluator, evaluator_configs[0], f"127.0.0.1:{moved_port}", "evaluator-original-journal",
              work / "store-0.sock")
        wait_for(lambda: listening(moved_port), "the moved original journal did not open")
        replacement = start(gateway, gateway_config, gateway_port, "gateway-moved-journal")
        wait_for(lambda: query(gateway_port), "the gateway using the moved journal did not open")

        if not mixed:
            def replay_blocked():
                result = latest()
                evaluation = result["evaluation"]
                if "The replay budget is 0" in (evaluation.get("message") or ""):
                    assert result["id"] == initial["runId"] and evaluation["status"] == "pending", result
                    assert "replay needs 2 or more rows" in evaluation["message"], result
                    return result

            wait_for(replay_blocked, "the completed journals did not expose the replay budget in HTTP status")
            assert rows(work / "gateway.sqlite", "SELECT count(*) FROM hydra_shard_seals") == [0]
            stop(replacement)
            gateway_config["remote"]["shardReplayReports"] = 1
            start(gateway, gateway_config, gateway_port, "gateway-raised-replay-budget")
            wait_for(lambda: query(gateway_port), "the gateway with the raised budget did not open")
        wait_for(lambda: latest()["status"] == "succeeded", "replacement did not seal and realize both shards")
        assert latest()["id"] == initial["runId"], latest()
        if not mixed:
            checkpoint_sizes = rows(work / "gateway.sqlite",
                                    "SELECT next FROM hydra_shard_replay_checkpoints ORDER BY next")
            assert checkpoint_sizes == [1, 2], checkpoint_sizes
        def right_output():
            return next((build for build in latest()["builds"]
                         if build["selection"]["name"] == ["right", "job"] and build["outputPath"]), None)

        right = wait_for(right_output, "right realization observation was lost")
        assert (worker_root / right["outputPath"].lstrip("/")).read_text() == "right", right
        derivation = right["derivationPath"].lstrip("/")
        assert (origin_roots[1] / derivation).is_file(), right
        assert not (origin_roots[0] / derivation).exists(), right
        replay = query(gateway_port, "one")
        assert replay["replayed"] and replay["runId"] == run[0] and retained_left() == retained, replay
        assert sorted(launches.read_text().splitlines()) == ["0", "1"], "recovery launched duplicate producers"
        if mixed:
            canonical = {tuple(report["name"]): report for report in rows(work / "gateway.sqlite", reports)}
            assert canonical[("left", "job")] == early_citation, canonical
            assert canonical[("right", "job")]["ordinal"] > 0, canonical

        second = query(gateway_port, "two")
        assert second["runId"] != initial["runId"], second
        wait_for(lambda: latest()["id"] == second["runId"] and latest()["status"] == "succeeded",
                 "second parent could not use the original static worker profiles")
        assert sorted(launches.read_text().splitlines()) == ["0", "0", "1", "1"], "unexpected producer identities"
        print(f"Early split-store realization, automatic restart, and a second {mode} profile trigger passed")


if __name__ == "__main__":
    fixture(*sys.argv[1:])
