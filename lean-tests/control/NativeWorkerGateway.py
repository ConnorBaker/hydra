"""Drive HTTP, gRPC, SQLite and local Nix with scripted reports or managed Iets in a guest."""

from contextlib import ExitStack, closing, contextmanager, suppress
import json
import os
from pathlib import Path
import re
import shlex
import signal
import socket
import socketserver
import sqlite3
import subprocess
import sys
import threading
import time
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import HTTPCookieProcessor, HTTPRedirectHandler, Request, build_opener, urlopen


def wait_for(check, label, seconds=45):
    deadline = time.monotonic() + seconds
    while time.monotonic() < deadline:
        try:
            if result := check():
                return result
        except OSError:
            pass
        time.sleep(0.1)
    raise RuntimeError(f"fixture timed out: {label}")


def stop(process):
    if process.poll() is None:
        process.terminate()
        try:
            process.wait(timeout=3)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait(timeout=3)


def allocate_port():
    with socket.socket() as candidate:
        candidate.bind(("127.0.0.1", 0))
        return candidate.getsockname()[1]


def request(port, token=None, *, timeout=4, path=""):
    url = f"http://127.0.0.1:{port}/api/v1/jobsets/demo/native{path}"
    data = None
    if token is not None:
        url += "/trigger"
        data = json.dumps({"force": False, "triggerId": token}).encode()
    with urlopen(Request(url, data=data, headers={"Content-Type": "application/json"}), timeout=timeout) as reply:
        return json.load(reply)


@contextmanager
def web_pages(server, work, port, gateway_port, *, server_env=None):
    """Run the packaged Perl frontend against the gateway surviving this cut."""
    origin = f"http://127.0.0.1:{port}"
    jobset = origin + "/jobset/demo/native"
    data = work / "web"
    redirects = []
    (data / "www").mkdir(parents=True, exist_ok=True)
    env = os.environ | (server_env or {}) | {"HYDRA_JOBSET_GATEWAY_ONLY": "1", "HYDRA_DATA": str(data),
                        "HYDRA_JOBSET_GATEWAY_ENDPOINT": f"http://127.0.0.1:{gateway_port}"}

    class Redirect(HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, headers, newurl):
            assert req.get_method() == "POST" and code == 303 and newurl == jobset, (code, newurl)
            redirects.append(newurl)
            return super().redirect_request(req, fp, code, msg, headers, newurl)

    browser = build_opener(HTTPCookieProcessor(), Redirect())

    def page(path="", token=None):
        redirects.clear()
        headers = {"Accept": "text/html"}
        body = None
        if token is not None:
            headers.update({"Origin": origin, "Referer": jobset})
            body = urlencode({"triggerId": token}).encode()
        with browser.open(Request(jobset + path, data=body, headers=headers), timeout=20) as response:
            assert redirects == ([jobset] if token is not None else []) and response.url == jobset + path
            return response.read().decode()

    with (work / "web.log").open("a") as log:
        process = subprocess.Popen([server, "--host", "127.0.0.1", "--port", str(port)],
                                   env=env, stdout=log, stderr=subprocess.STDOUT)
        try:
            def listening():
                if process.poll() is not None:
                    raise RuntimeError((work / "web.log").read_text())
                with socket.create_connection(("127.0.0.1", port), timeout=0.2):
                    return True

            wait_for(listening, "Perl frontend listening")
            yield page
        finally:
            stop(process)


class DropWorkerReply(socketserver.ThreadingTCPServer):
    """Forward h2c and cut selected application replies."""

    daemon_threads = True

    def __init__(self, worker_port, drop, *, paused=False, port=0, drop_data=None):
        super().__init__(("127.0.0.1", port), WorkerReplyHandler, bind_and_activate=not paused)
        if paused:
            # Reserve the port without listening. No old request can queue for later delivery.
            self.server_bind()
        self.worker_port = worker_port
        self.drop = drop
        self.drop_data = drop_data
        self.connections = 0
        self.worker_connect_failures = 0
        self.response_stream_frames = 0
        self.lock = threading.Lock()
        self.cut = threading.Event()
        self.disconnect = threading.Event()
        self.disconnect.set()

    def progress(self):
        with self.lock:
            return {
                "connections": self.connections,
                "workerConnectFailures": self.worker_connect_failures,
                "responseStreamFrames": self.response_stream_frames,
                "cut": self.cut.is_set(),
            }


class WorkerReplyHandler(socketserver.BaseRequestHandler):
    def handle(self):
        with self.server.lock:
            self.server.connections += 1
            connection = self.server.connections
        try:
            worker = socket.create_connection(("127.0.0.1", self.server.worker_port), timeout=2)
        except OSError:
            with self.server.lock:
                self.server.worker_connect_failures += 1
            return
        with worker:
            worker.settimeout(None)

            def forward():
                try:
                    while data := self.request.recv(8192):
                        worker.sendall(data)
                except OSError:
                    pass
                finally:
                    try:
                        worker.shutdown(socket.SHUT_WR)
                    except OSError:
                        pass

            outgoing = threading.Thread(target=forward, daemon=True)
            outgoing.start()
            try:
                with worker.makefile("rb") as response:
                    while header := response.read(9):
                        payload = response.read(int.from_bytes(header[:3]))
                        stream = int.from_bytes(header[5:9]) & 0x7FFFFFFF
                        if stream != 0:
                            with self.server.lock:
                                self.server.response_stream_frames += 1
                            if self.server.drop(connection) or (
                                header[3] == 0 and self.server.drop_data and self.server.drop_data(payload)
                            ):
                                self.server.cut.set()
                                self.server.disconnect.wait(timeout=10)
                                break
                        self.request.sendall(header + payload)
            except OSError:
                pass
            finally:
                try:
                    self.request.shutdown(socket.SHUT_RDWR)
                except OSError:
                    pass
                outgoing.join(timeout=2)


def fixture(gateway, evaluator, worker, sqlite, nix, nix_store, bash, system, directory):
    work = Path(directory).resolve(strict=True)
    store_root = work / "store"
    store = f"local?store={store_root}&state={work / 'nix-state'}&log={work / 'nix-log'}"
    database = work / "gateway.sqlite"
    gate = work / "release"
    os.mkfifo(gate)
    environment = os.environ | {
        "NIX_CONF_DIR": str(work / "nix-conf"),
        "NIX_USER_CONF_FILES": "",
        "NIX_CONFIG": (
            "experimental-features = nix-command\nplugin-files =\n"
            "builders =\nmax-jobs = 1\nbuild-users-group =\n"
            "sandbox = false\nsubstitute = false\n"
        ),
    }

    generated = work / "job.nix"
    generated.write_text(f"""
      derivation {{
        name = "hydra-native-web-output";
        system = {json.dumps(system)};
        builder = {json.dumps(bash)};
        gate = {json.dumps(str(gate))};
        args = [ "-c" ''
          set -eu
          exec 3<> "$gate"
          IFS= read -r -t 70 release <&3
          test "$release" = release
          printf '%s\n' observed-by-native-worker > "$out"
        '' ];
      }}
    """)

    def run_tool(arguments):
        return subprocess.check_output(arguments, env=environment, timeout=15, text=True).strip()

    drv = run_tool([Path(nix).with_name("nix-instantiate"), "--store", store, generated])
    output = run_tool([nix_store, "--store", store, "--query", "--outputs", drv])
    alternate = work / "alternate-job.nix"
    alternate.write_text(generated.read_text().replace("hydra-native-web-output", "alternate-native-output"))
    alternate_drv = run_tool([Path(nix).with_name("nix-instantiate"), "--store", store, alternate])
    alternate_output = run_tool([nix_store, "--store", store, "--query", "--outputs", alternate_drv])
    path = Path(output)
    assert not path.exists(), "fixture store already contains the selected output"
    report = {"attrPath": ["job"], "drvPath": drv, "outputs": {"out": output}}
    producer = work / "report-producer"
    producer.write_text(f"#!{bash}\nprintf '%s\\n' {shlex.quote(json.dumps(report))}\n")
    producer.chmod(0o700)
    launch_log = work / "builds"
    wrapped_nix = work / "worker-nix"
    wrapped_nix.write_text(
        f"#!{bash}\n"
        'for argument in "$@"; do\n'
        '  if test "$argument" = build; then\n'
        f"    printf '%s\\n' build >> {shlex.quote(str(launch_log))}\n"
        '    break\n'
        '  fi\n'
        'done\n'
        f'exec {shlex.quote(nix)} "$@" 2>> {shlex.quote(str(work / "nix.log"))}\n'
    )
    wrapped_nix.chmod(0o700)

    with socket.socket() as worker_address, socket.socket() as evaluator_address:
        worker_address.bind(("127.0.0.1", 0))
        evaluator_address.bind(("127.0.0.1", 0))
        worker_port = worker_address.getsockname()[1]
        evaluator_port = evaluator_address.getsockname()[1]
    worker_config = {
        "nix": str(wrapped_nix), "nixStore": nix_store,
        "ledger": {
            "database": str(database), "executable": sqlite, "pool": "native",
            "slots": 1, "durableLaunches": True,
        },
        "profiles": [{
            "key": "fixed-output", "originStore": store, "targetStore": store,
            "storeDir": str(store_root), "derivationPath": drv, "outputName": "out", "outputPath": output,
        }],
    }

    # Reject conflicting connection settings before opening either ledger.
    fixed = {"service": "worker", "serviceFile": str(work / "worker.conf")}
    for options, message in (
        ({"postgres": fixed}, "ledger.postgres requires ledger.backend postgres"),
        ({"backend": "sqlite", "postgres": fixed}, "ledger.postgres requires ledger.backend postgres"),
        ({"backend": "postgres", "durableLaunches": False}, "ledger.database requires a SQLite worker ledger"),
    ):
        ledger = worker_config["ledger"] | options
        target = work / "mixed-ledger.json"
        target.write_text(json.dumps(worker_config | {"ledger": ledger}))
        result = subprocess.run([worker, target, f"127.0.0.1:{worker_port}"], env=environment,
                                capture_output=True, text=True, timeout=5)
        assert result.returncode != 0 and message in result.stderr, result
        assert not database.exists()

    evaluator_config = {
        "sqlite": sqlite, "iets": str(producer), "journal": str(work / "evaluation.sqlite"),
        "profiles": [{"key": "evaluation", "source": str(generated)}],
    }
    gateway_config = {
        "tools": {"iets": str(producer), "nix": nix, "nixStore": nix_store,
                  "store": store, "storeDir": str(store_root)},
        "jobsets": [{"project": "demo", "name": "native", "source": str(generated),
                     "selections": [{"name": ["job"], "output": "out"}]}],
        "remote": {
            "evaluator": {"authority": "fixture-evaluator", "host": "127.0.0.1", "port": evaluator_port,
                          "iets": str(producer)},
            "profiles": [{"project": "demo", "jobset": "native", "profile": "evaluation"}],
            "registry": {"backend": "sqlite", "database": str(database), "executable": sqlite},
            "reservations": {"pool": "native", "slots": 1},
            "realizationWorker": {"name": "native", "host": "127.0.0.1", "port": worker_port,
                                  "profiles": [{"key": "fixed-output", "derivationPath": drv,
                                                "outputName": "out", "outputPath": output,
                                                "targetStore": store}]},
        },
    }

    def query(sql, ledger=database):
        return run_tool([sqlite, "-readonly", "-cmd", ".timeout 2000", ledger, sql])

    def count(sql, ledger=database):
        return int(query(sql, ledger))

    def held():
        return count("SELECT count(*) FROM hydra_reserved_grants WHERE slot_held = 1")

    def claims():
        return count("SELECT count(*) FROM hydra_worker_launches")

    def release_ready():
        fd = os.open(gate, os.O_WRONLY | os.O_NONBLOCK)
        try:
            os.write(fd, b"release\n")
        finally:
            os.close(fd)
        return True

    def release_if_running():
        try:
            release_ready()
        except OSError:
            pass

    with ExitStack() as cleanup:
        def start(program, config, address, label, probe_port):
            target = work / f"{label}.json"
            target.write_text(json.dumps(config))
            with (work / f"{label}.log").open("w") as log:
                process = subprocess.Popen([program, target, str(address)], env=environment,
                                           stdout=log, stderr=subprocess.STDOUT)
            cleanup.callback(stop, process)

            def listening():
                if process.poll() is not None:
                    raise RuntimeError((work / f"{label}.log").read_text())
                with socket.create_connection(("127.0.0.1", probe_port), timeout=0.2):
                    return True

            wait_for(listening, f"{label} listening")
            return process

        def start_gateway(label, config=gateway_config):
            port = allocate_port()
            return port, start(gateway, config, port, label, port)

        def refused_gateway(label, config, verdict="different"):
            path = work / f"{label}.json"
            path.write_text(json.dumps(config))
            refused = subprocess.run(
                [gateway, path, str(allocate_port())], env=environment,
                capture_output=True, text=True, timeout=8,
            )
            assert refused.returncode != 0, label
            assert f"cannot use completion mode shared: {verdict}" in refused.stderr, refused.stderr

        def latest(port):
            return request(port)["jobset"]["latest"]

        start(evaluator, evaluator_config, f"127.0.0.1:{evaluator_port}", "evaluator", evaluator_port)
        # A peer accepts TCP but never completes the HTTP/2 handshake.
        with socket.socket() as silent:
            silent.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            silent.bind(("127.0.0.1", worker_port))
            silent.listen(8)
            silent.settimeout(15)
            gateway_port, first_gateway = start_gateway("gateway-first")
            request(gateway_port, "trigger")
            connection, _ = silent.accept()
            with connection:
                wait_for(lambda: "remains unconfirmed" in (latest(gateway_port).get("message") or ""),
                         "native worker handshake deadline")
                assert held() == 1 and claims() == 0 and not path.exists()

        direct = json.loads(json.dumps(gateway_config))
        del direct["remote"]["realizationWorker"]
        refused_gateway("direct-mode", direct)
        legacy_moved = json.loads(json.dumps(gateway_config))
        legacy_moved["remote"]["realizationWorker"]["port"] = allocate_port()
        refused_gateway("legacy-moved-address", legacy_moved)

        alternate_config = json.loads(json.dumps(worker_config))
        alternate_config["profiles"][0]["derivationPath"] = alternate_drv
        alternate_config["profiles"][0]["outputPath"] = alternate_output
        wrong_worker = start(worker, alternate_config, f"127.0.0.1:{worker_port}", "wrong-worker", worker_port)
        cleanup.callback(release_if_running)
        wait_for(lambda: "rejected the exact launch descriptor" in (latest(gateway_port).get("message") or ""),
                 "worker refused wrong work under the same profile key")
        assert held() == 1 and claims() == 0
        assert not launch_log.exists() and not Path(alternate_output).exists()
        stop(wrong_worker)

        old_binding = query("SELECT hex(binding) FROM hydra_web_completion_mode")
        same_grant = "SELECT request_id, generation, operation, claimant, assignment, hex(descriptor) FROM hydra_reserved_grants"
        original_grant = query(same_grant)
        assert original_grant
        wrong_port = allocate_port()
        migrated = json.loads(json.dumps(gateway_config))
        migrated["remote"]["realizationWorker"].update({
            "port": wrong_port, "movableEndpoint": True,
            "previousEndpoint": {"host": "127.0.0.1", "port": worker_port},
        })
        changed = json.loads(json.dumps(migrated))
        changed["remote"]["realizationWorker"]["name"] = "different-authority"
        refused_gateway("changed-migration", changed)
        assert query("SELECT hex(binding) FROM hydra_web_completion_mode") == old_binding
        assert count("SELECT count(*) FROM hydra_native_worker_scope") == 0

        fresh_database = work / "uninitialized.sqlite"
        fresh = json.loads(json.dumps(migrated))
        fresh["jobsets"] = []
        fresh["remote"]["registry"]["database"] = str(fresh_database)
        refused_gateway("migration-without-old-policy", fresh, "used")
        assert count("SELECT count(*) FROM hydra_web_completion_mode", fresh_database) == 0
        assert count("SELECT count(*) FROM hydra_native_worker_scope", fresh_database) == 0
        del fresh["remote"]["realizationWorker"]["previousEndpoint"]
        _, fresh_gateway = start_gateway("fresh-scoped-gateway", fresh)
        assert count("SELECT count(*) FROM hydra_native_worker_scope", fresh_database) == 1
        stop(fresh_gateway)

        stop(first_gateway)

        # A second authority has the same grant and work but allocates its own scope.
        wrong_database = work / "wrong-ledger.sqlite"
        with closing(sqlite3.connect(database)) as original, closing(sqlite3.connect(wrong_database)) as copy:
            original.backup(copy)
        independent = json.loads(json.dumps(migrated))
        independent["jobsets"] = []
        independent["remote"]["registry"]["database"] = str(wrong_database)
        _, independent_gateway = start_gateway("independent-authority", independent)
        stop(independent_gateway)
        same_profile = json.loads(json.dumps(worker_config))
        same_profile["ledger"]["database"] = str(wrong_database)
        distinct_worker = start(worker, same_profile, f"127.0.0.1:{wrong_port}", "wrong-ledger-worker", wrong_port)
        migrated_port, migrated_gateway = start_gateway("migrated-gateway", migrated)
        wait_for(lambda: "rejected the reservation scope or claimant" in (latest(migrated_port).get("message") or ""),
                 "worker refused an exact-looking dispatch from the other ledger")
        scope_query = "SELECT lower(hex(identity)) FROM hydra_native_worker_scope"
        scope = query(scope_query)
        assert len(scope) == 64 and scope != query(scope_query, wrong_database)
        assert query(same_grant) == query(same_grant, wrong_database) == original_grant
        assert held() == 1 and claims() == 0 and not launch_log.exists()
        assert count("SELECT count(*) FROM hydra_worker_launches", wrong_database) == 0
        stop(migrated_gateway)
        stop(distinct_worker)
        refused_gateway("old-mode-after-migration", gateway_config)

        correct_port = allocate_port()
        start(worker, worker_config, f"127.0.0.1:{correct_port}", "worker", correct_port)
        cleanup.callback(release_if_running)
        # Each unary worker call connects separately: Bind, Observe, then Start.
        with DropWorkerReply(correct_port, lambda connection: connection == 3) as proxy:
            forwarding = threading.Thread(target=proxy.serve_forever, daemon=True)
            forwarding.start()
            try:
                migrated["remote"]["realizationWorker"]["port"] = proxy.server_address[1]
                _, cut_gateway = start_gateway("duplicate-migration", migrated)
                assert proxy.cut.wait(timeout=25), "worker Start reply was not cut"
                wait_for(lambda: launch_log.exists() and launch_log.stat().st_size > 0, "worker's physical build")
                assert held() == 1 and claims() == 1 and query(scope_query) == scope
                assert query(same_grant) == original_grant
                cut_gateway.kill()
                cut_gateway.wait(timeout=3)
            finally:
                proxy.shutdown()
                forwarding.join(timeout=3)
        migrated["remote"]["realizationWorker"]["port"] = correct_port
        del migrated["remote"]["realizationWorker"]["previousEndpoint"]
        replacement_port, _ = start_gateway("gateway-replacement", migrated)

        wait_for(release_ready, "local Nix builder FIFO")

        def succeeded(port):
            result = latest(port)
            if result["status"] != "succeeded":
                return False
            build, = result["builds"]
            assert build["outputPath"] == output and build["worker"] == "native", result
            return True

        wait_for(lambda: succeeded(replacement_port), "worker result through replacement gateway")
        assert path.read_text() == "observed-by-native-worker\n"
        assert launch_log.read_text().splitlines() == ["build"]
        assert held() == 1 and claims() == 1, "gateway released physical work without worker evidence"
        final_port, _ = start_gateway("gateway-final", migrated)
        historical, = latest(final_port)["builds"]
        assert historical["status"] == "succeeded" and historical["outputPath"] == output
        wait_for(lambda: succeeded(final_port), "fresh gateway accounted for the retained evaluation")

    print("HTTP native worker dispatch kept one exact grant across migration, wrong scope, and a lost Start reply")


def sqlite_progress(path, queries):
    def observe(db, query):
        try:
            return db.execute(query).fetchall()
        except sqlite3.Error as error:
            return {"error": str(error)}

    try:
        with closing(sqlite3.connect(path.as_uri() + "?mode=ro", uri=True, timeout=0.1)) as db:
            db.execute("BEGIN")
            return {name: observe(db, query) for name, query in queries.items()}
    except sqlite3.Error as error:
        return {"error": str(error)}


def log_tail(path):
    try:
        with path.open("rb") as log:
            end = log.seek(0, os.SEEK_END)
            log.seek(max(0, end - 2048))
            return log.read(2048).decode("utf-8", errors="replace")
    except OSError as error:
        return {"error": str(error)}


def worker_cut_timeout(work, journal, database, proxy, processes, output):
    # These are separate samples after the deadline. In particular, a
    # completion can appear after the proxy wait but before this read.
    return {
        "proxy": proxy.progress(),
        "processExitCodes": {label: process.poll() for label, process in processes.items()},
        "evaluation": sqlite_progress(journal, {
            "attempts": "SELECT next_ordinal, outcome IS NOT NULL FROM hydra_eval_attempts",
            "reports": "SELECT count(*) FROM hydra_eval_reports",
        }),
        "ledger": sqlite_progress(database, {
            "runs": "SELECT count(*) FROM hydra_jobset_runs",
            "intents": "SELECT count(*) FROM hydra_realization_intents",
            "grantsByHeldSlot": ("SELECT slot_held, count(*) FROM hydra_reserved_evidenced_grants "
                                 "GROUP BY slot_held"),
            "launchesByState": "SELECT state, count(*) FROM hydra_evidenced_worker_launches GROUP BY state",
            "decisionsByStateAndReceipt": ("SELECT state, success_reference IS NOT NULL, count(*) "
                                           "FROM hydra_reserved_evidenced_requests GROUP BY 1, 2"),
            "publications": "SELECT count(*) FROM hydra_native_publications",
        }),
        "nixBuildMarkerExists": (work / "builds").is_file(),
        "expectedOutputExists": output.exists(),
        "logTails": {label: log_tail(work / f"{label}.log") for label in (*processes, "nix")},
    }


def dynamic_fixture(gateway, evaluator, worker, sqlite, nix, nix_store, bash, system, directory,
                    retained=False, managed=None, planning=None, joint=False):
    work = Path(directory).resolve(strict=True)
    store_root = work / "store"
    store = f"local?store={store_root}&state={work / 'nix-state'}&log={work / 'nix-log'}"
    database = work / "gateway.sqlite"
    if managed:
        # Iets instantiates through the guest daemon. The worker signs its
        # build in the same source store. Only the receiver has another root.
        assert retained and work == Path("/var/lib/hydra-managed-iets/publication")
        store_root, store = Path("/nix/store"), "local"
    destination_root = work / "destination"
    roots = work / "publication-roots"
    environment = os.environ | {
        "NIX_CONF_DIR": str(work / "nix-conf"),
        "NIX_USER_CONF_FILES": "",
        "NIX_CONFIG": (
            "experimental-features = nix-command\nplugin-files =\nsandbox = false\n"
            "use-cgroups = false\nrequire-drop-supplementary-groups = false\n"
            "builders =\nmax-jobs = 1\nbuild-users-group =\nsubstituters =\n"
        ),
    }

    def run_tool(*arguments):
        return subprocess.check_output(arguments, env=environment, timeout=15, text=True).strip()

    worker_environment = environment.copy()
    if retained:
        # An input-addressed build imported by a second store must pass
        # Nix's independent trust check there, even on an entirely local route.
        secret, public = work / "worker.key", work / "worker.pub"
        # Opening the default store here can create the sandbox HOME,
        # which nested Nix builds require to be absent.
        run_tool(nix_store, "--store", store, "--generate-binary-cache-key", "fixture-worker-1", secret, public)
        environment["NIX_CONFIG"] += f"trusted-public-keys = {public.read_text().strip()}\n"
        worker_environment["NIX_CONFIG"] += f"secret-key-files = {secret}\n"

    def derive(name, with_dependency=False):
        source = work / f"{name}.nix"
        input_field = 'dependency = builtins.toFile "fixture-input" "dependency bytes";' if with_dependency else ""
        reference = 'printf "\\n%s" "$dependency" >> "$out"' if with_dependency else ""
        source.write_text(f"""
          derivation {{
            name = {json.dumps(name)};
            system = {json.dumps(system)};
            builder = {json.dumps(bash)};
            {input_field}
            args = [ "-c" ''
              printf '%s' {shlex.quote(name)} > "$out"
              {reference}
            '' ];
          }}
        """)
        drv = run_tool(Path(nix).with_name("nix-instantiate"), "--store", store, source)
        return drv, Path(run_tool(nix_store, "--store", store, "--query", "--outputs", drv))

    siblings = retained and not managed and not planning and not joint

    def record_grant(role):
        if not siblings and not (joint and role == "producer"):
            return ""
        # The fixture issues one trigger at a time. At each process boundary
        # sample the sole held, pending grant before it can produce an answer.
        prefix = "hydra_scoped_reserved_evaluation" if role == "producer" else "hydra_reserved_evidenced"
        launch = "" if role == "producer" else (
            "JOIN hydra_evidenced_worker_launches l USING (request_id, generation, assignment) ")
        query = (
            "SELECT json_group_array(json_object('request', g.request_id, 'generation', g.generation, 'operation', g.operation, "
            "'claimant', g.claimant, 'assignment', CAST(g.assignment AS INTEGER), "
            "'descriptor', CAST(g.descriptor AS TEXT))) "
            f"FROM {prefix}_requests r JOIN {prefix}_grants g USING (request_id, generation) "
            f"{launch}WHERE r.state = 'pending' AND g.slot_held = 1")
        if launch:
            query += " AND l.state = 'claimed'"
        log = work / f"{role}-grants"
        sample = shlex.join([sqlite, "-readonly", "-cmd", ".timeout 5000", str(database), query])
        script = f"{sample} >> {shlex.quote(str(log))} || exit 1\n"
        if role == "worker":
            script += f'printf "%s\\n" "${{!#}}" >> {shlex.quote(str(work / "installables"))}\n'
        return script

    gate = work / "seal"
    invocations = work / "producers"
    if retained and not joint:
        os.mkfifo(gate)
    if managed:
        producer, source, systemd_run, web_server = managed
    elif joint:
        # Report one job with two unknown paths. Only dev refers to the extra input.
        expression = work / "joint.nix"
        expression.write_text(f"""
          derivation {{
            name = "hydra-joint";
            system = {json.dumps(system)};
            builder = {json.dumps(bash)};
            outputs = [ "out" "dev" ];
            dependency = builtins.toFile "joint-input" "headers";
            args = [ "-c" ''printf program > "$out"; printf '%s' "$dependency" > "$dev"'' ];
          }}
        """)
        drv = run_tool(Path(nix).with_name("nix-instantiate"), "--store", store, expression)
        outputs = {name: run_tool(nix_store, "--store", store, "-q", "--binding", name, drv)
                   for name in ("out", "dev")}
        source = work / "joint-report.jsonl"
        source.write_text(json.dumps({"attrPath": ["job"], "drvPath": drv, "outputs": dict.fromkeys(outputs)}) + "\n")
        producer = work / "joint-producer"
        producer.write_text(
            f"#!{bash}\n{record_grant('producer')}IFS= read -r line < {shlex.quote(str(source))}\n"
            f'printf "%s\\n" "$line" >> {shlex.quote(str(invocations))}\nprintf "%s\\n" "$line"\n'
        )
        producer.chmod(0o700)
    else:
        first = derive("hydra-fresh-first", with_dependency=retained)
        second = derive("hydra-fresh-second")
        assert first[0] != second[0] and first[1] != second[1]
        source = work / "current-report.jsonl"
        producer = work / "report-producer"
        script = f"#!{bash}\n{record_grant('producer')}"
        script += f"IFS= read -r line < {shlex.quote(str(source))}\nprintf '%s\\n' \"$line\"\n"
        if retained:
            script += f"""
          printf '%s\\n' "$line" >> {shlex.quote(str(invocations))}
          if [[ "$line" == *{shlex.quote(first[0])}* ]]; then
            IFS= read -r -t 90 release <> {shlex.quote(str(gate))} && test "$release" = release
          fi
            """
        producer.write_text(script)
        producer.chmod(0o700)

    def release():
        with open(os.open(gate, os.O_WRONLY | os.O_NONBLOCK), "w") as writer:
            print('"release"' if managed else 'release', file=writer)

    def unblock():
        with suppress(OSError):
            release()

    def managed_job(run_id, sealed):
        with closing(sqlite3.connect(database)) as db:
            (binding,), = db.execute("SELECT binding FROM hydra_jobset_runs WHERE invocation=? AND trigger=?",
                                     (run_id, first_token.encode()))
            grant, = db.execute(
                "SELECT request_id, generation, operation, claimant, assignment, descriptor, slot_held "
                "FROM hydra_scoped_reserved_evaluation_grants")
        citation = json.loads(binding)["producer"]
        profile = bytes(citation["journalSource"])
        assert json.loads(profile) == dict(profile="evaluation", executable=producer, source=source,
                                           evaluationArgs=args, bindingDescriptor=descriptor)
        assert citation["authority"] == "fixture-evaluator" and len(citation["operation"]) == 32
        assert grant[:5] == (str(run_id), "0", "0", "0", "0"), grant
        assert json.loads(grant[5]) == {
            "invocation": str(run_id), "attempt": "0", "authority": citation["authority"],
            "profile": "evaluation", "profileBinding": profile.decode(), "operation": citation["operation"],
            "requiresAuthority": False,
        }, grant
        if not sealed:
            assert grant[6] == 1, grant
        expected = b"\0hydra.jobset-operation.v1" + bytes(citation["operation"]) + profile
        with closing(sqlite3.connect(evaluator_config["journal"])) as journal:
            row, = journal.execute(
                "SELECT invocation, number, next_ordinal, ordinal, source, report, outcome "
                "FROM hydra_eval_attempts JOIN hydra_eval_reports USING (invocation, number)"
            )
        assert row[:5] == (str(run_id), "0", "1", "0", expected), row
        report = json.loads(row[5])
        assert report["attrPath"] == ["job"] and report["system"] == system
        assert invocations.read_text().splitlines() == ["launch"]
        if sealed:
            result = json.loads(row[6])
            assert result["managedIets"] == 1 and result["outcome"] == "completed"
            assert (result["invocation"], result["attempt"]) == (str(run_id), "0")
            assert bytes(result["source"]) == expected
        else:
            assert row[6] is None
        return report["drvPath"], Path(report["outputs"]["out"])

    def check_attempt(run_id, sealed):
        if managed:
            assert managed_job(run_id, sealed) == first
            return
        with closing(sqlite3.connect(evaluator_config["journal"], timeout=1)) as journal:
            rows = journal.execute(
                "SELECT invocation, number, next_ordinal, outcome IS NOT NULL, ordinal, report "
                "FROM hydra_eval_attempts LEFT JOIN hydra_eval_reports USING (invocation, number)"
            ).fetchall()
        assert rows == [(str(run_id), "0", "1", sealed, "0", source.read_bytes())], rows
        assert invocations.read_bytes() == source.read_bytes()

    def citation_and_grant():
        with closing(sqlite3.connect(database)) as db:
            db.execute("BEGIN")
            intents = db.execute(
                "SELECT request_id, invocation, attempt_number, job_name, selection, ordinal, evidence "
                "FROM hydra_realization_intents"
            ).fetchall()
            grants = db.execute(
                "SELECT request_id, generation, operation, claimant, descriptor, assignment, slot_held "
                "FROM hydra_reserved_evidenced_grants"
            ).fetchall()
        if not grants:
            return None
        intent, = intents
        grant, = grants
        return intent, grant

    def publication_reference():
        with closing(sqlite3.connect(database)) as ledger:
            (result, reference), = ledger.execute(
                "SELECT native_result, retention_reference FROM hydra_native_publications")
        assert json.loads(result) == first_receipt and reference
        return reference

    def closure_metadata(selector):
        entries = json.loads(run_tool(nix, "--store", selector, "path-info", "--recursive", "--json",
                                     "--json-format", "1", first[1]))
        return {path: (entry["narHash"], entry["narSize"], entry["references"])
                for path, entry in entries.items()}

    def select(drv):
        source.write_text(json.dumps({"attrPath": ["job"], "drvPath": drv, "outputs": {"out": None}}) + "\n")

    if not managed and not joint:
        select(first[0])
    launch_log = work / "builds"
    wrapped_nix = work / "worker-nix"
    wrapped_nix.write_text(
        f"#!{bash}\n"
        'for argument in "$@"; do\n'
        '  if test "$argument" = build; then\n'
        f'{record_grant("worker")}'
        f'printf "build\\n" >> {shlex.quote(str(launch_log))}; break; fi\n'
        'done\n'
        f'exec {shlex.quote(nix)} "$@" 2>> {shlex.quote(str(work / "nix.log"))}\n'
    )
    wrapped_nix.chmod(0o700)
    worker_port, evaluator_port = allocate_port(), allocate_port()
    scope = {"key": "new-derivations", "originStore": store, "targetStore": store, "systems": [system]}
    # Each consumed launch keeps its charge. The scripted publication case
    # submits a third request for the first derivation under a new token.
    slots = 3 if retained and not managed else 2
    worker_config = {
        "nix": str(wrapped_nix), "nixStore": nix_store,
        "ledger": {"database": str(database), "executable": sqlite, "pool": "native", "slots": slots,
                   "durableLaunches": True, "evidencedResults": True},
        "launchScopes": [scope | {"storeDir": str(store_root)}],
    }
    evaluator_config = {
        "sqlite": sqlite, "iets": str(producer), "journal": str(work / "evaluation.sqlite"),
        "profiles": [{"key": "evaluation", "source": str(source)}],
    }

    if managed:
        directory = work / "managed"
        directory.mkdir(mode=0o700)
        args = ["--impure", "--workers", "1", "--force-recurse"]
        descriptor = {"managedExecution": "systemd-cgroup-v2"}
        evaluator_config["profiles"][0].update(evaluationArgs=args, bindingDescriptor=descriptor)
        evaluator_config["managedIets"] = {"directory": str(directory), "systemdRun": systemd_run}

    def receipts():
        with closing(sqlite3.connect(database, timeout=1)) as ledger:
            rows = ledger.execute(
                "SELECT success_reference FROM hydra_reserved_evidenced_requests "
                "WHERE state = 'succeeded' ORDER BY request_id"
            )
            return [json.loads(reference) for reference, in rows]

    def check_charges(*completed):
        # This worker has no managed execution boundary. Every consumed
        # launch still holds its own slot even after logical completion.
        with closing(sqlite3.connect(database, timeout=1)) as ledger:
            rows = ledger.execute(
                "SELECT request_id, generation, assignment, slot_held, state "
                "FROM hydra_reserved_evidenced_grants LEFT JOIN hydra_evidenced_worker_launches "
                "USING (request_id, generation, assignment) ORDER BY request_id"
            ).fetchall()
        assert len(rows) == len(completed), rows
        for row, receipt in zip(rows, completed):
            binding = receipt["binding"]
            assert row[:4] == (str(binding["request"]), str(binding["generation"]),
                               str(binding["assignment"]), 1), rows
            assert row[4] in ("claimed", "retired-claimed"), rows

    def verify_receipt(receipt, work_item, name="out"):
        drv, output = work_item
        binding, result = receipt["binding"], receipt["result"]
        descriptor = binding["descriptor"]
        prefix = "hydra-realization:1:"
        assert descriptor.startswith(prefix)
        expected = json.loads(descriptor[len(prefix):])
        assert expected["outputPath"] == (str(output) if managed else None)
        assert expected["derivationPath"] == result["derivationPath"] == drv
        assert expected["outputName"] == result["outputName"] == name
        assert result["targetStore"] == store and result["storeDir"] == str(store_root)
        assert result["path"] == str(output) and result["narSize"] > 0
        metadata, = json.loads(run_tool(nix, "--store", store, "path-info", "--json", "--json-format", "1",
                                        str(output))).values()
        assert (result["narHash"], result["narSize"]) == (metadata["narHash"], metadata["narSize"])

    def publication_origin(token, run_id, receipt, *, sealed=True):
        # Follow the scoped trigger, never the output path, to its retained result.
        name = receipt["result"]["outputName"]
        with closing(sqlite3.connect(database)) as db:
            db.execute("BEGIN")
            (binding, request_id, ordinal, evidence), = db.execute(
                "SELECT binding, request_id, ordinal, evidence FROM hydra_jobset_runs r "
                "JOIN hydra_realization_intents i ON i.invocation = CAST(r.invocation AS TEXT) "
                "WHERE r.scope = ? AND r.trigger = ? AND r.submission = ? AND r.invocation = ? "
                "AND i.attempt_number = '0' AND i.job_name = ? AND i.selection = ?",
                (b'["demo","native"]', token.encode(), b'false', run_id, b'["job"]', name.encode()))
            # The registration allocator biases UInt64 into SQLite's signed range.
            key = str(request_id + 2**63)
            (operation, claimant, assignment, descriptor, native, reference), = db.execute(
                "SELECT g.operation, g.claimant, g.assignment, g.descriptor, p.native_result, p.retention_reference "
                "FROM hydra_reserved_evidenced_requests r "
                "JOIN hydra_reserved_evidenced_grants g USING (request_id, generation) "
                "JOIN hydra_native_publications p USING (request_id, generation) "
                "WHERE r.request_id = ? AND r.generation = '0' AND r.winning_operation = g.operation "
                "AND r.state = 'succeeded' AND r.success_reference = p.native_result", (key,))
        registered = json.loads(binding)
        assert registered["source"] == str(source)
        assert registered["selections"] == gateway_config["jobsets"][0]["selections"]
        producer = registered["producer"]
        assert producer["authority"] == "fixture-evaluator" and ordinal == "0"
        with closing(sqlite3.connect(evaluator_config["journal"])) as journal:
            (identity, report), = journal.execute(
                "SELECT source, report FROM hydra_eval_attempts JOIN hydra_eval_reports USING (invocation, number) "
                "WHERE invocation = ? AND number = '0' AND ordinal = ? AND (outcome IS NOT NULL) = ?",
                (str(run_id), ordinal, sealed))
        operation_source = b"\0hydra.jobset-operation.v1" + bytes(producer["operation"])
        assert identity == operation_source + bytes(producer["journalSource"])
        drv = receipt["result"]["derivationPath"]
        expected = receipt["result"]["path"] if managed else None
        report = json.loads(report)
        if managed:
            # Iets includes system and scheduling metadata beyond the scripted report.
            report = {field: report[field] for field in ("attrPath", "drvPath", "outputs")}
        reported = dict.fromkeys(outputs) if joint else {"out": expected}
        assert report == {"attrPath": ["job"], "drvPath": drv, "outputs": reported}
        assert json.loads(evidence) == {"derivationPath": drv, "outputs": [[k, reported[k]] for k in sorted(reported)]}
        assert json.loads(native) == receipt and receipt["binding"] == {
            "request": key, "generation": "0", "operation": operation, "claimant": claimant,
            "assignment": int(assignment), "descriptor": descriptor.decode(),
        }
        handle = json.loads(reference)
        assert handle["destination"] == "verified-receiver" and handle["directory"] == str(roots)
        assert handle["key"] == f"native-publication-81-{key}-0-{operation}"
        manifest = json.loads((roots / (handle["key"] + ".json")).read_bytes())
        assert manifest["identity"] == handle["identity"] and manifest["rootPaths"] == [receipt["result"]["path"]]
        return producer["historyEpoch"], identity, reference

    def stored_receipt(receipt):
        with closing(sqlite3.connect(database)) as db:
            (raw,), = db.execute(
                "SELECT native_result FROM hydra_native_publications WHERE request_id = ? AND generation = '0'",
                (receipt["binding"]["request"],))
        assert json.loads(raw) == receipt
        return raw

    def replace_receipt(receipt, expected, replacement):
        with closing(sqlite3.connect(database)) as db, db:
            for table, column in [("hydra_reserved_evidenced_requests", "success_reference"),
                                  ("hydra_native_publications", "native_result")]:
                changed = db.execute(
                    f"UPDATE {table} SET {column} = ? WHERE request_id = ? AND generation = '0' AND {column} = ?",
                    (replacement, receipt["binding"]["request"], expected))
                assert changed.rowcount == 1

    def check_joint(port, publishing):
        trigger = request(port, "joint", timeout=20)
        assert trigger["durable"] and not trigger["replayed"], trigger
        run_id = trigger["runId"]

        def published():
            with closing(sqlite3.connect(database)) as db:
                return db.execute(
                    "SELECT count(*) FROM hydra_native_publications "
                    "WHERE EXISTS (SELECT 1 FROM hydra_scoped_reserved_evaluation_grants WHERE slot_held = 0)"
                ).fetchone() == (2,)

        wait_for(published, "both output publications and evaluator release")
        stop(publishing)
        port, _ = start_gateway("gateway-joint-reader")
        completed = receipts()
        check_charges(*completed)
        by_name = {r["result"]["outputName"]: r for r in completed}
        assert len(completed) == 2 and by_name.keys() == outputs.keys()
        origins = {}
        for name, receipt in by_name.items():
            verify_receipt(receipt, (drv, outputs[name]), name)
            origins[name] = publication_origin("joint", run_id, receipt)
        check_launches([("joint", run_id, None)])
        epoch, identity, reference = origins["dev"]
        assert origins["out"][:2] == (epoch, identity) and origins["out"][2] != reference
        receiver = gateway_config["remote"]["realizationWorker"]["publication"]["store"]
        received = destination_root / "nix" / "store"
        assert (received / Path(outputs["out"]).name).read_text() == "program"
        dependency = (received / Path(outputs["dev"]).name).read_text()
        headers = received / Path(dependency).name
        assert headers.read_text() == "headers"
        selections = gateway_config["jobsets"][0]["selections"]
        assert launch_log.read_text().splitlines() == ["build", "build"]

        def history(live, *, crossed=False):
            detail = request(port, path=f"/runs/{epoch}/{run_id}", timeout=20)
            assert detail["epoch"] == epoch and detail["run"]["id"] == run_id, detail
            run = detail["run"]
            assert run["status"] == "succeeded" and run["evaluation"]["status"] == "succeeded", run
            assert [b["selection"] for b in run["builds"]] == selections, run
            for build in run["builds"]:
                name = build["selection"]["output"]
                assert build["status"] == "succeeded" and build["derivationPath"] == drv, build
                assert build["reportedPath"] is None and build["outputPath"] == (outputs[name] if live else None), build
                assert build["publication"]["destination"] == "verified-receiver", build
                assert build["publication"]["retained"] is live, build
                assert build["worker"] == (None if crossed and name == "dev" else "native"), build
                if not live and name == "out":
                    assert build["publication"]["message"] == "selected outputs unavailable together", build
            return run["builds"]

        offset = trace.stat().st_size
        visible = history(True)
        # A pair of independent singleton observations cannot establish this read.
        commands = [json.loads(line) for line in trace.read_bytes()[offset:].splitlines()]
        prefix = ["--extra-experimental-features", "nix-command", "--store", receiver]
        capture = prefix + ["path-info", "--recursive", "--json", "--json-format", "2", "--"]
        capture += [outputs[selection["output"]] for selection in selections]
        assert any(a == b == capture and verify == prefix + ["store", "verify", "--stdin"]
                   for a, verify, b in zip(commands, commands[1:], commands[2:])), commands

        # Individual rechecks still succeed when only the joint path-info fails.
        reject_joint.touch()
        try:
            history(False)
        finally:
            reject_joint.unlink()

        root = roots / (json.loads(reference)["key"] + ".root-0")
        sibling = roots / (json.loads(origins["out"][2])["key"] + ".root-0")
        saved = headers.rename(work / "saved-input")
        try:
            history(False)
            assert root.is_symlink() and sibling.is_symlink() and not headers.exists()
        finally:
            saved.rename(headers)
        assert history(True) == visible

        # Cross only dev's dispatch. Keep its result bytes and both roots intact.
        dev = by_name["dev"]
        original = stored_receipt(dev)
        crossed = json.dumps(dev | {"binding": by_name["out"]["binding"]},
                             sort_keys=True, separators=(",", ":")).encode()
        replace_receipt(dev, original, crossed)
        try:
            history(False, crossed=True)
        finally:
            replace_receipt(dev, crossed, original)
        assert history(True) == visible

        # Losing the indirect root can also remove its entry from Nix's GC inventory.
        root.unlink()
        history(False)
        assert not root.is_symlink() and sibling.is_symlink()
        assert receipts() == completed
        check_launches([("joint", run_id, None)])
        check_charges(*completed)
        assert launch_log.read_text().splitlines() == ["build", "build"]
        print("One job's two publications required a shared receiver read and both original dispatches")

    def check_launches(runs):
        def samples(role):
            entries = (work / f"{role}-grants").read_bytes().splitlines()
            assert len(entries) == len(runs)
            grants = []
            for entry in entries:
                grant, = json.loads(entry)
                grants.append(grant)
            return grants

        if not joint:
            assert samples("worker") == [receipt["binding"] for _, _, receipt in runs]
            assert (work / "installables").read_text().splitlines() == [
                receipt["result"]["derivationPath"] + "^out" for _, _, receipt in runs]
        reports = []
        with closing(sqlite3.connect(database)) as db, closing(sqlite3.connect(evaluator_config["journal"])) as journal:
            for (token, run_id, _), launch in zip(runs, samples("producer")):
                (raw, descriptor), = db.execute(
                    "SELECT j.binding, g.descriptor FROM hydra_jobset_runs j "
                    "JOIN hydra_scoped_reserved_evaluation_requests r ON r.request_id = CAST(j.invocation AS TEXT) "
                    "JOIN hydra_scoped_reserved_evaluation_grants g USING (request_id, generation) "
                    "WHERE j.trigger = ? AND j.invocation = ? AND r.generation = '0' AND r.state = 'succeeded' "
                    "AND r.winning_operation = g.operation AND g.operation = '0' AND g.claimant = '0' "
                    "AND g.assignment = '0' AND g.expected IS NULL AND g.slot_held = 0",
                    (token.encode(), run_id))
                producer_binding = json.loads(raw)["producer"]
                profile = bytes(producer_binding["journalSource"])
                assert json.loads(profile) == dict(profile="evaluation", executable=str(producer),
                                                   source=str(source), evaluationArgs=[])
                assert json.loads(descriptor) == dict(invocation=str(run_id), attempt="0",
                    authority="fixture-evaluator", profile="evaluation", profileBinding=profile.decode(),
                    operation=producer_binding["operation"], requiresAuthority=False)
                assert launch == dict(request=str(run_id), generation="0", operation="0", claimant="0",
                                      assignment=0, descriptor=descriptor.decode())
                (report,), = journal.execute(
                    "SELECT report FROM hydra_eval_attempts JOIN hydra_eval_reports USING (invocation, number) "
                    "WHERE invocation = ? AND number = '0' AND ordinal = '0' AND next_ordinal = '1' AND outcome = ?",
                    (str(run_id), b'"completed"'))
                reports.append(report)
        assert invocations.read_bytes() == b"".join(reports)

    def check_run_page(page, epoch, run_id, retained_path):
        # A slow retention scan can exceed the frontend timeout. Retry only this GET.
        for attempt in range(3):
            try:
                html = page(f"/run/{epoch}/{run_id}")
                break
            except HTTPError as error:
                if error.code != 502 or attempt == 2:
                    raise
                error.close()
        assert f"Run {run_id} of jobset" in html and f"/build/{epoch}/{run_id}/" in html
        assert "<code>job</code>" in html and ">out</a>" in html and "succeeded (recorded)" in html
        assert "Publication destination <strong>verified-receiver</strong>" in html
        if retained_path:
            assert "Current retention verified for this read" in html and f"<code>{first[1]}</code>" in html
            assert "Current retention is unconfirmed" not in html
        else:
            assert "Current retention is unconfirmed" in html and str(first[1]) not in html
            assert "Current retention verified for this read" not in html

    with ExitStack() as cleanup:
        def start(program, config, address, label, port):
            target = work / f"{label}.json"
            target.write_text(json.dumps(config))
            log_path = work / f"{label}.log"
            with log_path.open("w") as log:
                env = worker_environment if program == worker else environment
                process = subprocess.Popen([program, target, str(address)], env=env,
                                           stdout=log, stderr=subprocess.STDOUT)
            cleanup.callback(stop, process)

            def listening():
                if process.poll() is not None:
                    raise RuntimeError(log_path.read_text())
                with socket.create_connection(("127.0.0.1", port), timeout=0.2):
                    return True

            wait_for(listening, f"{label} listening")
            return process

        cut_enabled = threading.Event()
        cut_enabled.set()
        proxy = cleanup.enter_context(DropWorkerReply(
            worker_port, lambda _: cut_enabled.is_set() and receipts(), paused=bool(managed),
        ))
        gateway_config = {
            "tools": {"iets": str(producer), "nix": nix, "nixStore": nix_store,
                      "store": store, "storeDir": str(store_root)},
            "jobsets": [{"project": "demo", "name": "native", "source": str(source),
                         "selections": [{"name": ["job"], "output": "out"}]}],
            "remote": {
                "evaluator": {"authority": "fixture-evaluator", "host": "127.0.0.1", "port": evaluator_port,
                              "iets": str(producer)},
                "profiles": [{"project": "demo", "jobset": "native", "profile": "evaluation"}],
                "registry": {"backend": "sqlite", "database": str(database), "executable": sqlite},
                "reservations": {"pool": "native", "slots": slots},
                "realizationWorker": {"name": "native", "host": "127.0.0.1", "port": proxy.server_address[1],
                                      "dynamicScope": scope},
            },
        }
        if joint:
            trace = work / "receiver-commands"
            reject_joint = work / "reject-joint"
            traced = work / "gateway-nix"
            traced.write_text(f"""#!{sys.executable}
import json, os, sys
with open({str(trace)!r}, "a") as log:
    print(json.dumps(sys.argv[1:]), file=log)
if os.path.exists({str(reject_joint)!r}) and "path-info" in sys.argv and set({list(outputs.values())!r}) <= set(sys.argv):
    sys.exit(1)
os.execv({nix!r}, [{nix!r}, *sys.argv[1:]])
""")
            traced.chmod(0o700)
            gateway_config["tools"]["nix"] = str(traced)
            gateway_config["jobsets"][0]["selections"] = [
                {"name": ["job"], "output": name} for name in reversed(outputs)]
            gateway_config["remote"]["realizationWorker"]["port"] = worker_port
        if siblings or joint:
            gateway_config["remote"]["evaluationAdmission"] = {"pool": "evaluation", "slots": 1}
        if managed:
            gateway_config["jobsets"][0]["evaluationArgs"] = args
            gateway_config["remote"]["profiles"][0]["managedExecution"] = True
            gateway_config["remote"]["evaluationAdmission"] = {"pool": "evaluation", "slots": 1}
        if retained:
            gateway_config["remote"]["realizationWorker"]["publication"] = {
                "sourceStore": store, "destination": "verified-receiver",
                "store": f"local?root={destination_root}&store={store_root}", "rootDirectory": str(roots),
                "authority": 81,
            }

        if planning:
            scheduler, oracle_program = planning
            gateway_config["remote"].update(
                plannedRealization=True, headlessReconciliation=True,
                evaluationAdmission={"pool": "evaluation", "slots": 1},
            )
            scheduler_port = allocate_port()
            gate_port = allocate_port()
            controller_file = work / "controller.json"
            controller_file.write_text(json.dumps(gateway_config | {
                "realizationPlanner": {"host": "127.0.0.1", "port": gate_port, "timeoutMs": 10000},
            }))

        def launch(label, *args):
            with (work / (label + ".log")).open("w") as log:
                process = subprocess.Popen(args, env=environment, stdout=log, stderr=subprocess.STDOUT)
            cleanup.callback(stop, process)
            return process

        def interrupt(process):
            process.kill()
            assert process.wait(timeout=3) == -signal.SIGKILL

        def start_gateway(label):
            port = allocate_port()
            return port, start(gateway, gateway_config, port, label, port)

        last_observation = None

        def succeeded(port, output, run_status="succeeded"):
            nonlocal last_observation
            # Retention reads include a Nix GC root scan on the host.
            latest = request(port, timeout=20 if retained else 4)["jobset"]["latest"]
            last_observation = latest
            if latest["status"] != run_status or not latest["builds"]:
                return False
            build, = latest["builds"]
            if retained:
                published = build.get("publication") or {}
                if published.get("destination") != "verified-receiver" or not published.get("retained"):
                    return False
            return build["status"] == "succeeded" and build["outputPath"] == str(output) and build["worker"] == "native"

        running_evaluator = start(evaluator, evaluator_config, f"127.0.0.1:{evaluator_port}", "evaluator", evaluator_port)
        running_worker = start(worker, worker_config, f"127.0.0.1:{worker_port}", "worker", worker_port)
        if joint:
            check_joint(*start_gateway("gateway-joint"))
            return
        gateway_label = "gateway-before-cut"
        gateway_port, first_gateway = start_gateway(gateway_label)
        if retained:
            cleanup.callback(unblock)
            # Do not expose EOF until this gateway can no longer start
            # publication by recovering the committed receipt from SQLite.
            proxy.disconnect.clear()
            cleanup.callback(proxy.disconnect.set)
        first_token = "first"
        if managed:
            web_port = allocate_port()
            with web_pages(web_server, work, web_port, gateway_port) as page:
                form = page()
                field = re.search(r'name="triggerId"\s+value="([0-9a-f-]{36})"', form)
                assert field and "Evaluate jobset" in form
                first_token = field[1]
                confirmation = page(token=first_token)
                fresh = re.search(r"Evaluation request registered as run ([0-9]+)\.", confirmation)
                assert fresh, confirmation
                first_id = int(fresh[1])
            saved = wait_for(citation_and_grant, "the first cited job has a held grant")
            interrupt(first_gateway)
            assert citation_and_grant() == saved
            first = managed_job(first_id, False)
            intent, grant = saved
            assert intent[1:6] == (str(first_id), "0", b'["job"]', b"out", "0"), intent
            assert json.loads(intent[6]) == {"derivationPath": first[0], "outputs": [["out", str(first[1])]]}
            # SQLite biases unsigned request keys into signed integers.
            assert grant[0] == str(intent[0] + 2**63) and grant[-1] == 1, grant
            with closing(sqlite3.connect(database)) as db:
                assert not db.execute("SELECT 1 FROM hydra_evidenced_worker_launches").fetchall()
            assert not receipts() and not launch_log.exists() and not first[1].exists()
            proxy.server_activate()

        threading.Thread(target=proxy.serve_forever, daemon=True).start()
        cleanup.callback(proxy.shutdown)
        if managed:
            gateway_label = "gateway-after-citation"
            gateway_port, first_gateway = start_gateway(gateway_label)
        else:
            first_id = request(gateway_port, first_token)["runId"]
        if planning:
            # A committed trigger is insufficient. An empty advice reply must
            # leave both the proposal and reservation inventories empty.
            incompatible = json.loads(json.dumps(gateway_config))
            del incompatible["remote"]["plannedRealization"]
            target = work / "direct.json"
            target.write_text(json.dumps(incompatible))
            failed = subprocess.run([gateway, target, str(allocate_port())], env=environment,
                                    capture_output=True, text=True, timeout=15)
            assert failed.returncode and "cannot use completion mode shared: different" in failed.stderr, failed
            planner = launch("scheduler", scheduler, f"127.0.0.1:{scheduler_port}")
            oracle = launch("gate", oracle_program, work, f"127.0.0.1:{gate_port}", f"127.0.0.1:{scheduler_port}", "native")
            issuer = launch("controller", gateway, "--reconcile", controller_file)
            wait_for(lambda: len((work / "empty-plans").read_text().splitlines()) >= 2,
                     "repeated empty advice on a nonempty inventory")
            with closing(sqlite3.connect(database)) as db:
                (encoded,), = db.execute("SELECT request_id FROM hydra_realization_intents")
                offer = f"{encoded + 2**63}/0"
                assert not db.execute("SELECT 1 FROM hydra_grant_proposals").fetchall()
                assert not db.execute("SELECT 1 FROM hydra_reserved_evidenced_requests").fetchall()
            assert not launch_log.exists()
            assert {line.split()[0] for line in (work / "empty-plans").read_text().splitlines()} == {offer}
            (work / "allow-plan").touch()
        if not proxy.cut.wait(timeout=30):
            processes = {"evaluator": running_evaluator, "worker": running_worker, gateway_label: first_gateway}
            evidence = worker_cut_timeout(work, Path(evaluator_config["journal"]), database, proxy, processes, first[1])
            raise AssertionError(
                "Timed out waiting for the proxy to drop a reply after worker completion. "
                "Diagnostic samples follow.\n" + json.dumps(evidence, indent=2)
            )
        if planning:
            interrupt(issuer)
            stop(oracle)
            stop(planner)
        interrupt(first_gateway)
        proxy.disconnect.set()
        stop(running_worker)
        cut_enabled.clear()
        if managed:
            assert citation_and_grant() == saved
        first_receipt, = receipts()
        verify_receipt(first_receipt, first)
        check_charges(first_receipt)
        contents = "hydra-fresh-first"
        if retained:
            check_attempt(first_id, False)
            with closing(sqlite3.connect(database, timeout=1)) as ledger:
                assert not ledger.execute("SELECT 1 FROM hydra_native_publications").fetchall()
            assert not list(roots.glob("*.root-0"))
            dependency, = run_tool(nix_store, "--store", store, "-q", "--references", first[1]).splitlines()
            received = destination_root / "nix" / "store" / first[1].name
            received_input = received.parent / Path(dependency).name
            assert not received.exists() and not received_input.exists()
            contents += "\n" + dependency
        assert first[1].read_text() == contents
        assert launch_log.read_text().splitlines() == ["build"]

        if not retained:
            run_tool(nix, "--store", store, "store", "delete", "--ignore-liveness", str(first[1]))
            assert not first[1].exists()
        replacement_port, publisher = start_gateway("gateway-after-cut")
        if planning:
            # Existing receipts remain consumable with no worker or planner.
            launch("controller-recovered", gateway, "--reconcile", controller_file)
        if managed:
            # Observe the commit directly, before any status request to this gateway.
            def committed():
                with closing(sqlite3.connect(database)) as db:
                    return db.execute("SELECT 1 FROM hydra_native_publications").fetchone()

            wait_for(committed, "publication commit with the worker offline")
            committed_reference = publication_reference()
            interrupt(publisher)
            assert publication_reference() == committed_reference
            check_attempt(first_id, False)
            source_closure = closure_metadata(store)
            run_tool(nix, "--store", store, "store", "delete", "--ignore-liveness", str(first[1]))
            assert not first[1].exists()
            replacement_port, _ = start_gateway("gateway-after-publication")

        def await_success(output, label, run_status="succeeded"):
            try:
                wait_for(lambda: succeeded(replacement_port, output, run_status), label)
            except RuntimeError as error:
                error.add_note(f"Last gateway observation: {last_observation}")
                raise

        if retained:
            await_success(first[1], "recover publication before producer seal", "pending")
            assert last_observation["id"] == first_id and last_observation["evaluation"]["status"] == "pending"
            check_attempt(first_id, False)
            receiver = gateway_config["remote"]["realizationWorker"]["publication"]["store"]
            reference = publication_reference()
            closure = closure_metadata(receiver)
            assert set(closure) == {str(first[1]), dependency}, closure
            if managed:
                assert reference == committed_reference and closure == source_closure
                assert citation_and_grant() == saved and not first[1].exists()
                origin = publication_origin(first_token, first_id, first_receipt, sealed=False)
                epoch, _, retained_reference = origin
                assert retained_reference == committed_reference
                with web_pages(web_server, work, web_port, replacement_port) as page:
                    replayed = page(token=first_token)
                    assert f"This request was already registered as run {first_id}." in replayed
                    assert f'/jobset/demo/native/run/{epoch}/{first_id}"' in replayed
                    check_run_page(page, epoch, first_id, True)
                check_attempt(first_id, False)
            else:
                assert closure == closure_metadata(store)
            assert received.read_text() == contents
            assert received_input.read_text() == "dependency bytes"
            release()
        await_success(first[1], "recover the exact result after losing completion reply")
        assert receipts() == [first_receipt]
        assert launch_log.read_text().splitlines() == ["build"]
        if retained:
            replay = request(replacement_port, first_token, timeout=20)
            assert replay["durable"] and replay["replayed"] and replay["runId"] == first_id, replay
            assert last_observation["id"] == first_id and last_observation["evaluation"]["status"] == "succeeded"
            check_attempt(first_id, True)
            if not managed:
                run_tool(nix, "--store", store, "store", "delete", "--ignore-liveness", str(first[1]))
            assert not first[1].exists() and succeeded(replacement_port, first[1])
            if managed:
                assert citation_and_grant() == saved
                assert closure_metadata(receiver) == closure
                assert received.read_text() == contents and received_input.read_text() == "dependency bytes"
                assert publication_origin(first_token, first_id, first_receipt) == origin

            if managed or planning:
                def evaluation_released():
                    with closing(sqlite3.connect(database)) as db:
                        (held,), = db.execute("SELECT slot_held FROM hydra_scoped_reserved_evaluation_grants")
                    return held == 0

                wait_for(evaluation_released, "evaluator to release its original slot")
            link, = roots.glob("*.root-0")
            link.unlink()
            cold_port, cold = start_gateway("gateway-after-root-loss")
            latest = request(cold_port)["jobset"]["latest"]
            historical, = latest["builds"]
            assert historical["status"] == "succeeded" and historical.get("outputPath") is None
            assert historical["worker"] == "native" and historical["publication"] == {
                "destination": "verified-receiver", "retained": False, "message": "Current retention is unconfirmed",
            }
            assert received.read_text() == contents and not link.exists()
            if managed:
                with web_pages(web_server, work, web_port, cold_port) as page:
                    check_run_page(page, epoch, first_id, False)
                assert publication_origin(first_token, first_id, first_receipt) == origin
                check_attempt(first_id, True)
            assert receipts() == [first_receipt] and publication_reference() == reference
            assert launch_log.read_text().splitlines() == ["build"]
            stop(cold)

        check_charges(first_receipt)
        if planning:
            assert (work / "submitted").read_text().splitlines() == [offer]
            assert (work / "selected").read_text().splitlines() == [offer]
            with closing(sqlite3.connect(database)) as db:
                (raw,), = db.execute("SELECT binding FROM hydra_jobset_runs")
                producer_binding = json.loads(raw)["producer"]
                grant, = db.execute("SELECT request_id, generation, operation, claimant, assignment, descriptor, "
                                     "slot_held FROM hydra_scoped_reserved_evaluation_grants")
                assert grant[:5] == (str(first_id), "0", "0", "0", "0") and grant[6] == 0
                assert json.loads(grant[5]) == {
                    "invocation": str(first_id), "attempt": "0", "authority": "fixture-evaluator",
                    "profile": "evaluation", "operation": producer_binding["operation"],
                    "profileBinding": bytes(producer_binding["journalSource"]).decode(), "requiresAuthority": False,
                }
                proposal, = db.execute(
                    "SELECT p.scope, p.request_id || '/' || p.generation, p.operation, p.claimant, p.expected, "
                    "p.descriptor, p.receipt FROM hydra_grant_proposals p")
            binding = first_receipt["binding"]
            assert proposal == (b"native-realization/native", offer, binding["operation"], binding["claimant"],
                                None, binding["descriptor"].encode(), str(binding["assignment"])), proposal
            assert offer == f"{binding['request']}/{binding['generation']}"
            epoch, _, original = publication_origin(first_token, first_id, first_receipt)
            assert original == reference
            run = request(replacement_port, path=f"/runs/{epoch}/{first_id}", timeout=20)["run"]
            assert run["id"] == first_id and run["builds"] == [historical]
            print("Recovered the exact planned publication after losing the worker reply and planner")
            return
        if managed:
            print("Recovered the managed Iets selection before seal, verified its destination after source deletion "
                  "and hid the path after root loss", flush=True)
            return
        replacement_worker = start(worker, worker_config, f"127.0.0.1:{worker_port}", "replacement-worker", worker_port)
        select(second[0])
        unrelated = request(replacement_port, "second")
        await_success(second[1], "unrelated derivation on the same worker scope")
        preserved, second_receipt = receipts()
        verify_receipt(second_receipt, second)
        check_charges(first_receipt, second_receipt)
        assert preserved == first_receipt
        assert second_receipt["binding"]["request"] != first_receipt["binding"]["request"]
        assert second[1].read_text() == "hydra-fresh-second"
        assert launch_log.read_text().splitlines() == ["build", "build"]

        if retained:
            # Same job, report, derivation and receiver bytes. The missing root
            # of the first publication must stay missing after the third succeeds.
            runs = [("first", first_id, first_receipt),
                    ("second", unrelated["runId"], second_receipt)]
            origins = [publication_origin(*run) for run in runs]
            assert origins[0][2] == reference
            select(first[0])
            repeated = request(replacement_port, "third")
            assert repeated["durable"] and not repeated["replayed"], repeated
            await_success(first[1], "publish identical output under a fresh trigger", "pending")
            release()
            await_success(first[1], "finish the third run")
            _, _, third_receipt = receipts()
            verify_receipt(third_receipt, first)
            assert third_receipt["result"] == first_receipt["result"]
            assert closure_metadata(receiver) == closure and received.read_text() == contents
            runs.append(("third", repeated["runId"], third_receipt))
            origins.append(publication_origin(*runs[-1]))
            for column in zip(*origins):
                assert len(set(column)) == len(runs), column
            def all_released():
                with closing(sqlite3.connect(database)) as db:
                    (count,), = db.execute("SELECT count(*) FROM hydra_scoped_reserved_evaluation_grants WHERE slot_held = 0")
                    return count == len(runs)

            wait_for(all_released, "release the three evaluator grants")
            check_launches(runs)
            stop(publisher)
            stop(replacement_worker)
            # The third run recreated the first source output. Remove it again
            # before asking a cold gateway which occurrence is still retained.
            run_tool(nix, "--store", store, "store", "delete", "--ignore-liveness", str(first[1]))
            assert not first[1].exists()
            cold_port, _ = start_gateway("gateway-after-identical-output")
            assert request(cold_port, "first", timeout=20) == replay
            try:
                request(cold_port, path=f"/runs/{origins[0][0]}/{repeated['runId']}", timeout=20)
            except HTTPError as error:
                with error:
                    assert error.code == 404 and json.load(error)["code"] == "unknown_run"
            else:
                raise AssertionError("third run accepted the first run's epoch")

            # Cross only the first run's reference. The third run has the same
            # output and a live root, but its handle names a different dispatch.
            def replace_first_reference(expected, replacement):
                with closing(sqlite3.connect(database)) as db, db:
                    changed = db.execute(
                        "UPDATE hydra_native_publications SET retention_reference = ? "
                        "WHERE request_id = ? AND generation = ? AND retention_reference = ?",
                        (replacement, first_receipt["binding"]["request"],
                         first_receipt["binding"]["generation"], expected))
                    assert changed.rowcount == 1

            live_reference = origins[2][2]
            replace_first_reference(reference, live_reference)
            try:
                crossed = request(cold_port, path=f"/runs/{origins[0][0]}/{first_id}", timeout=20)
                assert crossed["epoch"] == origins[0][0] and crossed["run"]["id"] == first_id, crossed
                hidden, = crossed["run"]["builds"]
                assert hidden == historical | {"publication": historical["publication"] | {
                    "message": "Current retention verification failed",
                }}, crossed
                third = request(cold_port, path=f"/runs/{origins[2][0]}/{repeated['runId']}", timeout=20)
                assert third["epoch"] == origins[2][0] and third["run"]["id"] == repeated["runId"], third
                visible, = third["run"]["builds"]
                assert visible["publication"]["retained"] and visible["outputPath"] == str(first[1]), third
            finally:
                replace_first_reference(live_reference, reference)

            # Keep the third request's root live and its two SQL receipt copies
            # equal. A receipt for the same output under the first grant must
            # still fail the worker's exact dispatch check.
            third_bytes, first_bytes = stored_receipt(third_receipt), stored_receipt(first_receipt)
            replace_receipt(third_receipt, third_bytes, first_bytes)
            try:
                crossed = request(cold_port, path=f"/runs/{origins[2][0]}/{repeated['runId']}", timeout=20)
                assert crossed["epoch"] == origins[2][0] and crossed["run"]["id"] == repeated["runId"], crossed
                hidden, = crossed["run"]["builds"]
                assert hidden == historical | {"worker": None}, crossed
                assert (roots / (json.loads(live_reference)["key"] + ".root-0")).is_symlink()
            finally:
                replace_receipt(third_receipt, first_bytes, third_bytes)

            assert request(cold_port, "third", timeout=20) == repeated | {"replayed": True}
            for (token, run_id, receipt), (epoch, _, ref) in zip(runs, origins):
                detail = request(cold_port, path=f"/runs/{epoch}/{run_id}", timeout=20)
                assert detail["epoch"] == epoch and detail["run"]["id"] == run_id
                build, = detail["run"]["builds"]
                assert build["selection"] == {"name": ["job"], "output": "out"}
                assert build["status"] == "succeeded"
                assert build["derivationPath"] == receipt["result"]["derivationPath"]
                live = token != "first"
                root = roots / (json.loads(ref)["key"] + ".root-0")
                assert root.is_symlink() == live
                assert build["publication"]["destination"] == "verified-receiver"
                assert build["publication"]["retained"] is live
                if not live:
                    assert build == historical, detail
                if token == "third":
                    assert build == visible, detail
                assert build["outputPath"] == (receipt["result"]["path"] if live else None), detail
            assert not first[1].exists() and closure_metadata(receiver) == closure
            assert received.read_text() == contents and received_input.read_text() == "dependency bytes"
            assert request(cold_port, timeout=20)["jobset"]["latest"]["id"] == repeated["runId"]
            assert [publication_origin(*run) for run in runs] == origins
            assert receipts() == [first_receipt, second_receipt, third_receipt]
            check_charges(first_receipt, second_receipt, third_receipt)
            check_launches(runs)
            assert launch_log.read_text().splitlines() == ["build"] * 3

    if retained:
        print("Replacement recovered publication before seal and distinguished two runs with identical output "
              "after only one lost its root")
    else:
        print("HTTP dynamic worker retained exact unknown outputs across a lost completion reply and replacement")


if __name__ == "__main__":
    if sys.argv[1] == "--dynamic":
        dynamic_fixture(*sys.argv[2:])
    elif sys.argv[1] == "--managed-published":
        dynamic_fixture(*sys.argv[6:], retained=True, managed=sys.argv[2:6])
    elif sys.argv[1] == "--planned-published":
        dynamic_fixture(*sys.argv[4:], retained=True, planning=sys.argv[2:4])
    elif sys.argv[1] == "--published":
        dynamic_fixture(*sys.argv[2:], retained=True)
        directory = Path(sys.argv[-1]) / "joint"
        directory.mkdir()
        dynamic_fixture(*sys.argv[2:-1], directory, retained=True, joint=True)
    else:
        fixture(*sys.argv[1:])
