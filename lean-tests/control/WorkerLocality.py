"""Compare input NAR registrations with HTTP response bodies for named worker dispatch."""

from contextlib import ExitStack, closing
from io import StringIO
import json
import os
from pathlib import Path
import runpy
import socket
import sqlite3
import subprocess
import sys
import threading


def tool(*args):
    return subprocess.check_output(args, text=True, timeout=30).strip()


def inventory(nix, store):
    # These are tiny, otherwise empty private stores. Check independently of the probe.
    data = tool(nix, "--store", store, "path-info", "--all", "--json", "--json-format", "2")
    return {row["storeDir"] + "/" + name: (row["narSize"], row["narHash"])
            for name, row in json.loads(data)["info"].items()}


def check_grants(ledger, offers):
    with closing(sqlite3.connect(ledger)) as db:
        rows = db.execute("""
            SELECT r.state, g.slot_held, l.state, g.request_id, g.generation, g.operation,
                   g.claimant, g.assignment, g.descriptor
            FROM hydra_resource_reserved_grants g
            JOIN hydra_resource_reserved_requests r USING(request_id, generation)
            LEFT JOIN hydra_resource_worker_launches l USING(request_id, generation, assignment)
            WHERE r.winning_operation = g.operation ORDER BY g.request_id
        """).fetchall()
        assert len(rows) == len(offers), rows
        for i, (row, offer) in enumerate(zip(rows, offers)):
            assert row[3:8] == (str(2**63 + i), "0", offer["operation"], offer["claimant"], "0"), row
            assert json.loads(row[8]) == {"work": offer["descriptor"], "demand": offer["demand"]}
        assert db.execute("""
            SELECT request_id, generation, operation, CAST(resource AS TEXT), units
            FROM hydra_resource_reserved_charges ORDER BY request_id
        """).fetchall() == [row[3:6] + ("slot", 1) for row in rows]
        return [row[:3] for row in rows]


def check_proposal(ledger, receipt):
    # One preparation and one authoritative grant with byte-for-byte identical inputs.
    with closing(sqlite3.connect(ledger)) as db:
        proposal, = db.execute("""
            SELECT scope, request_id, generation, operation, claimant, expected, descriptor, receipt
            FROM hydra_grant_proposals
        """)
        grant, = db.execute("""
            SELECT request_id, generation, operation, claimant, expected, descriptor
            FROM hydra_resource_reserved_grants
        """)
        assert grant[4] is None and proposal == (b"build", *grant, receipt), (proposal, grant)
        return grant


def fixture(helpers, scheduler, worker, sqlite, nix, nix_store, system, bash, key, directory, lean, probe, server_script, cache_script):
    native = runpy.run_path(helpers)
    work = Path(directory)
    work.mkdir()
    origin = f"local?root={work / 'origin'}"
    os.environ["NIX_CONFIG"] += "\nsubstitute = false\n"
    builder = tool(nix, "--store", origin, "store", "add-path", "--name", "builder", "--", bash)
    expression = f"""
      let d = derivation {{
        name = "hydra-locality";
        system = {json.dumps(system)};
        builder = builtins.storePath {json.dumps(builder)};
        payload = builtins.toFile "payload" "same job\\n";
        args = [ "-c" ''set -eu; read -r line < "$payload"; printf %s "$line" > "$out"'' ];
      }};
      in {{ inherit (d) drvPath; output = d.outPath; }}
    """

    def instantiate(expr):
        return json.loads(tool(nix, "--store", origin, "eval", "--impure", "--json", "--expr", expr))

    paths = instantiate(expression)
    drv, output = paths["drvPath"], paths["output"]
    tool(nix, "--store", origin, "store", "sign", "--recursive", "--key-file", key, "--", drv)
    inputs = inventory(nix, origin)
    assert set(inputs) == set(tool(nix_store, "--store", origin, "-qR", drv).splitlines())
    assert len(inputs) == 3 and builder in inputs and drv in inputs and output not in inputs

    payload, = inputs.keys() - {builder, drv}

    def observe_group(port, target, present):
        # Two roots share a missing builder and the already registered payload.
        other = instantiate(expression.replace("hydra-locality", "second-job"))["drvPath"]
        assert other != drv
        assert set(tool(nix_store, "--store", origin, "-qR", other).splitlines()) == {other, builder, payload}
        second = inventory(nix, origin)[other][0]
        shared = inputs[builder][0]
        first = inputs[drv][0]
        result = json.loads(tool(lean, "-DwarningAsError=true", "--run", probe, "--live",
                                 str(port), origin, target, drv, other))
        assert result == [first + shared, second + shared, first + second + shared, None], result
        assert inventory(nix, target) == present
        print("worker observations: first, second, union, wrong scope", result)

    def instrument(root, label):
        # Count origin root queries. Fail the grouped read alone in the
        # unavailable case, keeping all four scalar observations intact.
        path = root / f"nix-probe-{label}"
        path.write_text(f"""#!{sys.executable}
import os, sys
args = sys.argv[1:]
if "path-info" in args and {origin!r} in args:
    roots = [arg for arg in args if arg.endswith(".drv")]
    if roots:
        with open({str(root / 'calls')!r}, "a") as log:
            print({label!r}, *roots, file=log)
        if len(roots) > 1 and {root.name == 'missing-group'}:
            sys.exit(1)
os.execv({nix!r}, [{nix!r}, *args])
""")
        path.chmod(0o700)
        return str(path)

    # Worker-specific endpoints distinguish their requests even on one host.
    cache = work / "cache"
    tool(nix, "copy", "--from", origin, "--to", f"{cache.as_uri()}?secret-key={key}", "--", drv)
    archives = {}

    def index_archive(path, size):
        info = cache / (Path(path).name[:32] + ".narinfo")
        fields = dict(line.split(": ", 1) for line in info.read_text().splitlines())
        assert fields["Sig"].startswith("hydra-derivation-replica-fixture:")
        assert fields["StorePath"] == path and int(fields["NarSize"]) == size
        assert fields["URL"].startswith("nar/") and int(fields["FileSize"]) > 0
        archives[path] = (fields["URL"], int(fields["FileSize"]))

    for path, (size, _) in inputs.items():
        index_archive(path, size)
    assert len({url for url, _ in archives.values()}) == len(inputs)
    Cache = runpy.run_path(server_script)["Cache"]
    snapshot = runpy.run_path(cache_script, init_globals={"json": json})["cache_snapshot"]

    def open_cache(stack):
        server = stack.enter_context(Cache(("127.0.0.1", 0), cache, StringIO()))
        threading.Thread(target=server.serve_forever, args=(0.05,), daemon=True).start()
        stack.callback(server.shutdown)
        return server

    def archive_bodies(rows):
        return [(r["url"], r["bytes"]) for r in rows if r["method"] == "GET" and r["url"].startswith("nar/")]

    def completed_requests(server):
        def read():
            with server.lock:
                rows = snapshot(server.log.getvalue())
            # wait_for retries falsey results. An empty log is a completed observation.
            return None if rows is None else (rows,)

        rows, = native["wait_for"](read, "pending cache requests")
        return rows

    def read_cache(server):
        rows = completed_requests(server)
        for row in rows:
            assert row["method"] in ("GET", "HEAD") and row["status"] == 200, row
        return rows

    # Probe the managed preparation gate directly. No grant or build is involved.
    with ExitStack() as stack:
        server = open_cache(stack)
        target = f"local?root={work / 'managed'}"
        url = f"http://127.0.0.1:{server.server_port}"
        command = [lean, "-DwarningAsError=true", "--run", probe, "--stage",
                   nix, nix_store, system, url, target, drv, output]
        env = dict(os.environ, NO_PROXY="127.0.0.1", no_proxy="127.0.0.1",
                   XDG_CACHE_HOME=str(work / "managed-cache"))
        assert not inventory(nix, target)
        expected = sorted(archives.values())
        for _ in range(2):  # Empty store, then a completely warm store.
            previous = read_cache(server)
            subprocess.run(command, env=env, timeout=30, check=True)
            received = read_cache(server)[len(previous):]
            bodies = sorted((r["url"], r["bytes"]) for r in received
                            if r["method"] == "GET" and r["url"].startswith("nar/"))
            assert bodies == expected, bodies
            assert inventory(nix, target) == inputs
            tool(nix_store, "--store", target, "--verify-path", "--", *inputs)
        # A missing body for an already registered dependency must block launch.
        missing = archives[payload][0]
        source = cache / missing
        withheld = work / "withheld"
        source.rename(withheld)
        try:
            failed = subprocess.run(command, env=env, timeout=30, capture_output=True)
            assert failed.returncode != 0, failed
            rows = completed_requests(server)
            assert any(row["url"] == missing and row["method"] == "GET" and
                       row["status"] == 404 for row in rows), rows
            assert inventory(nix, target) == inputs
        finally:
            withheld.rename(source)

    # The managed warm supervisor receives an advertised closure in its
    # execution store. Force a new advertisement observation on each call.
    with ExitStack() as stack:
        server = open_cache(stack)
        receiver = work / "advertised"
        target = f"local?root={receiver}"
        url = f"http://127.0.0.1:{server.server_port}"
        command = [lean, "-DwarningAsError=true", "--run", probe, "--stage-advertised",
                   nix, nix_store, system, url, target, drv, output]
        root_info = Path(drv).name[:32] + ".narinfo"

        def prepare(label, success):
            env = dict(os.environ, NO_PROXY="127.0.0.1", no_proxy="127.0.0.1",
                       XDG_CACHE_HOME=str(work / f"advertised-cache-{label}"))
            before = len(completed_requests(server))
            result = subprocess.run(command, env=env, timeout=30, capture_output=True, check=False)
            assert (result.returncode == 0) == success, result
            rows = completed_requests(server)[before:]
            if label != "absent":
                assert all(r["status"] == 200 for r in rows), rows
                assert any(r["url"] == root_info and r["method"] == "GET" for r in rows), rows
            return rows

        assert not inventory(nix, target)
        assert sorted(archive_bodies(prepare("cold", True))) == sorted(archives.values())
        assert inventory(nix, target) == inputs
        assert not archive_bodies(prepare("warm", True))
        tool(nix_store, "--store", target, "--verify-path", "--", *inputs)
        root_index = cache / root_info
        hidden = work / "hidden.narinfo"
        root_index.rename(hidden)
        try:
            rows = prepare("absent", False)
            assert any(r["url"] == root_info and r["status"] == 404 for r in rows), rows
            assert not archive_bodies(rows)
        finally:
            hidden.rename(root_index)
        damaged = receiver / payload.removeprefix("/")
        damaged.chmod(0o644)
        damaged.write_bytes(b"Same job\n")
        damaged.chmod(0o444)
        assert inventory(nix, target) == inputs
        assert not archive_bodies(prepare("corrupt", False))

    def monitored(root, label, target, retry):
        # The worker runs the ordinary Nix command. Preserve inventories on
        # both sides of each successful copy, even when losing its status.
        shim = root / f"copy-{label}"
        shim.write_text(f"""#!{sys.executable}
import fcntl, json, os, subprocess, sys
args = sys.argv[1:]
nix = {nix!r}
if args[:3] != ["--extra-experimental-features", "nix-command", "copy"]:
    os.execv(nix, [nix, *args])

def snapshot():
    return json.loads(subprocess.check_output([nix, "--store", {target!r}, "path-info",
                                               "--all", "--json", "--json-format", "2"]))

def identity():
    return [(s.st_dev, s.st_ino) for s in map(os.stat, {store_paths(root, label)!r})]

# Only inventory observations are serialized. The copies can overlap.
def observe(phase):
    with open({str(root / f"imports-{label}")!r}, "a") as log:
        fcntl.flock(log, fcntl.LOCK_EX)
        pin = identity()
        rows = snapshot()
        assert pin == identity()
        print(json.dumps([phase, args, pin, rows]), file=log)

observe("before")
subprocess.run([nix, *args], check=True)
observe("after")
if {retry!r} and not os.path.exists({str(root / 'resume')!r}):
    with open({str(root / 'copied')!r}, "a") as log:
        log.write("ok")
    sys.exit(19)
""")
        shim.chmod(0o700)
        return str(shim)

    def store_paths(root, label):
        path = root / label
        return [str(path), str(path / "nix/store"), str(path / "nix/var/nix/db/db.sqlite")]

    def info(store, *roots):
        query = ["--recursive", "--", *roots] if roots else ["--all"]
        return json.loads(tool(nix, "--store", store, "path-info", "--json", "--json-format", "2", *query))

    checks = []

    def trial(stack, name, expected, advice, reverse=False, seed=None, accounting=None):
        http = name.startswith("http-")
        retry = name.startswith("http-retry-")
        delayed = name == "http-delayed-receipt"
        pair = seed is not None
        trace = http and (pair or retry)
        batch = jobs if pair else [paths]
        root = work / name
        root.mkdir()
        ledger, registrations = root / "ledger.sqlite", root / "registrations.sqlite"
        config = root / "queue.json"
        limits = [{"name": "slot", "maximum": len(batch)}]
        targets = [f"local?root={root / label}" for label in ("first", "second")]
        # Same missing path count at each worker. Reverse the two cached inputs
        # to rule out a planner which always switches to the second worker.
        if not pair:
            seed = [{builder}, {payload}] if reverse else [{payload}, {builder}]
        for target, present in zip(targets, seed):
            tool(nix, "copy", "--from", origin, "--to", target, "--", *sorted(present))
        before = [inventory(nix, target) for target in targets]
        source = inventory(nix, origin) if pair else inputs
        assert before == [{path: source[path] for path in present} for present in seed], before
        queue = {
            "sqlite": sqlite, "ledger": str(ledger), "registrations": str(registrations),
            "pool": "build", "resourceLimits": limits, "evaluationScopes": [],
            "reportAuthority": name, "realizationWorkers": [],
            "realizationEligibility": {"nix": nix, "nixStore": nix_store, "workers": []},
        }

        if trace:
            identities = []
            for label in ("first", "second"):
                handles = []
                for path in store_paths(root, label):
                    fd = os.open(path, os.O_RDONLY)
                    stack.callback(os.close, fd)
                    handles.append(os.fstat(fd))
                identities.append([[s.st_dev, s.st_ino] for s in handles])

            def current(i):
                stats = map(os.stat, store_paths(root, ("first", "second")[i]))
                return [[s.st_dev, s.st_ino] for s in stats] == identities[i]

            opening = [info(target) for target in targets]

        def run(command="reconcile"):
            config.write_text(json.dumps(queue))
            return tool(scheduler, command, config, "--once")

        batches = [[] for _ in batch]
        for i, target in enumerate(targets):
            label = ("first", "second")[i]
            route = {"host": "127.0.0.1", "port": 1 + i, "claimant": str(19 + i)}
            stores = {"originStore": target if http else origin, "targetStore": target, "storeDir": "/nix/store"}
            scope = {"key": "builder", "systems": [system], **stores}
            if http:
                # Eligibility sees the publisher locally. Only workers contact the cache.
                scope["metadataStore"] = origin
            queue["realizationWorkers"].append(route)
            queue["realizationEligibility"]["workers"].append({
                **route, "footprintScope": label, "launchScopes": [scope],
            })
            for job, offers in zip(batch, batches):
                launch = {"profile": "builder", "derivationPath": job["drvPath"],
                          "outputName": "out", "outputPath": job["output"], **stores}
                offers.append({
                    "id": label, "worker": label, "operation": str(29 + i), "claimant": route["claimant"],
                    "descriptor": "hydra-realization:1:" + json.dumps(launch, separators=(",", ":"), sort_keys=True),
                    "demand": [{"name": "slot", "units": 1}],
                })

        if pair and not http:
            (root / "calls").touch()
        if name == "shared-scalar":
            for invalid in ({"accounting": None}, {"accounting": "other"}, {"accountig": "perStore"}):
                queue["workerLocality"] = {"timeoutMs": 5000, "maxOffers": 8, **invalid}
                config.write_text(json.dumps(queue))
                result = subprocess.run([scheduler, "reconcile", config, "--once"], capture_output=True, timeout=30)
                assert result.returncode and "workerLocality" in result.stderr.decode(), result
                assert not result.stdout and not ledger.exists(), result
            del queue["workerLocality"]
        run()  # Initialize the ledger before workers open its protected history.

        def serve(settings, *options):
            port = native["allocate_port"]()
            path = root / f"listener-{port}.json"
            path.write_text(json.dumps(settings))
            process = subprocess.Popen([worker, *options, path, f"127.0.0.1:{port}"], env=env)
            stack.callback(native["stop"], process)

            def ready():
                assert process.poll() is None
                with socket.create_connection(("127.0.0.1", port), timeout=0.3):
                    return True

            native["wait_for"](ready, "worker listener")
            return port

        servers = []
        env = None
        if http:
            pins = json.loads(tool(scheduler, "named-pins", config))
            env = dict(os.environ, NO_PROXY="127.0.0.1", no_proxy="127.0.0.1", XDG_CACHE_HOME=str(root / "cache-home"))
        for route, policy in zip(queue["realizationWorkers"], queue["realizationEligibility"]["workers"], strict=True):
            worker_nix = instrument(root, policy["footprintScope"]) if pair and not http else nix
            settings = {"nix": worker_nix, "nixStore": nix_store, "launchScopes": policy["launchScopes"],
                        "footprintScope": policy["footprintScope"]}
            capacity = {"backend": "named-sqlite", "database": str(ledger), "executable": sqlite,
                        "resourceLimits": limits, "pool": "build", "durableLaunches": True, "claimant": route["claimant"]}
            if http:
                server = open_cache(stack)
                servers.append(server)
                scope, = policy["launchScopes"]
                launch = dict(scope, derivationCache=f"http://127.0.0.1:{server.server_port}")
                del launch["metadataStore"]
                settings["launchScopes"] = [launch]
                if trace:
                    settings["nix"] = monitored(root, policy["footprintScope"], launch["targetStore"], retry)
                listener = serve(dict(pins, ledger=capacity), "--serve-named-authority")
                settings["namedAuthority"] = dict(pins, claimant=route["claimant"], host="127.0.0.1",
                                                  port=listener, trustDirectSuccess=True)
            else:
                settings["ledger"] = dict(capacity, trustDirectSuccess=True)
            route["port"] = policy["port"] = serve(settings)

        if name == "inline":
            observe_group(queue["realizationWorkers"][0]["port"], targets[0], before[0])

        with closing(sqlite3.connect(registrations)) as db, db:
            for index, offers in enumerate(batches):
                db.execute("INSERT INTO hydra_realization_intents VALUES (?,?,'0',?,?,'0',?)",
                           (index, str(index + 1), b'["job"]', b"out", json.dumps({"placements": offers}).encode()))
            db.execute("UPDATE hydra_realization_range SET next_request=?", (len(batch),))
        if advice:
            queue["workerLocality"] = {"timeoutMs": 5000, "maxOffers": 8}
        if accounting:
            queue["workerLocality"]["accounting"] = accounting
        if name == "scope-mismatch":
            queue["realizationEligibility"]["workers"][1]["footprintScope"] = "wrong-store"
        assert all(not read_cache(server) for server in servers)
        if delayed:
            # Fail the proposal journal write only. The authority has already
            # committed its comparison in a separate transaction.
            with closing(sqlite3.connect(ledger)) as db, db:
                db.execute("""
                    CREATE TRIGGER delay_receipt BEFORE UPDATE OF receipt ON hydra_grant_proposals
                    BEGIN SELECT RAISE(ABORT, 'injected journal delay'); END
                """)
            config.write_text(json.dumps(queue))
            result = subprocess.run([scheduler, "reconcile", config, "--once"], capture_output=True,
                                    text=True, timeout=30)
            assert result.returncode == 1 and "injected journal delay" in result.stderr, result
            report = result.stdout
        else:
            report = run()
        events = [json.loads(line) for line in report.splitlines()]
        plan, = [event for event in events if event["event"] == "planning" and event["readyRequests"]]
        assert plan["mode"] == ("forecastConfigured" if advice else "inline"), plan
        assert plan.get("phaseAdvice") == advice, plan
        assert len(plan["selections"]) == len(batch)
        winners = []
        for index, selected in enumerate(plan["selections"]):
            offer = batches[index][0 if pair and index == 0 else expected]
            assert selected == {
                "kind": "realization", "request": str(2**63 + index), "generation": "0",
                "machine": offer["worker"], "alternative": offer["id"],
                "operation": offer["operation"], "charges": ["1"],
            }, plan
            winners.append(offer)
        assert check_grants(ledger, winners) == [("pending", 1, None)] * len(batch)
        assert [inventory(nix, target) for target in targets] == before
        if pair and not http:
            roots = [job["drvPath"] for job in batch]
            calls = (root / "calls").read_text().splitlines()
            expected_calls = [f"{label} {drv}" for drv in roots for label in ("first", "second")] if advice else []
            if accounting == "perStore":
                expected_calls.append("first " + " ".join(sorted(roots)))
            assert calls == expected_calls, calls
            return

        if http:
            receipts = [e for e in events if e["event"] == "admission" and e["status"] == "grantReceipt"]
            assert plan["authority"] == name and plan["status"] == "proposed" and plan["readyRequests"] == len(batch)
            for receipt, selected in zip(receipts, plan["selections"], strict=True):
                assert receipt["stage"] == "submission" and receipt["source"] == "authority" and receipt["assignment"] == "0"
                assert all(receipt[k] == plan[k] for k in ("authority", "session", "pool", "sweep"))
                assert all(receipt[k] == selected[k] for k in ("request", "generation", "operation"))
            required = set.union(*closures) if pair else set(inputs)
            metadata = {Path(path).name[:32] + ".narinfo" for path in required}
            planning = [read_cache(server) for server in servers]
            for rows in planning:
                assert bool(rows) == bool(advice), rows
                if advice:
                    assert all(row["url"] in metadata or row["url"] == "nix-cache-info" for row in rows), rows
                    assert {r["url"] for r in rows if r["method"] == "GET"} >= metadata, rows

            # Send the actual winning proposals again, separately from planning.
            # Check each target and the accepted grant before attributing bytes.
            assert json.loads(tool(scheduler, "named-pins", config)) == pins

            def quote(policy, calls):
                return [lean, "-DwarningAsError=true", "--run", probe, "--winner", str(policy["port"]),
                        policy["footprintScope"], policy["claimant"], json.dumps(calls)]

            estimates, gaps = [], []
            for j, policy in enumerate(queue["realizationEligibility"]["workers"] if advice else []):
                indices = [i for i, offer in enumerate(winners) if offer["claimant"] == policy["claimant"]]
                if not indices:
                    estimates.append(None)
                    gaps.append(set())
                    continue
                with closing(sqlite3.connect(ledger)) as db:
                    calls = db.execute("""
                        SELECT request_id, generation, operation, CAST(descriptor AS TEXT)
                        FROM hydra_resource_reserved_grants
                        WHERE claimant=? AND expected IS NULL AND assignment='0' AND slot_held=1 ORDER BY request_id
                    """, (policy["claimant"],)).fetchall()
                assert [r[0] for r in calls] == [str(2**63 + i) for i in indices]
                for call in calls:
                    descriptor = json.loads(call[3])["work"]
                    launch = json.loads(descriptor.removeprefix("hydra-realization:1:"))
                    assert launch["targetStore"] == launch["originStore"] == targets[j]
                gap = set.union(*(closures[i] if pair else set(inputs) for i in indices)) - before[j].keys()
                gaps.append(gap)
                winner_command = quote(policy, calls)
                if trace:
                    assert current(j)
                estimate = int(tool(*winner_command))
                if trace:
                    assert current(j)
                assert estimate == sum(source[path][0] for path in gap)
                estimates.append(estimate)
            probes = [read_cache(server) for server in servers]
            for observed, prior in zip(probes, planning, strict=True):
                assert observed[:len(prior)] == prior and not any(r["url"].startswith("nar/") for r in observed)
            assert [inventory(nix, target) for target in targets] == before
            accounting_bytes = {
                "winnerMissingNarBytes": estimates,
                "planningMetadataResponses": [len(rows) for rows in planning],
                "planningMetadataBodyBytes": [sum(r["bytes"] for r in rows) for rows in planning],
                "winnerProbeMetadataBodyBytes": [sum(r["bytes"] for r in rows[len(prev):])
                                                  for rows, prev in zip(probes, planning, strict=True)],
            }

        # Move the cached builder after the grant. The first worker now lacks
        # only the derivation, while the selected second worker lacks every input.
        moved_http = name == "http-moved-builder"
        if moved_http:
            original = check_proposal(ledger, "0")
        at_dispatch = before
        if name in ("moved-builder", "http-moved-builder"):
            tool(nix, "copy", "--from", origin, "--to", targets[0], "--", builder)
            tool(nix_store, "--store", targets[1], "--delete", "--", builder)
            at_dispatch = [{path: inputs[path] for path in (payload, builder)}, {}]

        # Reconcile the committed placement with the comparison disabled.
        queue.pop("workerLocality", None)
        if delayed:
            assert receipt["journalSettlement"] == "uncertain", receipt
            original = check_proposal(ledger, None)
            # A held charge alone cannot contact a worker absent from the roster.
            routes = queue["realizationWorkers"]
            queue["realizationWorkers"] = routes[:1]
            config.write_text(json.dumps(queue))
            missing = subprocess.run([scheduler, "execute-realizations", config, "--once"],
                                     capture_output=True, text=True, timeout=30)
            anchor = ":".join(original[:3])
            assert missing.returncode == 1 and (
                f"held realization {anchor}: no route for this realization claimant" in missing.stderr
            ), missing
            assert check_proposal(ledger, None) == original
            queue["realizationWorkers"] = routes
        else:
            run()
        assert check_grants(ledger, winners) == [("pending", 1, None)] * len(batch)
        assert [inventory(nix, target) for target in targets] == at_dispatch

        if http:
            assert [read_cache(server) for server in servers] == probes

        if moved_http:
            # Re-read the held proposal after eviction and the advice-free sweep.
            # The same unary probe now prices the more expensive second store.
            held = check_proposal(ledger, "0")
            assert held == original and expected == 1 and held[4] is None
            worker_policy = queue["realizationEligibility"]["workers"][expected]
            assert worker_policy["claimant"] == held[3]
            recheck = quote(worker_policy, [(*held[:3], held[5].decode())])
            assert recheck == winner_command
            fresh_gap = inputs.keys() - at_dispatch[expected].keys()
            assert fresh_gap == gaps[expected] | {builder} == inputs.keys()
            assert inputs.keys() - at_dispatch[0].keys() == {drv}
            fresh = int(tool(*recheck))
            assert fresh == estimates[expected] + inputs[builder][0] == sum(inputs[p][0] for p in fresh_gap)
            assert check_proposal(ledger, "0") == original
            assert check_grants(ledger, winners) == [("pending", 1, None)]
            assert [inventory(nix, target) for target in targets] == at_dispatch

            refreshed = [read_cache(server) for server in servers]
            assert refreshed[0] == probes[0]
            prior = probes[expected]
            assert refreshed[expected][:len(prior)] == prior
            # Nix may reuse metadata without contacting the cache.
            rows = refreshed[expected][len(prior):]
            assert all(row["url"] in metadata or row["url"] == "nix-cache-info" for row in rows)
            accounting_bytes.update(dispatchMissingNarBytes=fresh,
                                    dispatchProbeMetadataBodyBytes=sum(row["bytes"] for row in rows))
            probes = refreshed

        if name == "http-locality":
            # Both workers are live. Cross the consumer ports after planning.
            # Keep the eligibility routes consistent for the pins check.
            routes = queue["realizationWorkers"]

            def cross_ports():
                for pair in (routes, queue["realizationEligibility"]["workers"]):
                    pair[0]["port"], pair[1]["port"] = pair[1]["port"], pair[0]["port"]

            with closing(sqlite3.connect(ledger)) as db:
                handle, = db.execute("""
                    SELECT request_id, generation, operation, claimant, assignment, CAST(descriptor AS TEXT)
                    FROM hydra_resource_reserved_grants
                """)
            cross_ports()
            config.write_text(json.dumps(queue))
            refused = subprocess.run([scheduler, "execute-realizations", config, "--once"],
                                     capture_output=True, text=True, timeout=30)
            anchor = ":".join(handle[:3])
            assert refused.returncode == 1 and (
                f"held realization {anchor}: unconfirmed realization worker command" in refused.stderr
            ), refused
            assert check_grants(ledger, winners) == [("pending", 1, None)]
            assert json.loads(tool(scheduler, "named-pins", config)) == pins
            # The sweep reports a generic command error. Repeat its Bind
            # separately to require a worker refusal on the crossed route.
            tool(lean, "-DwarningAsError=true", "--run", probe, "--crossed-bind",
                 str(routes[expected]["port"]), pins["scope"], *handle)
            assert check_grants(ledger, winners) == [("pending", 1, None)]
            assert [inventory(nix, target) for target in targets] == at_dispatch
            assert [read_cache(server) for server in servers] == probes
            cross_ports()

        if retry:
            original = check_proposal(ledger, "0")
            failed = subprocess.run([scheduler, "execute-realizations", config, "--once"],
                                    capture_output=True, text=True, timeout=30)
            anchor = ":".join(original[:3])
            assert failed.returncode == 1 and (
                f"held realization {anchor}: unconfirmed realization worker command" in failed.stderr
            ), failed
            assert (root / "copied").read_text() == "ok", failed
            assert check_grants(ledger, winners) == [("pending", 1, None)], failed
            assert check_proposal(ledger, "0") == original
            assert inventory(nix, targets[expected]) == inputs
            tool(nix_store, "--store", targets[expected], "--verify-path", "--", *inputs)
            observed = read_cache(servers[expected])
            assert observed[:len(probes[expected])] == probes[expected]
            failed_rows = observed[len(probes[expected]):]
            assert sorted(archive_bodies(failed_rows)) == sorted(archives[p] for p in gaps[expected])
            if name == "http-retry-warm":
                # Keep the same selector, claim and installed input metadata.
                # Only the independently held store objects distinguish the copy.
                old = root / "second"
                old.rename(root / "original")
                try:
                    tool(nix, "copy", "--from", origin, "--to", targets[expected], "--derivation", "--", drv)
                    assert inventory(nix, targets[expected]) == inputs and not current(expected)
                finally:
                    old.rename(root / "replacement")
                    (root / "original").rename(old)
                assert current(expected)
            if name == "http-retry-evicted":
                tool(nix_store, "--store", targets[expected], "--delete", "--", drv)
            missing = {drv} if name == "http-retry-evicted" else set()
            present = {p: data for p, data in inputs.items() if p not in missing}
            assert inventory(nix, targets[expected]) == present
            measured = int(tool(*winner_command))
            assert measured == sum(inputs[p][0] for p in missing)
            assert inventory(nix, targets[expected]) == present
            assert check_grants(ledger, winners) == [("pending", 1, None)]
            resumed = read_cache(servers[expected])
            recheck = resumed[len(observed):]
            assert resumed[:len(observed)] == observed
            assert not any(row["url"].startswith("nar/") for row in recheck)
            accounting_bytes.update(retryMissingNarBytes=measured,
                                    retryProbeMetadataBodyBytes=sum(r["bytes"] for r in recheck))
            (root / "resume").touch()

        def completed():
            run("execute-realizations")
            return check_grants(ledger, winners) == [("succeeded", 0, "retired-claimed")] * len(batch)

        native["wait_for"](completed, "named settlement")
        responses = [read_cache(server) for server in servers]
        if trace:
            for j, target in enumerate(targets):
                label = ("first", "second")[j]
                log = root / f"imports-{label}"
                indices = [i for i, offer in enumerate(winners) if offer["worker"] == label]
                if not indices:
                    assert not log.exists()
                    continue
                assert all(winners[i]["claimant"] == str(19 + j) for i in indices)
                needs = {batch[i]["drvPath"]: closures[i] if pair else set(inputs) for i in indices}
                roots = list(needs)
                assert len(roots) == len(indices)
                outputs = {batch[i]["output"] for i in indices}
                observations = [json.loads(line) for line in log.read_text().splitlines()]
                cache_url = f"http://127.0.0.1:{servers[j].server_port}"
                cuts, imported, active, finished = [opening[j]], [], set(), []
                for phase, args, pin, rows in observations:
                    path = args[-1]
                    assert args == ["--extra-experimental-features", "nix-command", "copy", "--from",
                                    cache_url, "--to", target, "--derivation", "--", path]
                    assert path in needs and pin == identities[j]
                    # A previous job may register its output during another copy.
                    change = {"/nix/store/" + p for p in rows["info"].keys() - cuts[-1]["info"].keys()}
                    additions = change - outputs
                    assert additions <= set().union(*(needs[p] for p in active))
                    imported.extend(additions)
                    cuts.append(rows)
                    if phase == "before":
                        assert path not in active
                        active.add(path)
                    else:
                        assert phase == "after" and path in active
                        assert needs[path] <= {"/nix/store/" + p for p in rows["info"]}
                        active.remove(path)
                        finished.append(path)
                assert not active and sorted(finished) == sorted(roots * (2 if retry else 1))
                assert current(j)
                verified = info(target, *roots)
                tool(nix_store, "--store", target, "--verify-path", "--",
                     *["/nix/store/" + p for p in verified["info"]])
                assert current(j)
                evidence = root / f"registration-{label}.json"
                evidence.write_text(json.dumps(dict(source=info(origin, *roots), verified=verified,
                                                    quote=estimates[j], cuts=cuts)))
                added = sum(source[p][0] for p in imported)
                lost = inputs[drv][0] if name == "http-retry-evicted" else 0
                assert added == estimates[j] + lost
                checks.append((evidence, [added, lost]))
                assert sorted(archives[p] for p in imported) == sorted(
                    archive_bodies(responses[j][len(probes[j]):]))
                print(name, label, "registered and lost NAR bytes", added, lost)
        if pair:
            assert completed()
            assert [read_cache(server) for server in servers] == responses
            measured = []
            for j, target in enumerate(targets):
                selected = [job for job, offer in zip(batch, winners, strict=True) if offer["claimant"] == str(19 + j)]
                received = inventory(nix, target)
                assert set(received) == set(before[j]) | gaps[j] | {job["output"] for job in selected}
                assert all(received[path] == source[path] for path in set(before[j]) | gaps[j])
                tool(nix_store, "--store", target, "--verify-path", "--", *received)
                for job in selected:
                    actual = root / ("first", "second")[j] / job["output"].lstrip("/")
                    assert actual.read_bytes() == job["label"].encode()
                assert responses[j][:len(probes[j])] == probes[j]
                execution = responses[j][len(probes[j]):]
                if not selected:
                    assert not execution
                bodies = archive_bodies(execution)
                assert set(bodies) == {archives[path] for path in gaps[j]}, bodies
                common = archives[batch[0]["common"]]
                assert bodies.count(common) == int(bool(selected)), bodies
                measured.append({
                    "inputNarBytes": sum(received[path][0] for path in gaps[j]),
                    "sharedArchiveGets": bodies.count(common),
                    "executionArchiveGets": len(bodies),
                    "executionArchiveBodyBytes": sum(n for _, n in bodies),
                    "executionMetadataBodyBytes": sum(r["bytes"] for r in execution if not r["url"].startswith("nar/")),
                })
            print(json.dumps({"trial": name, **accounting_bytes, "winners": plan["selections"], "execution": measured}))
            return sum(n for n in estimates if n is not None)

        if delayed:
            assert check_proposal(ledger, None) == original
            with closing(sqlite3.connect(ledger)) as db, db:
                db.execute("DROP TRIGGER delay_receipt")
                # Even an attempted duplicate preparation must fail the trial.
                db.execute("""
                    CREATE TRIGGER forbid_reissue BEFORE INSERT ON hydra_grant_proposals
                    BEGIN SELECT RAISE(ABORT, 'unexpected preparation'); END
                """)
            # The worker is already retired. Recover a historical receipt,
            # without new advice, another submission or a renewed hold.
            empty, recovered = [json.loads(line) for line in run().splitlines()]
            assert empty["event"] == "planning" and empty["mode"] == "inline"
            assert empty["readyRequests"] == 0 and empty["selections"] == [], empty
            assert empty["resources"] == [{"name": "slot", "held": "0", "limit": "1"}]
            assert empty["session"] != receipt["session"]
            assert recovered == dict(receipt, session=empty["session"], stage="recovery",
                                     journalSettlement="settled"), recovered
            assert check_proposal(ledger, "0") == original
            assert check_grants(ledger, winners) == [("succeeded", 0, "retired-claimed")]
        assert completed()
        assert [read_cache(server) for server in servers] == responses
        after = [inventory(nix, target) for target in targets]
        assert after[1 - expected] == at_dispatch[1 - expected]
        received = after[expected]
        assert set(received) == set(inputs) | {output}, received
        assert all(received[path] == info for path, info in inputs.items())
        tool(nix_store, "--store", targets[expected], "--verify-path", "--", *received)
        assert (root / offer["worker"] / output.lstrip("/")).read_bytes() == b"same job"
        delta = inputs.keys() - at_dispatch[expected].keys()
        size = sum(received[path][0] for path in delta)
        if moved_http:
            assert delta == fresh_gap and size == fresh
            assert check_proposal(ledger, "0") == original
        if http:
            # Count complete response bodies. NAR sizes above are uncompressed inventory deltas.
            assert responses[1 - expected] == probes[1 - expected]
            prior = probes[expected]
            assert responses[expected][:len(prior)] == prior
            execution = responses[expected][len(prior):]
            if retry:
                assert check_proposal(ledger, "0") == original
                assert responses[expected][:len(resumed)] == resumed
                replay = responses[expected][len(resumed):]
                assert archive_bodies(replay) == [archives[p] for p in missing]
                execution = failed_rows + replay
                accounting_bytes.update(
                    failedArchiveBodyBytes=sum(n for _, n in archive_bodies(failed_rows)),
                    retryArchiveBodyBytes=sum(n for _, n in archive_bodies(replay)))
            expected_archives = {archives[path] for path in delta}
            allowed = metadata | {"nix-cache-info"} | {url for url, _ in expected_archives}
            assert all(row["url"] in allowed for row in execution), execution
            bodies = archive_bodies(execution)
            # Check unique archive coverage, but count all responses including repeats.
            assert set(bodies) == expected_archives, bodies
            print(json.dumps({
                "trial": name, "worker": offer["worker"], "assignment": receipt["assignment"],
                "request": receipt["request"], "generation": receipt["generation"], "operation": receipt["operation"],
                "inputNarBytes": size,
                **accounting_bytes,
                "executionArchiveGets": len(bodies),
                "executionArchiveBodyBytes": sum(count for _, count in bodies),
                "executionMetadataBodyBytes": sum(r["bytes"] for r in execution if not r["url"].startswith("nar/")),
            }))
        print(f"{name}: {offer['worker']}, {len(delta)} new input paths, {size} uncompressed NAR bytes")
        return size

    with ExitStack() as stack:
        cold = trial(stack, "inline", 0, None)
    with ExitStack() as stack:
        warm = trial(stack, "locality", 1, "changed")
    with ExitStack() as stack:
        assert trial(stack, "scope-mismatch", 0, "unavailable") == cold
    with ExitStack() as stack:
        assert trial(stack, "reversed", 0, "declined", reverse=True) == warm
    assert cold - warm == inputs[builder][0] - inputs[payload][0] > 0
    with ExitStack() as stack:
        moved = trial(stack, "moved-builder", 1, "changed")
    assert inputs[drv][0] < warm < moved == warm + inputs[builder][0]

    for name, winner, expected_size in [("http-inline", 0, cold), ("http-locality", 1, warm),
                                         ("http-moved-builder", 1, moved), ("http-delayed-receipt", 1, warm),
                                         ("http-retry-warm", 1, warm), ("http-retry-evicted", 1, warm)]:
        with ExitStack() as stack:
            assert trial(stack, name, winner, "changed" if winner else None) == expected_size

    # The same jobs lack either one common input or equal-size private inputs.
    jobs = []
    for label in ("a", "b"):
        jobs.append(instantiate(f"""
          let
            common = builtins.toFile "shared" "{'s' * 1024}";
            private = builtins.toFile "private-{label}" "{label * 1024}";
            bias = builtins.toFile "bias-{label}" "{label * (2048 if label == 'a' else 1)}";
            d = derivation {{
              inherit common private bias;
              name = "locality-{label}";
              system = {json.dumps(system)};
              builder = builtins.storePath {json.dumps(builder)};
              args = [ "-c" ''printf %s {label} > "$out"'' ];
            }};
          in {{ inherit common private bias; inherit (d) drvPath; output = d.outPath; }}
        """))
        jobs[-1]["label"] = label
    roots = [job["drvPath"] for job in jobs]
    tool(nix, "--store", origin, "store", "sign", "--recursive", "--key-file", key, "--", *roots)
    closures = [set(tool(nix_store, "--store", origin, "-qR", root).splitlines()) for root in roots]
    sizes = inventory(nix, origin)
    tool(nix, "copy", "--from", origin, "--to", f"{cache.as_uri()}?secret-key={key}", "--", *roots)
    for path in set.union(*closures):
        index_archive(path, sizes[path][0])
    assert len({url for url, _ in archives.values()}) == len(archives)

    def score(paths):
        return sum(sizes[path][0] for path in paths)

    evidence = []
    for shared in (True, False):
        world = "shared" if shared else "disjoint"
        cached = [job["private"] for job in jobs] if shared else [jobs[0]["common"]]
        seed = [{builder, job["bias"], *cached} for job in jobs]
        missing = [[closure - present for present in seed] for closure in closures]
        scores = [score(paths) for row in missing for paths in row]
        evidence.append(scores)
        aa = score(missing[0][0] | missing[1][0])
        ab = scores[0] + scores[3]
        assert scores[0] < scores[1] and scores[3] < scores[2]
        assert ab < score(missing[0][1] | missing[1][1])
        assert (aa < ab if shared else aa > ab)
        print(world, "per offer", scores, "per store AA, AB", aa, ab)
        if shared:
            with ExitStack() as stack:
                trial(stack, "pair-inline", 0, None, seed=seed)
        with ExitStack() as stack:
            trial(stack, world + "-scalar", 1, "changed", seed=seed, accounting=None if shared else "perOffer")
        with ExitStack() as stack:
            trial(stack, world, int(not shared), "unavailable" if shared else "changed", seed=seed, accounting="perStore")
        if shared:
            with ExitStack() as stack:
                assert trial(stack, "http-shared-scalar", 1, "changed", seed=seed, accounting="perOffer") == ab
            with ExitStack() as stack:
                assert trial(stack, "http-shared-group", 0, "unavailable", seed=seed, accounting="perStore") == aa
        if not shared:
            with ExitStack() as stack:
                trial(stack, "missing-group", 0, "unavailable", seed=seed, accounting="perStore")
    assert evidence[0] == evidence[1]

    # Check both single-worker retries, the split and the shared destination
    # in one native Lean invocation, independently of the per-command log.
    assert len(checks) == 5
    files, expected = zip(*checks)
    rows = tool(lean, "-DwarningAsError=true", "--run", probe, "--imports", *files)
    assert tuple(map(json.loads, rows.splitlines())) == expected


if __name__ == "__main__":
    fixture(*sys.argv[1:])
