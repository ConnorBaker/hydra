"""One browser, scheduler, Iets and managed Nix scenario on two SQL authorities."""

from base64 import urlsafe_b64encode
from contextlib import ExitStack, closing, nullcontext
import hashlib
import json
import os
from pathlib import Path
import re
import socket
import sqlite3
import subprocess
import sys
import threading

from NativeWorkerGateway import DropWorkerReply, request, stop, wait_for, web_pages
from PostgresNativeWorkerGateway import checked, instrument, json_file, log_entries, sql_command


class Ledger:
    """Require one row until fresh admission, then distinguish both occurrences."""

    index = None

    def __init__(self, backend, settings):
        self.sqlite = backend == "sqlite"
        self.database = Path(settings["work"]) / "ledger.sqlite"
        self.psql, self.service = settings["psql"], settings["service"]
        if self.sqlite:
            self.route = dict(backend="sqlite", database=str(self.database), executable=settings["sqlite"])
        else:
            assert backend == "postgres"
            self.route = dict(backend="postgres", executable=self.psql,
                              postgres=dict(service="paired", serviceFile=self.service))

    def row(self, sqlite, postgres, optional=False):
        if self.sqlite:
            with closing(sqlite3.connect(self.database.as_uri() + "?mode=ro", uri=True)) as db:
                db.row_factory = sqlite3.Row
                records = [dict(row) for row in db.execute(f"SELECT * FROM {sqlite}")]
        else:
            command = sql_command(self.psql, "paired", f"SELECT row_to_json(r) FROM {postgres} r")
            rows = checked(command, env={"PGSERVICEFILE": self.service}).splitlines()
            records = [{key: bytes.fromhex(value[2:]) if isinstance(value, str) and value.startswith("\\x") else value
                        for key, value in json.loads(row).items()} for row in rows]
        if self.index is not None and records and ("request_id" in records[0] or "invocation" in records[0]):
            if len(records) == 1 and optional and self.index == 1:
                return None
            assert len(records) == 2, records
            field = "request_id" if "request_id" in records[0] else "invocation"
            first, second = sorted(records, key=lambda row: int(row[field]))
            assert int(first[field]) < int(second[field])
            return (first, second)[self.index]
        if not records and optional:
            return None
        record, = records
        return record

    def run(self):
        row = self.row("hydra_jobset_runs", "hydra_jobset_run_registry.runs")
        if self.sqlite:
            row["trigger_id"] = row.pop("trigger")
        return row

    def registration(self):
        row = self.row("hydra_realization_intents", "hydra_realization_registration.bindings")
        if self.sqlite:
            row["name"] = row.pop("job_name")
            row["attempt"] = int(row.pop("attempt_number"))
            row["request_id"] += 2**63
        return row

    def grant(self, evaluation=False):
        sqlite = "hydra_scoped_reserved_evaluation" if evaluation else "hydra_reserved_evidenced"
        postgres = "hydra_reserved_evaluation" if evaluation else "hydra_reserved_evidenced"
        row = self.row(sqlite + "_grants", postgres + ".recoverable_grants")
        if self.sqlite:
            held = row.pop("slot_held")
        else:
            slot = self.row("", postgres + ".slot_grants")
            for field in ("request_id", "generation", "operation"):
                assert slot[field] == row[field]
            held = slot["held"]
        assert held in (0, 1) and row["expected"] is None
        assert str(row["generation"]) == str(row["claimant"]) == str(row["assignment"]) == "0"
        if self.index != 1:
            assert str(row["operation"]) == "0"
        binding = dict(request=str(row["request_id"]), generation="0", operation=str(row["operation"]),
                       claimant="0", assignment=0, descriptor=row["descriptor"].decode())
        return binding, bool(held)

    def proposal(self):
        return self.row("hydra_grant_proposals", "hydra_grant_proposals.calls", optional=True)

    def completion(self):
        row = self.row("hydra_reserved_evidenced_requests", "hydra_reserved_evidenced.recoverable_requests", True)
        return row if row and row["state"] == "succeeded" else None

    def publication(self):
        return self.row("hydra_native_publications", "hydra_reserved_evidenced.publications", True)

    def inject_reference(self, reference):
        """Fault injection in the one-row fixture only. Keep the two receipt copies equal."""
        if self.sqlite:
            with closing(sqlite3.connect(self.database)) as db, db:
                db.execute("UPDATE hydra_reserved_evidenced_requests SET success_reference=?", (reference,))
                db.execute("UPDATE hydra_native_publications SET native_result=?", (reference,))
        else:
            literal = f"decode('{reference.hex()}', 'hex')"
            checked(sql_command(self.psql, "paired", f"""
                BEGIN;
                UPDATE hydra_reserved_evidenced.recoverable_requests SET success_reference={literal};
                UPDATE hydra_reserved_evidenced.publications SET native_result={literal};
                COMMIT;
            """), env={"PGSERVICEFILE": self.service})

    def execution(self, grant, settled):
        launch = self.row("hydra_evidenced_worker_launches", "hydra_reserved_evidenced.launches")
        physical = self.row("hydra_evidenced_worker_executions", "") if self.sqlite else launch
        for row in (launch, physical):
            assert str(row["request_id"]) == grant["request"]
            assert str(row["generation"]) == str(row["assignment"]) == "0"
        assert launch["state"] == ("retired-claimed" if settled else "claimed")
        if settled:
            assert physical["quiet_evidence"] == b"whole-action-joined"
        return physical["boundary"].decode(), physical["occurrence"].decode()


def selection(work, grant, run, intent, evaluator, profile, sealed, *, paired=False):
    producer = json.loads(run["binding"])["producer"]
    source = bytes(producer["journalSource"])
    assert json.loads(source) == profile
    assert producer["authority"] == "journal" and producer["profile"] == profile["profile"]
    assert len(producer["operation"]) == 32
    assert evaluator["request"] == str(run["invocation"]) == str(intent["invocation"])
    assert grant["request"] == str(intent["request_id"])
    assert intent["attempt"] == 0 and intent["ordinal"] == "0"
    assert json.loads(intent["name"]) == ["job"] and intent["selection"] == b"out"
    assert json.loads(evaluator["descriptor"]) == {
        "invocation": evaluator["request"], "attempt": "0", "authority": "journal",
        "profile": profile["profile"], "profileBinding": source.decode(), "operation": producer["operation"],
        "requiresAuthority": False,
    }
    with closing(sqlite3.connect(work / "reports.sqlite")) as db:
        rows = db.execute("SELECT invocation,number,source,ordinal,report,outcome FROM hydra_eval_attempts "
                          "JOIN hydra_eval_reports USING(invocation,number)").fetchall()
        assert len(rows) == (2 if paired else 1)
        row, = [r for r in rows if r[0] == evaluator["request"]]
    assert row[:4] == (evaluator["request"], "0", b"\0hydra.jobset-operation.v1" +
                       bytes(producer["operation"]) + source, 0)
    if sealed:
        outcome = json.loads(row[5])
        assert outcome["managedIets"] == 1 and outcome["outcome"] == "completed"
        assert outcome["invocation"] == evaluator["request"] and outcome["attempt"] == "0"
        assert bytes(outcome["source"]) == row[2]
    else:
        assert row[5] is None
    job = json.loads(row[4])
    drv, output = job["drvPath"], job["outputs"]["out"]
    assert job["attrPath"] == ["job"] and json.loads(intent["evidence"]) == {
        "derivationPath": drv, "outputs": [["out", output]],
    }
    assert grant["descriptor"].startswith("hydra-realization:1:")
    assert json.loads(grant["descriptor"].removeprefix("hydra-realization:1:")) == {
        "derivationPath": drv, "outputName": "out", "outputPath": output, "profile": "dynamic",
        "originStore": "local", "targetStore": "local", "storeDir": "/nix/store",
    }
    return drv, output


def check_launch(ledger, authority, grant, settled):
    scope, occurrence = ledger.execution(grant, settled)
    assert scope == (authority / "boundary.json").read_text() and occurrence == grant["request"] + "-0-0"
    pool = ledger.row("hydra_reserved_evidenced_lineage", "hydra_reserved_evidenced.slot_pool")
    identity = pool["identity"].hex() if ledger.sqlite else pool["lineage"].replace("-", "")
    assert json.loads((authority / "ledger.json").read_bytes()) == [scope, ["hydra_reserved_evidenced", identity]]
    decisions, joins = list(authority.glob("*.decision")), list(authority.glob("*.quiescence"))
    assert len(decisions) == len(joins) == (1 if ledger.index is None else 2)
    decision, = [p for p in decisions if p.stem == occurrence]
    joined, = [p for p in joins if p.stem == occurrence]
    assert decision.stem == joined.stem == occurrence
    record = json.loads(joined.read_bytes())
    assert record["version"] == 2 and record["scope"] == scope and record["admission"] == decision.read_text()
    transcript = json.loads(record["result"])
    descriptor = json.loads(grant["descriptor"].removeprefix("hydra-realization:1:"))
    assert transcript["derivation"] and transcript["report"]
    assert transcript["work"] == {
        "originStore": descriptor["originStore"], "targetStore": descriptor["targetStore"],
        "storeDir": descriptor["storeDir"], "derivationPath": descriptor["derivationPath"],
        "output": descriptor["outputName"], "expectedPath": descriptor["outputPath"],
    }
    assert json.loads(record["admission"]) == grant | {"assignment": "0", "decision": "admitted-bound-join"}
    return record


def verify_page(html, history, epoch, invocation, drv, output, retained, *, attributed=True):
    assert history["project"] == "demo" and history["name"] == "native"
    assert type(history["run"]["id"]) is int
    assert history["epoch"] == epoch and history["run"]["id"] == invocation
    build, = history["run"]["builds"]
    selection = build["selection"]
    assert selection == dict(name=["job"], output="out") and build["derivationPath"] == drv
    assert build["status"] == "succeeded"
    assert build.get("worker") == ("managed" if attributed else None)
    publication = build["publication"]
    assert publication["destination"] == "verified-receiver" and publication["retained"] is retained
    assert build.get("outputPath") == (output if retained else None)

    jobset = "http://127.0.0.1:20100/jobset/demo/native"
    assert f'Run {invocation} of jobset <a href="{jobset}">demo/native</a>' in " ".join(html.split())
    key = json.dumps([selection["name"], selection["output"]], separators=(",", ":")).encode()
    token = urlsafe_b64encode(key).decode().rstrip("=")
    row, = (r for r in re.findall(r"<tr>(.*?)</tr>", html, re.S) if 'class="gateway-path"' in r)
    label = "managed" if attributed else "—"
    assert f'<td data-field="Realization worker">{label}</td>' in row
    assert "succeeded (recorded)" in row
    cell, = re.findall(r'<td class="gateway-path">(.*?)</td>', row, re.S)
    assert f'href="{jobset}/build/{epoch}/{invocation}/{token}"' in row
    assert 'Publication destination <strong>verified-receiver</strong>' in cell
    assert ("Current retention verified for this read" in cell) is retained
    assert ("Current retention is unconfirmed" in cell) is not retained
    if retained:
        assert f"<code>{output}</code>" in cell
    else:
        assert output not in html
    return publication


def run(settings, backend, cleanup):
    work = Path(settings["work"])
    handoff = None
    if "successor" in settings:
        from ManagedPublicationHandoff import Replacement
        handoff = Replacement(settings, backend, cleanup)
    ledger = Ledger(backend, settings)
    boundary = work / "executions"
    roots = work / "roots"
    nix, nix_store = settings["nix"], settings["nixStore"]
    secret, public = work / "worker.key", work / "worker.pub"
    checked([nix_store, "--store", "local", "--generate-binary-cache-key", "fixture-1", secret, public])
    env = os.environ | {"NIX_CONFIG": "experimental-features = nix-command\nsubstitute = false\n"
                        f"extra-trusted-public-keys = {public.read_text().strip()}\n", "IETS_CACHE": "false"}
    producer = instrument(work, settings["bash"], settings["iets"], "iets", work / "evaluations")
    builder = instrument(work, settings["bash"], nix, "nix", work / "builds", secret)
    checked([settings["worker"], "--init-managed-nix", boundary], env=env)
    (work / "managed").mkdir(mode=0o700)
    seal = work / "seal"
    os.mkfifo(seal)

    def release():
        with open(os.open(seal, os.O_WRONLY | os.O_NONBLOCK), "w") as stream:
            print('"release"', file=stream)

    common = dict(systemdRun=settings["systemdRun"])
    args = ["--impure", "--workers", "1", "--force-recurse"]
    profile = dict(profile="evaluation", executable=producer, source=settings["source"],
                   evaluationArgs=args, bindingDescriptor={"managedExecution": "systemd-cgroup-v2"})
    profiles = [profile]
    if handoff:
        profiles.append(profile | dict(profile="next", source=settings["successor"]))
    evaluator = json_file(work / "evaluator.json", {
        "iets": producer, "sqlite": settings["sqlite"], "journal": str(work / "reports.sqlite"),
        "profiles": [dict(key=p["profile"], source=p["source"], evaluationArgs=args,
                          bindingDescriptor=p["bindingDescriptor"]) for p in profiles],
        "managedIets": common | {"directory": str(work / "managed")},
    })
    scope = dict(key="dynamic", originStore="local", targetStore="local", systems=[settings["system"]])
    worker = json_file(work / "worker.json", {
        "nix": builder, "nixStore": nix_store,
        "ledger": ledger.route | dict(pool="native", slots=1, durableLaunches=True, evidencedResults=True),
        "managedNix": common | {"directory": str(boundary)},
        "launchScopes": [scope | {"storeDir": "/nix/store"}],
    })

    def start(label, program, *args, port=None):
        path = work / f"{label}.log"
        with path.open("w") as log:
            process = subprocess.Popen([settings[program], *args], stdout=log, stderr=subprocess.STDOUT, env=env)
        cleanup.callback(stop, process)

        def ready():
            if process.poll() is not None:
                raise RuntimeError(f"{label}: {path.read_text()}")
            if not port:
                return "Hydra reconciliation started" in path.read_text()
            with socket.create_connection(("127.0.0.1", port), timeout=1):
                return True

        wait_for(ready, label)
        return process

    start("evaluation", "evaluator", evaluator, "127.0.0.1:20060", port=20060)
    executor = start("worker", "worker", worker, "127.0.0.1:20070", port=20070)
    scheduler = start("scheduler", "scheduler", "127.0.0.1:20080", port=20080)
    oracle = start("oracle", "oracle", work, "127.0.0.1:20081", port=20081)
    armed = threading.Event()
    armed.set()
    proxy = cleanup.enter_context(DropWorkerReply(20070, lambda _: armed.is_set() and ledger.completion(), port=20071))
    proxy.disconnect.clear()
    threading.Thread(target=proxy.serve_forever, daemon=True).start()
    cleanup.callback(proxy.shutdown)
    cleanup.callback(proxy.disconnect.set)
    receiver = f"local?root={work / 'receiver'}&store=/nix/store"
    web = {
        "tools": dict(iets=producer, nix=nix, nixStore=nix_store, store="local", storeDir="/nix/store"),
        "jobsets": [dict(project="demo", name="native", source=profile["source"], evaluationArgs=args,
                         selections=[dict(name=["job"], output="out")])],
        "remote": {
            "headlessReconciliation": True, "plannedRealization": True, "registry": ledger.route,
            "evaluator": dict(authority="journal", host="127.0.0.1", port=20060, iets=producer),
            "profiles": [dict(project="demo", jobset="native", profile="evaluation", managedExecution=True)],
            "evaluationAdmission": dict(pool="evaluation", slots=1),
            "reservations": dict(pool="native", slots=1),
            "realizationWorker": dict(name="managed", host="127.0.0.1", port=proxy.server_address[1],
                                      dynamicScope=scope, publication=dict(sourceStore="local", store=receiver,
                                      destination="verified-receiver", rootDirectory=str(roots), authority=81)),
        },
    }
    gateway = json_file(work / "gateway.json", web)
    controller = json_file(work / "controller.json", web | {
        "realizationPlanner": dict(host="127.0.0.1", port=20081, timeoutMs=10000)})
    listener = start("listener", "gateway", gateway, "20090", port=20090)
    # Observe the actual responses used by Perl. A second HTTP read can see a different root.
    observer = {"PERL5OPT": f"-I{Path(__file__).resolve().parent} -MObserveJobset"}
    trace = work / "web" / "gateway.jsonl"
    api = "http://127.0.0.1:20090/api/v1/jobsets/demo/native"

    def submit(page, token, replayed):
        trace.write_text("")
        html = page(token=token)
        post, redirect = map(json.loads, trace.read_bytes().splitlines())
        method, url, body, status, raw = post
        assert (method, url, status) == ("POST", api + "/trigger", 202)
        command = json.loads(body)
        assert command["force"] is False and command == {"force": False, "triggerId": token}
        receipt = json.loads(raw)
        assert receipt["accepted"] is True and receipt["durable"] is True
        assert receipt["replayed"] is replayed and type(receipt["runId"]) is int
        assert redirect[:4] == ["GET", api, "", 200]
        assert isinstance(receipt["epoch"], str) and receipt["epoch"]
        return html, receipt["runId"], receipt["epoch"]

    def browser():
        return web_pages(settings["server"], work, 20100, 20090, server_env=observer)

    mounted = cleanup.enter_context(browser()) if handoff else None
    with (nullcontext(mounted) if mounted else browser()) as page:
        form = page()
        token = re.search(r'name="triggerId"\s+value="([0-9a-f-]{36})"', form)[1]
        fresh, invocation, posted = submit(page, token, False)
        assert f"Evaluation request registered as run {invocation}." in fresh
    run = ledger.run()
    assert run["invocation"] == invocation and run["trigger_id"] == token.encode() and run["submission"] == b"false"
    assert json.loads(run["scope"]) == ["demo", "native"]
    binding = json.loads(run["binding"])
    assert binding["source"] == profile["source"] and binding["selections"] == web["jobsets"][0]["selections"]
    epoch = binding["producer"]["historyEpoch"]
    assert posted == epoch
    issuer = start("controller", "gateway", "--reconcile", controller)
    wait_for(lambda: len(log_entries(work / "empty-plans")) >= 2, "repeated empty advice before authorization")
    intent = ledger.registration()
    key = str(intent["request_id"]) + "/0"
    assert {line.split()[0] for line in log_entries(work / "empty-plans")} == {key}
    assert not ledger.proposal() and not log_entries(work / "builds")
    evaluator_grant, held = ledger.grant(True)
    assert held and log_entries(work / "evaluations") == ["launched"]
    (work / "allow-plan").touch()
    assert proxy.cut.wait(timeout=60), "no worker response after commit"
    issuer.kill()
    issuer.wait(timeout=5)
    armed.clear()
    proxy.disconnect.set()
    for process in (listener, scheduler, oracle, executor):
        stop(process)
    assert not ledger.publication()
    grant, held = ledger.grant()
    assert held and log_entries(work / "submitted") == log_entries(work / "selected") == [key]
    drv, output = selection(work, grant, run, intent, evaluator_grant, profile, False)
    proposed = ledger.proposal()
    namespace = proposed["scope"] if ledger.sqlite else ledger.row("", "hydra_grant_proposals.scopes")["name"]
    assert namespace == b"native-realization/native"
    assert str(proposed["request_id"]) == grant["request"] and proposed["descriptor"].decode() == grant["descriptor"]
    assert proposed["expected"] is None and all(str(proposed[k]) == "0" for k in ("generation", "operation", "claimant", "receipt"))
    completion = ledger.completion()
    assert str(completion["request_id"]) == grant["request"]
    assert str(completion["generation"]) == str(completion["winning_operation"]) == "0"
    receipt = json.loads(completion["success_reference"])
    assert receipt["binding"] == grant and receipt["result"]["path"] == output
    assert receipt["result"]["derivationPath"] == drv and receipt["result"]["outputName"] == "out"
    launch = check_launch(ledger, boundary, grant, False)
    assert len(log_entries(work / "builds")) == 1

    if handoff:
        handoff.replace(ledger)
        assert ledger.run() == run and ledger.registration() == intent and ledger.proposal() == proposed
        assert ledger.grant() == (grant, True) and ledger.grant(True) == (evaluator_grant, True)
        assert ledger.completion() == completion and not ledger.publication()
        assert check_launch(ledger, boundary, grant, False) == launch

    # Recover the receiving closure while both the worker and planner are offline.
    replacement = start("replacement", "gateway", gateway, "20090", port=20090)
    recovered = start("recovered", "gateway", "--reconcile", controller)
    publication = wait_for(ledger.publication, "recover the original native receipt")
    assert publication["native_result"] == completion["success_reference"]
    assert str(publication["request_id"]) == grant["request"] and str(publication["generation"]) == "0"
    handle = json.loads(publication["retention_reference"])
    root = "native-publication-81-" + grant["request"] + "-0-0"
    assert handle["destination"] == "verified-receiver" and handle["directory"] == str(roots) and handle["key"] == root
    manifest = json.loads((roots / (root + ".json")).read_bytes())
    assert manifest["identity"] == handle["identity"] and manifest["rootPaths"] == [output]
    assert ledger.grant() == (grant, True) and ledger.grant(True) == (evaluator_grant, True)

    def closure(store, output=output):
        result = json.loads(checked([nix, "--store", store, "path-info", "--recursive", "--json",
                                    "--json-format", "1", output], env=env))
        return {path: [entry["narHash"], entry["narSize"], entry["references"]] for path, entry in result.items()}

    original = closure("local")
    rows = [[path, {"narHash": digest, "narSize": size, "references": sorted(set(refs))}]
            for path, (digest, size, refs) in sorted(original.items())]
    encoded = json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()
    assert receipt["version"] == 2 and receipt["closureSha256"] == hashlib.sha256(encoded).hexdigest()
    assert len(original) == 2 and original == closure(receiver)
    assert original[output][:2] == [receipt["result"]["narHash"], receipt["result"]["narSize"]]
    for path in original:
        assert Path(path).read_bytes() == (work / "receiver" / path.lstrip("/")).read_bytes()

    def retained(key, selected, expected):
        # Check registration, contents and root independently before trusting
        # a positive observation on the historical Perl route.
        assert closure(receiver, selected) == expected
        checked([nix, "--store", receiver, "store", "verify", "--no-trust", "--recursive", "--", selected], env=env)
        links = checked([nix_store, "--store", receiver, "--query", "--roots", "--", selected], env=env)
        path = roots / (key + ".root-0")
        assert str(path.readlink()) == selected and f"{path} -> {selected}" in links.splitlines()
        return True

    if handoff:
        assert retained(root, output, original)

    def detail(page, retained, *, attributed=True, epoch=epoch, invocation=invocation, drv=drv, output=output):
        trace.write_text("")
        html = page(f"/run/{epoch}/{invocation}")
        # The restart capability and diagnostics are separate reads. Only
        # the historical response is evidence for the displayed publication.
        record, restart_check, diagnostics = map(json.loads, trace.read_bytes().splitlines())
        route = f"{api}/runs/{epoch}/{invocation}"
        method, url, body, status, raw = record
        assert (method, url, body, status) == ("GET", route, "", 200)
        assert restart_check[:4] == ["GET", api, "", 200]
        assert diagnostics[:4] == ["GET", route + "/diagnostics", "", 200]
        diag = json.loads(diagnostics[4])["diagnostics"]
        assert type(diag["id"]) is int
        assert (diag["project"], diag["name"], diag["epoch"], diag["id"]) == ("demo", "native", epoch, invocation)
        return verify_page(html, json.loads(raw), epoch, invocation, drv, output, retained, attributed=attributed)

    with (nullcontext(mounted) if mounted else browser()) as page:
        replay, repeated, replay_epoch = submit(page, token, True)
        assert (repeated, replay_epoch) == (invocation, epoch)
        assert f"This request was already registered as run {invocation}." in replay
        assert f'/jobset/demo/native/run/{epoch}/{invocation}"' in replay
        visible = detail(page, True)
        assert selection(work, grant, run, intent, evaluator_grant, profile, False) == (drv, output)
        start("worker-reopened", "worker", worker, "127.0.0.1:20070", port=20070)
        wait_for(lambda: not ledger.grant()[1], "physical worker retirement")
        release()
        wait_for(lambda: not ledger.grant(True)[1], "evaluator seal and retirement")
        wait_for(lambda: request(20090)["jobset"]["latest"]["status"] == "succeeded", "sealed run")
        stop(recovered)
        # Cross only the embedded grant identity. The SQL keys, accepted output,
        # entire NAR, receiving reference and live root remain unchanged.
        link = roots / (root + ".root-0")
        target = link.readlink()
        original_bytes = completion["success_reference"]
        for old, new, change in [
            (b'"generation":"0"', b'"generation":"1"', {"generation": "1"}),
            (b'"assignment":0', b'"assignment":1', {"assignment": 1}),
        ]:
            crossed = original_bytes.replace(old, new, 1)
            assert json.loads(crossed) == receipt | {"binding": grant | change}
            try:
                ledger.inject_reference(crossed)
                assert ledger.completion() == completion | {"success_reference": crossed}
                assert ledger.publication() == publication | {"native_result": crossed}
                detail(page, False, attributed=False)
                assert link.readlink() == target and link.exists()
            finally:
                ledger.inject_reference(original_bytes)
            assert ledger.completion() == completion and ledger.publication() == publication
            assert detail(page, True) == visible
        link.unlink()
        hidden = detail(page, False)
    assert ledger.run() == run and ledger.registration() == intent and ledger.proposal() == proposed
    assert ledger.grant() == (grant, False) and ledger.grant(True) == (evaluator_grant, False)
    assert ledger.completion() == completion and ledger.publication() == publication
    assert check_launch(ledger, boundary, grant, True) == launch
    assert selection(work, grant, run, intent, evaluator_grant, profile, True) == (drv, output)
    assert len(log_entries(work / "builds")) == 1 and log_entries(work / "evaluations") == ["launched"]
    assert closure(receiver) == original
    extra = {}
    if handoff:
        # Recover the original link after the negative control, before any
        # second grant. The same Perl process and browser remain mounted.
        link.symlink_to(target)
        assert retained(root, output, original) and detail(mounted, True) == visible
        stop(replacement)
        fresh_profile = profiles[1]
        web["jobsets"][0]["source"] = fresh_profile["source"]
        web["remote"]["profiles"][0]["profile"] = fresh_profile["profile"]
        json_file(gateway, web)
        json_file(controller, web | {"realizationPlanner": dict(host="127.0.0.1", port=20081, timeoutMs=10000)})
        start("fresh-listener", "gateway", gateway, "20090", port=20090)
        start("fresh-scheduler", "scheduler", "127.0.0.1:20080", port=20080)
        start("fresh-oracle", "oracle", work, "127.0.0.1:20081", port=20081)
        fresh_token = re.search(r'name="triggerId"\s+value="([0-9a-f-]{36})"', mounted())[1]
        assert fresh_token != token
        _, fresh_id, fresh_epoch = submit(mounted, fresh_token, False)
        # Standby promotion can legitimately skip PostgreSQL sequence values.
        assert fresh_id > invocation
        ledger.index = 1
        next_run = ledger.run()
        assert next_run["invocation"] == fresh_id and next_run["trigger_id"] == fresh_token.encode()
        assert next_run["scope"] == run["scope"] and next_run["submission"] == b"false"
        next_binding = json.loads(next_run["binding"])
        assert next_binding["source"] == fresh_profile["source"] and next_binding["selections"] == binding["selections"]
        next_epoch = next_binding["producer"]["historyEpoch"]
        assert fresh_epoch == next_epoch
        assert next_epoch != epoch and next_binding["producer"]["operation"] != binding["producer"]["operation"]
        driver = start("fresh-controller", "gateway", "--reconcile", controller)
        second = wait_for(ledger.publication, "fresh managed publication", seconds=90)
        wait_for(lambda: not ledger.grant()[1] and not ledger.grant(True)[1], "fresh retirements")
        wait_for(lambda: request(20090)["jobset"]["latest"]["status"] == "succeeded", "fresh sealed run")
        stop(driver)
        second_grant, second_evaluation = ledger.grant()[0], ledger.grant(True)[0]
        assert second_grant["request"] != grant["request"]
        new_descriptor = second_grant["descriptor"].encode()
        planned = ledger.proposal()
        assert planned["expected"] is None
        assert planned["scope"] == proposed["scope"] and planned["descriptor"] == new_descriptor
        assert all(str(planned[k]) == str(second_grant[name]) for k, name in (
            ("request_id", "request"), ("generation", "generation"), ("operation", "operation"),
            ("claimant", "claimant"), ("receipt", "assignment")))
        new_key = second_grant["request"] + "/0"
        assert log_entries(work / "submitted") == log_entries(work / "selected") == [key, new_key]
        second_intent = ledger.registration()
        new_drv, new_output = selection(work, second_grant, next_run, second_intent, second_evaluation,
                                       fresh_profile, True, paired=True)
        assert new_drv != drv and new_output != output
        second_launch = check_launch(ledger, boundary, second_grant, True)
        assert second_launch != launch
        assert len(log_entries(work / "builds")) == 2 and log_entries(work / "evaluations") == ["launched"] * 2
        second_result = ledger.completion()
        assert str(second_result["winning_operation"]) == second_grant["operation"]
        for row in (second_result, second):
            assert str(row["request_id"]) == second_grant["request"] and str(row["generation"]) == "0"
        assert second["native_result"] == second_result["success_reference"]
        next_receipt = json.loads(second["native_result"])
        assert next_receipt["binding"] == second_grant
        result = next_receipt["result"]
        assert (result["derivationPath"], result["outputName"], result["path"]) == (new_drv, "out", new_output)
        second_root = f"native-publication-81-{second_grant['request']}-0-{second_grant['operation']}"
        next_handle = json.loads(second["retention_reference"])
        assert next_handle["destination"] == "verified-receiver" and next_handle["directory"] == str(roots)
        assert next_handle["key"] == second_root and next_handle != handle
        new_manifest = json.loads((roots / (second_root + ".json")).read_bytes())
        assert new_manifest["identity"] == next_handle["identity"] and new_manifest["rootPaths"] == [new_output]
        second_closure = closure("local", new_output)
        assert len(second_closure) == 2 and second_closure[new_output][:2] == [result["narHash"], result["narSize"]]
        assert retained(second_root, new_output, second_closure)
        next_visible = detail(mounted, True, epoch=next_epoch, invocation=fresh_id, drv=new_drv, output=new_output)
        assert submit(mounted, fresh_token, True)[1:] == (fresh_id, next_epoch)
        assert submit(mounted, token, True)[1:] == (invocation, epoch)
        assert request(20090)["jobset"]["latest"]["id"] == fresh_id
        assert ledger.run() == next_run and ledger.registration() == second_intent and ledger.proposal() == planned
        assert ledger.grant() == (second_grant, False) and ledger.grant(True) == (second_evaluation, False)
        assert ledger.completion() == second_result and ledger.publication() == second
        assert check_launch(ledger, boundary, second_grant, True) == second_launch
        assert retained(second_root, new_output, second_closure)
        assert detail(mounted, True, epoch=next_epoch, invocation=fresh_id,
                      drv=new_drv, output=new_output) == next_visible
        ledger.index = 0
        assert ledger.run() == run and ledger.registration() == intent and ledger.proposal() == proposed
        assert ledger.grant() == (grant, False) and ledger.grant(True) == (evaluator_grant, False)
        assert ledger.completion() == completion and ledger.publication() == publication
        assert check_launch(ledger, boundary, grant, True) == launch
        assert selection(work, grant, run, intent, evaluator_grant, profile, True, paired=True) == (drv, output)
        assert retained(root, output, original) and detail(mounted, True) == visible
        handoff.check()
        extra["successor"] = dict(profile=fresh_profile, workerGrant=second_grant, receipt=next_receipt,
                                  publication=next_visible, closure=second_closure, selection=next_binding["selections"])
        print(f"{backend}: replayed {invocation} and verified fresh invocation {fresh_id}", flush=True)
    # Browser nonce, history epoch, evaluator operation and physical boundary
    # are independently minted. The dispatch, exact receipt and NARs must agree.
    json_file(work / "observation.json", {
        "invocation": invocation, "evaluationRequest": evaluator_grant["request"], "profile": profile,
        "workerGrant": grant, "receipt": receipt, "publication": [visible, hidden],
        "closure": original, "selection": binding["selections"], **extra,
    })


if __name__ == "__main__":
    config = json.loads(Path(sys.argv[1]).read_bytes())
    try:
        with ExitStack() as stack:
            run(config, sys.argv[2], stack)
    except BaseException:
        for path in Path(config["work"]).glob("*.log"):
            print(path.name, path.read_text()[-2500:], file=sys.stderr)
        raise
