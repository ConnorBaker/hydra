"""One browser, scheduler, Iets and managed Nix scenario on two SQL authorities."""

from base64 import urlsafe_b64encode
from contextlib import ExitStack, closing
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
    """Only adapt storage names and representations. Each table must have exactly one relevant row."""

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
        assert str(row["generation"]) == str(row["operation"]) == str(row["claimant"]) == "0"
        assert str(row["assignment"]) == "0"
        binding = dict(request=str(row["request_id"]), generation="0", operation="0",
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


def selection(work, grant, run, intent, evaluator, profile, sealed):
    producer = json.loads(run["binding"])["producer"]
    source = bytes(producer["journalSource"])
    assert json.loads(source) == profile
    assert producer["authority"] == "journal" and producer["profile"] == "evaluation"
    assert len(producer["operation"]) == 32
    assert evaluator["request"] == str(run["invocation"]) == str(intent["invocation"])
    assert grant["request"] == str(intent["request_id"])
    assert intent["attempt"] == 0 and intent["ordinal"] == "0"
    assert json.loads(intent["name"]) == ["job"] and intent["selection"] == b"out"
    assert json.loads(evaluator["descriptor"]) == {
        "invocation": evaluator["request"], "attempt": "0", "authority": "journal",
        "profile": "evaluation", "profileBinding": source.decode(), "operation": producer["operation"],
    }
    with closing(sqlite3.connect(work / "reports.sqlite")) as db:
        row, = db.execute("SELECT invocation,number,source,ordinal,report,outcome FROM hydra_eval_attempts "
                          "JOIN hydra_eval_reports USING(invocation,number)")
    assert row[:4] == (evaluator["request"], "0", b"\0hydra.jobset-operation.v1" +
                       bytes(producer["operation"]) + source, "0")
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
    decision, = authority.glob("*.decision")
    joined, = authority.glob("*.quiescence")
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
    evaluator = json_file(work / "evaluator.json", {
        "iets": producer, "sqlite": settings["sqlite"], "journal": str(work / "reports.sqlite"),
        "profiles": [dict(key="evaluation", source=profile["source"], evaluationArgs=args,
                          bindingDescriptor=profile["bindingDescriptor"])],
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
        return html, receipt["runId"]

    with web_pages(settings["server"], work, 20100, 20090, server_env=observer) as page:
        form = page()
        token = re.search(r'name="triggerId"\s+value="([0-9a-f-]{36})"', form)[1]
        fresh, invocation = submit(page, token, False)
        assert f"Evaluation request registered as run {invocation}." in fresh
    run = ledger.run()
    assert run["invocation"] == invocation and run["trigger_id"] == token.encode() and run["submission"] == b"false"
    assert json.loads(run["scope"]) == ["demo", "native"]
    binding = json.loads(run["binding"])
    assert binding["source"] == profile["source"] and binding["selections"] == web["jobsets"][0]["selections"]
    epoch = binding["producer"]["historyEpoch"]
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

    # Recover the receiving closure while both the worker and planner are offline.
    start("replacement", "gateway", gateway, "20090", port=20090)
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

    def closure(store):
        result = json.loads(checked([nix, "--store", store, "path-info", "--recursive", "--json",
                                    "--json-format", "1", output], env=env))
        return {path: [entry["narHash"], entry["narSize"], entry["references"]] for path, entry in result.items()}

    original = closure("local")
    assert len(original) == 2 and original == closure(receiver)
    assert original[output][:2] == [receipt["result"]["narHash"], receipt["result"]["narSize"]]
    for path in original:
        assert Path(path).read_bytes() == (work / "receiver" / path.lstrip("/")).read_bytes()

    def detail(page, retained, *, attributed=True):
        trace.write_text("")
        html = page(f"/run/{epoch}/{invocation}")
        record, = map(json.loads, trace.read_bytes().splitlines())
        method, url, body, status, raw = record
        assert (method, url, body, status) == ("GET", f"{api}/runs/{epoch}/{invocation}", "", 200)
        return verify_page(html, json.loads(raw), epoch, invocation, drv, output, retained, attributed=attributed)

    with web_pages(settings["server"], work, 20100, 20090, server_env=observer) as page:
        replay, repeated = submit(page, token, True)
        assert repeated == invocation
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
    # Browser nonce, history epoch, evaluator operation and physical boundary
    # are independently minted. The dispatch, exact receipt and NARs must agree.
    json_file(work / "observation.json", {
        "invocation": invocation, "evaluationRequest": evaluator_grant["request"], "profile": profile,
        "workerGrant": grant, "receipt": receipt, "publication": [visible, hidden],
        "closure": original, "selection": binding["selections"],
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
