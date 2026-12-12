import re
import time
from datetime import timedelta

timeout = timedelta(seconds=90)
state = tools["state"]
journal = f"{state}/reports.sqlite"
ledger = f"{state}/ledger.sqlite"
registry = f"{state}/registry.sqlite"
args = ["--impure", "--workers", "1", "--max-memory-size", "1024", "--eval-store", "daemon"]
selection = {"name": ["early.job"], "output": "dev"}
revisions = ("one", "two")
origin = "http://127.0.0.1:3000"
# Direct success alone does not establish quiescence. Reserve both eval
# slots for the life of this test and give the worker independent capacity.
pool = {"pool": "paired", "resourceLimits": [{"name": "eval", "maximum": 2}, {"name": "build", "maximum": 1}]}
evaluation = {"worker": "producer", "operation": "17", "claimant": "7", "demand": [{"name": "eval", "units": 1}]}
placement = {"id": "one", "worker": "native", "claimant": "19", "operation": "29", "profile": "builder",
             "targetStore": "local", "demand": [{"name": "build", "units": 1}]}


def query(database, sql):
    return shlex.join([tools["sqlite"], "-readonly", "-cmd", ".timeout 5000", database, sql])


def read(machine, database, sql):
    return machine.succeed(query(database, sql), timeout=timeout).strip()


def configure(machine, path, value):
    machine.succeed("umask 077; " + shlex.join(["printf", "%s", json.dumps(value)]) + " > " + shlex.quote(path))


def scheduler(command):
    return shlex.join([tools["scheduler"], command, f"{state}/queue.json", "--once"])


def prepare(machine, provider):
    machine.wait_for_unit("nix-daemon.socket", timeout=timeout)
    machine.succeed(f"install -d -m 0700 {state} {builder['state']} && touch {state}/producers")
    machine.succeed(f"{builder['nix']} --store local path-info --all > {state}/baseline && "
                    f'grep -Fx "$(readlink -f /run/current-system)" {state}/baseline', timeout=timeout)
    route = {"host": "127.0.0.1", "port": 50060, "authority": f"{provider}-journal"}
    override = {} if provider == "iets" else {"nixEvalJobs": tools["alternate"]}
    descriptor = {"bindingDescriptor": override} if override else {}
    inputs = {rev: {"source": snapshots[rev], "evaluationArgs": args} for rev in revisions}
    configure(machine, f"{state}/evaluator.json", {
        "journal": journal, "iets": tools["iets"], "sqlite": tools["sqlite"],
        "profiles": [inputs[rev] | {"key": rev} | descriptor for rev in revisions],
    })
    configure(machine, f"{state}/gateway.json", {
        "tools": {"store": "local"},
        "jobsets": [inputs[rev] | {"project": "demo", "name": rev, "selections": [selection]} for rev in revisions],
        "remote": {
            "evaluator": route | {"iets": tools["iets"]},
            "profiles": [{"project": "demo", "jobset": rev, "profile": rev} | override for rev in revisions],
            "registry": {"backend": "sqlite", "database": registry, "executable": tools["sqlite"]},
            "namedQueue": pool | {"ledger": ledger, "evaluationPlacement": evaluation},
        },
    })
    configure(machine, f"{state}/queue.json", pool | {
        "sqlite": tools["sqlite"], "ledger": ledger, "registrations": registry,
        "evaluationScopes": [f'["demo","{rev}"]' for rev in revisions],
        "evaluators": [route | {"claimant": evaluation["claimant"]}],
        "materialization": {"selections": [selection | {
            "authority": route["authority"], "profile": rev, "originStore": "local",
            "storeDir": "/nix/store", "placements": [placement],
        } for rev in revisions]},
        "realizationWorkers": [{"host": "127.0.0.1", "port": builder["port"], "claimant": placement["claimant"],
                                "timeoutMs": 60000}],
    })
    configure(machine, f"{builder['state']}/worker.json", {
        "nix": builder["nix"], "nixStore": builder["nixStore"],
        "ledger": pool | {"backend": "named-sqlite", "database": ledger, "executable": tools["sqlite"],
                          "durableLaunches": True, "claimant": placement["claimant"]},
        "managedNix": {"directory": f"{builder['state']}/execution", "systemdRun": builder["systemdRun"]},
        "launchScopes": [{"key": placement["profile"], "originStore": "local", "targetStore": "local",
                          "storeDir": "/nix/store", "systems": [tools["system"]]}],
    })
    machine.succeed("systemctl start comparison-evaluator comparison-web")
    for port in (50060, 3000):
        machine.wait_for_open_port(port, addr="127.0.0.1", timeout=timeout)
    machine.succeed(f"systemctl start {builder['unit']}")
    machine.wait_for_open_port(builder["port"], addr="127.0.0.1", timeout=timeout)


def launches(machine):
    return machine.succeed(f"cat {state}/producers").splitlines()


def expected_launch(provider, revision):
    prefix = ["iets", "eval-jobs"] if provider == "iets" else ["nix-eval-jobs"]
    return " ".join([*prefix, *args, snapshots[revision]])


def run_revision(machine, provider, revision, invocation):
    url = f"{origin}/jobset/demo/{revision}"
    curl = [tools["curl"], "-fsS", "--max-time", "10", url]
    detail = shlex.join(curl + ["-H", "Accept: application/json"])
    machine.wait_until_succeeds(detail, timeout=timeout)
    assert json.loads(machine.succeed(detail))["latest"] is None
    page = machine.succeed(shlex.join(curl + ["-H", "Accept: text/html"]))
    form = re.search(r'<form method="post"\s+action="([^"]+)">', page)
    field = re.search(r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', page)
    assert form and form[1] == url and field and "Evaluate jobset" in page, page
    post = shlex.join(curl + [
        "-H", "Accept: text/html", "-H", f"Origin: {origin}", "--referer", url,
        "--data-urlencode", f"triggerId={field[1]}", "-o", "/dev/null", "-w", "%{http_code} %{redirect_url}",
    ])
    for _ in range(2):
        assert machine.succeed(post) == f"303 {url}"
    enrolled = read(machine, registry, "SELECT CAST(binding AS TEXT) FROM hydra_jobset_runs "
                    f"WHERE invocation={invocation} AND CAST(trigger AS TEXT)='{field[1]}'")
    binding = json.loads(enrolled)
    assert binding["arguments"] == [*args, snapshots[revision]] and binding["selections"] == [selection]
    retained = binding["producer"]
    profile = bytes(retained["journalSource"])
    executable = tools["iets"] if provider == "iets" else tools["alternate"]
    expected = {"profile": revision, "source": snapshots[revision],
                "evaluationArgs": args, "executable": executable}
    if provider != "iets":
        expected["bindingDescriptor"] = {"nixEvalJobs": executable}
    assert json.loads(profile) == expected
    source = (b"\0hydra.jobset-operation.v1" + bytes(retained["operation"]) + profile).hex()
    assert read(machine, journal, "SELECT count(*) FROM hydra_eval_attempts") == str(invocation - 1)
    assert read(machine, ledger, "SELECT count(*) FROM hydra_resource_reserved_grants") == str(2 * (invocation - 1))
    machine.succeed(scheduler("reconcile"), timeout=timeout)
    assert read(machine, ledger, "SELECT operation, slot_held FROM hydra_resource_reserved_grants "
                f"WHERE request_id='{invocation}'") == "17|1"
    expected_calls = [expected_launch(provider, rev) for rev in revisions[:invocation]]
    assert launches(machine) == expected_calls[:-1]
    machine.succeed(scheduler("execute-evaluations"), timeout=timeout)

    # Wait for both rows and the terminal marker. Report order can differ
    # by provider. Only the selected report's actual ordinal may be cited.
    attempt = f"invocation='{invocation}' AND number='0'"
    terminal = f"SELECT next_ordinal, CAST(outcome AS TEXT) FROM hydra_eval_attempts WHERE {attempt} AND outcome IS NOT NULL"
    machine.wait_until_succeeds(query(journal, terminal) + " | grep -q .", timeout=timeout)
    sealed = read(machine, journal, terminal)
    assert sealed.split("|", 1)[0] == "2", sealed
    assert launches(machine) == expected_calls
    assert read(machine, journal, f"SELECT lower(hex(source)) FROM hydra_eval_attempts WHERE {attempt}") == source
    rows = read(machine, journal, f"SELECT ordinal, hex(report) FROM hydra_eval_reports WHERE {attempt} ORDER BY ordinal")
    # The journal keeps the producer's line endings.
    reports = {int(i): json.loads(bytes.fromhex(raw)) for i, raw in (line.split("|") for line in rows.splitlines())}
    assert set(reports) == {0, 1}
    facts = {}
    for report in reports.values():
        assert report["system"] == tools["system"]
        facts[tuple(report["attrPath"])] = (report["drvPath"], report["outputs"])
        for path in [report["drvPath"], *report["outputs"].values()]:
            assert machine.execute(shlex.join(["grep", "-Fx", path, f"{state}/baseline"]))[0] == 1, path
    assert set(facts) == {("early.job",), ("early", "job")}
    drv, outputs = facts[("early.job",)]
    assert set(outputs) == {"out", "dev"} and set(facts[("early", "job")][1]) == {"out"}
    output = outputs["dev"]
    ordinal = next(i for i, row in reports.items() if row["attrPath"] == selection["name"])
    machine.succeed(scheduler("execute-evaluations"), timeout=timeout)
    row = read(machine, registry, "SELECT request_id, CAST(evidence AS TEXT) FROM hydra_realization_intents "
               f"WHERE invocation='{invocation}' AND attempt_number='0' AND ordinal='{ordinal}'")
    encoded_id, evidence = row.split("|", 1)
    # The SQLite registration table biases unsigned request IDs into the signed range.
    request = str(2**63 + int(encoded_id))
    intent = json.loads(evidence)
    citation = intent["headlessReport"]
    assert citation == selection | {
        "authority": f"{provider}-journal", "invocation": str(invocation), "attempt": "0", "binding": source,
        "operation": "17", "assignment": "0", "ordinal": str(ordinal), "derivation": drv,
        "outputs": [list(pair) for pair in sorted(outputs.items())], "originStore": "local",
    }, citation
    (offer,) = intent["placements"]
    expected_work = json.loads(offer["descriptor"].removeprefix("hydra-realization:1:"))
    assert expected_work["derivationPath"] == drv and expected_work["outputPath"] == output
    assert expected_work["outputName"] == "dev"

    machine.succeed(scheduler("reconcile"), timeout=timeout)
    grant = read(machine, ledger, "SELECT CAST(descriptor AS TEXT) FROM hydra_resource_reserved_grants "
                 f"WHERE request_id='{request}' AND operation='29' AND assignment='0' AND slot_held=1")
    assert json.loads(grant) == {"work": offer["descriptor"], "demand": placement["demand"]}
    assert _worker_invalid(machine, builder, drv, *outputs.values()) == set(outputs.values())
    result = query(ledger, f"SELECT state FROM hydra_resource_reserved_requests WHERE request_id='{request}'")
    machine.wait_until_succeeds(scheduler("execute-realizations") + " && " + result + " | grep -Fx succeeded",
                                timeout=timeout)
    admission, transcript = builder_join(machine, builder, f"{request}-0-0")
    assert admission["descriptor"] == grant and admission["operation"] == "29" and admission["claimant"] == "19"
    (built,) = json.loads(json.loads(transcript)["report"])
    assert built["drvPath"] == drv and built["outputs"]["dev"] == output
    sibling = facts[("early", "job")][1]["out"]
    assert _worker_invalid(machine, builder, output, sibling) == {sibling}
    machine.succeed(shlex.join([str(builder["nixStore"]), "--store", "local", "--verify-path", output]))
    contents = machine.succeed(shlex.join(["cat", output]))
    assert contents == revision + "\n"
    assert machine.succeed(post) == f"303 {url}"
    for command in ("reconcile", "execute-evaluations", "execute-realizations"):
        machine.succeed(scheduler(command), timeout=timeout)
    assert launches(machine) == expected_calls
    assert read(machine, registry, "SELECT count(*) FROM hydra_jobset_runs") == str(invocation)
    assert read(machine, registry, "SELECT count(*) FROM hydra_realization_intents") == str(invocation)
    launches_sql = "SELECT state FROM hydra_resource_worker_launches"
    assert read(machine, ledger, launches_sql).splitlines() == ["retired-claimed"] * invocation
    grants = "SELECT operation, slot_held FROM hydra_resource_reserved_grants ORDER BY operation"
    assert read(machine, ledger, grants).splitlines() == ["17|1"] * invocation + ["29|0"] * invocation
    # The gateway accounts for retained reports asynchronously on read.
    deadline = time.monotonic() + timeout.total_seconds()
    final = json.loads(machine.succeed(detail))["latest"]
    while final["status"] == "pending" and time.monotonic() < deadline:
        time.sleep(0.2)
        final = json.loads(machine.succeed(detail))["latest"]
    assert final["id"] == invocation and final["status"] == final["evaluation"]["status"] == "succeeded", final
    (build,) = final["builds"]
    assert build["selection"] == selection and build["derivationPath"] == drv and build["status"] == "succeeded", build
    print(f"{provider} {revision} built {drv} dev {output} containing {contents!r}")
    return facts


start_all()
results = {}
for guest, name in ((primary, "iets"), (alternate, "nix-eval-jobs")):
    with subtest(f"Configure {name} with an independent store and queue"):
        prepare(guest, name)
    for index, revision in enumerate(revisions, 1):
        with subtest(f"{name} builds the selected dev output for revision {revision}"):
            results[name, revision] = run_revision(guest, name, revision, index)

for revision in revisions:
    assert results["iets", revision] == results["nix-eval-jobs", revision]
before, after = (results["iets", revision] for revision in revisions)
assert before[("early", "job")] == after[("early", "job")]
assert before[("early.job",)][0] != after[("early.job",)][0]
assert before[("early.job",)][1]["dev"] != after[("early.job",)][1]["dev"]
