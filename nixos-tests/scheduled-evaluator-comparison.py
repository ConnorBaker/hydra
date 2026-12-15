import hashlib
import re
import time
from datetime import timedelta

timeout = timedelta(seconds=90)
state = tools["state"]
journal = f"{state}/reports.sqlite"
ledger = f"{state}/ledger.sqlite"
registry = f"{state}/registry.sqlite"
capacity = tools["capacity"]
physical = bool(capacity)
args = ["--impure", "--workers", "1", "--max-memory-size", "1280" if physical else "1024",
        "--eval-store", "daemon"]
overlap = tools["overlap"] == "yes"
variants = {(f"variant-{i}",) for i in range(int(tools["variants"]))}
live = bool(variants)
interval = 50  # ms between completed scheduler sweeps
drivers = ("reconcile", "execute-evaluations", "execute-realizations")
names = {"one": ("early.job",), "two": ("early", "job")}
selected = ("one", "two") if overlap else ("one",)
selections = [{"name": list(names[label]), "output": "dev"} for label in selected]
revisions = ("one", "two")
origin = "http://127.0.0.1:3000"
# Only the physical comparison trusts direct evaluator success to release
# its slot. The other fixtures keep each successful evaluation charged.
limits = [{"name": "eval", "maximum": 1 if physical else 2}]
if capacity != "shared":
    limits.append({"name": "build", "maximum": 1})
pool = {"pool": "paired", "resourceLimits": limits}
evaluation = {"worker": "producer", "operation": "17", "claimant": "7", "demand": [{"name": "eval", "units": 1}]}
placement = {"id": "one", "worker": "native", "claimant": "19", "operation": "29", "profile": "builder",
             "targetStore": "local", "demand": [{"name": "eval" if capacity == "shared" else "build", "units": 1}]}


def query(database, sql):
    return shlex.join([tools["sqlite"], "-readonly", "-cmd", ".timeout 5000", database, sql])


def read(machine, database, sql):
    return machine.succeed(query(database, sql), timeout=timeout).strip()


def configure(machine, path, value):
    machine.succeed("umask 077; " + shlex.join(["printf", "%s", json.dumps(value)]) + " > " + shlex.quote(path))


def scheduler(command):
    return shlex.join([tools["scheduler"], command, f"{state}/queue.json", "--once"])


def descriptor(provider, revision):
    settings = {} if provider == "iets" else {"nixEvalJobs": tools["alternate"]}
    return settings if staging is None else settings | staging.artifact(revision)


def prepare(machine, provider):
    machine.wait_for_unit("nix-daemon.socket", timeout=timeout)
    machine.succeed(f"install -d -m 0700 {state} {builder['state']} && touch {state}/producers")
    machine.succeed(f"{builder['nix']} --store local path-info --all > {state}/baseline && "
                    f'grep -Fx "$(readlink -f /run/current-system)" {state}/baseline', timeout=timeout)
    route = {"host": "127.0.0.1", "port": 50060, "authority": f"{provider}-journal"}
    if staging is not None:
        machine.succeed(f"mkfifo {state}/start")
    descriptors = {rev: descriptor(provider, rev) for rev in revisions}
    inputs = {rev: {"source": snapshots[rev], "evaluationArgs": args} for rev in revisions}
    configure(machine, f"{state}/evaluator.json", {
        "journal": journal, "iets": tools["iets"], "sqlite": tools["sqlite"],
        "profiles": [inputs[rev] | {"key": rev} |
                     ({"bindingDescriptor": desc} if desc else {}) for rev, desc in descriptors.items()],
        **(staging.config if staging is not None else {}),
    })
    configure(machine, f"{state}/gateway.json", {
        "tools": {"store": "local"},
        "jobsets": [inputs[rev] | {"project": "demo", "name": rev, "selections": selections} for rev in revisions],
        "remote": {
            "evaluator": route | {"iets": tools["iets"]},
            "profiles": [{"project": "demo", "jobset": rev, "profile": rev} | descriptors[rev] for rev in revisions],
            "registry": {"backend": "sqlite", "database": registry, "executable": tools["sqlite"]},
            "namedQueue": pool | {"ledger": ledger, "evaluationPlacement": evaluation},
        },
    })
    configure(machine, f"{state}/queue.json", pool | {
        "sqlite": tools["sqlite"], "ledger": ledger, "registrations": registry,
        **({"interval": interval} if live else {}),
        "evaluationScopes": [f'["demo","{rev}"]' for rev in revisions],
        "evaluators": [route | {"claimant": evaluation["claimant"], "trustDirectSuccess": physical}],
        "materialization": {"reportPage": int(tools["reportPage"]), "selections": [selection | {
            "authority": route["authority"], "profile": rev, "originStore": "local",
            "storeDir": "/nix/store", "placements": [placement],
        } for rev in revisions for selection in selections]},
        "realizationWorkers": [{"host": "127.0.0.1", "port": builder["port"], "claimant": placement["claimant"],
                                "timeoutMs": 60000}],
    })
    configure(machine, f"{builder['state']}/worker.json", {
        "nix": builder["nix"] if overlap else tools["timedNix"], "nixStore": builder["nixStore"],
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

    if live:
        # Initialize the ledger before opening consumers. From here on only
        # these independent long-running services advance the live queue.
        machine.succeed(scheduler("reconcile"), timeout=timeout)
        for driver in drivers:
            machine.succeed(shlex.join(["systemd-run", "--unit", f"live-{driver}", tools["scheduler"],
                                        driver, f"{state}/queue.json"]))
            machine.wait_for_unit(f"live-{driver}.service", timeout=timeout)


def launches(machine):
    return machine.succeed(f"cat {state}/producers").splitlines()


def expected_launch(provider, revision):
    prefix = ["iets", "eval-jobs"] if provider == "iets" else ["nix-eval-jobs"]
    return " ".join([*prefix, *args, snapshots[revision]])


# Poll both facts in a single read-only guest snapshot. The polling window
# includes scheduler delays and the query itself. No assumption about which
# poll sees the selected row relative to the seal.
def observe(machine, invocation):
    script = r"""
import hashlib, json, sqlite3, sys, time
from pathlib import Path
database, invocation, path, registry, execution, ledger = sys.argv[1:]
live = registry != "-"
times = Path(database).with_name("times")
if live:
    runs = sqlite3.connect(f"file:{registry}?mode=ro", uri=True)
    def intent():
        return runs.execute("SELECT request_id, ordinal FROM hydra_realization_intents "
                            "WHERE invocation=? AND attempt_number='0'", (invocation,)).fetchall()
    assert not intent()
    baseline = times.stat().st_size if times.exists() else 0
def tick():
    return Path("/proc/uptime").read_text().split()[0]
db = sqlite3.connect(f"file:{database}?mode=ro", uri=True)
sql = ("SELECT a.outcome, r.ordinal, r.report FROM hydra_eval_attempts a "
       "LEFT JOIN hydra_eval_reports r USING(invocation,number) "
       "WHERE a.invocation=? AND a.number='0'")
previous = tick()
assert not db.execute(sql, (invocation,)).fetchall()
sample = {"boot": Path("/proc/sys/kernel/random/boot_id").read_text().strip()}
Path(path + ".ready").touch()
while "seal" not in sample or (live and "joined" not in sample):
    start = tick()
    if live:
        if "intent" not in sample and (entries := intent()):
            ((request, ordinal),) = entries
            sample["intent"] = [previous, tick()]
            sample["request"] = str(2**63 + request)
            sample["intentOrdinal"] = int(ordinal)
            if ledger != "-":
                with sqlite3.connect(f"file:{ledger}?mode=ro", uri=True) as queue:
                    sample["holdsAfterIntent"] = queue.execute(
                        "SELECT operation, slot_held FROM hydra_resource_reserved_grants "
                        "WHERE request_id IN (?,?) ORDER BY operation",
                        (invocation, sample["request"])).fetchall()
        if "intent" in sample and "joined" not in sample:
            if (Path(execution) / (sample["request"] + "-0-0.quiescence")).is_file():
                sample["joined"] = [previous, tick()]
        # Observe the wrapper or join first, then open a fresh read transaction.
        # An open journal proves neither process liveness nor concurrent CPU use.
        if "dispatch" not in sample and times.exists():
            if any(line.split()[2:3] == [b"build"] for line in times.read_bytes()[baseline:].splitlines()):
                sample["dispatch"] = True
    if "selected" in sample:
        rows = db.execute("SELECT outcome, NULL, NULL FROM hydra_eval_attempts "
                          "WHERE invocation=? AND number='0'", (invocation,)).fetchall()
    else:
        rows = db.execute(sql, (invocation,)).fetchall()
    for outcome, ordinal, raw in rows:
        if raw is not None and "selected" not in sample:
            report = json.loads(raw)
            if report["attrPath"] == ["early.job"] and report["outputs"].get("dev"):
                sample["ordinal"] = int(ordinal)
                sample["sha256"] = hashlib.sha256(raw).hexdigest()
                sample["selected"] = [previous, tick()]
        if outcome is not None:
            assert json.loads(outcome) == "completed"
            sample.setdefault("seal", [previous, tick()])
    if "holdsAfterIntent" in sample:
        assert rows
        sample.setdefault("openAfterHoldRead", rows[0][0] is None)
    if live and "dispatch" in sample:
        assert rows and "selected" in sample
        sample.setdefault("openAfterDispatch", rows[0][0] is None)
        if "joined" in sample:
            sample.setdefault("openAfterJoin", rows[0][0] is None)
    previous = start
    if "seal" not in sample or (live and "joined" not in sample):
        time.sleep(0.01)
assert "selected" in sample
Path(path + ".tmp").write_text(json.dumps(sample))
Path(path + ".tmp").rename(path)
"""
    path = f"{state}/sample-{invocation}"
    machine.succeed(shlex.join(["systemd-run", "--property=RuntimeMaxSec=180", tools["python"],
                                "-c", script, journal, str(invocation), path, registry if live else "-",
                                f"{builder['state']}/execution", ledger if physical else "-"]))
    machine.wait_until_succeeds(f"test -e {path}.ready", timeout=timeout)


def timing(machine, provider, revision, index, invocation, ordinal, raw, intent):
    path = f"{state}/sample-{invocation}"
    machine.wait_until_succeeds(f"test -s {path}", timeout=timeout)
    sample = json.loads(machine.succeed(f"cat {path}"))
    assert sample["ordinal"] == ordinal and sample["sha256"] == hashlib.sha256(raw).hexdigest()
    drv = json.loads(raw)["drvPath"]
    records = [line.split(" ", 2) for line in machine.succeed(f"cat {state}/times").splitlines()]
    assert re.fullmatch(r"[0-9a-f-]{36}", sample["boot"])
    assert {boot for boot, _, _ in records} == {sample["boot"]}
    events = ["submit", "wrapper", "evaluator"] + (["build"] if live else ["intent", "build", "joined"])
    assert [label.split()[0] for _, _, label in records] == events * index
    trial = records[-len(events):]
    argv = expected_launch(provider, revision).split(" ", 1)[1]
    assert trial[1][2] == "wrapper " + argv and trial[2][2] == "evaluator " + argv
    assert trial[events.index("build")][2].endswith(" build --no-link --json -- " + drv + "^dev")

    def ms(value):
        assert re.fullmatch(r"[0-9]+\.[0-9]{2}", value)
        return int(value.replace(".", "")) * 10

    submitted = ms(trial[0][1])
    stamps = {key: ms(entry[1]) - submitted for key, entry in zip(events, trial)}
    # Only the serial command log has a fixed order. Adjacent ticks may coincide.
    assert list(stamps.values()) == sorted(stamps.values())

    def window(key):
        # Subtract two truncated clock readings. Pad by one tick on
        # either side and bound the earliest event by submission.
        last_absent, observed = map(ms, sample[key])
        assert observed >= max(submitted + stamps["evaluator"], last_absent)
        return {"windowMs": [max(0, last_absent - submitted - 10), observed - submitted + 10],
                "observedMs": observed - submitted}

    result = {"provider": provider, "revision": revision, "invocation": invocation, "ordinal": ordinal,
              "boot": sample["boot"], "source": snapshots[revision], "dev": json.loads(raw)["outputs"]["dev"],
              "offsetMs": stamps, "selectedReport": window("selected"), "completedSeal": window("seal")}
    if live:
        assert sample["intentOrdinal"] == ordinal
        assert sample["request"] == str(2**63 + int(intent.split("|", 1)[0]))
        result.update(reports=len(variants) + 2, schedulerIntervalMs=interval, intent=window("intent"),
                      joined=window("joined"), openAfterDispatch=sample["openAfterDispatch"],
                      openAfterJoin=sample["openAfterJoin"])
    if physical:
        # The wrapper precedes Nix. The sandboxed builder reads the same boot
        # clock in its first command. Read only the selected derivation's log.
        command = shlex.join([str(builder["nixStore"]), "--store", "local", "--read-log", drv])
        log = machine.succeed(f"set -o pipefail; {command} | head -c 513", timeout=timeout)
        assert len(log) <= 512
        marker, output, timestamp = log.split()
        assert marker == "hydra-start" and output == result["dev"], log
        first = ms(timestamp) - submitted
        assert stamps["build"] <= first <= ms(sample["joined"][1]) - submitted
        bounds = [max(0, stamps["build"] - 10), first + 10]
        low, high = result["completedSeal"]["windowMs"]
        order = "before-seal" if bounds[1] < low else "after-seal" if high < bounds[0] else "unknown"
        if capacity == "shared":
            assert order != "before-seal" and not sample["openAfterDispatch"]
        result.update(capacity=capacity, holdsAfterIntent=sample["holdsAfterIntent"],
                      openAfterHoldRead=sample["openAfterHoldRead"],
                      firstBuilderCommandMs=first, launchWindowMs=bounds, builderOrder=order)
    return result


def arm(machine, revision):
    root = tools["gateDirectory"]
    directory = f"{root}/{revision}"
    machine.succeed(f"install -d -m 0700 {root}")
    unit = f"gate-{revision}.service"
    command = [tools["python"], tools["gateScript"], directory]
    machine.succeed(shlex.join(["systemd-run", "--remain-after-exit", "--unit", unit, *command]))
    machine.wait_until_succeeds(f"test -s {directory}/ready", timeout=timeout)
    return directory, unit, command


def check_gate(machine, gate):
    directory, unit, command = gate
    machine.succeed(f"systemctl is-active --quiet {unit}")
    pid = machine.succeed(shlex.join([*command, "--check-blocked"])).strip()
    assert pid.isdecimal(), pid
    group = machine.succeed("systemctl show -p ControlGroup --value comparison-evaluator").strip()
    assert group and machine.succeed(f"cat /proc/{pid}/cgroup").strip() == f"0::{group}"
    return pid


def reports_at(machine, attempt, source, sealed):
    status = ("SELECT next_ordinal, outcome IS NULL, CAST(outcome AS TEXT), lower(hex(source)) "
              f"FROM hydra_eval_attempts WHERE {attempt}")
    ready = "outcome IS NOT NULL" if sealed else "next_ordinal != '0'"
    machine.wait_until_succeeds(query(journal, status + " AND " + ready) + " | grep -q .", timeout=timeout)
    count, is_open, outcome, actual = read(machine, journal, status).split("|", 3)
    assert actual == source
    if sealed:
        assert int(count) == len(variants) + 2 and json.loads(outcome) == "completed", outcome
    else:
        assert count == "1" and is_open == "1", outcome
    # Hex preserves line endings. Compare the original row across release.
    rows = read(machine, journal, f"SELECT ordinal, hex(report) FROM hydra_eval_reports WHERE {attempt} ORDER BY ordinal")
    reports = {int(i): bytes.fromhex(raw) for i, raw in (line.split("|") for line in rows.splitlines())}
    assert set(reports) == set(range(int(count)))
    return reports


def facts_of(machine, reports):
    facts = {}
    baseline = set(machine.succeed(f"cat {state}/baseline").splitlines())
    for raw in reports.values():
        report = json.loads(raw)
        assert report["system"] == tools["system"]
        name = tuple(report["attrPath"])
        assert name not in facts and (name in names.values() or name in variants)
        facts[name] = (report["drvPath"], report["outputs"])
        for path in [report["drvPath"], *report["outputs"].values()]:
            assert path not in baseline, path
    return facts


def check_builds(latest, invocation, facts):
    assert latest["id"] == invocation, latest
    builds = latest["builds"]
    assert len(builds) == len(facts)
    for name, (drv, _) in facts.items():
        (build,) = [b for b in builds if b["selection"] == {"name": list(name), "output": "dev"}]
        assert build["derivationPath"] == drv and build["status"] == "succeeded", build


def build_report(machine, provider, revision, invocation, source, ordinal, raw):
    report = json.loads(raw)
    selection = {"name": report["attrPath"], "output": "dev"}
    assert selection in selections
    drv, outputs = report["drvPath"], report["outputs"]
    assert set(outputs) == {"out", "dev"}
    output = outputs["dev"]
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
    if staging is not None:
        machine.succeed(tools["intent"])
    if not live:
        machine.succeed(scheduler("reconcile"), timeout=timeout)
    grant = read(machine, ledger, "SELECT CAST(descriptor AS TEXT) FROM hydra_resource_reserved_grants "
                 f"WHERE request_id='{request}' AND operation='29' AND assignment='0'" +
                 ("" if live else " AND slot_held=1"))
    assert json.loads(grant) == {"work": offer["descriptor"], "demand": placement["demand"]}
    if not live:
        assert _worker_invalid(machine, builder, drv, *outputs.values()) == set(outputs.values())
    result = query(ledger, f"SELECT state FROM hydra_resource_reserved_requests WHERE request_id='{request}'")
    start = "" if live else scheduler("execute-realizations") + " && "
    machine.wait_until_succeeds(start + result + " | grep -Fx succeeded", timeout=timeout)
    admission, transcript = builder_join(machine, builder, f"{request}-0-0")
    assert admission["descriptor"] == grant and admission["operation"] == "29" and admission["claimant"] == "19"
    (built,) = json.loads(json.loads(transcript)["report"])
    if staging is not None:
        machine.succeed(tools["joined"])
    assert built["drvPath"] == drv and built["outputs"]["dev"] == output
    assert not _worker_invalid(machine, builder, output)
    machine.succeed(shlex.join([str(builder["nixStore"]), "--store", "local", "--verify-path", output]))
    contents = machine.succeed(shlex.join(["cat", output]))
    value = revision if tuple(selection["name"]) == names["one"] else "sibling-" + revision
    assert contents == value + "\n"
    released = query(ledger, f"SELECT slot_held FROM hydra_resource_reserved_grants WHERE request_id='{request}'")
    machine.wait_until_succeeds(released + " | grep -Fx 0", timeout=timeout)
    print(f"{provider} {revision} report {ordinal} built {drv} dev {output} containing {contents!r}", flush=True)
    return row


def submit(machine, provider, revision, invocation, earlier_builds, previous=None, timed=False):
    url = f"{origin}/jobset/demo/{revision}"
    curl = [tools["curl"], "-fsS", "--max-time", "10", url]
    detail = shlex.join(curl + ["-H", "Accept: application/json"])
    machine.wait_until_succeeds(detail, timeout=timeout)
    assert json.loads(machine.succeed(detail))["latest"] == previous
    page = machine.succeed(shlex.join(curl + ["-H", "Accept: text/html"]))
    form = re.search(r'<form method="post"\s+action="([^"]+)">', page)
    field = re.search(r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', page)
    assert form and form[1] == url and field and "Evaluate jobset" in page, page
    post = shlex.join(curl + [
        "-H", "Accept: text/html", "-H", f"Origin: {origin}", "--referer", url,
        "--data-urlencode", f"triggerId={field[1]}", "-o", "/dev/null", "-w", "%{http_code} %{redirect_url}",
    ])
    first_post = tools["submit"] + " && " + post if timed else post
    assert machine.succeed(first_post) == f"303 {url}"
    if live:
        # Wait only on the passive observer. No explicit queue steps or
        # further gateway requests before both seal and worker join.
        machine.wait_until_succeeds(f"test -s {state}/sample-{invocation}", timeout=timeout)
    else:
        assert machine.succeed(post) == f"303 {url}"
    enrolled = read(machine, registry, "SELECT CAST(binding AS TEXT) FROM hydra_jobset_runs "
                    f"WHERE invocation={invocation} AND CAST(trigger AS TEXT)='{field[1]}'")
    binding = json.loads(enrolled)
    assert binding["arguments"] == [*args, snapshots[revision]] and binding["selections"] == selections
    retained = binding["producer"]
    profile = bytes(retained["journalSource"])
    executable = tools["iets"] if provider == "iets" else tools["alternate"]
    expected = {"profile": revision, "source": snapshots[revision],
                "evaluationArgs": args, "executable": executable}
    if desc := descriptor(provider, revision):
        expected["bindingDescriptor"] = desc
    assert retained["authority"] == f"{provider}-journal" and len(retained["operation"]) == 32
    assert json.loads(profile) == expected
    source = (b"\0hydra.jobset-operation.v1" + bytes(retained["operation"]) + profile).hex()
    if not live:
        assert read(machine, journal, "SELECT count(*) FROM hydra_eval_attempts") == str(invocation - 1)
        count = read(machine, ledger, "SELECT count(*) FROM hydra_resource_reserved_grants")
        assert int(count) == invocation - 1 + earlier_builds
        machine.succeed(scheduler("reconcile"), timeout=timeout)
    grant = read(machine, ledger, "SELECT CAST(descriptor AS TEXT) FROM hydra_resource_reserved_grants "
                 f"WHERE request_id='{invocation}' AND operation='17' AND generation='0' "
                 "AND assignment='0' AND claimant='7'" + ("" if physical else " AND slot_held=1"))
    envelope = json.loads(grant)
    assert envelope["demand"] == evaluation["demand"]
    assert json.loads(envelope["work"]) == {
        "invocation": str(invocation), "attempt": "0", "authority": retained["authority"],
        "profile": revision, "profileBinding": profile.decode(), "operation": retained["operation"],
    }
    return detail, post, source


def terminal(machine, detail):
    deadline = time.monotonic() + timeout.total_seconds()
    while True:
        latest = json.loads(machine.succeed(detail))["latest"]
        if latest["status"] != "pending" or time.monotonic() >= deadline:
            return latest
        time.sleep(0.2)


def failed_history(machine, held=False):
    assert read(machine, ledger, "SELECT slot_held FROM hydra_resource_reserved_grants "
                "WHERE request_id='1'") == str(int(held))
    if not held:
        assert read(machine, ledger, "SELECT state FROM hydra_resource_reserved_requests "
                    "WHERE request_id='1'") == "failed"
    assert read(machine, journal, "SELECT count(*) FROM hydra_eval_reports WHERE invocation='1'") == "0"
    assert read(machine, registry, "SELECT count(*) FROM hydra_realization_intents WHERE invocation='1'") == "0"
    return (
        read(machine, registry, "SELECT hex(trigger), hex(binding) FROM hydra_jobset_runs WHERE invocation=1"),
        read(machine, ledger, "SELECT operation, generation, assignment, claimant, hex(descriptor) "
             "FROM hydra_resource_reserved_grants WHERE request_id='1'"),
        read(machine, journal, "SELECT number, next_ordinal, lower(hex(source)), hex(outcome) "
             "FROM hydra_eval_attempts WHERE invocation='1'"),
    )


def reject_missing_input(machine, provider, stage):
    detail, post, source = submit(machine, provider, "one", 1, 0)
    stage.after_grant(machine, "one", withhold=True)
    machine.succeed(scheduler("execute-evaluations"), timeout=timeout)
    failed = terminal(machine, detail)
    assert failed["id"] == 1 and not failed["builds"], failed
    assert failed["status"] == failed["evaluation"]["status"] == "failed", failed
    history = failed_history(machine, held=True)
    assert history[1].startswith("17|0|0|7|"), history
    number, ordinal, binding, outcome = history[2].split("|")
    assert (number, ordinal, binding) == ("0", "0", source)
    diagnostic = "evaluator input staging failed"
    assert json.loads(bytes.fromhex(outcome)) == {"prelaunchRejected": {"diagnostic": diagnostic}}
    assert diagnostic in failed["evaluation"]["message"], failed
    assert not launches(machine)
    # The second sweep can release a recorded prelaunch refusal, unlike
    # a direct producer success without independent quiescence evidence.
    machine.succeed(scheduler("execute-evaluations"), timeout=timeout)
    assert failed_history(machine) == history
    stage.repair(machine, "one")
    assert machine.succeed(post) == f"303 {origin}/jobset/demo/one"
    machine.succeed(scheduler("reconcile"), timeout=timeout)
    machine.succeed(scheduler("execute-evaluations"), timeout=timeout)
    assert json.loads(machine.succeed(detail))["latest"] == failed
    assert not launches(machine) and failed_history(machine) == history
    stage.offline(machine)
    return failed, history


def run_revision(machine, provider, revision, index, previous, overlap):
    invocation = index + int(staging is not None)
    if not overlap:
        observe(machine, invocation)
    detail, post, source = submit(machine, provider, revision, invocation, (index - 1) * len(selections),
                                  previous, timed=not overlap)
    expected_calls = [expected_launch(provider, rev) for rev in revisions[:index]]
    if previous is not None:
        rejected = read(machine, journal, "SELECT lower(hex(source)) FROM hydra_eval_attempts WHERE invocation='1'")
        assert source != rejected
    if not live:
        assert launches(machine) == expected_calls[:-1]
    attempt = f"invocation='{invocation}' AND number='0'"
    gate = arm(machine, revision) if overlap else None
    if staging is not None:
        staging.after_grant(machine, revision, withhold=False)
    if not live:
        machine.succeed(scheduler("execute-evaluations"), timeout=timeout)
    if staging is not None:
        staging.before_exec(machine, revision, index)

    if gate:
        directory, unit, command = gate
        machine.wait_until_succeeds(f"test -s {directory}/blocked", timeout=timeout)
        first = machine.succeed(f"cat {directory}/first").strip()
        second = machine.succeed(f"cat {directory}/blocked").strip()
        assert {first, second} == set(names)
        reader = check_gate(machine, gate)
        prefix = reports_at(machine, attempt, source, sealed=False)
        early = facts_of(machine, prefix)
        assert set(early) == {names[first]}
        assert launches(machine) == expected_calls
        machine.succeed(scheduler("execute-evaluations"), timeout=timeout)
        first_intent = build_report(machine, provider, revision, invocation, source, 0, prefix[0])
        pending = json.loads(machine.succeed(detail))["latest"]
        assert pending["status"] == pending["evaluation"]["status"] == "pending", pending
        check_builds(pending, invocation, early)
        assert read(machine, ledger, "SELECT slot_held FROM hydra_resource_reserved_grants "
                    f"WHERE request_id='{invocation}'") == "1"
        assert read(machine, registry, f"SELECT count(*) FROM hydra_realization_intents WHERE invocation='{invocation}'") == "1"
        assert read(machine, ledger, "SELECT count(*) FROM hydra_resource_worker_launches") == str(2 * invocation - 1)
        assert reports_at(machine, attempt, source, sealed=False) == prefix
        assert check_gate(machine, gate) == reader
        print(f"{provider} {revision} first build succeeded while reader {reader} waited on {second}", flush=True)
        machine.succeed(shlex.join([*command, "--release"]))
        machine.wait_until_succeeds(f"test -s {directory}/done && "
                                    f"systemctl show -p SubState --value {unit} | grep -Fx exited", timeout=timeout)
        assert machine.succeed(f"cat {directory}/done").strip() == second

    reports = reports_at(machine, attempt, source, sealed=True)
    facts = facts_of(machine, reports)
    assert set(facts) == set(names.values()) | variants and launches(machine) == expected_calls
    if not live:
        machine.succeed(scheduler("execute-evaluations"), timeout=timeout)
    if gate:
        assert reports[0] == prefix[0] and tuple(json.loads(reports[1])["attrPath"]) == names[second]
        assert read(machine, registry, "SELECT request_id, CAST(evidence AS TEXT) FROM hydra_realization_intents "
                    f"WHERE invocation='{invocation}' AND attempt_number='0' AND ordinal='0'") == first_intent
        build_report(machine, provider, revision, invocation, source, 1, reports[1])
    else:
        # In the sealed comparison neither producer's order is prescribed.
        ordinal = next(i for i, row in reports.items() if tuple(json.loads(row)["attrPath"]) == names["one"])
        intent = build_report(machine, provider, revision, invocation, source, ordinal, reports[ordinal])
        sibling = facts[names["two"]][1]
        assert set(sibling) == {"out"} and _worker_invalid(machine, builder, sibling["out"]) == {sibling["out"]}

    # The gateway accounts for retained reports asynchronously on read.
    final = terminal(machine, detail)
    assert final["id"] == invocation and final["status"] == final["evaluation"]["status"] == "succeeded", final
    check_builds(final, invocation, {names[label]: facts[names[label]] for label in selected})
    assert machine.succeed(post) == f"303 {origin}/jobset/demo/{revision}"
    for command in drivers:
        if live:
            machine.succeed(f"systemctl is-active --quiet live-{command}")
        else:
            machine.succeed(scheduler(command), timeout=timeout)
    assert json.loads(machine.succeed(detail))["latest"] == final
    assert launches(machine) == expected_calls
    builds = index * len(selections)
    assert read(machine, registry, "SELECT count(*) FROM hydra_jobset_runs") == str(invocation)
    assert read(machine, registry, "SELECT count(*) FROM hydra_realization_intents") == str(builds)
    launches_sql = "SELECT state FROM hydra_resource_worker_launches"
    assert read(machine, ledger, launches_sql).splitlines() == ["retired-claimed"] * builds
    grants = "SELECT operation, slot_held FROM hydra_resource_reserved_grants ORDER BY operation, request_id"
    rejected = [] if staging is None else ["17|0"]
    if physical:
        machine.wait_until_succeeds(query(ledger, "SELECT count(*) FROM hydra_resource_reserved_grants "
                                         "WHERE slot_held=1") + " | grep -Fx 0", timeout=timeout)
    expected = rejected + ["17|0" if physical else "17|1"] * index + ["29|0"] * builds
    assert read(machine, ledger, grants).splitlines() == expected
    if not overlap:
        measurements.append(timing(machine, provider, revision, index, invocation, ordinal, reports[ordinal], intent))
    return facts


measurements: list[dict] = []
results = {}
for guest, name in ((primary, "iets"), (alternate, "nix-eval-jobs")):
    with subtest(f"Configure {name} with an independent store and queue"):
        prepare(guest, name)
    previous = None
    if staging is not None:
        with subtest(f"{name} rejects the missing payload and preserves the rejection after repair"):
            previous, rejected = reject_missing_input(guest, name, staging)
    for index, revision in enumerate(revisions, 1):
        with subtest(f"{name} builds the selected dev output for revision {revision}"):
            results[name, revision] = run_revision(guest, name, revision, index, previous, overlap)
            previous = None
            if staging is not None:
                assert failed_history(guest) == rejected

    if live:
        guest.succeed("systemctl stop " + " ".join(f"live-{driver}" for driver in drivers))

for revision in revisions:
    assert results["iets", revision] == results["nix-eval-jobs", revision]
before, after = (results["iets", revision] for revision in revisions)
if not overlap:
    assert before[names["two"]] == after[names["two"]]
for label in selected:
    assert before[names[label]][0] != after[names[label]][0]
    assert before[names[label]][1]["dev"] != after[names[label]][1]["dev"]

assert len(measurements) == (0 if overlap else 4)
assert len({sample["boot"] for sample in measurements}) == (0 if overlap else 2)
for sample in measurements:
    label = "scheduled-evaluator-live" if live else "scheduled-evaluator-timing"
    if physical:
        label = "scheduled-evaluator-physical"
    print(label + " " + json.dumps(sample, sort_keys=True), flush=True)
