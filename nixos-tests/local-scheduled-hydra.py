"""Exercise a browser-triggered named queue using only the packaged launcher."""

import json
import re
import shlex
from datetime import timedelta


timeout = timedelta(seconds=90)
state = tools["state"]
unit = tools["name"] + ".service"
journal = f"{state}/reports.sqlite"
registry = f"{state}/registry.sqlite"
ledger = f"{state}/ledger.sqlite"
gate = f"{state}/release.nix"
host = "127.0.0.1"
origin = f"http://{host}:3000"
url = f"{origin}/jobset/demo/scheduled"
curl = [tools["curl"], "-fsS", "--max-time", "10", url]
detail = shlex.join(curl + ["-H", "Accept: application/json"])


def configure(name, value):
    command = shlex.join(["printf", "%s", json.dumps(value)])
    machine.succeed(f"umask 077; {command} > {state}/{name}.json")


def query(database, sql):
    return shlex.join([tools["sqlite"], "-readonly", "-cmd", ".timeout 5000", database, sql])


def read(database, sql):
    return machine.succeed(query(database, sql), timeout=timeout).strip()


def wait_latest(predicate):
    machine.wait_until_succeeds(
        detail + " | " + shlex.join([tools["jq"], "-e", predicate]), timeout=timeout,
    )
    return json.loads(machine.succeed(detail))["latest"]


def observe(path, *, origin=origin):
    return json.loads(machine.succeed(shlex.join([
        tools["curl"], "-fsS", "--max-time", "10", "-H", "Accept: application/json", origin + path,
    ]), timeout=timeout))


def check_capacity(page, *, evaluation_held):
    resources = sorted(page["resources"], key=lambda row: row["name"])
    assert resources == [
        {"name": "build", "capacity": 1, "charged": 0, "free": 1},
        {"name": "eval", "capacity": 1, "charged": evaluation_held, "free": 1 - evaluation_held},
    ], resources


def check_history(evaluation_state):
    page = observe("/status?history=1")
    assert page["source"] == "scheduled" and page["next"] is None, page
    assert page["hasUnknownStatus"] is False, page
    evaluation, build = page["rows"]
    for row in page["rows"]:
        assert (row["project"], row["name"], row["runId"], row["attempt"]) == ("demo", "scheduled", 1, 0), row
    assert evaluation["selection"] is None and build["assigned"] is None, page
    assert evaluation["status"] == evaluation_state and build["status"] == "succeeded", page
    assert build["selection"] == selection and build["ordinal"] == 0, build
    expected_assignment = True if evaluation_state == "pending" else None
    assert evaluation["assigned"] is expected_assignment, evaluation
    # Check the catalog against the two grants retained by the queue.
    keys = read(ledger, "SELECT request_id, generation FROM hydra_resource_reserved_grants ORDER BY operation")
    assert keys.splitlines() == [
        f"{row['request']['request']}|{row['request']['generation']}" for row in page["rows"]
    ], page


def submit(token, *, origin=origin, url=url):
    post = shlex.join([tools["curl"], "-fsS", "--max-time", "10", url,
        "-H", "Accept: text/html", "-H", f"Origin: {origin}", "--referer", url,
        "--data-urlencode", f"triggerId={token}", "-o", "/dev/null", "-w", "%{http_code} %{redirect_url}",
    ])
    assert machine.succeed(post).strip() == f"303 {url}"


def scheduler_child(command, executable="hydra-scheduler"):
    leader = machine.succeed(f"systemctl show -p MainPID --value {unit}").strip()
    assert int(leader) > 0
    lookup = shlex.join([tools["pgrep"], "-P", leader, "-f", f"/{executable} {command} "])
    machine.wait_until_succeeds(lookup, timeout=timeout)
    (child,) = machine.succeed(lookup).splitlines()
    return child


def unit_journal(unit=unit):
    invocation = machine.succeed(f"systemctl show -p InvocationID --value {unit}").strip()
    assert re.fullmatch("[0-9a-f]{32}", invocation), invocation
    return f"journalctl _SYSTEMD_INVOCATION_ID={invocation} -o cat"


def wait_stopped():
    processes = f"/sys/fs/cgroup/system.slice/{unit}/cgroup.procs"
    machine.wait_until_succeeds(f"test ! -e {processes} || ! grep -q '[0-9]' {processes}", timeout=timeout)


machine.start()
machine.wait_for_unit("nix-daemon.socket", timeout=timeout)
machine.succeed(f"install -d -m 0700 {state}/managed && chmod 0700 {state} && mkfifo -m 0600 {gate}")
machine.succeed('test -z "$(find /nix/store -maxdepth 1 -name \'*-local-scheduled-artifact\' -print -quit)"')

pool = {"pool": "scheduled", "resourceLimits": [{"name": name, "maximum": 1} for name in ("eval", "build")]}
inputs = {
    "source": tools["jobs"],
    "evaluationArgs": ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon"],
}
route = {"host": host, "port": 50060, "authority": "managed-journal"}
evaluation = {"worker": "producer", "claimant": "7", "operation": "17", "demand": [{"name": "eval", "units": 1}]}
selection = {"name": ["ci", "job"], "output": "out"}
placement = {"id": "one", "worker": "native", "claimant": "19", "operation": "29", "profile": "builder",
             "targetStore": "local", "demand": [{"name": "build", "units": 1}]}
endpoint = {"host": host, "port": 50080}
deployment = {
    "stateDirectory": ".", "gateway": "gateway.json", "evaluator": "evaluator.json",
    "worker": "worker.json", "scheduler": "queue.json",
}
configure("evaluator", {
    "journal": journal, "iets": tools["iets"], "sqlite": tools["sqlite"],
    "managedIets": {"directory": f"{state}/managed", "systemdRun": tools["systemdRun"]},
    "profiles": [inputs | {"key": "jobs", "bindingDescriptor": {"managedExecution": "systemd-cgroup-v2"}}],
})
configure("worker", {
    "ledger": pool | {"backend": "named-sqlite", "database": ledger, "executable": tools["sqlite"],
                      "durableLaunches": True, "claimant": placement["claimant"]},
    "managedNix": {"directory": f"{state}/execution", "systemdRun": tools["systemdRun"]},
    "launchScopes": [{"key": placement["profile"], "originStore": "local", "targetStore": "local",
                      "storeDir": "/nix/store", "systems": [tools["system"]]}],
})
configure("gateway", {
    "tools": {"store": "local"},
    "jobsets": [inputs | {"project": "demo", "name": "scheduled", "selections": [selection]}],
    "remote": {
        "evaluator": route | {"iets": tools["iets"]},
        "profiles": [{"project": "demo", "jobset": "scheduled", "profile": "jobs", "managedExecution": True}],
        "registry": {"backend": "sqlite", "database": registry, "executable": tools["sqlite"]},
        "namedQueue": pool | {"ledger": ledger, "evaluationPlacement": evaluation, "readCapacity": True},
    },
})
queue = pool | {
    "sqlite": tools["sqlite"], "ledger": ledger, "registrations": registry,
    "evaluationScopes": ['["demo","scheduled"]'],
    "evaluators": [route | {"claimant": evaluation["claimant"]}],
    "materialization": {"reportPage": 1, "selections": [selection | {
        "authority": route["authority"], "profile": "jobs", "originStore": "local",
        "storeDir": "/nix/store", "placements": [placement],
    }]},
    "realizationWorkers": [{"host": host, "port": 50070, "claimant": placement["claimant"], "timeoutMs": 60000}],
}
configure("queue", queue | {"remotePlanner": endpoint | {"timeoutMs": 4000, "requestBytes": 65536, "replyBytes": 4096}})

claims = "SELECT operation, slot_held FROM hydra_resource_reserved_grants ORDER BY operation"
attempts = "SELECT invocation, number, next_ordinal, outcome IS NULL FROM hydra_eval_attempts"
runs = "SELECT invocation, CAST(trigger AS TEXT) FROM hydra_jobset_runs"
execution = ("SELECT l.state, CAST(e.occurrence AS TEXT), CAST(e.quiet_evidence AS TEXT) "
             "FROM hydra_resource_worker_launches l JOIN hydra_resource_worker_executions e "
             "USING (request_id,generation,assignment)")


def wait_settlement(evaluation_held, *, ledger=ledger):
    # The scheduler consumes settlement evidence independently of web reads.
    sql = f"SELECT group_concat(operation || '=' || slot_held) FROM ({claims})"
    machine.wait_until_succeeds(
        query(ledger, sql) + f" | grep -Fx '17={evaluation_held},29=0'", timeout=timeout,
    )


with subtest("A mismatched planner endpoint is rejected before any role starts"):
    configure("deployment", deployment | {"planner": endpoint | {"backend": "highs", "port": 50081}})
    machine.succeed(f"systemctl start {unit}")
    machine.wait_until_succeeds(f"systemctl is-failed --quiet {unit}", timeout=timeout)
    wait_stopped()
    machine.wait_until_succeeds(
        f"journalctl -u {unit} -o cat | grep -F 'the bundled planner and its caller must name the same endpoint'",
        timeout=timeout,
    )
    machine.succeed(f"test ! -e {registry} && test ! -e {ledger} && test ! -e {journal}")

configure("deployment", deployment | {"planner": endpoint | {"backend": "highs"}})
with subtest("The packaged scheduler realizes the reported job while the evaluator is still open"):
    machine.succeed(f"systemctl start {unit}")
    assert wait_latest(".latest == null") is None
    for command in ("reconcile", "execute-evaluations", "execute-realizations"):
        scheduler_child(command)
    html = machine.succeed(shlex.join(curl + ["-H", "Accept: text/html"]))
    field = re.search(r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', html)
    assert field is not None, html
    token = field[1]
    planner = scheduler_child(".*127[.]0[.]0[.]1:50080", "hydra-scheduler-highs")
    planner_log = unit_journal()
    machine.succeed(f"kill -STOP {planner}")
    try:
        submit(token)
        machine.wait_until_succeeds(
            f"{planner_log} | grep -E 'remote planner:.*(deadline|time expired)'", timeout=timeout,
        )
        assert read(registry, runs) == f"1|{token}" and not read(ledger, claims)
    finally:
        machine.succeed(f"kill -CONT {planner}")
    early = wait_latest('.latest.builds[0].status == "succeeded"')
    assert early["id"] == 1 and early["status"] == early["evaluation"]["status"] == "pending", early
    assert read(journal, attempts) == "1|0|1|1"
    report = json.loads(read(journal, "SELECT CAST(report AS TEXT) FROM hydra_eval_reports"))
    (build,) = early["builds"]
    assert report["attrPath"] == selection["name"] and report["drvPath"] == build["derivationPath"], early
    output = report["outputs"]["out"]
    assert machine.succeed(shlex.join(["cat", output])) == "scheduled\n"
    wait_settlement(1)
    check_history("pending")
    # The catalog reads the grants. The latest summary only sees the registration.
    latest = observe("/status")
    runner = observe("/queue-runner-status")
    inventory = observe("/machines")
    assert latest["unavailable"] == runner["unavailable"] == 1 and runner["observed"] == 0, (latest, runner)
    assert inventory["mode"] == runner["mode"] == "scheduled", (inventory, runner)
    assert inventory["topology"] == runner["topology"] == {
        "evaluation": "scheduled", "realization": "scheduled", "placement": "scheduled",
    }, inventory
    check_capacity(inventory, evaluation_held=1)
    check_capacity(runner, evaluation_held=1)
    (executor,) = inventory["machines"]
    assert executor["role"] == "evaluation" and executor["profiles"] == 1, executor
    # The launcher shares a journal stream across roles. Match the HiGHS
    # decision by its fields regardless of how the JSON keys were ordered.
    decisions = []
    for line in machine.succeed(planner_log).splitlines():
        try:
            row = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(row, dict) and "selected" in row:
            decisions.append(row)
    assert any(
        type(row["selected"]) is int and row["selected"] == 1
        and isinstance(row.get("snapshot"), str) and row["snapshot"].endswith("/remote-window")
        and row.get("optimalityVerified") is False
        for row in decisions
    ), decisions
    receipt = read(ledger, execution)
    assert receipt == f"retired-claimed|{2**63}-0-0|whole-action-joined", receipt

with subtest("The same scheduler releases the evaluation slot after the last report"):
    machine.succeed(f"printf '%s\\n' '\"release\"' > {gate}", timeout=timeout)
    final = wait_latest('.latest.status == "succeeded"')
    assert final["id"] == 1 and read(registry, runs) == f"1|{token}", final
    assert read(journal, attempts) == "1|0|1|0"
    wait_settlement(0)

with subtest("Losing a scheduler loop stops the bundle and a restart preserves the original receipts"):
    child = scheduler_child("execute-realizations")
    machine.succeed(f"kill -KILL {child}")
    machine.wait_until_succeeds(f"systemctl is-failed --quiet {unit}", timeout=timeout)
    wait_stopped()
    machine.wait_until_succeeds(
        f"{planner_log} | grep -F 'hydra: scheduler execute-realizations exited with signal 9'",
        timeout=timeout,
    )
    configure("deployment", deployment | {"planner": endpoint | {"backend": "reference"}})
    machine.succeed(f"systemctl start {unit}")
    reference = scheduler_child("127[.]0[.]0[.]1:50080")
    scheduler_child("execute-realizations")
    assert wait_latest('.latest.status == "succeeded"')["id"] == 1
    submit(token)
    assert wait_latest('.latest.status == "succeeded"')["id"] == 1
    assert read(registry, runs) == f"1|{token}"
    assert read(journal, attempts) == "1|0|1|0"
    assert read(ledger, execution) == receipt
    check_history("succeeded")
    assert read(ledger, claims) == "17|0\n29|0"
    reference_log = unit_journal()
    machine.succeed(f"kill -KILL {reference}")
    machine.wait_until_succeeds(f"systemctl is-failed --quiet {unit}", timeout=timeout)
    wait_stopped()
    machine.wait_until_succeeds(
        f"{reference_log} | grep -F 'hydra: planner exited with signal 9'",
        timeout=timeout,
    )

with subtest("An inline restart after planner loss preserves the same settlement"):
    configure("queue", queue)
    configure("deployment", deployment)
    machine.succeed(f"systemctl start {unit}")
    scheduler_child("reconcile")
    assert wait_latest('.latest.status == "succeeded"')["id"] == 1
    assert read(registry, runs) == f"1|{token}" and read(ledger, execution) == receipt
    machine.succeed(f"systemctl stop {unit}")
    wait_stopped()


with subtest("Machine status reads the pinned local Nix daemon population independently of grants"):
    # Provision against the existing ledger and an independently identified
    # service. This cgroup can include unrelated callers and exclude builds.
    daemon = "nix-daemon.service"
    machine.succeed(f"systemctl start {daemon}")
    group = machine.succeed(f"systemctl show -p ControlGroup --value {daemon}").strip()
    invocation = machine.succeed(f"systemctl show -p InvocationID --value {daemon}").strip()
    boot = machine.succeed("cat /proc/sys/kernel/random/boot_id").strip()
    directory = "/sys/fs/cgroup" + group
    epoch = machine.succeed(shlex.join([tools["stat"], "-L", "--format=%d:%i", directory])).strip()
    meter = {
        "worker": placement["worker"], "incarnation": invocation, "clockId": boot,
        "scope": {"provider": "linux-cgroup-v2", "identity": f"{group.lstrip('/')}/@{boot}:{epoch}",
                  "domain": "resourceGroup", "memoryBasis": "charged"},
    }
    configure("population", {
        "worker": meter["worker"], "unit": daemon, "systemctl": tools["systemctl"], "intervalMs": 500,
        "pin": {"stat": tools["stat"], "expected": meter},
    })
    sample = f"{state}/population-sample.json"
    gateway = json.loads(machine.succeed(f"cat {state}/gateway.json"))
    loads = {
        "history": read(ledger, "SELECT lower(hex(identity)) FROM hydra_resource_reserved_lineage"),
        "scope": read(ledger, "SELECT lower(hex(identity)) FROM hydra_resource_worker_scope"),
        "sources": [{"route": queue["realizationWorkers"][0], "population": "Local Nix daemon",
                     "meter": {"sample": sample, "expected": meter,
                               "maxAgeUsec": 60000000, "persistUsec": 60000000}}],
    }
    gateway["remote"]["namedQueue"].update(routeLoads=loads, readRouteChecks=True, readRouteHolds=True)
    configure("gateway", gateway)
    worker = json.loads(machine.succeed(f"cat {state}/worker.json"))
    configure("worker", worker | {"enableRouteCheck": True})
    configure("deployment", deployment | {"readSchedulerRoster": True})
    machine.succeed(f"systemctl start {unit}")
    scheduler_child("reconcile")
    assert wait_latest('.latest.status == "succeeded"')["id"] == 1

    # Confirm the listener independently. A later per-request probe can time
    # out without invalidating a meter reading or an observed hold count.
    probe = shlex.join([tools["curl"], "-fsS", "--max-time", "10", "-H",
                        "Accept: application/json", origin + "/machines"])
    answer = '.realizationChecks == [{"claimant": "19", "response": "answered"}]'
    machine.wait_until_succeeds(probe + " | " + shlex.join([tools["jq"], "-e", answer]), timeout=timeout)

    def load_row():
        inventory = observe("/machines")
        assert inventory["realizationHolds"] == [{"claimant": "19", "held": 0}], inventory
        (check,) = inventory["realizationChecks"]
        assert check["claimant"] == "19" and check["response"] in ("answered", "unconfirmed", "skipped"), check
        (row,) = inventory["realizationLoads"]
        assert (row["claimant"], row["population"], row["domain"]) == ("19", "Local Nix daemon", "resourceGroup")
        return row

    assert load_row()["sample"] == {"status": "unavailable"}
    collect = shlex.join([tools["collector"], "--baseline", f"{state}/population.json"])
    machine.succeed(f"umask 077; {collect} > {sample}.tmp && mv {sample}.tmp {sample}")
    pair = json.loads(machine.succeed(f"cat {sample}"))
    assert pair["meter"] == meter
    first, last = pair["first"], pair["last"]
    elapsed = last["clockUsec"] - first["clockUsec"]
    cpu = last["cpuUsec"] - first["cpuUsec"]
    assert elapsed > 0 and cpu >= 0 and last["memoryBytes"] is not None, pair
    rate = (1000 * cpu + elapsed - 1) // elapsed
    row = load_row()
    assert 0 <= int(row["cutMs"]) - pair["lastAtMs"] <= 60000, row
    assert row["sample"] == {
        "status": "recent", "lastAtMs": str(pair["lastAtMs"]), "elapsedUsec": str(elapsed),
        "cpuUsec": str(cpu), "cpuMilli": str(rate),
        "memory": {"basis": "charged", "bytes": str(last["memoryBytes"])},
    }, row
    html = machine.succeed(shlex.join([tools["curl"], "-fsS", "-H",
                                      "Accept: text/html", origin + "/machines"]))
    assert "Local Nix daemon" in html and f"{rate} milli-threads" in html and directory not in html

    # Alter only the reported clock, then only the UTC calibration.
    def replace_pair(value):
        configure("replacement", value)
        machine.succeed(f"mv {state}/replacement.json {sample}")

    replace_pair(pair | {"meter": meter | {"clockId": "another-boot"}})
    assert load_row()["sample"] == {"status": "rejected"}
    earlier = pair["lastAtMs"] - 61000
    replace_pair(pair | {"lastAtMs": earlier})
    assert load_row()["sample"] == {"status": "stale", "lastAtMs": str(earlier)}
    machine.succeed(f"rm {sample}")
    assert load_row()["sample"] == {"status": "unavailable"}
    assert read(registry, runs) == f"1|{token}" and read(ledger, execution) == receipt
    machine.succeed(f"systemctl stop {unit}")
    wait_stopped()


with subtest("The checkout example runs both queue stages with HiGHS and serves the greeting"):
    # Keep relative paths and packaged defaults intact, with a fresh writable state directory.
    example = f"{state}/example"
    base = f"http://{host}:3011"
    jobset = base + "/jobset/local/hello"
    database = f"{example}/_out/local-scheduled"
    machine.succeed(f"install -d -m 0700 {example}/examples && "
                    f"cp -r {tools['local']} {example}/examples/local && "
                    f"cp -r {tools['scheduled']} {example}/examples/local-scheduled")

    def fetch(target, accept="application/json"):
        return shlex.join([tools["curl"], "-fsS", "--max-time", "10", "-H", f"Accept: {accept}", target])

    machine.succeed("systemctl start hydra-example")
    log = unit_journal("hydra-example.service")
    machine.wait_until_succeeds(fetch(jobset), timeout=timeout)
    form = machine.succeed(fetch(jobset, "text/html"))
    (trigger,) = re.findall(r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', form)
    submit(trigger, origin=base, url=jobset)
    complete = '.latest.status == "succeeded" and .latest.builds[0].worker == "claimant 19"'
    machine.wait_until_succeeds(fetch(jobset) + " | " + shlex.join([tools["jq"], "-e", complete]), timeout=timeout)
    view = json.loads(machine.succeed(fetch(jobset)))
    run = view["latest"]
    (greeting,) = run["builds"]
    assert run["id"] == 1 and run["evaluation"]["status"] == "succeeded", run
    assert greeting["status"] == "succeeded" and greeting["worker"] == "claimant 19", greeting
    assert greeting["outputPath"] == greeting["reportedPath"], greeting
    output_file = greeting["outputPath"] + "/greeting.txt"
    machine.succeed(shlex.join([tools["cmp"], output_file, f"{example}/examples/local/files/greeting.txt"]))
    wait_settlement(0, ledger=f"{database}/ledger.sqlite")
    # Capture both exact grants before restart. Keep the full realization key out of jq.
    settled = read(f"{database}/ledger.sqlite",
                   "SELECT request_id, generation, operation, claimant, assignment "
                   "FROM hydra_resource_reserved_grants ORDER BY operation").splitlines()
    history_path = "/status?history=1"

    def example_history():
        page = observe(history_path, origin=base)
        assert page["source"] == "scheduled" and page["next"] is None, page
        evaluation, build = page["rows"]
        assert evaluation["selection"] is None and build["selection"] == {"name": ["greeting"], "output": "out"}, page
        for row, record, route in zip(page["rows"], settled, [("17", "7"), ("29", "19")], strict=True):
            assert (row["project"], row["name"], row["runId"], row["attempt"]) == ("local", "hello", 1, 0), row
            request, generation, operation, claimant, assignment = record.split("|")
            assert (operation, claimant) == route and row["status"] == "succeeded", row
            assert row["request"] == {"request": int(request), "generation": int(generation)}, row
            assert row["grant"] == {"operation": operation, "claimant": claimant,
                                    "assignment": assignment, "held": False}, row
        return page["rows"]

    def matching_proposal(_last):
        # Either stage can supply the last nonempty batch. Retry if it changes between reads.
        shown = [row for row in example_history() if "proposal" in row]
        if not shown:
            return False
        (row,) = shown
        batch = row["proposal"]["batch"]
        assert re.fullmatch("[0-9a-f]{32}", batch) and row["proposal"]["position"] == 1, row
        html = machine.succeed(fetch(base + history_path, "text/html"))
        for cell in html.split("</td>"):
            if f"Batch <code>{batch}</code>" in cell:
                assert "Position 1 among shown proposals" in cell, cell
                assert f"Claimant {row['grant']['claimant']}<" in cell, cell
                assert f"Operation {row['grant']['operation']}<" in cell, cell
                return True
        return False

    retry(matching_proposal, timeout=timeout)
    machines = observe("/machines", origin=base)
    assert machines["realizationRoutes"] == ["19"], machines
    assert machines["realizationHolds"] == [{"claimant": "19", "held": 0}], machines
    answered = '.realizationChecks == [{"claimant": "19", "response": "answered"}]'
    machine.wait_until_succeeds(
        fetch(base + "/machines") + " | " + shlex.join([tools["jq"], "-e", answered]), timeout=timeout,
    )
    (evaluator,) = machines["machines"]
    assert evaluator["role"] == "evaluation" and evaluator["profiles"] == 1, evaluator
    check_capacity(machines, evaluation_held=0)
    check_capacity(observe("/queue-runner-status", origin=base), evaluation_held=0)
    assert read(f"{database}/evaluator.sqlite", attempts) == "1|0|1|0"
    assert read(f"{database}/registry.sqlite", runs) == f"1|{trigger}"
    # Match remote planning decisions without depending on log ordering or a proof of optimality.
    plans = (
        '[inputs | fromjson? | objects | select(.version == 1 and .event == "planning" and .mode == "remote" '
        'and .pool == "local-scheduled" and .authority == "local-scheduled") | .selections[].kind] '
        '| unique == ["evaluation", "realization"]'
    )
    machine.wait_until_succeeds(log + " | " + shlex.join([tools["jq"], "-Rne", plans]), timeout=timeout)
    html = machine.succeed(fetch(jobset, "text/html"))
    prefix = f"{jobset}/build/{view['epoch']}/1/"
    (link,) = {u for u in re.findall(r'\shref="([^"]+)"', html) if u.startswith(prefix)}
    assert "claimant 19" in machine.succeed(fetch(link, "text/html"))
    assert json.loads(machine.succeed(fetch(link))) == greeting

with subtest("The same build link shows the worker observation after restart"):
    machine.succeed("systemctl restart hydra-example")
    available = '.status == "succeeded" and .worker == "claimant 19"'
    machine.wait_until_succeeds(fetch(link) + " | " + shlex.join([tools["jq"], "-e", available]), timeout=timeout)
    retained = json.loads(machine.succeed(fetch(link)))
    assert retained == greeting, (retained, greeting)
    # No fresh work was submitted. The new launcher retains grants but starts with no proposal file.
    for row in example_history():
        assert "proposal" not in row, row
    assert "claimant 19" in machine.succeed(fetch(link, "text/html"))
    assert read(f"{database}/registry.sqlite", runs) == f"1|{trigger}"
    machine.succeed("systemctl stop hydra-example")
