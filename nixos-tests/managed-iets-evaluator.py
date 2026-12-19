import json
import re
import shlex
from datetime import timedelta

machine.start()
timeout = timedelta(seconds=60)
state = settings["state"]
gate = f"{state}/release.nix"
begin_gate = f"{state}/begin-reply"
finish_gate = f"{state}/finish.nix"
managed = f"{state}/whole-cgroup-authority"
recordings = f"{state}/recordings"
meter = f"{state}/meter-reads"
intervals = 24
interval_ms = 400
machine.succeed(f"install -d -m 0700 {state}")
machine.succeed(f"mkfifo -m 0600 {gate} {begin_gate} {finish_gate}")
args = [
    "--impure", "--workers", "1", "--force-recurse",
    "--argstr", "system", settings["system"],
    "--arg", "builder", f'builtins.storePath "{settings["builder"]}" + "/bin/bash"',
    "--argstr", "releaseGate", gate,
]
specs = [
    ("gated", settings["gatedSource"], args),
    ("waiting", settings["fastSource"], ["--workers", "1"]),
]


def write_config(path, value):
    machine.succeed(f"printf '%s\n' {shlex.quote(json.dumps(value))} > {shlex.quote(path)}")


def start_service(unit, role, config):
    address = "127.0.0.1:50060" if role == "evaluator" else "8089"
    probe = 50060 if role == "evaluator" else 8089
    machine.succeed(shlex.join([
        settings["systemdRun"], "--unit", unit, "--property=Type=exec",
        f"--setenv=TMPDIR={state}", settings[role], config, address,
    ]), timeout=timeout)
    machine.wait_for_open_port(probe, addr="127.0.0.1", timeout=timeout)


def configure(tag, systemd_run, selected, evaluator_sqlite=None, measure=False):
    reports, registry = f"{state}/{tag}-reports.sqlite", f"{state}/{tag}-registry.sqlite"
    authority = f"{state}/{tag}-authority"
    machine.succeed(f"install -d -m 0700 {authority}")
    evaluator_config = f"{state}/{tag}-evaluator.json"
    gateway_config = f"{state}/{tag}-gateway.json"
    evaluator = {
        "iets": settings["launcher"], "sqlite": evaluator_sqlite or settings["sqlite"], "journal": reports,
        "managedIets": {"directory": authority, "systemdRun": systemd_run},
        "profiles": [{"key": key, "source": source, "evaluationArgs": options,
                      "bindingDescriptor": {"managedExecution": "systemd-cgroup-v2"}}
                     for key, source, options in selected],
    }
    write_config(evaluator_config, evaluator)
    journal_id = tag
    if measure:
        machine.succeed(f"install -d -m 0700 {recordings}")
        journal_id = machine.succeed(shlex.join([
            settings["evaluator"], "--provision-journal", evaluator_config,
        ])).strip()
        assert re.fullmatch("hydra-journal-v1:[0-9a-f]{64}", journal_id), journal_id
        telemetry = {
            "profile": "gated", "directory": recordings, "systemctl": settings["meterSystemctl"],
            "cgroupRoot": "/sys/fs/cgroup", "worker": "managed-worker", "workKey": "gated-work",
            "intervalMs": interval_ms, "intervals": intervals, "stat": settings["stat"],
        }
        write_config(evaluator_config, evaluator | {
            "prelaunchAuthority": journal_id,
            "managedIets": {"directory": authority, "systemdRun": systemd_run, "telemetry": telemetry},
        })
    write_config(gateway_config, {
        "tools": {"iets": settings["launcher"], "nix": settings["nix"],
                  "nixStore": settings["nixStore"], "store": "daemon", "storeDir": "/nix/store"},
        "jobsets": [{"project": "managed", "name": key, "source": source, "evaluationArgs": options,
                     "selections": [{"name": ["unselected"], "output": "out"}]}
                    for key, source, options in selected],
        "remote": {
            "evaluator": {"authority": journal_id, "host": "127.0.0.1", "port": 50060},
            "profiles": [{"project": "managed", "jobset": key, "profile": key, "managedExecution": True}
                         for key, _, _ in selected],
            "registry": {"backend": "sqlite", "executable": settings["sqlite"], "database": registry},
            "evaluationAdmission": {"pool": tag, "slots": 1},
        },
    })
    start_service(f"{tag}-evaluator", "evaluator", evaluator_config)
    start_service(f"{tag}-gateway", "gateway", gateway_config)
    return reports, registry, journal_id


def query(database, sql):
    return shlex.join([settings["sqlite"], "-readonly", "-batch", "-noheader", "-cmd", ".timeout 5000",
                       database, sql])


def holds(registry):
    return query(registry, "SELECT count(*) FROM hydra_scoped_reserved_evaluation_grants WHERE slot_held=1")


def outcome(reports, invocation):
    return query(reports, f"SELECT CAST(outcome AS TEXT) FROM hydra_eval_attempts WHERE invocation='{invocation}'")


curl = [settings["curl"], "-fsS", "--max-time", "5"]


def jobset(key):
    return f"http://127.0.0.1:8089/api/v1/jobsets/managed/{key}"


def trigger(key):
    post = shlex.join([*curl, "-H", "Content-Type: application/json", "--data",
                       json.dumps({"force": False, "triggerId": f"managed-{key}"}), jobset(key) + "/trigger"])
    receipt = json.loads(machine.succeed(post, timeout=timeout))
    assert receipt["accepted"], receipt
    return receipt


def service_process(service):
    return int(machine.succeed(f"systemctl show --property=MainPID --value {service}").strip())


def replace_evaluator(old, replacement):
    pid = service_process(old)
    assert pid > 0
    machine.succeed(f"systemctl kill --kill-whom=main --signal=SIGKILL {old}")
    machine.wait_until_succeeds(f"test ! -e /proc/{pid}", timeout=timeout)
    start_service(replacement, "evaluator", f"{state}/whole-cgroup-evaluator.json")
    assert service_process(replacement) != pid


def before_launch():
    machine.succeed(f"test ! -e {meter} && test ! -e {state}/producer-launches")
    assert not machine.succeed(f"find {managed} -name '*.started.json'; ls -A {recordings}")


def source_hex(record):
    values = record["source"]
    assert isinstance(values, list) and values and all(type(x) is int and 0 <= x <= 255 for x in values)
    return bytes(values).hex().upper()


def producer(capture_unit, wrapper, child, issued_source):
    marker = json.loads(machine.succeed(f"cat {managed}/*.started.json"))
    assert source_hex(marker) == issued_source
    command = marker["nonce"]
    unit = f"hydra-iets-{command}.service"
    assert capture_unit != f"hydra-iets-capture-{command}.service"
    assert machine.succeed(f"echo {managed}/*.started.json").strip() == f"{managed}/{command}.started.json"
    assert marker["startedUsec"] > 0, marker
    invocation = machine.succeed(f"systemctl show --value --property=InvocationID {unit}").strip()
    assert re.fullmatch("[a-f0-9]{32}", invocation) and int(invocation, 16), invocation
    assert marker["invocationId"] == invocation, marker
    group = machine.succeed(f"systemctl show --value --property=ControlGroup {unit}").strip()
    assert group.startswith("/") and group.endswith("/" + unit), group
    for pid in (wrapper, child):
        assert machine.succeed(f"cat /proc/{pid}/cgroup").strip() == "0::" + group
    assert machine.succeed(f"cat {state}/producer-launches").splitlines() == [str(child)]
    return marker, group


def recording(command):
    assert machine.succeed(f"ls -A {recordings}").splitlines() == [command + ".json"]
    return machine.succeed(f"cat {recordings}/{command}.json")


def monotonic_usec():
    return int(machine.succeed(shlex.join([
        settings["python"], "-c", "import time; print(time.monotonic_ns() // 1000)",
    ])))


def meter_epoch(group):
    device_inode = machine.succeed(shlex.join([
        settings["stat"], "-L", "--format=%d:%i", "--", "/sys/fs/cgroup" + group,
    ])).strip()
    return machine.succeed("cat /proc/sys/kernel/random/boot_id").strip() + ":" + device_inode


def check_profile(raw, marker, group, authority, attempt, reads, burst_cpu, epoch):
    assert marker["authority"] == authority, marker
    assert f"{marker['invocation']}/{marker['attempt']}" == attempt, marker
    record = json.loads(raw)
    assert record["unit"] == f"hydra-iets-{marker['nonce']}.service", record
    assert record["stopped"] == "sampleLimit" and record["offsetUsec"] > 0, record
    assert record["reference"] == "postSpawn", record
    profile = record["profile"]
    assert profile["kind"] == "evaluation" and profile["clock"] == "elapsed", profile
    assert profile["execution"] == {
        "authority": authority, "attempt": attempt, "occurrence": marker["nonce"],
    }, profile
    citation = profile["citation"]
    assert citation["build"] == marker["invocationId"] and citation["recordedAtMs"] > 0, citation
    assert citation["worker"] == "managed-worker" and citation["key"] == "gated-work", citation
    assert profile["scope"] == {
        "provider": "linux-cgroup-v2", "identity": group[1:] + "/@" + epoch, "domain": "resourceGroup",
        "memoryBasis": "charged",
    }, profile
    points = profile["points"]
    assert len(points) == intervals, points
    # Two attachment checks around counter open, then a manager check either side of each reading.
    rows = [json.loads(line) for line in reads.splitlines()]
    assert len(rows) == 2 + 2 * (intervals + 1), rows
    assert all(r["group"] == group and r["unit"] == record["unit"] and r["epoch"] == epoch
               and r["invocation"] == marker["invocationId"] for r in rows), rows
    assert rows[0]["clockUsec"] <= rows[1]["clockUsec"] and rows[0]["cpuUsec"] <= rows[1]["cpuUsec"], rows[:2]
    bounds = [r["cpuUsec"] for r in rows[2:]]
    endpoints = record["readings"]
    assert len(endpoints) == intervals + 1
    assert endpoints[0]["clockUsec"] == marker["startedUsec"] + record["offsetUsec"]
    for i, sample in enumerate(endpoints):
        assert sample["incarnation"] == marker["invocationId"], sample
        low, high = bounds[2 * i:2 * i + 2]
        assert low <= sample["cpuUsec"] <= high, (sample, low, high)
        assert rows[2 * i + 2]["clockUsec"] <= sample["clockUsec"] <= rows[2 * i + 3]["clockUsec"]
    for i, point in enumerate(points):
        before, after = endpoints[i:i + 2]
        assert point["runningUsec"] == after["clockUsec"] - before["clockUsec"]
        assert point["cpuUsec"] == after["cpuUsec"] - before["cpuUsec"]
        assert point["memoryBytes"] == after["memoryBytes"]
        assert point["runnableMilli"] == after["runnableMilli"]
        assert point["runningUsec"] >= (interval_ms - 1) * 1000, point
        assert point["memoryBytes"] > 0 and point["runnableMilli"] is None, point
        low, high, next_low, next_high = bounds[2 * i:2 * i + 4]
        assert next_low - high <= point["cpuUsec"] <= next_high - low, (point, rows)
    bracket = rows[-1]["cpuUsec"] - rows[0]["cpuUsec"]
    measured = sum(point["cpuUsec"] for point in points)
    assert 10000 <= burst_cpu <= measured <= bracket, (burst_cpu, measured, bracket, points)


def forecast(record, command):
    profile = record["profile"]
    points = profile["points"]
    span = sum(p["runningUsec"] for p in points)
    # Put the first reading one microsecond inside a slot. The last
    # reading lands 1..100 microseconds inside another, leaving 99 full slots.
    width = span // 100
    lag = record["offsetUsec"]
    offset = 2 * width - lag % width + 1
    start = offset + lag
    first = start // width
    slots = first + 102
    worker = "managed-worker"
    offer = {
        "request": "next-evaluation", "alternative": "local", "worker": worker,
        "workKey": "gated-work", "kind": "evaluation", "profile": profile["citation"],
        "execution": profile["execution"], "maxAgeMs": 60000,
        "reference": "postSpawn", "offsetUsec": offset,
    }
    # The idle baseline and limits are fixture inputs. Withhold only one
    # interior memory baseline and require CPU support in that same slot.
    gap = first + 50
    series = [
        {"worker": worker, "metric": "cpuMilli", "limit": 2000, "held": [0] * slots,
         "measurement": {"domain": "resourceGroup"}},
        {"worker": worker, "metric": "memoryBytes", "limit": 2**31,
         "held": [None if i == gap else 0 for i in range(slots)],
         "measurement": {"domain": "resourceGroup", "memoryBasis": "charged"}},
    ]
    cut = int(machine.succeed("date +%s%3N"))
    config = {
        "history": "managed-iets", "recordings": [f"{recordings}/{command}.json"], "cutMs": cut,
        "grid": {"originMs": cut, "slotUsec": width, "slots": slots, "clock": "elapsed", "series": series},
    }

    def project(candidate, files=None):
        path = f"{state}/forecast.json"
        write_config(path, config | {"offers": [candidate], "recordings": config["recordings"] if files is None else files})
        return json.loads(machine.succeed(shlex.join([settings["forecast"], path]), timeout=timeout))

    result = project(offer)
    assert result["cutMs"] == cut and result["clock"] == "elapsed", result
    assert (result["originMs"], result["slotUsec"], result["slots"]) == (cut, width, slots)
    observed, = result["observed"]
    assert observed["kind"] == "evaluation" and observed["clock"] == "elapsed", observed
    assert observed["execution"] == profile["execution"] and observed["scope"] == profile["scope"], observed
    assert observed["offer"]["profile"] == profile["citation"] and observed["trackedUsec"] == span, observed
    alignment, = result["alignment"]
    for field in ("request", "alternative", "worker", "workKey", "maxAgeMs"):
        assert alignment[field] == offer[field], alignment
    assert alignment["reference"] == "postSpawn" and alignment["stopped"] == "sampleLimit", alignment
    assert (alignment["offsetUsec"], alignment["lagUsec"], alignment["alignedUsec"]) == (offset, lag, start)

    # Each point already passed the independent cgroup counter brackets.
    # Recompute peak rounded interval rates and sampled gauges per covered slot.
    windows = []
    left = start
    for point in points:
        duration = point["runningUsec"]
        cpu = (1000 * point["cpuUsec"] + duration - 1) // duration
        windows.append((left, left + duration, cpu, point["memoryBytes"]))
        left += duration
    # The longest of 24 intervals spans at least four slot widths.
    index = max(range(len(points)), key=lambda i: points[i]["runningUsec"])
    expected = {}
    affected = {}
    for slot in range(first + 1, first + 100):
        overlap = [i for i, (a, b, _, _) in enumerate(windows) if a < (slot + 1) * width and b > slot * width]
        expected["cpuMilli", slot] = max(windows[i][2] for i in overlap)
        if index in overlap:
            affected["cpuMilli", slot] = max(0 if i == index else windows[i][2] for i in overlap)
        if slot != gap:
            expected["memoryBytes", slot] = max(windows[i][3] for i in overlap)

    def charges(result):
        placement, = result["offers"]
        assert placement["request"] == offer["request"] and placement["alternative"] == offer["alternative"], placement
        assert placement["machine"] == worker and placement["kind"] == "evaluation", placement
        actual = {}
        for resource, value in zip(result["resources"], placement["charges"], strict=True):
            assert resource["name"].startswith("phase:"), resource
            destination, (metric, slot) = json.loads(resource["name"].removeprefix("phase:"))
            assert resource["limit"] == {"cpuMilli": 2000, "memoryBytes": 2**31}[metric], resource
            assert destination == worker and resource["held"] == 0 and (metric, slot) not in actual
            actual[metric, slot] = value
        return actual

    actual = charges(result)
    assert actual == expected, (actual, expected)
    assert any(value > 0 for (metric, _), value in actual.items() if metric == "cpuMilli")
    missing = f'phase:["{worker}",["memoryBytes",{gap}]]'
    assert any(issue["reason"] == "held load is unavailable" and issue["dimension"] == missing
               for issue in result["issues"]), result["issues"]

    # Change only a scratch copy, leaving its citation and execution intact.
    scratch = f"{state}/forecast-copy.json"

    def replace_cpu(value):
        changed = points.copy()
        changed[index] = points[index] | {"cpuUsec": value}
        write_config(scratch, record | {"profile": profile | {"points": changed}})

    replace_cpu(None)
    rejected = project(offer, [*config["recordings"], scratch])
    assert not rejected["resources"] and not rejected["offers"] and not rejected["observed"], rejected
    assert any(issue["reason"] == "recording citation ambiguous" for issue in rejected["issues"])
    incomplete = charges(project(offer, [scratch]))
    replace_cpu(0)
    zero = charges(project(offer, [scratch]))
    assert incomplete == {k: v for k, v in expected.items() if k not in affected}
    assert zero == expected | affected and 0 in affected.values()

    for mismatch, change in [
        ("execution", {"execution": profile["execution"] | {"occurrence": command + "-other"}}),
        ("workload", {"workKey": "other-work"}),
        ("reference", {"reference": "launch"}),
    ]:
        rejected = project(offer | change)
        assert not rejected["resources"] and not rejected["offers"], rejected
        assert any(issue["reason"] == f"recording {mismatch} mismatch" for issue in rejected["issues"]), rejected


with subtest("Stream actual Iets and wait for its detached process before releasing capacity"):
    reports, registry, journal_id = configure("whole-cgroup", settings["holdFirstSubmission"], specs,
                                               settings["delayFirstBegin"], measure=True)
    original = trigger("gated")
    machine.wait_until_succeeds(f"test -s {state}/first-submission-withheld", timeout=timeout)
    withheld = int(machine.succeed(f"cat {state}/first-submission-withheld"))
    attempts = query(reports, "SELECT count(*) FROM hydra_eval_attempts")
    assert machine.succeed(attempts).strip() == "0"
    before_launch()
    grants = ("SELECT request_id, generation, operation, claimant, quote(expected), assignment, hex(descriptor) "
              "FROM hydra_scoped_reserved_evaluation_grants")
    grant = query(registry, grants + " WHERE slot_held=1")
    held = machine.succeed(grant).splitlines()
    assert len(held) == 1
    replace_evaluator("whole-cgroup-evaluator", "submitted-evaluator")
    machine.wait_until_succeeds(f"test ! -e /proc/{withheld}", timeout=timeout)
    machine.succeed(f"touch {state}/allow-submission")
    machine.wait_until_succeeds(f"test -e {state}/first-begin-committed", timeout=timeout)
    capture_unit = machine.succeed(
        "systemctl list-units 'hydra-iets-capture-*.service' --no-legend --no-pager --plain "
        "--state=running | cut -d ' ' -f1"
    ).strip()
    owner = service_process(capture_unit)
    assert owner > 0
    assert machine.succeed(attempts).strip() == "1"
    before_launch()
    assert machine.succeed(grant).splitlines() == held
    assert not machine.succeed(outcome(reports, 1)).strip()
    # Pin the only committed Begin before the launcher or its marker exists.
    begin = query(reports, "SELECT invocation || '/' || number, hex(source) FROM hydra_eval_attempts")
    attempt, issued_source = machine.succeed(begin).strip().split("|")
    assert attempt.startswith("1/")
    nonce = capture_unit.removeprefix("hydra-iets-capture-").removesuffix(".service")
    machine.succeed(f"mkdir {state}/whole-cgroup-authority/{nonce}.begin.json")
    replace_evaluator("submitted-evaluator", "observed-begin-evaluator")
    assert service_process(capture_unit) == owner
    before_launch()
    machine.succeed(f"printf 'continue' > {begin_gate}", timeout=timeout)
    report = query(reports, "SELECT CAST(report AS TEXT) FROM hydra_eval_reports")
    try:
        machine.wait_until_succeeds(f"{report} | grep -F 'hydra-iets-job.drv'", timeout=timedelta(seconds=20))
    except Exception:
        print(machine.succeed(f"{report}; journalctl --unit 'hydra-iets-capture-*.service' --no-pager --output cat"))
        print(machine.succeed(shlex.join([*curl, jobset("gated")])))
        raise
    observed = json.loads(machine.succeed(report))
    assert observed["attrPath"] == ["ci", "job"], observed
    nix_store = settings["nixStore"]
    outputs = machine.succeed(shlex.join([nix_store, "--store", "daemon", "--query", "--outputs",
                                          observed["drvPath"]]))
    assert observed["outputs"]["out"] in outputs.splitlines(), observed
    child = int(machine.succeed(f"cat {state}/iets"))
    wrapper = int(machine.succeed(f"cat {state}/launcher"))
    machine.wait_until_succeeds(f"test $(wc -l < {meter}) -ge 4", timeout=timeout)
    marker, group = producer(capture_unit, wrapper, child, issued_source)
    unit = f"hydra-iets-{marker['nonce']}.service"
    helper = service_process(unit)
    assert helper > 0
    machine.wait_until_succeeds(f"test -s {state}/descendant", timeout=timeout)
    descendant = int(machine.succeed(f"cat {state}/descendant"))
    assert machine.succeed(f"cat /proc/{descendant}/cgroup").strip() == "0::" + group
    # Before killing the public listener, retain the private marker and
    # meter pin alongside the independently observed Begin and unit.
    command = marker["nonce"]
    epoch = meter_epoch(group)
    capture_group = machine.succeed(f"systemctl show --value --property=ControlGroup {capture_unit}").strip()
    assert capture_group.startswith("/") and capture_group.endswith("/" + capture_unit)
    control_epoch = meter_epoch(capture_group)
    assert control_epoch != epoch
    machine.succeed(f"cp {managed}/{command}.started.json {state}/audit-started.json; "
                    f"cp {managed}/{command}.meter.json {state}/audit-meter.json")
    assert not machine.succeed(f"ls -A {recordings}")
    assert not machine.succeed(outcome(reports, 1)).strip()
    assert machine.succeed(grant).splitlines() == held
    before_restart = monotonic_usec()
    replace_evaluator("observed-begin-evaluator", "observed-report-evaluator")
    after_restart = monotonic_usec()
    assert meter_epoch(group) == epoch
    assert service_process(capture_unit) == owner
    retried = trigger("gated")
    assert retried["replayed"] and retried["runId"] == original["runId"], retried
    assert producer(capture_unit, wrapper, child, issued_source) == (marker, group)
    assert machine.succeed(grant).splitlines() == held
    assert not machine.succeed(f"ls -A {recordings}")

    # The detached observer must still bracket fresh work after restart.
    usage = f"awk '$1 == \"usage_usec\" {{print $2}}' /sys/fs/cgroup{group}/cpu.stat"
    baseline = int(machine.succeed(usage))
    machine.succeed(f"cat {settings['burst']} > {gate}", timeout=timeout)
    machine.wait_until_succeeds(f"test $({usage}) -ge {baseline + 10000}", timeout=timeout)
    burst_cpu = int(machine.succeed(usage)) - baseline
    after_burst = monotonic_usec()
    machine.wait_until_succeeds(f"test -s {recordings}/{command}.json", timeout=timeout)
    raw = recording(command)
    assert machine.succeed(begin).strip() == f"{attempt}|{issued_source}"
    reads = machine.succeed(f"cat {meter}")
    check_profile(raw, marker, group, journal_id, attempt, reads, burst_cpu, epoch)
    machine.succeed(f"cp {recordings}/{command}.json {state}/audit-recording.json")
    with subtest("Project only supported slots from the still-open Iets producer"):
        forecast(json.loads(raw), command)
        assert recording(command) == raw
    with subtest("Audit every CPU increment across listener replacement before release"):
        sample = json.loads(raw)
        invocation, number = map(int, attempt.split("/"))
        write_config(f"{state}/audit.json", {
            "authority": journal_id, "invocation": invocation, "attempt": number,
            "source": list(bytes.fromhex(issued_source)), "nonce": command,
            "incarnation": marker["invocationId"], "group": group, "epoch": epoch,
            "controlEpoch": control_epoch, "startedUsec": marker["startedUsec"],
            "beforeRestart": before_restart,
            "afterRestart": after_restart, "afterBurst": after_burst,
            "firstUsec": sample["readings"][0]["clockUsec"],
            "lastUsec": sample["readings"][-1]["clockUsec"],
        })
        audited = int(machine.succeed(shlex.join([
            settings["driver"], "-j1", "-DwarningAsError=true", "--run", settings["audit"],
            state, settings["systemctl"],
        ]), timeout=timeout))
        assert audited == sum(point["cpuUsec"] for point in sample["profile"]["points"])
        assert recording(command) == raw and machine.succeed(f"cat {meter}") == reads
        assert meter_epoch(group) == epoch and machine.succeed(grant).splitlines() == held
        print(f"Audited {intervals} CPU increments across listener replacement: {audited} us in epoch {epoch}")
    assert producer(capture_unit, wrapper, child, issued_source) == (marker, group)
    assert machine.succeed(grant).splitlines() == held
    assert service_process(capture_unit) == owner
    machine.succeed(f"test -e /proc/{child} && test -e /proc/{wrapper}")
    assert json.loads(machine.succeed(report)) == observed
    assert machine.succeed(holds(registry)).strip() == "1"
    assert not machine.succeed(outcome(reports, 1)).strip()

    ordinary = json.loads(machine.succeed(f"cat {state}/whole-cgroup-gateway.json"))
    for profile in ordinary["remote"]["profiles"]:
        profile.pop("managedExecution")
    ordinary_path = f"{state}/ordinary-gateway.json"
    write_config(ordinary_path, ordinary)
    try_ordinary = shlex.join([settings["timeout"], "5", settings["gateway"], ordinary_path, "8090"])
    status, refusal = machine.execute(f"TMPDIR={state} {try_ordinary} 2>&1", timeout=timeout)
    assert status != 0 and "cannot change its evaluator admission policy" in refusal, refusal
    ordinary_db = f"{state}/ordinary-registry.sqlite"
    ordinary["remote"]["registry"]["database"] = ordinary_db
    write_config(ordinary_path, ordinary)
    machine.succeed(shlex.join([
        settings["systemdRun"], "--unit", "ordinary-gateway", "--property=Type=exec",
        f"--setenv=TMPDIR={state}", settings["gateway"], ordinary_path, "8090",
    ]), timeout=timeout)
    machine.wait_for_open_port(8090, addr="127.0.0.1", timeout=timeout)
    plain_policy = query(ordinary_db, "SELECT CAST(binding AS TEXT) FROM hydra_web_evaluator_pool")
    assert json.loads(machine.succeed(plain_policy)) == {"authority": journal_id, "pool": "whole-cgroup", "slots": 1}
    machine.succeed("systemctl stop ordinary-gateway")

    trigger("waiting")
    waiting = shlex.join([*curl, jobset("waiting")])
    machine.wait_until_succeeds(f"{waiting} | grep -F 'Waiting for an evaluator slot'", timeout=timeout)
    machine.succeed(f"kill -KILL {wrapper}")
    machine.wait_until_succeeds(
        f"test ! -e /proc/{wrapper} && ls {state}/whole-cgroup-authority/*.exit.json",
        timeout=timeout,
    )
    machine.succeed(f"test -e /proc/{child}")
    assert not machine.succeed(outcome(reports, 1)).strip()
    assert machine.succeed(holds(registry)).strip() == "1"
    assert not machine.succeed(outcome(reports, 2)).strip()
    machine.succeed(f"printf '\"release\"\n' > {finish_gate}", timeout=timeout)
    machine.wait_until_succeeds(f"test ! -e /proc/{child}", timeout=timeout)
    with subtest("Keep the same charge across restart with only a background descendant left"):
        cgroup = f"/sys/fs/cgroup{group}"
        machine.wait_until_succeeds(
            f'test ! -e /proc/{helper} && test "$(cat {cgroup}/cgroup.procs)" = {descendant}',
            timeout=timeout,
        )
        receipt = json.loads(machine.succeed(f"cat {managed}/{command}.exit.json"))
        assert receipt["reports"] == 1 and receipt["exitCode"] != 0, receipt
        assert receipt["command"]["nonce"] == command, receipt
        for field in ("invocation", "attempt"):
            assert receipt["command"][field] == marker[field], receipt
        replace_evaluator("observed-report-evaluator", "observed-descendant-evaluator")
        retry = trigger("gated")
        assert retry["replayed"] and retry["runId"] == original["runId"], retry
        assert service_process(capture_unit) == owner
        assert machine.succeed(f"systemctl show --property=InvocationID --value {unit}").strip() == marker["invocationId"]
        assert machine.succeed(f"cat {cgroup}/cgroup.procs").splitlines() == [str(descendant)]
        streams = [f"/proc/{descendant}/fd/{fd}" for fd in range(3)]
        assert machine.succeed(shlex.join(["readlink", *streams])).splitlines() == ["/dev/null"] * 3
        assert machine.succeed(attempts).strip() == "1"
        assert not machine.succeed(outcome(reports, 1)).strip()
        assert machine.succeed(grant).splitlines() == held
        machine.wait_until_succeeds(f"{waiting} | grep -F 'Waiting for an evaluator slot'", timeout=timeout)
        machine.succeed(f"touch {state}/allow-exit")
        machine.wait_until_succeeds(
            f"test ! -e /proc/{descendant} && "
            f"(test ! -e {cgroup} || grep -qx 'populated 0' {cgroup}/cgroup.events)",
            timeout=timeout,
        )
        assert int(machine.succeed(f"cat {state}/leaving")) == descendant

    for invocation, result in [(1, "commandFailed"), (2, "completed")]:
        terminal = outcome(reports, invocation)
        machine.wait_until_succeeds(f"{terminal} | grep -F {result}", timeout=timeout)
        sealed = json.loads(machine.succeed(terminal))
        assert sealed["managedIets"] == 1 and sealed["invocation"] == str(invocation), sealed
        if invocation == 1:
            assert sealed["unit"] == unit and sealed["attempt"] == marker["attempt"], sealed
            assert source_hex(sealed) == source_hex(receipt["command"]) == issued_source
        source = query(reports, f"SELECT hex(source) FROM hydra_eval_attempts WHERE invocation='{invocation}'")
        assert source_hex(sealed) == machine.succeed(source).strip()
    machine.wait_until_succeeds(f"{holds(registry)} | grep -x 0", timeout=timeout)
    assert machine.succeed(f"cat {state}/producer-launches").splitlines() == [str(child)]
    assert held[0] in machine.succeed(query(registry, grants + " WHERE slot_held=0")).splitlines()
    replace_evaluator("observed-descendant-evaluator", "observed-join-evaluator")
    replayed = trigger("gated")
    assert replayed["replayed"] and replayed["runId"] == original["runId"], replayed
    assert recording(command) == raw
    assert machine.succeed(f"cat {state}/producer-launches").splitlines() == [str(child)]
    machine.succeed("systemctl stop whole-cgroup-gateway observed-join-evaluator")

with subtest("A lost manager reply preserves exact logical closure and keeps the hold"):
    reports, registry, _ = configure("manager-reply", settings["loseManagerReply"], specs[1:])
    trigger("waiting")
    terminal = outcome(reports, 1)
    machine.wait_until_succeeds(f"{terminal} | grep -F completed", timeout=timeout)
    assert json.loads(machine.succeed(terminal)) == "completed"
    assert machine.succeed(holds(registry)).strip() == "1"
    machine.succeed("systemctl stop manager-reply-gateway manager-reply-evaluator")

with subtest("A truncated report prefix cannot become a logical terminal"):
    selected = [("truncated", settings["reportSource"], ["--workers", "1", "--no-instantiate"])]
    reports, registry, _ = configure("truncated-stream", settings["truncateManagedStream"], selected)
    trigger("truncated")
    machine.wait_until_succeeds(
        "journalctl --unit 'hydra-iets-capture-*.service' --no-pager --output cat "
        "| grep -F 'no terminal marker after 1 committed reports'",
        timeout=timeout,
    )
    raw_exit = json.loads(machine.succeed(f"cat {state}/truncated-stream-authority/*.exit.json"))
    assert raw_exit["reports"] == 2 and raw_exit["exitCode"] == 0, raw_exit
    assert not machine.succeed(outcome(reports, 1)).strip()
    assert machine.succeed(holds(registry)).strip() == "1"
    machine.succeed("systemctl stop truncated-stream-gateway truncated-stream-evaluator")

with subtest("A valid large native Start crosses both protected handoffs"):
    authority = f"{state}/large-authority"
    config = f"{state}/large-evaluator.json"
    machine.succeed(f"install -d -m 0700 {authority}")
    write_config(config, {
        "iets": settings["launcher"], "sqlite": settings["sqlite"], "journal": f"{state}/large-reports.sqlite",
        "managedIets": {"directory": authority, "systemdRun": settings["systemdRun"]},
        "profiles": [{"key": "large", "source": settings["largeSource"],
                      "evaluationArgs": ["--workers", "1", "--argstr", "long", "x" * 40000],
                      "bindingDescriptor": {"managedExecution": "systemd-cgroup-v2"}}],
    })
    start_service("large-evaluator", "evaluator", config)
    machine.succeed(shlex.join([settings["driver"], "--run", settings["largeDriver"], "50060",
                               settings["launcher"], settings["largeSource"]]), timeout=timeout)
