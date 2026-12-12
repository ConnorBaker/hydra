

# The source is a dedicated daemon allocation. Host-side evidence of the
# sandbox's membership does not attribute every charged CPU cycle to that job.
unit = "nix-daemon.service"
sample = "/run/warm-meter/pair.json"
relay_log = "/run/warm-delivery"
turn_log = "/run/warm-turns"
threshold = 100
max_age_ms = 15000


def records(path):
    # An append can race this read. Use only complete JSON records.
    return [json.loads(line) for line in kube2.succeed("cat " + path).split("\n")[:-1]]


def turns(index=1):
    return [row for row in records(turn_log) if row["claimant"] == claimants[index]]


def check_lanes():
    # The source has drained and the same relay has logged every publication.
    sent = {(row["clockUsec"], row["cpuMilli"]) for row in records(relay_log) if row["published"]}
    last = 0
    for row in records(turn_log):
        index = claimants.index(row["claimant"])
        assert row["name"] == names[index], row
        if index == 0:
            assert "pressure" not in row, row
            continue
        reason = row["pressure"]
        assert reason["source"] == claimants[0], row
        if reason["cpuMilli"] is None:
            assert "clockUsec" not in reason, row
        else:
            assert reason["cpuMilli"] >= threshold and reason["clockUsec"] > last, row
            last = reason["clockUsec"]
            assert (last, reason["cpuMilli"]) in sent, row
    assert last > 0
    assert sum(row["action"] == "activated" for row in turns()) == 2


# Only the continuous scaler uses this forwarding client. Hold the next
# baseline Deployment read before it reaches K3s, never a setup or probe call.
delay = "/run/warm-delay"
client = delay + "/k3s"


def install_client():
    script = f"""#!/bin/sh
set -eu
cd {delay}
if test "$#" = 10 && test "$1" = kubectl && test "$7" = get &&
   test "$8" = deployment/{names[0]} && test -e arm && ! test -e release; then
    echo "$$" >> entered
    n=0
    while ! test -e release; do
        n=$((n + 1))
        test "$n" -le 300 || exit 124
        /run/current-system/sw/bin/sleep 1
    done
    echo "$$" >> resumed
fi
exec {tools["k3s"]} "$@"
"""
    kube2.succeed(f"mkdir -m 0700 {delay} && printf %s {shlex.quote(script)} > {client} && chmod 0700 {client}")


def held_reader():
    pid = kube2.succeed(f"cd {delay} && test ! -e resumed && cat entered").strip()
    assert pid.isdecimal(), pid
    kube2.succeed(f"kill -0 {pid}")
    return pid


def only_baseline():
    expect(0, "pending|1|claimed")
    assert sql("SELECT count(*) FROM hydra_realization_intents", registrations) == "1"
    assert sql("SELECT count(*) FROM hydra_resource_reserved_grants") == "1"
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "1"


def stays_cold():
    # Exclude a sweep which had already started before publication.
    count = len(turns())
    until(lambda: len(turns()) >= count + 2)
    for row in turns()[count:]:
        assert row["action"] == "cold", row
        assert row["pressure"] == {"source": claimants[0], "cpuMilli": None}, row
    only_baseline()
    assert cold()


def start_source(name):
    kube1.succeed(shlex.join([
        "systemd-run", "--unit=" + name, tools["collector"], "--serve-baseline", meter_file,
        f"0.0.0.0:{tools['meterPort']}",
    ]))
    kube1.wait_for_open_port(tools["meterPort"], timeout=timeout)


def validate_pair(payload):
    pair = json.loads(payload)
    assert pair["meter"] == meter
    first, last = pair["first"], pair["last"]
    assert first["incarnation"] == last["incarnation"] == meter["incarnation"]
    elapsed = last["clockUsec"] - first["clockUsec"]
    cpu = last["cpuUsec"] - first["cpuUsec"]
    assert elapsed >= rule["minIntervalUsec"] and cpu >= 0
    return pair, (1000 * cpu + elapsed - 1) // elapsed


def delivered():
    return validate_pair(kube2.succeed("cat " + sample))


def interrupted(name):
    # Stop only the source. The relay must keep retrying without renewing
    # the final observation. Allow an in-flight call to drain.
    kube1.succeed("systemctl stop " + name)
    count = len(records(relay_log))
    until(lambda: len(records(relay_log)) >= count + 3)
    history = records(relay_log)
    assert not any(row["published"] for row in history[count + 1:])
    pair, rate = delivered()
    sent = [row for row in history if row["published"]]
    assert all(x["clockUsec"] < y["clockUsec"] for x, y in zip(sent, sent[1:]))
    assert sent[-1]["lastAtMs"] == pair["lastAtMs"]
    assert sent[-1]["clockUsec"] == pair["last"]["clockUsec"] and sent[-1]["cpuMilli"] == rate
    kube2.succeed("systemctl is-active --quiet meter-relay")
    return pair, rate


with subtest("The baseline hold without fresh busy readings leaves the standby cold"):
    kube1.succeed(f"mkfifo -m 0666 {gates}/pulse")
    admit(0)
    launch(0)
    group = kube1.succeed(f"systemctl show -p ControlGroup --value {unit}").strip()
    assert group == "/system.slice/nix-daemon.service", group
    kube1.succeed(f"""
        for pid in $(cat /sys/fs/cgroup{group}/cgroup.procs); do
            if grep -zFxq label=base /proc/$pid/environ; then exit 0; fi
        done
        exit 1
    """)
    meter = {
        "worker": names[0], "scope": {"provider": "linux-cgroup-v2", "identity": group.lstrip("/"),
                                      "domain": "resourceGroup", "memoryBasis": "charged"},
        "incarnation": kube1.succeed(f"systemctl show -p InvocationID --value {unit}").strip(),
        "clockId": kube1.succeed("cat /proc/sys/kernel/random/boot_id").strip(),
    }
    meter_file = "/run/dedicated-daemon.json"
    source = {"worker": names[0], "unit": unit, "systemctl": tools["systemctl"], "intervalMs": 2000}
    kube1.succeed(shlex.join(["printf", "%s", json.dumps(source)]) + " > " + meter_file)
    rule = {
        "source": claimants[0], "standby": claimants[1], "minIntervalUsec": 500000, "cpuMilli": threshold,
        "meter": {"expected": meter, "sample": sample, "maxAgeUsec": max_age_ms * 1000,
                  "persistUsec": max_age_ms * 1000},
    }
    install_client()
    pool = json.loads(kube2.succeed("cat " + pool_file))
    pool["kubernetes"]["k3s"] = client
    config(pool_file, pool | {"pressure": [rule], "parallelism": 2})
    kube2.succeed(shlex.join([
        "systemd-run", "--unit=scaler", "-p", "StandardOutput=append:" + turn_log,
        "-p", "StandardError=journal", *scaler,
    ]))
    kube2.wait_until_succeeds("test -s " + turn_log, timeout=timeout)
    # Only the relay writes the protected sample. Start it before the source.
    kube2.succeed("install -d -m 0700 /run/warm-meter")
    relay_file = "/run/meter-relay.json"
    config(relay_file, {"host": tools["meterHost"], "port": tools["meterPort"], "timeoutMs": 2000,
                        "intervalMs": 500, "meter": rule["meter"]})
    kube2.succeed(shlex.join([
        "systemd-run", "--unit=meter-relay", "-p", "StandardOutput=append:" + relay_log,
        "-p", "StandardError=journal", tools["collector"], "--relay-baseline", relay_file,
    ]))
    kube2.wait_until_succeeds("test -s " + relay_log, timeout=timeout)
    stays_cold()
    assert not any(row["published"] for row in records(relay_log))
    kube2.fail("test -e " + sample)

    started_by = int(kube2.succeed("date +%s%3N"))
    kube1.wait_until_succeeds(f"test $(date +%s%3N) -gt {started_by}", timeout=timeout)
    # The standalone collector remains usable without a listener. Its
    # output is observed here and never handed to the scaler.
    standalone, quiet = validate_pair(kube1.succeed(
        shlex.join([tools["collector"], "--baseline", meter_file]), timeout=timeout,
    ))
    assert quiet < threshold and standalone["lastAtMs"] > started_by, standalone
    kube2.fail("test -e " + sample)
    assert cold()
    start_source("meter-source")
    kube2.wait_until_succeeds("test -s " + sample, timeout=timeout)
    idle, low = delivered()
    assert low < threshold and idle["lastAtMs"] > started_by, idle
    stays_cold()

    # Delay the consumer, not the sample. Resume with a genuine expired
    # busy reading, retaining the same scaler process and start time.
    kube2.succeed("systemctl freeze scaler")
    kube2.wait_until_succeeds("test $(systemctl show -p FreezerState --value scaler) = frozen", timeout=timeout)
    kube1.succeed(f"printf 'busy\\n' > {gates}/pulse", timeout=timeout)
    until(lambda: delivered()[1] >= threshold)
    stale, high = interrupted("meter-source")
    assert high >= threshold and stale["last"]["clockUsec"] > idle["last"]["clockUsec"]
    expiry = stale["lastAtMs"] + max_age_ms
    kube2.wait_until_succeeds(f"test $(date +%s%3N) -gt {expiry}", timeout=timeout)
    assert delivered()[0] == stale
    kube2.succeed("systemctl thaw scaler")
    stays_cold()
    assert delivered()[0] == stale


with subtest("The relay prewarms B while A waits on a Deployment read before a second grant"):
    try:
        kube2.succeed(f"touch {delay}/arm")
        kube2.wait_until_succeeds(f"test -s {delay}/entered", timeout=timeout)
        reader = held_reader()
        previous = turns(0)
        assert previous and previous[-1]["action"] == "running"
        stays_cold()
        cutoff = len(records(relay_log))
        start_source("meter-resumed")
        until(lambda: ready(1))
        until(lambda: any(row["action"] == "activated" for row in turns()))
        (activation,) = [row for row in turns() if row["action"] == "activated"]
        reason = activation["pressure"]
        assert reason["source"] == claimants[0] and reason["cpuMilli"] >= threshold
        assert reason["clockUsec"] > stale["last"]["clockUsec"]
        # The relay appends its log after publishing the file. Wait for that
        # exact endpoint even when several intervals round to the same rate.
        until(lambda: any(row["published"] and row["clockUsec"] == reason["clockUsec"]
                          and row["cpuMilli"] == reason["cpuMilli"] for row in records(relay_log)[cutoff:]))
        assert identity(0) == baseline
        only_baseline()
        elastic = identity(1)
        assert held_reader() == reader and turns(0) == previous
    finally:
        kube2.succeed(f"touch {delay}/release")
    until(lambda: len(turns(0)) > len(previous))
    assert turns(0)[len(previous)]["action"] == "running"
    assert kube2.succeed(f"cat {delay}/resumed").strip() == reader
    print("Dedicated daemon milli-threads", {
        "idle": low, "stale": high, "activated": reason["cpuMilli"], "clockUsec": reason["clockUsec"],
    }, flush=True)


with subtest("A source outage leaves the prewarmed build charged until release"):
    admit(1)
    launch(1)
    assert identity(1) == elastic
    retained, rate = interrupted("meter-resumed")
    assert rate >= threshold and retained["last"]["clockUsec"] > stale["last"]["clockUsec"]
    start_turn = len(turns())
    start_poll = len(records(relay_log))
    kube1.succeed(f"touch {gates}/stop")
    kube2.succeed(f"sleep {grace + 3}")
    running = turns()[start_turn + 1:]
    # The first row may come from a turn already in progress. After
    # skipping it, a reader can still consume the final published pair
    # once. Require the exact endpoint and two later null observations.
    if running and running[0]["pressure"]["cpuMilli"] is not None:
        late, *running = running
        assert late["action"] == "running"
        assert late["pressure"] == {
            "source": claimants[0], "clockUsec": retained["last"]["clockUsec"], "cpuMilli": rate,
        }
    assert len(running) >= 2 and all(row["action"] == "running" and
                                     row["pressure"]["cpuMilli"] is None for row in running), running
    unavailable = records(relay_log)[start_poll:]
    assert len(unavailable) >= 2 and not any(row["published"] for row in unavailable)
    assert delivered()[0] == retained
    assert identity(1) == elastic
    expect(1, "pending|1|claimed")
    finish(1)
    assert identity(1) == elastic
    until(cold)
    expect(0, "pending|1|claimed")
    assert identity(0) == baseline


with subtest("A later grant alone reactivates B while the source remains unavailable"):
    cutoff = len(turns())
    admit(2)
    until(lambda: ready(1))
    until(lambda: any(row["action"] == "activated" for row in turns()[cutoff:]))
    renewed = identity(1)
    assert renewed[0] != elastic[0] and renewed[1] != elastic[1]
    assert all(row["pressure"]["cpuMilli"] is None for row in turns()[cutoff:])
    kube2.succeed("systemctl is-active --quiet meter-relay")
    assert delivered()[0] == retained
    launch(2)
    finish(2)
    finish(0)
    check_lanes()
    assert kube1.succeed(f"cat {gates}/started").splitlines() == ["base"]
    assert kube3.succeed(f"cat {gates}/started").splitlines() == ["burst", "reuse"]
