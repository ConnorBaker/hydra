

# The source is a dedicated daemon allocation. Host-side evidence of the
# sandbox's membership does not attribute every charged CPU cycle to that job.
unit = "nix-daemon.service"
sample = "/run/warm-sample.json"
turn_log = "/run/warm-turns"
threshold = 100
max_age_ms = 15000


def turns():
    # An append can race this read. Use only complete JSON records.
    lines = kube2.succeed("cat " + turn_log).split("\n")[:-1]
    return [row for row in map(json.loads, lines) if row["claimant"] == claimants[1]]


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


def collect_pair():
    payload = kube1.succeed(shlex.join([tools["collector"], "--baseline", meter_file]), timeout=timeout)
    pair = json.loads(payload)
    assert pair["meter"] == meter
    first, last = pair["first"], pair["last"]
    assert first["incarnation"] == last["incarnation"] == meter["incarnation"]
    elapsed = last["clockUsec"] - first["clockUsec"]
    cpu = last["cpuUsec"] - first["cpuUsec"]
    assert elapsed >= rule["minIntervalUsec"] and cpu >= 0
    return pair, (1000 * cpu + elapsed - 1) // elapsed


def publish(pair, *, expired=False):
    # The driver is the trusted inter-host relay. Preserve both clocks and
    # the original source identity. Wait out any lead of the source clock.
    endpoint = pair["lastAtMs"]
    after = endpoint + (max_age_ms + 1 if expired else 0)
    kube2.wait_until_succeeds(f"test $(date +%s%3N) -ge {after}", timeout=timeout)
    config(sample + ".next", pair)
    kube2.succeed(f"mv {sample}.next {sample}")
    if not expired:
        age = int(kube2.succeed("date +%s%3N")) - endpoint
        assert 0 <= age and age * 1000 + pair["last"]["clockUsec"] - pair["first"]["clockUsec"] < max_age_ms * 1000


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
    source = {"worker": names[0], "unit": unit, "systemctl": tools["systemctl"], "intervalMs": 1000}
    kube1.succeed(shlex.join(["printf", "%s", json.dumps(source)]) + " > " + meter_file)
    rule = {
        "source": claimants[0], "standby": claimants[1], "minIntervalUsec": 500000, "cpuMilli": threshold,
        "meter": {"expected": meter, "sample": sample, "maxAgeUsec": max_age_ms * 1000,
                  "persistUsec": max_age_ms * 1000},
    }
    config(pool_file, json.loads(kube2.succeed("cat " + pool_file)) | {"pressure": [rule]})
    kube2.succeed(shlex.join([
        "systemd-run", "--unit=scaler", "-p", "StandardOutput=append:" + turn_log,
        "-p", "StandardError=journal", *scaler,
    ]))
    kube2.wait_until_succeeds("test -s " + turn_log, timeout=timeout)
    stays_cold()
    # The process requires an observation strictly newer than its own start.
    started_by = int(kube2.succeed("date +%s%3N"))
    kube1.wait_until_succeeds(f"test $(date +%s%3N) -gt {started_by}", timeout=timeout)
    idle, low = collect_pair()
    assert low < threshold, idle
    publish(idle)
    stays_cold()
    kube1.succeed(f"printf 'busy\\n' > {gates}/pulse", timeout=timeout)
    stale, high = collect_pair()
    assert high >= threshold, stale
    publish(stale, expired=True)
    stays_cold()


with subtest("Measured daemon pressure brings up B before a second intent or grant"):
    rates = []

    def ready_from_pressure():
        pair, rate = collect_pair()
        rates.append(rate)
        publish(pair)
        return ready(1)

    until(ready_from_pressure)
    until(lambda: any(row["action"] == "activated" for row in turns()))
    (activation,) = [row for row in turns() if row["action"] == "activated"]
    reason = activation["pressure"]
    assert reason["source"] == claimants[0] and reason["cpuMilli"] in rates
    assert reason["cpuMilli"] >= threshold
    assert identity(0) == baseline
    only_baseline()
    elastic = identity(1)
    print("Dedicated daemon milli-threads", {"idle": low, "stale": high, "activated": reason["cpuMilli"]},
          flush=True)


with subtest("The subsequent grant uses the prewarmed pod, then release permits contraction"):
    kube1.succeed(f"touch {gates}/stop")
    admit(1)
    launch(1)
    assert identity(1) == elastic
    finish(1)
    assert identity(1) == elastic
    # No further publications. The frozen last pair must not keep B warm.
    until(cold)
    expect(0, "pending|1|claimed")
    assert identity(0) == baseline
    finish(0)
    assert kube1.succeed(f"cat {gates}/started").splitlines() == ["base"]
    assert kube3.succeed(f"cat {gates}/started").splitlines() == ["burst"]
