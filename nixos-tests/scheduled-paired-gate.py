# Hold the second import behind a checked lease on the producer host.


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
    first = machine.succeed(f"cat {directory}/first").strip()
    second = machine.succeed(f"cat {directory}/blocked").strip()
    assert {first, second} == set(names)
    # The gate verifies both the reader PID and its kernel start time. Only
    # the managed producer may hold the read, excluding its capture owner.
    reader = machine.succeed(shlex.join([*command, "--check-blocked"])).strip()
    assert reader.isdecimal(), reader
    group = machine.succeed(f"cat /proc/{reader}/cgroup").strip()
    match = re.fullmatch(r"0::(/.*/(hydra-iets-[0-9a-f]{32}\.service))", group)
    assert match, group
    service = match[2]
    properties = machine.succeed(f"systemctl show {service} -p ControlGroup -p InvocationID -p ActiveState")
    actual = dict(line.split("=", 1) for line in properties.splitlines())
    assert actual["ControlGroup"] == match[1] and actual["ActiveState"] == "active", actual
    assert re.fullmatch("[0-9a-f]{32}", actual["InvocationID"]), actual
    return reader, service, actual["InvocationID"]


def release_gate(machine, gate):
    directory, unit, command = gate
    second = machine.succeed(f"cat {directory}/blocked").strip()
    machine.succeed(shlex.join([*command, "--release"]))
    machine.wait_until_succeeds(f"test -s {directory}/done && "
                                f"systemctl show -p SubState --value {unit} | grep -Fx exited", timeout=timeout)
    assert machine.succeed(f"cat {directory}/done").strip() == second


def reports_at(machine, attempt, source, sealed):
    status = ("SELECT invocation, number, next_ordinal, outcome IS NULL, CAST(outcome AS TEXT), lower(hex(source)) "
              f"FROM hydra_eval_attempts WHERE {attempt}")
    ready = "outcome IS NOT NULL" if sealed else "next_ordinal != '0'"
    machine.wait_until_succeeds(query(journal, status + " AND " + ready) + " | grep -q .", timeout=timeout)
    invocation, number, count, is_open, outcome, actual = read(machine, journal, status).split("|", 5)
    assert actual == source
    if sealed:
        assert count == "2" and is_open == "0", outcome
        terminal = json.loads(outcome)
        assert terminal["managedIets"] == 1 and terminal["outcome"] == "completed", terminal
        assert terminal["invocation"] == invocation and terminal["attempt"] == number, terminal
        assert bytes(terminal["source"]).hex() == source, terminal
    else:
        assert count == "1" and is_open == "1", outcome
    # Hex preserves line endings. Compare the original row across release.
    rows = read(machine, journal, f"SELECT ordinal, hex(report) FROM hydra_eval_reports WHERE {attempt} ORDER BY ordinal")
    reports = {int(i): bytes.fromhex(raw) for i, raw in (line.split("|") for line in rows.splitlines())}
    assert set(reports) == set(range(int(count)))
    return reports


def known_paths(outputs):
    return {path for path in outputs.values() if path is not None}


def facts_of(machine, reports, revision):
    facts = {}
    for raw in reports.values():
        report = json.loads(raw)
        assert report["system"] == tools["system"]
        name = tuple(report["attrPath"])
        assert name not in facts and name in names.values()
        outputs = report["outputs"]
        # Alternate the content-addressed job without prescribing traversal order.
        floating = names["two"] if revision == "one" else names["one"]
        if name == floating:
            assert outputs == {"dev": None, "out": None}, report
        else:
            assert set(outputs) == {"out", "dev"} and len(known_paths(outputs)) == 2, report
        facts[name] = (report["drvPath"], outputs)
        for path in [report["drvPath"], *known_paths(outputs)]:
            assert machine.execute(shlex.join(["grep", "-Fx", path, f"{state}/baseline"]))[0] == 1, path
    return facts


def compare(results, alternate):
    # Compare by structured name, keeping the original unresolved paths
    # separate from the worker and direct-build observations.
    for revision in ("one", "two"):
        result = results["iets", revision]
        for key in ("reports", "realized", "closures"):
            assert set(result[key]) == set(names.values())
        assert result == results[alternate, revision], results
    before, after = (results["iets", revision] for revision in ("one", "two"))
    assert before["prerequisite"] != after["prerequisite"]
    for name in names.values():
        assert before["reports"][name][0] != after["reports"][name][0]
        for output in ("out", "dev"):
            assert before["realized"][name][output] != after["realized"][name][output]
