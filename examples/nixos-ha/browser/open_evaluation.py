boot = "cat /proc/sys/kernel/random/boot_id"
probe = f"timeout 4 bash -c 'exec 3<>/dev/tcp/{worker_ip}/18060'"


def capture_gate(pid, reader):
    # The absolute multicall binary can report a truncated store path in comm.
    # Match the exact arguments and the pipe shared with this evaluator.
    check = """
        set -eu
        mapfile -d '' -t args < "/proc/$1/cmdline"
        [[ ${#args[@]} == 2 && ${args[0]} == "$3" && ${args[1]} == infinity ]]
        [[ /proc/$1/exe -ef $3 && -p /proc/$1/fd/1 ]]
        for fd in /proc/$2/fd/*; do
            if [[ $fd -ef /proc/$1/fd/1 ]]; then exit 0; fi
        done
        exit 1
    """
    return shlex.join(["bash", "-c", check, "capture-gate", pid, reader, gate_sleep])


def survivors():
    second.succeed(owns)
    ids = [machine.succeed(boot).strip() for machine in (controller, second, caller)]
    for machine, units in (
        (controller, ["hydra-fleet-control", "hydra-fleet-authority", "haproxy"]),
        (second, ["hydra-browser", "keepalived", "haproxy"]),
    ):
        for unit in units:
            machine.succeed(f"systemctl is-active --quiet {unit}")
            ids.append(machine.succeed(f"systemctl show {unit} -p InvocationID --value").strip())
    assert all(ids)
    return ids


def query(sql, database="ledger", mode="-quote"):
    return shlex.join([
        sqlite, "-readonly", mode, "-cmd", ".timeout 5000", f"{state}/{database}.sqlite", sql,
    ])


def snapshot():
    # SQLite quote mode retains every field, including assignment and descriptor blobs.
    return {table: controller.succeed(query(f"SELECT * FROM hydra_{table} ORDER BY rowid", db)).splitlines() for db, tables in (
        ("registry", ["jobset_runs", "realization_intents"]),
        ("ledger", ["resource_reserved_requests", "resource_reserved_grants", "resource_reserved_charges",
                    "resource_worker_launches", "queue_report_rows", "queue_report_cursor"]),
    ) for table in tables}


def check_open(count):
    # Settlement and report consumption may follow the first successful read.
    grants = query("""
        SELECT operation,slot_held,CAST(resource AS TEXT),units
        FROM hydra_resource_reserved_grants
        LEFT JOIN hydra_resource_reserved_charges USING(request_id,generation,operation)
        ORDER BY operation,slot_held DESC
    """, mode="-list")
    cursor = query("SELECT next_ordinal,report_count IS NULL FROM hydra_queue_report_cursor "
                   "ORDER BY request_id", mode="-list")
    expected = ["17|1|eval|1"] + ["17|0|eval|1"] * (count - 1) + ["29|0|build|1"] * count
    for command, rows in ((grants, expected), (cursor, ["1|1"] + ["1|0"] * (count - 1))):
        answer = shlex.quote("\n".join(rows))
        controller.wait_until_succeeds(f'test "$({command})" = {answer}', timeout=timeout)
        assert controller.succeed(command).splitlines() == rows


def open_build():
    run = json.loads(caller.succeed(detail))["latest"]
    assert run["id"] == original["invocation"] and run["status"] == "pending", run
    assert run["evaluation"]["status"] == "pending", run
    assert run["evaluation"]["message"] == "The evaluator journal remains open", run
    build, = run["builds"]
    assert build["selection"] == {"name": ["greeting"], "output": "out"}, build
    assert build["status"] == "succeeded" and build["reportedPath"], build
    path = shlex.quote(build["reportedPath"])
    worker.succeed(f"nix-store --store daemon --verify-path {path}")
    controller.fail(f"nix-store --store daemon --verify-path {path}")
    assert worker.succeed(f"cat {path}/greeting.txt") == "Hello from Hydra!\n"
    return build["derivationPath"], build["reportedPath"]


with subtest("Observe the early greeting while the first capture still awaits EOF"):
    ready = '.latest.builds[0] | .status == "succeeded" and .worker == "claimant 19"'
    caller.wait_until_succeeds(detail + " | " + shlex.join([jq, "-e", ready]), timeout=timeout)
    paths = open_build()
    before = evaluation_history([original], original)
    check_open(1)
    committed = snapshot()
    assert all(committed.values())
    launches = f"cat {state}/launches"
    producer = worker.succeed(launches)
    assert producer.strip().isdigit()
    alive = survivors()
    previous = worker.succeed(boot).strip()
    controller.succeed(probe)
    evaluator = worker.succeed("systemctl show hydra-fleet-evaluator -p MainPID --value").strip()
    assert evaluator.isdigit() and int(evaluator) > 1
    gate = capture_gate(producer.strip(), evaluator)
    worker.wait_until_succeeds(gate, timeout=timedelta(seconds=10))
    assert producer == worker.succeed(f"cat {state}/opened")
    worker.fail(capture_gate(producer.strip(), "1"))
    worker.succeed("sync")
    assert evaluation_history([original], original) == before
    assert worker.succeed(launches) == producer
    worker.succeed(gate)
    worker.crash()


with subtest("Replay the receipt with the evaluator and worker host powered off"):
    controller.fail(probe)
    second.succeed("sleep 6")
    assert survivors() == alive
    assert caller.succeed(post).strip().splitlines()[-1] == f"303 {url}"
    assert records() == [original]
    assert snapshot() == committed


with subtest("Read the original open journal and early build after retained disk boot"):
    worker.start()
    worker.wait_for_unit("multi-user.target", timeout=timeout)
    current = worker.succeed(boot).strip()
    assert current and previous and current != previous
    for role, port in (("evaluator", 18060), ("worker", 18070)):
        worker.wait_for_unit(f"hydra-fleet-{role}.service", timeout=timeout)
        controller.wait_for_open_port(port, addr=worker_ip, timeout=timeout)
    controller.succeed(probe)
    page = caller.succeed(shlex.join([*html, "-f", url]))
    assert f"This request was already registered as run {original['invocation']}." in page, page
    assert open_build() == paths
    assert evaluation_history([original], original) == before
    assert worker.succeed(launches) == producer
    assert snapshot() == committed and records() == [original]
    assert survivors() == alive


with subtest("Finish a fresh invocation using spare capacity with the first slot still held"):
    fresh_token, fresh_post = form()
    assert fresh_token != token
    assert caller.succeed(fresh_post).strip().splitlines()[-1] == f"303 {url}"
    retained, fresh = records()
    assert retained == original and fresh["invocation"] > retained["invocation"]
    verify(fresh, fresh_token)
    assert completed(fresh["invocation"]) == paths
    check_open(2)
    after = evaluation_history([original, fresh], original)
    for old_rows, rows in zip(before, after, strict=True):
        assert rows[:1] == old_rows
    updated = snapshot()
    for table, old_rows in committed.items():
        assert updated[table][:len(old_rows)] == old_rows, table
    assert len(worker.succeed(launches).splitlines()) == 2
    assert survivors() == alive
