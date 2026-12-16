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
