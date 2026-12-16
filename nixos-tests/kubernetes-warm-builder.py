"""Keep the old worker live during an accepted deletion and a Ready replacement."""


def daemon_builder():
    # Identify the process in the host PID namespace. A sandbox PID is
    # reusable, and a Pod counter cannot identify delegated Nix work.
    unit = "nix-daemon.service"
    props = kube3.succeed(f"systemctl show {unit} -p MainPID -p InvocationID -p ControlGroup")
    service = dict(line.split("=", 1) for line in props.splitlines())
    assert int(service["MainPID"]) > 0 and service["InvocationID"]
    assert service["ControlGroup"] == "/system.slice/nix-daemon.service"
    boot = kube3.succeed("cat /proc/sys/kernel/random/boot_id").strip()
    (process,) = kube3.succeed(f"""
        for pid in $(cat /sys/fs/cgroup/system.slice/nix-daemon.service/cgroup.procs); do
            grep -zFxq label=lost /proc/$pid/environ || continue
            grep -zFxq {quote('out=' + outputs[3])} /proc/$pid/environ || continue
            test -p /proc/$pid/root/hydra-gates/lost || exit 1
            test /proc/$pid/root/hydra-gates/lost -ef {gates}/lost || exit 1
            awk '{{print $1, $22}}' /proc/$pid/stat
        done
    """).splitlines()
    pid, ticks = map(int, process.split())
    assert boot and pid > 0 and ticks > 0
    return boot, service, pid, ticks


def lost_claim():
    return sql(f"""
        SELECT g.request_id, g.generation, g.operation, g.claimant, quote(g.expected), hex(g.descriptor),
               g.assignment, g.slot_held, hex(c.resource), c.units, l.state
        FROM hydra_resource_reserved_grants g
        JOIN hydra_resource_reserved_charges c USING (request_id, generation, operation)
        JOIN hydra_resource_worker_launches l USING (request_id, generation, assignment)
        WHERE g.request_id='{2**63 + 3}'
    """)


def probe_claim(host, operation, result, **extra):
    request = {"reservationScope": pins["scope"], "operation": operation, "dispatch": {
        "request": str(2**63 + 3), "generation": "0", "operation": placements[3][1]["operation"],
        "claimant": claimants[1], "assignment": "0", "profile": bytes.fromhex(original_descriptor).decode(),
    }}
    reply = json.loads(kube2.succeed(shlex.join([
        tools["grpcurl"], "-plaintext", "-connect-timeout", "5", "-max-time", "10",
        "-import-path", tools["authorityProto"], "-proto", "authority.proto",
        "-d", json.dumps(request), f"{host}:{port}", "hydra.worker.v1.RealizationWorker/Control",
    ]), timeout=timeout))
    assert reply == request | {"result": result} | extra, reply
