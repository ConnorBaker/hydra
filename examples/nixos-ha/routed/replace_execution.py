import json

split_roles = evaluator_guest is not execution


def pack(files):
    return machine.succeed(f"set -o pipefail; cd {state} && tar czf - {files} | base64 -w0").strip()


def restore(guest, encoded):
    guest.succeed(f"install -d -m700 {state}")
    for offset in range(0, len(encoded), 3000):
        guest.succeed(f"printf %s {encoded[offset:offset+3000]} >> {state}/saved")
    guest.succeed(f"cd {state} && base64 -d saved | tar xzf - && rm saved")


with subtest("Retain the settled execution authority before powering off the combined host"):
    profiles = json.loads(machine.succeed(f"cat {state}/worker.json"))["profiles"]
    outputs = [p["outputPath"] for p in profiles]
    assert len(set(outputs)) == 3
    paths = [p["derivationPath"] for p in profiles] + outputs[:2]
    machine.fail(f"test -e {outputs[2]}")
    machine.succeed(f"{nix_store} --store local --export {shlex.join(paths)} > {state}/paths")
    # All managed executors have joined, and the gateway driver exited with its children stopped.
    eval_files = "reports.sqlite* evaluation-roots jobs.nix other.nix fresh.nix evaluator.json trace-iets"
    build_files = "execution-boundary worker.json trace-nix"
    if split_roles:
        machine.succeed(f"cd {state} && sha256sum execution-boundary/* paths > retained")
        build_archive = pack(f"{build_files} paths retained")
        machine.succeed(f"{nix_store} --store local --export {shlex.join(paths[:3])} > {state}/paths",
                        f"cd {state} && sha256sum reports.sqlite* paths > retained")
        eval_archive = pack(f"{eval_files} paths retained")
    else:
        machine.succeed(f"cd {state} && sha256sum execution-boundary/* reports.sqlite* paths > retained")
        build_archive = pack(f"{build_files} {eval_files} paths retained")
    control = pack("gateway.json saved.json trace-psql")
    probe = f"nc -z -w 4 {old_ip} 18094"
    backup.succeed(probe)
    machine.crash()
    backup.fail(probe)


def stage(guest, archive, ip):
    guest.start()
    guest.wait_for_unit("nix-daemon.socket")
    restore(guest, archive)
    guest.succeed(f"cd {state} && sha256sum -c retained",
                  f"{nix_store} --store local --import < {state}/paths",
                  f"ip addr add {ip}/32 dev eth1")
    guest.fail(f"test -e {outputs[2]}")


def listen(guest, name, suffix=""):
    program, ip, port = endpoints[name]
    guest.succeed(f"systemd-run --unit=hydra-{name}{suffix} --setenv=TMPDIR={state} --setenv=IETS_CACHE=false "
                  f"{program} {state}/{name}.json {ip}:{port}")
    guest.wait_for_open_port(port, addr=ip, timeout=timeout)


endpoints = {"worker": (worker, execution_ip, 20070), "evaluator": (evaluator, evaluator_ip, 20060)}
worker_guest = execution
with subtest("Restore the authorized execution directory"):
    stage(worker_guest, build_archive, execution_ip)
    if split_roles:
        stage(evaluator_guest, eval_archive, evaluator_ip)
        worker_guest.fail(f"test -e {state}/reports.sqlite")
        evaluator_guest.fail(f"test -e {state}/execution-boundary")
    listen(evaluator_guest, "evaluator")
    listen(worker_guest, "worker")

with subtest("Move the gateway endpoint under exclusion"):
    successor.start()
    successor.wait_for_unit("haproxy.service")
    restore(successor, control)
    successor.succeed(f"mkdir {state}/transactions",
                      f"ip addr add {old_ip}/32 dev eth1",
                      f"ip route replace {browser_ip}/32 dev eth1 src {old_ip}",
                      f"{arping} -U -c 3 -I eth1 {old_ip}",
                      f"systemd-run --unit=hydra-gateway --setenv=TMPDIR={state} {gateway} {state}/gateway.json 18093")
    successor.wait_for_open_port(18093, timeout=timeout)


def rpc(name):
    _, ip, port = endpoints[name]
    return f"nc -z -w 4 {ip} {port}"


def boot_id(guest):
    return guest.succeed("cat /proc/sys/kernel/random/boot_id").strip()


def live_service(guest, unit):
    guest.succeed(f"systemctl is-active {unit}.service")
    invocation = guest.succeed(f"systemctl show -p InvocationID --value {unit}.service").strip()
    assert invocation
    return boot_id(guest), invocation


def survivors():
    backup.succeed(owns, probe)
    successor.succeed(rpc(other_name))
    for db in (replica, routesreplica):
        assert db.succeed(sql("SELECT NOT pg_is_in_recovery()")).strip() == "t"
    return (live_service(backup, "hydra-browser"), live_service(successor, "hydra-gateway"),
            live_service(replica, "postgresql"), live_service(routesreplica, "postgresql"),
            live_service(other_guest, f"hydra-{other_name}"))


verify_command = f"TMPDIR={state} PYTHONPATH={driver_path} {verify}"
if split_roles:
    with subtest(f"Power off only the settled {role_loss} host and recover its authority"):
        if role_loss == "builder":
            victim, name, archive = worker_guest, "worker", build_archive
            other_guest, other_name = evaluator_guest, "evaluator"
            fingerprint = f"cd {state} && sha256sum execution-boundary/*"
        else:
            victim, name, archive = evaluator_guest, "evaluator", eval_archive
            other_guest, other_name = worker_guest, "worker"
            journal = f"{sqlite} -readonly {state}/reports.sqlite"
            fingerprint = ("set -o pipefail; "
                           f'test "$({journal} "PRAGMA quick_check")" = ok && '
                           f'test "$({journal} "SELECT count(DISTINCT invocation) FROM hydra_eval_reports")" = 2 && '
                           f"{journal} .dump | sha256sum")
        unchanged = survivors()
        original = boot_id(victim)
        retained = victim.succeed(fingerprint)
        successor.succeed(rpc(name), f"{verify_command} replay", timeout=timedelta(seconds=120))
        # The saved copy is usable only because neither authority has advanced.
        assert victim.succeed(fingerprint) == retained
        for guest in (worker_guest, evaluator_guest):
            guest.succeed(f"test ! -e {state}/evaluation-launches.log && test ! -e {state}/build-invocations.log")
        victim.crash()
        successor.fail(rpc(name))
        assert survivors() == unchanged

        _, address, _ = endpoints[name]
        stage(spare_guest, archive, address)
        assert boot_id(spare_guest) != original
        assert spare_guest.succeed(fingerprint) == retained
        spare_guest.succeed(f"{arping} -U -c 3 -I eth1 {address}")
        listen(spare_guest, name)
        successor.wait_until_succeeds(rpc(name), timeout=timeout)
        assert survivors() == unchanged
        if role_loss == "builder":
            worker_guest = spare_guest
        else:
            evaluator_guest = spare_guest


def restore_joined_builder(observe, occurrence, checkpoint):
    worker_guest.succeed(f"{observe} release")
    boundary = f"{state}/execution-boundary"
    join = f"{boundary}/{occurrence}.quiescence"
    worker_guest.wait_until_succeeds(f"test -s {join}", timeout=timeout)

    def joined():
        worker_guest.succeed(f"{observe} joined")
        record = json.loads(worker_guest.succeed(f"cat {join}"))
        result, = json.loads(json.loads(record["result"])["report"])
        assert result["drvPath"] == profiles[2]["derivationPath"]
        assert result["outputs"] == {"out": outputs[2]}
        worker_guest.succeed(f"{nix_store} --store local --verify-path {shlex.join(outputs)}")
        assert worker_guest.succeed(f"cat {outputs[2]}") == "built after replacement\n"
        return worker_guest.succeed(f"cd {state} && sha256sum execution-boundary/* worker.json "
                                    "trace-nix detached-identity build-invocations.log")

    retained = joined()
    checkpoint("joined")
    previous = boot_id(worker_guest)
    worker_guest.succeed("sync")
    worker_guest.crash()
    checkpoint("powered-off")

    # Reopen the same disk. Never restore the pre-launch archive over it.
    worker_guest.start()
    worker_guest.wait_for_unit("multi-user.target", timeout=timeout)
    current = boot_id(worker_guest)
    assert previous and current and current != previous
    assert joined() == retained
    worker_guest.succeed(f"ip addr add {execution_ip}/32 dev eth1",
                         f"{arping} -U -c 3 -I eth1 {execution_ip}")
    checkpoint("booted")
    listen(worker_guest, "worker")
    successor.wait_until_succeeds(rpc("worker"), timeout=timeout)
    successor.wait_for_file(f"{state}/settled", timeout=timedelta(seconds=120))
    # Exclude a second launch during recovery before inviting fresh work.
    assert joined() == retained
    worker_guest.succeed(f"test $(wc -l < {state}/build-invocations.log) = 1")
    evaluator_guest.succeed(f"test $(wc -l < {state}/evaluation-launches.log) = 1")
    assert survivors() == unchanged
    successor.succeed(f"touch {state}/verified")


def exercise_listener_loss():
    unit = "hydra-verify"
    mode = "reboot" if builder_reboot else "builder"
    successor.succeed(f"systemd-run --unit={unit} --remain-after-exit --setenv=TMPDIR={state} "
                      f"--setenv=PYTHONPATH={driver_path} {verify} {mode}")
    try:
        successor.wait_for_file(f"{state}/occurrence", timeout=timedelta(seconds=120))
        occurrence = successor.succeed(f"cat {state}/occurrence").strip()
        observe = f"TMPDIR={state} PYTHONPATH={driver_path} {detached} {shlex.quote(occurrence)}"
        worker_guest.succeed(f"{observe} before")
        decision = worker_guest.succeed(f"cat {state}/execution-boundary/{occurrence}.decision")
        assert json.loads(decision) == json.loads(successor.succeed(f"cat {state}/admission.json"))
        listener = live_service(worker_guest, "hydra-worker")
        successor.succeed(rpc("worker"))
        worker_guest.succeed("systemctl kill -s KILL hydra-worker.service")
        successor.wait_until_fails(rpc("worker"), timeout=timeout)

        def checkpoint(cut):
            successor.succeed(f"touch {state}/{cut}")
            successor.wait_for_file(f"{state}/{cut}-checked", timeout=timeout)
            if cut != "reopened":
                successor.fail(rpc("worker"))
            assert survivors() == unchanged

        checkpoint("offline")
        worker_guest.succeed(f"{observe} offline")
        worker_guest.fail(f"test -e {outputs[2]}")
        if builder_reboot:
            with subtest("Reboot the joined builder before the authority can release its grant"):
                restore_joined_builder(observe, occurrence, checkpoint)
        else:
            listen(worker_guest, "worker", "-reopened")
            assert live_service(worker_guest, "hydra-worker-reopened") != listener
            successor.succeed(rpc("worker"))
            checkpoint("reopened")
            worker_guest.succeed(f"{observe} reopened")
            worker_guest.fail(f"test -e {outputs[2]}")
            worker_guest.succeed(f"{observe} release")
        successor.wait_until_succeeds(f"test x$(systemctl show -p SubState --value {unit}) = xexited",
                                      timeout=timedelta(seconds=100))
        successor.succeed(f"test x$(systemctl show -p Result --value {unit}) = xsuccess")
        worker_guest.succeed(f"{observe} joined")
    finally:
        print(successor.succeed(f"journalctl -u {unit}.service --no-pager -n 60"))


with subtest("Replay the exact browser requests and realize a new output"):
    try:
        if role_loss == "builder":
            with subtest("Keep the detached Nix attempt charged across listener loss and retry"):
                exercise_listener_loss()
        else:
            successor.succeed(verify_command, timeout=timedelta(seconds=120))
    finally:
        print(successor.succeed("journalctl -u hydra-gateway.service --no-pager -n 40"))
        print(worker_guest.succeed("journalctl -u 'hydra-worker*.service' --no-pager -n 40"))
        print(evaluator_guest.succeed("journalctl -u hydra-evaluator.service --no-pager -n 40"))
    if split_roles:
        assert survivors() == unchanged
    backup.succeed(owns, "journalctl -u haproxy.service -o cat --no-pager "
                   "| grep -Fx 'status=303 method=POST path=/jobset/fixed-writer/fresh'")
    calls = 2 if builder_reboot else 1
    evaluator_guest.succeed(f"test $(wc -l < {state}/evaluation-launches.log) = {calls}")
    worker_guest.succeed(f"test $(wc -l < {state}/build-invocations.log) = {calls}",
                         f"{nix_store} --store local --verify-path {shlex.join(outputs)}")
    for path, expected in zip(outputs, ["managed build after gateway loss"] * 2 + ["built after replacement"]):
        assert worker_guest.succeed(f"cat {path}").strip() == expected
