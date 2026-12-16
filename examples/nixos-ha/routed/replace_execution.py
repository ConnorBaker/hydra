import json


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
    machine.succeed(f"cd {state} && sha256sum execution-boundary/* reports.sqlite* paths > retained")
    retained = pack("execution-boundary reports.sqlite* evaluation-roots jobs.nix other.nix fresh.nix "
                    "evaluator.json worker.json trace-iets trace-nix paths retained")
    control = pack("gateway.json saved.json trace-psql")
    probe = f"nc -z -w 4 {old_ip} 18094"
    backup.succeed(probe)
    machine.crash()
    backup.fail(probe)

with subtest("Restore the authorized execution directory on an independent host"):
    execution.start()
    execution.wait_for_unit("nix-daemon.socket")
    restore(execution, retained)
    execution.succeed(f"cd {state} && sha256sum -c retained",
                      f"{nix_store} --store local --import < {state}/paths",
                      f"ip addr add {execution_ip}/32 dev eth1")
    execution.fail(f"test -e {outputs[2]}")
    for name, program, port in (("evaluator", evaluator, 20060), ("worker", worker, 20070)):
        execution.succeed(f"systemd-run --unit=hydra-{name} --setenv=TMPDIR={state} --setenv=IETS_CACHE=false "
                          f"{program} {state}/{name}.json {execution_ip}:{port}")
        execution.wait_for_open_port(port, addr=execution_ip, timeout=timeout)

with subtest("Move the gateway endpoint under exclusion and recover the exact browser requests"):
    successor.start()
    successor.wait_for_unit("haproxy.service")
    restore(successor, control)
    successor.succeed(f"mkdir {state}/transactions",
                      f"ip addr add {old_ip}/32 dev eth1",
                      f"ip route replace {browser_ip}/32 dev eth1 src {old_ip}",
                      f"{arping} -U -c 3 -I eth1 {old_ip}",
                      f"systemd-run --unit=hydra-gateway --setenv=TMPDIR={state} {gateway} {state}/gateway.json 18093")
    successor.wait_for_open_port(18093, timeout=timeout)
    try:
        successor.succeed(f"TMPDIR={state} PYTHONPATH={driver_path} {verify}", timeout=timedelta(seconds=120))
    finally:
        print(successor.succeed("journalctl -u hydra-gateway.service --no-pager -n 40"))
        print(execution.succeed("journalctl -u hydra-worker.service -u hydra-evaluator.service --no-pager -n 40"))
    backup.succeed(owns, "journalctl -u haproxy.service -o cat --no-pager "
                   "| grep -Fx 'status=303 method=POST path=/jobset/fixed-writer/fresh'")
    execution.succeed(f"cd {state} && test $(wc -l < evaluation-launches.log) = 1 "
                      "&& test $(wc -l < build-invocations.log) = 1",
                      f"{nix_store} --store local --verify-path {shlex.join(outputs)}")
    for path, expected in zip(outputs, ["managed build after gateway loss"] * 2 + ["built after replacement"]):
        assert execution.succeed(f"cat {path}").strip() == expected
