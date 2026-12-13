# Run the two-host example on a private test network. Only the identities
# printed by the packaged initializer cross hosts during provisioning.
origin = "http://127.0.0.1:3003"
control_ip = tools["controller"]
worker_ip = tools["producer"]
as_demo = [str(builder["systemdRun"]), "--uid=demo", "--working-directory=/home/demo"]
init = [*as_demo, "--wait", "--quiet", "--pipe", tools["init"]]


def start_role(machine, unit, *command):
    machine.succeed(shlex.join([*as_demo, f"--unit={unit}", *command]))


start_all()
for guest in (controller, producer):
    guest.wait_for_unit("nix-daemon.socket", timeout=timeout)
    candidates = guest.succeed("find /nix/store -maxdepth 1 -name '*-hydra-local-greeting*'").splitlines()
    if candidates:
        assert _worker_invalid(guest, builder, *candidates) == set(candidates)

with subtest("Provision the producer and start the browser UI and scheduler"):
    identity = producer.succeed(shlex.join([*init, "evaluator", state])).strip()
    start_role(producer, "example-evaluator", tools["evaluator"], f"{state}/evaluator.json",
               f"{worker_ip}:{tools['evaluatorPort']}")
    controller.wait_for_open_port(tools["evaluatorPort"], addr=worker_ip, timeout=timeout)
    controller.succeed(shlex.join([*init, "controller", state, worker_ip, identity]))
    start_role(controller, "example-hydra", tools["launcher"], f"{state}/deployment.json")
    detail = curl("hello", "-H", "Accept: application/json")
    controller.wait_until_succeeds(detail, timeout=timeout)

with subtest("Pin the worker to the queue served by the controller"):
    history, scope = controller.wait_until_succeeds(shlex.join([*init, "authority", state]), timeout=timeout).split()
    start_role(controller, "example-authority", tools["worker"], "--serve-named-authority",
               f"{state}/authority.json", f"{control_ip}:{tools['authorityPort']}")
    producer.wait_for_open_port(tools["authorityPort"], addr=control_ip, timeout=timeout)
    producer.succeed(shlex.join([*init, "worker", state, control_ip, history, scope]))
    start_role(producer, "example-worker", tools["worker"], f"{state}/worker.json",
               f"{worker_ip}:{tools['workerPort']}")
    controller.wait_for_open_port(tools["workerPort"], addr=worker_ip, timeout=timeout)

with subtest("The browser trigger evaluates and builds on the producer's own daemon"):
    submit("hello")
    deadline = time.monotonic() + timeout.total_seconds()
    while True:
        run = json.loads(controller.succeed(detail))["latest"]
        if run and run["status"] == "succeeded":
            build, = run["builds"]
            if build["worker"] is not None:
                break
        assert time.monotonic() < deadline, run
        time.sleep(0.5)

    assert run["evaluation"]["status"] == "succeeded", run
    assert build["worker"] == "claimant 19" and build["status"] == "succeeded", build
    assert build["selection"] == {"name": ["greeting"], "output": "out"}, build
    drv, output = build["derivationPath"], build["outputPath"]
    assert output and output == build["reportedPath"], build
    report = json.loads(producer.succeed(query(journal, "SELECT CAST(report AS TEXT) FROM hydra_eval_reports")))
    assert report["attrPath"] == ["greeting"] and report["drvPath"] == drv and report["outputs"] == {"out": output}
    assert _worker_invalid(controller, builder, drv, output) == {drv, output}
    outputs = shlex.join([nix_store, "--store", "daemon", "--query", "--outputs", drv])
    assert producer.succeed(outputs).splitlines() == [output]
    producer.succeed(shlex.join([nix_store, "--store", "daemon", "--verify-path", drv, output]))
    assert producer.succeed(shlex.join(["cat", f"{output}/greeting.txt"])) == "Hello from Hydra!\n"
