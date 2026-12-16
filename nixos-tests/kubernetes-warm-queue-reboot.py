"""Lose the single queue host while the first worker is inside the gated build."""


def recover_queue(token, output):
    global queue_host
    boot_id = "cat /proc/sys/kernel/random/boot_id"
    paths = [queue_file, pool_file, "/run/gateway.json", "/run/authority-0.json", "/run/authority-1.json"]

    def databases():
        # A missing file must not become an empty history through SQLite open.
        def dump(path):
            command = [tools["sqlite"], "-batch", "-bail", "-ifexists", "-cmd", ".timeout 5000", path]
            assert queue_host.succeed(shlex.join([*command, "PRAGMA integrity_check"])).strip() == "ok"
            return queue_host.succeed(shlex.join([*command, ".dump"]))

        return dump(registrations), dump(ledger)

    def external_work():
        # Query both worker hosts directly while the queue host is down.
        operators = [guest.succeed(boot_id + " && systemctl is-active scheduled-evaluator && "
                                   "systemctl show -p InvocationID --value scheduled-evaluator") for guest in hosts]
        assert primary.succeed(f"cat {gates}/started") == "job\n"
        standby.succeed(f"test ! -s {gates}/started")
        env, = primary.succeed(f"grep -slzxF {quote('out=' + output)} /proc/[0-9]*/environ || :").splitlines()
        stat = primary.succeed("cat " + env.removesuffix("environ") + "stat")
        # Field 22 is the start tick after the parenthesized command name.
        process = stat.split()[0], stat.rsplit(")", 1)[1].split()[19]
        return operators, process, [journal(i, ".dump") for i in range(2)]

    with subtest("Crash the only queue writer host with one claimed build and one open journal"):
        check_routes()
        open_first()
        expect(0, "pending|1|claimed")
        before = snapshot()
        retained = databases()
        running = external_work()
        # Only the transient configuration comes back from the driver.
        settings = {path: json.loads(queue_host.succeed("cat " + path)) for path in paths}
        old_boot = queue_host.succeed(boot_id).strip()
        assert old_boot and queue_host.booted
        queue_host.crash()
        assert not queue_host.booted
        assert external_work() == running

    with subtest("Check the retained queue and registration disk before restarting Hydra"):
        if relocate_queue is None:
            queue_host.start()
        else:
            queue_host = relocate_queue(queue_host)
        queue_host.wait_for_unit("multi-user.target", timeout=timeout)
        current = queue_host.succeed(boot_id).strip()
        assert current and current != old_boot
        for path in paths:
            queue_host.succeed("test ! -e " + path)
        assert databases() == retained
        assert external_work() == running
        queue_host.wait_for_unit("k3s.service", timeout=timeout)
        queue_host.wait_until_succeeds(
            f"k3s kubectl wait --for=jsonpath={{.status.nodeInfo.bootID}}={current} node/{queue_host.name} --timeout=5s",
            timeout=timeout,
        )
        live_nodes = " ".join("node/" + guest.name for guest in (*hosts, queue_host))
        queue_host.wait_until_succeeds(f"k3s kubectl wait --for=condition=Ready {live_nodes} --timeout=5s", timeout=timeout)
        assert [get("service/" + name)["spec"]["clusterIP"] for name in names] == services
        for path, settings_for_role in settings.items():
            config(path, settings_for_role)
        assert json.loads(queue_host.succeed(shlex.join([tools["scheduler"], "named-pins", queue_file]))) == pins
        for i in range(2):
            number = tools["authorityPort"] + i
            queue_host.succeed(shlex.join(["systemd-run", f"--unit=restored-authority-{i}", "--service-type=exec",
                                      tools["authority"], "--serve-named-authority", f"/run/authority-{i}.json",
                                      f"0.0.0.0:{number}"]))
            queue_host.wait_for_open_port(number, timeout=timeout)

        def rebound():
            slices = get("endpointslices", "-l", "kubernetes.io/service-name=" + names[0])
            endpoints = [endpoint["targetRef"]["uid"] for item in slices["items"]
                         for endpoint in (item.get("endpoints") or []) if endpoint["conditions"].get("ready")]
            return ready(0) and endpoints == [baseline[0]]

        until(rebound)
        check_routes()
        queue_host.wait_for_open_port(port, addr=services[0], timeout=timeout)
        queue_host.succeed("systemctl start scheduled-web")
        queue_host.wait_until_succeeds(curl("first", "-H", "Accept: application/json"), timeout=timeout)

    with subtest("Replay the original browser token through a fresh gateway and reconciler"):
        submit("first", token)
        once()
        once("execute-realizations")
        assert snapshot() == before
        open_first()
        expect(0, "pending|1|claimed")
        check_routes()
        assert external_work() == running
