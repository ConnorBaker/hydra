# Only worker-host loss. The listener stops before the detached Nix action
# finishes, so its local join is durable but has not yet released the slot.
def unaffected():
    return cohort(), [active(app, "hydra-reconciler") for app in apps]


def execution_starts(watched, expected):
    # PID 1 emits SD_MESSAGE_UNIT_STARTED for short-lived units too.
    cmd = ["journalctl", "-b", "-q", "-o", "json", "--output-fields=UNIT", "_PID=1",
           "MESSAGE_ID=39f53479d3a045ac8e11786248231fbf", *["UNIT=" + name for name in watched]]
    starts = [json.loads(line)["UNIT"] for line in worker.succeed(shlex.join(cmd)).splitlines()]
    assert sorted(starts) == sorted(expected), starts


def recovered_worker():
    drv, dependency, output = artifacts["original"]
    prefix = f"{boundary}/{occurrence}"
    assert worker.succeed(f"cat {prefix}.decision") == original[3]
    quiet = json.loads(worker.succeed(f"cat {prefix}.quiescence"))
    assert quiet["version"] == 2 and quiet["scope"] == scope and quiet["admission"] == original[3].strip()
    result, = json.loads(json.loads(quiet["result"])["report"])
    assert result["drvPath"] == drv and result["outputs"] == {"out": output}
    worker.succeed(f"{nix_store} --store local --verify-path {output} {dependency}")
    assert worker.succeed(f"cat {output}") == f"original with {dependency}\n"
    assert worker.succeed(f"cat {dependency}") == "original"
    return worker.succeed(f"sha256sum /etc/hydra-managed/worker.json {boundary}/boundary.json "
                          f"{boundary}/ledger.json {prefix}.decision {prefix}.quiescence")


def still_cold():
    assert invalid(worker, artifacts["fresh"]) == set(artifacts["fresh"])
    for path in artifacts["fresh"]:
        worker.succeed(f"test ! -e {path} && test ! -L {path}")


def reboot_joined_worker():
    rpc = f"timeout 5 bash -c 'exec 3<>/dev/tcp/{addresses['worker']}/20070'"
    peers = unaffected()

    def checkpoint():
        # A guest command against a stopped worker can boot it.
        for app in apps:
            app.fail(rpc)
        assert unaffected() == peers and active(evaluator, "forms") == form_client
        assert snapshot(1) == initial and reports() == original[1] and joined_history(original[1]) == first_join
        assert query(leader, "SELECT count(*) FROM public.releases") == "0"

    with subtest("Stop the listener and retain the detached action until its local join"):
        for app in apps:
            app.succeed(rpc)
        old = active(worker, worker_service, "haproxy")
        assert old[0] == original[2][0]
        trust = worker.succeed("cat /run/retained-trust.conf")
        worker.succeed(f"systemctl stop {worker_service}")
        checkpoint()
        assert held() == original
        worker.succeed("touch /run/release-output")
        worker.wait_until_succeeds(f"test -s {boundary}/{occurrence}.quiescence", timeout=timeout)
        retained = recovered_worker()
        still_cold()
        checkpoint()
        execution_starts(units, units)
        worker.succeed("sync")

    with subtest("Power off only the joined builder and replay the lost response through the same browser"):
        cut_started = time.monotonic()
        worker.crash()
        assert not worker.booted and worker.process is not None and worker.process.poll() is not None
        signal("retry")
        assert response("retried") == registered["invocation"]
        first.wait_until_succeeds(redirect + " | wc -l | grep -x 2", timeout=timeout)
        second.fail(redirect)
        replay = receipt("original", token)
        assert replay["runId"] == registered["invocation"]
        receipt("original", token | {"force": True}, conflict=True)
        checkpoint()
        assert not worker.booted and worker.process is not None and worker.process.poll() is not None
        print(f"Original form recovered with builder offline after {time.monotonic() - cut_started:.2f}s")

    with subtest("Verify the retained join and exact outstanding charge before starting the original service"):
        worker.start()
        worker.wait_for_unit("multi-user.target", timeout=timeout)
        worker.wait_for_unit("nix-daemon.socket", timeout=timeout)
        worker.succeed(shlex.join(["printf", "%s", trust]) + " > /run/retained-trust.conf")
        assert worker.succeed("cat /run/retained-trust.conf") == trust
        worker.fail(f"systemctl is-active --quiet {worker_service}")
        check_proxy(worker, addresses["worker"])
        assert active(worker, "haproxy")[0] != old[0]
        assert recovered_worker() == retained
        still_cold()
        assert receipt("original", token) == replay
        execution_starts(units, [])
        checkpoint()
        worker.succeed(f"systemctl start {worker_service}")
        for app in apps:
            app.wait_until_succeeds(rpc, timeout=timeout)
        assert all(a != b for a, b in zip(active(worker, worker_service, "haproxy"), old, strict=True))
        print(f"Reopened worker RPC after {time.monotonic() - cut_started:.2f}s")
    return retained, peers, replay
