def survivors():
    # The controller is the only host being replaced. Neither Patroni nor
    # the remote evaluation and execution authorities should turn over.
    assert one(dbs, "primary") == leader and one(dbs, "sync") == synced
    assert query(leader, "SELECT " + sync_sql) == "t"
    ids = []
    for host, units in [
        (worker, ["haproxy", "worker", "nix-serve"]),
        (evaluator, ["evaluator", "nix-serve", "forms"]),
        *((db, ["patroni", "etcd"]) for db in dbs.values()),
    ]:
        ids.append(host.succeed("cat /proc/sys/kernel/random/boot_id"))
        for service in units:
            uid = host.succeed(f"systemctl is-active --quiet {service} && systemctl show -P InvocationID {service}")
            assert len(uid.strip()) == 32
            ids.append(uid)
    for name in dbs:
        ids.append(query(name, "SELECT system_identifier, timeline_id, pg_postmaster_start_time(), pg_is_in_recovery() "
                         "FROM pg_control_system(), pg_control_checkpoint()"))
    return ids


def protected_files(host):
    return host.succeed(f"sha256sum {state}/gateway.json {manifest_path} && stat -c %i {manifest_path} {original_pin}")


def verify_volume(label, evidence):
    _, dependency, output = artifacts[label]
    pin = f"{roots}/native-publication-81-{evidence[0]}-0-0.root-0"
    assert controller.succeed(f"stat -c %i {pin}") == evidence[4]
    assert closure(controller, destination, output) == evidence[2]
    controller.succeed(shlex.join(store + ["--verify-path", output, dependency]))
    assert controller.succeed(shlex.join(store + ["--query", "--roots", output])).splitlines() == [
        f"{pin} -> {output}"
    ]


def unreconciled():
    spare.succeed("test $(systemctl show -P ActiveState hydra-reconciler) = inactive")
    assert snapshot(leader, 1) == saved and protected_files(spare) == files
    assert survivors() == unchanged
    for paths in artifacts.values():
        assert invalid(spare, *paths) == set(paths)
    assert not primary.booted


with subtest("Power off the application host after both standbys applied the retained result"):
    key = f"native-publication-81-{first[0]}-0-0"
    original_pin = f"{roots}/{key}.root-0"
    manifest_path = f"{roots}/{key}.json"
    store = [nix_store, "--store", destination]
    files = protected_files(primary)
    cut = query(leader, "SELECT pg_current_wal_flush_lsn()")
    for name in (synced, other):
        until(name, f"pg_is_in_recovery() AND pg_last_wal_replay_lsn() >= '{cut}'")
        assert snapshot(name, 1) == saved
    unchanged = survivors()
    assert not spare.booted and live() == lifetimes
    primary.succeed("sync")
    started = time.monotonic()
    primary.crash()
    assert not primary.booted and primary.process is not None and primary.process.poll() is not None
    status, code = evaluator.execute(f"{tools['curl']} -s --max-time 6 -o /dev/null -w '%{{http_code}}' {browser}/jobset/demo/original")
    assert status in (7, 28) and code.strip() == "000", (status, code)
    assert not spare.booted and survivors() == unchanged and snapshot(leader, 1) == saved

with subtest("Move only the original receiver disk to the cold host and collect before starting the gateway listener and reconciler"):
    # The launcher reuses an existing empty0.qcow2. Never copy the former
    # system disk or start the replacement before the old process has exited.
    old_image = primary.state_dir / "empty0.qcow2"
    new_image = spare.state_dir / "empty0.qcow2"
    assert old_image.is_file() and not old_image.is_symlink() and not new_image.exists()
    original = old_image.stat()
    old_image.rename(new_image)
    moved = new_image.stat()
    assert not old_image.exists() and (moved.st_dev, moved.st_ino) == (original.st_dev, original.st_ino)
    spare.start()
    spare.wait_for_unit("multi-user.target", timeout=timeout)
    spare.wait_for_unit("nix-daemon.socket", timeout=timeout)
    assert spare.succeed("cat /proc/sys/kernel/random/boot_id") != lifetimes[0]
    assert mount_volume(spare) == volume
    controller = spare
    spare.succeed("test $(systemctl show -P ActiveState listener) = inactive")
    unreconciled()
    spare.succeed(shlex.join(store + ["--gc"]))
    verify_volume("original", first)
    unreconciled()

with subtest("Observe the original result and replay the same form without staging or reconciliation"):
    trust(spare, [output_key])
    bind_application(spare)
    clients(leader)
    spare.succeed("systemctl start listener")
    spare.wait_for_open_port(18090, timeout=timeout)
    evaluator.wait_until_succeeds(detail("original") + " >/dev/null", timeout=timeout)
    signal("retry")
    assert response("retried") == registration["runId"]
    print(f"Cold application replacement replayed run {registration['runId']} through {browser} "
          f"after {time.monotonic() - started:.2f}s")
    assert check(saved, "original", token, registration) == first
    unreconciled()

    # Leave the closure, links and original manifest bytes intact. Hide just
    # the manifest from the listener. A successful ledger row cannot replace it.
    spare.succeed(f"touch /run/empty-manifest && mount --bind /run/empty-manifest {manifest_path}")
    try:
        hidden = json.loads(evaluator.succeed(detail("original")))["latest"]
        assert hidden["id"] == registration["runId"] and hidden["status"] == "succeeded"
        build, = hidden["builds"]
        assert build["status"] == "succeeded" and build["derivationPath"] == artifacts["original"][0]
        assert build["publication"]["destination"] == "verified" and not build["publication"]["retained"]
        assert build.get("outputPath") is None and snapshot(leader, 1) == saved
        verify_volume("original", first)
    finally:
        spare.succeed(f"umount {manifest_path}")
    assert check(saved, "original", token, registration) == first
    unreconciled()

with subtest("Stage only the fresh derivation and run the replacement reconciler"):
    fresh_drv = artifacts["fresh"][0]
    spare.succeed(shlex.join([nix, "copy", "--derivation", "--from", inputs, "--to", "local",
                              "--option", "extra-trusted-public-keys", input_key, fresh_drv]), timeout=timeout)
    cold("fresh")
    assert invalid(spare, *artifacts["original"]) == set(artifacts["original"])
    signal("submit-fresh")
    new_token, invocation = response("accepted")
    assert new_token != token and invocation != registration["runId"]
    fresh = receipt("fresh", new_token)
    assert fresh["runId"] == invocation
    spare.succeed("systemctl start hydra-reconciler")
    complete = settled(leader, "fresh", 2)
    assert all(old[0] in group for old, group in zip(saved, complete, strict=True))
    second = check(complete, "fresh", new_token, fresh)
    assert second[0] != first[0] and survivors() == unchanged
    print(f"Replacement verified fresh invocation {invocation}, request {second[0]}, "
          f"after {time.monotonic() - started:.2f}s")
    replacement = live()
    assert all(old != new for old, new in zip(lifetimes[:5], replacement[:5], strict=True))
    spare.succeed(shlex.join(store + ["--gc"]))
    verify_volume("original", first)
    verify_volume("fresh", second)
    # The same client repeats both requests on the replacement.
    signal("rejoined")
    assert response("replayed") == [registration["runId"], invocation]
    assert check(complete, "original", token, registration) == first
    assert check(complete, "fresh", new_token, fresh) == second
    assert snapshot(leader, 2) == complete and live() == replacement
    assert not primary.booted
