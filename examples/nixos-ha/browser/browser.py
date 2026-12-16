with subtest("Retry identical form bytes through the surviving Perl frontend"):
    assert caller.succeed(post).strip().splitlines()[-1] == f"303 {url}"
    page = caller.succeed(shlex.join([*html, "-f", url]))
    assert f"This request was already registered as run {original['invocation']}." in page, page
    assert records() == [original]
    paths = completed(original["invocation"])


if execution_recovery:
    with subtest("Replay through the same VIP while the evaluator and worker guest is off"):
        settled(1)
        before = evaluation_history([original])
        boot = "cat /proc/sys/kernel/random/boot_id"
        previous = worker.succeed(boot).strip()
        worker.succeed("sync")
        worker.crash()
        # Span two 2s health intervals before the retry. Do not follow the
        # redirect into a live journal observation until the guest returns.
        second.succeed("sleep 6")
        second.succeed(owns)
        assert caller.succeed(post).strip().splitlines()[-1] == f"303 {url}"
        assert records() == [original]
        settled(1)

    with subtest("Boot the retained execution disk without provisioning either fleet unit"):
        worker.start()
        worker.wait_for_unit("multi-user.target", timeout=timeout)
        current = worker.succeed(boot).strip()
        assert current and previous and current != previous
        for role, port in (("evaluator", 18060), ("worker", 18070)):
            worker.wait_for_unit(f"hydra-fleet-{role}.service", timeout=timeout)
            controller.wait_for_open_port(port, addr=worker_ip, timeout=timeout)
        assert evaluation_history([original]) == before
        worker.succeed(f"nix-store --store daemon --verify-path {shlex.quote(paths[1])}")
        page = caller.succeed(shlex.join([*html, "-f", url]))
        assert f"This request was already registered as run {original['invocation']}." in page, page
        assert records() == [original]


with subtest("A new form creates a second run on the same remote worker"):
    fresh_token, fresh_post = form()
    assert fresh_token != token
    assert caller.succeed(fresh_post).strip().splitlines()[-1] == f"303 {url}"
    retained, fresh = records()
    assert retained == original and fresh["invocation"] > retained["invocation"]
    verify(fresh, fresh_token)
    assert completed(fresh["invocation"]) == paths
    assert records() == [original, fresh]
    if execution_recovery:
        settled(2)
        after = evaluation_history([original, fresh])
        for previous_rows, rows in zip(before, after, strict=True):
            assert rows[:len(previous_rows)] == previous_rows
