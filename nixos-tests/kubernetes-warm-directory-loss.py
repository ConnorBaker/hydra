

def sweep_with_loss():
    # The consumer joins all rows before failing the pass. Only the lost
    # dispatch may fail, even when the same sweep advances A's fresh work.
    command = shlex.join([tools["scheduler"], "execute-realizations", queue_file, "--once"])
    errors = kube2.fail(command + " 2>&1", timeout=timeout)
    anchor = f"{2**63 + 3}:0:{placements[3][1]['operation']}"
    failures = [line for line in errors.splitlines() if "held realization" in line]
    assert failures == [f"hydra-scheduler: held realization {anchor}: worker could not recover realization binding"], errors
    assert "the realization pass had unavailable observations" in errors, errors
    check_lost()


with subtest("Refreshing a lost worker after claim preserves the original charge"):
    launch(3)
    original_descriptor = lost_descriptor()
    assert original_descriptor
    finish(0)
    assert identity(1) == returned
    check_lost()
    # Keep B's FIFO closed. Losing the Pod cannot prove its daemon stopped.
    if terminating is None:
        successor_uid, _ = replace_standby(returned[0], 9)
    else:
        successor_uid = terminating.replace(returned)
    check_lost()
    kube2.succeed(shlex.join(["systemd-run", "--unit=scaler-successor", *scaler]))
    until(lambda: ready(1))
    successor = identity(1)
    assert successor[0] == successor_uid and successor[1] != returned[1]
    kube2.wait_for_open_port(port, addr=services[1], timeout=timeout)
    sweep_with_loss()


with subtest("A completes fresh work while B's replacement refuses the old binding"):
    assert identity(0) == baseline
    observe(0, 1, baseline[0])
    observe(1, 9, successor_uid)
    admit(4)
    sweep_with_loss()
    kube1.wait_until_succeeds(f"grep -Fx fresh {gates}/started", timeout=timeout)
    expect(4, "pending|1|claimed")
    kube1.succeed(f"printf 'release\\n' > {gates}/fresh", timeout=timeout)

    def fresh_settled():
        sweep_with_loss()
        return state(4).endswith("|succeeded|0|retired-claimed")

    until(fresh_settled)
    expect(4, "succeeded|0|retired-claimed")
    kube1.succeed(shlex.join([tools["nixStore"], "--store", "daemon", "--verify-path", outputs[4]]))
    assert kube1.succeed("cat " + quote(outputs[4])) == "fresh\n"
    kube3.fail("test -e " + quote(outputs[4]))
    assert kube1.succeed(f"cat {gates}/started").splitlines() == ["base", "fresh"]
    assert sql("SELECT count(*), sum(slot_held) FROM hydra_resource_reserved_grants") == "5|1"
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "5"
    assert identity(0) == baseline and identity(1) == successor
    check_lost()
    if terminating is not None:
        terminating.check_claim()
