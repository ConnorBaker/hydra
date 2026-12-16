

def check_busy():
    check_lost()
    assert lost_claim() == charged and identity(1) == returned
    assert daemon_builder() == builder
    probe_claim(services[1], "OBSERVE", "FOUND", phase="ACTIVE")


with subtest("Drain B during its build and keep the original claim across the idle grace period"):
    launch(3)
    original_descriptor = lost_descriptor()
    charged = lost_claim()
    assert charged and len(charged.splitlines()) == 1
    builder = daemon_builder()
    check_busy()
    kube2.succeed(f"systemctl stop {observer}.timer {observer}.service")
    active = observe(1, 8, returned[0])
    started = monotonic()
    run_directory("drain", active)
    retiring_b = observe(1, 9, returned[0], draining=True)
    for delay in (0, grace):
        if delay:
            kube2.succeed(f"sleep {delay}", timeout=timeout)
        kube2.succeed(shlex.join([*scaler, "--once"]), timeout=timeout)
        check_busy()
        refresh(1, {"status": "disabled"})
        observe(1, 9, returned[0], draining=True)


with subtest("Settle the exact dispatch before withdrawing its still reachable route"):
    # Withdrawal only edits eligibility. The operator checks settlement first.
    # This fixed FIFO builder uses trustDirectSuccess, not a managed join record.
    finish(3)
    boot, daemon_info, pid, ticks = builder
    assert kube3.succeed("cat /proc/sys/kernel/random/boot_id").strip() == boot
    assert kube3.succeed("systemctl show nix-daemon.service -P InvocationID").strip() == daemon_info["InvocationID"]
    kube3.succeed(f"test ! -e /proc/{pid}/stat || test $(awk '{{print $22}}' /proc/{pid}/stat) != {ticks}")
    key, held_slot, resource, units, phase = charged.rsplit("|", 4)
    assert (held_slot, units, phase) == ("1", "1", "claimed")
    retired = f"{key}|0|{resource}|1|retired-claimed"
    assert lost_claim() == retired and identity(1) == returned
    run_directory("withdraw", retiring_b)
    observe(1, 10)
    print(f"Worker B withdrawn after {monotonic() - started:.2f}s from drain")


def withdrawn():
    refresh(1, {"status": "disabled"})
    observe(1, 10)
    observe(0, 1, baseline[0])
    assert identity(0) == baseline and lost_claim() == retired
    assert kube3.succeed(f"cat {gates}/started").splitlines() == ["burst", "reuse", "lost"]


with subtest("Neither stale registration nor a ready Pod can re-enroll the withdrawn role"):
    for saved in (active, retiring_b):
        stale = shlex.join([tools["scheduler"], "directory", queue_file, "register",
                            saved, returned[0], services[1], str(port)])
        assert "stale or inconsistent directory observation" in kube2.fail(stale + " 2>&1", timeout=timeout)
        withdrawn()
    enroll(4)
    once()
    expect(0, "pending|1|claimed")
    assert sql("SELECT count(*) FROM hydra_resource_reserved_grants") == "4"
    assert identity(1) == returned
    kube2.wait_for_open_port(port, addr=services[1], timeout=timeout)
    withdrawn()


with subtest("Replace the scaler, contract B and run the deferred work once on A"):
    kube2.succeed(shlex.join(["systemd-run", "--unit=scaler-withdrawn", *scaler]))
    until(standby_absent)
    withdrawn()
    finish(0)
    once()
    expect(4, "pending|1|")
    launch(4)
    release(4, outputs[4])
    kube3.fail("test -e " + quote(outputs[4]))
    assert kube1.succeed(f"cat {gates}/started").splitlines() == ["base", "fresh"]
    assert sql("SELECT count(*), sum(slot_held) FROM hydra_resource_reserved_grants") == "5|0"
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "5"
    assert standby_absent()
    withdrawn()
    print(f"Fresh work completed on A after {monotonic() - started:.2f}s from drain")
