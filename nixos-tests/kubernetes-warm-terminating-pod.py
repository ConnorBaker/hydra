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


class TerminatingWorker:
    def prepare(self):
        # Install the kubelet delay only for the last activation, at zero
        # replicas. The stock worker image and Service are unchanged.
        spec = {"terminationGracePeriodSeconds": 130, "containers": [
            {"name": "worker", "lifecycle": {"preStop": {"sleep": {"seconds": 100}}}},
        ]}
        patch = {"metadata": {"uid": deployments[1]}, "spec": {"template": {"spec": spec}}}
        kube2.succeed(shlex.join(["k3s", "kubectl", "-n", "hydra", "patch", "deployment/" + names[1],
                                  "--type=strategic", "-p", json.dumps(patch)]), timeout=timeout)

    def check_claim(self):
        check_lost()
        assert lost_claim() == self.claim

    def overlap(self):
        current = {p["metadata"]["uid"]: p for p in pods(1)}
        old = current.pop(self.worker[0])
        assert old["metadata"]["deletionTimestamp"] and old["status"]["phase"] == "Running"
        (container,) = old["status"]["containerStatuses"]
        assert "running" in container["state"] and container["containerID"] == self.worker[1]
        assert old["status"]["podIP"] == self.old_ip and old["spec"]["nodeName"] == worker_nodes[1]
        if not current:
            return None
        ((uid, new),) = current.items()
        assert not new["metadata"].get("deletionTimestamp")
        if not new["spec"].get("nodeName"):
            return None
        assert new["spec"]["nodeName"] == worker_nodes[1]
        status = new.get("status", {})
        containers = status.get("containerStatuses", [])
        if status.get("phase") != "Running" or not containers or not status.get("podIP"):
            return None
        (ready_container,) = containers
        if not ready_container.get("ready") or "running" not in ready_container.get("state", {}):
            return None
        slices = get("endpointslices", "-l", "kubernetes.io/service-name=" + names[1])
        serving = [e["targetRef"]["uid"] for s in slices["items"] for e in (s.get("endpoints") or [])
                   if e["conditions"].get("ready")]
        if serving != [uid]:
            return None
        assert ready_container["containerID"] != self.worker[1] and status["podIP"] != self.old_ip
        return uid, status["podIP"], ready_container["containerID"]

    def contested_turn(self):
        assert self.overlap() == self.successor and admitted_uid(1) == self.worker[0].encode()
        assert daemon_builder() == self.builder
        self.check_claim()
        code, text = kube2.execute(shlex.join([*scaler, "--once"]) + " 2>&1", timeout=timeout)
        # A non-current Deployment lacks a serving identity. If its counts
        # look current, the two selected Pods must fail inventory validation.
        if code == 0:
            rows = [json.loads(line) for line in text.splitlines()]
            assert rows[1] == {"claimant": claimants[1], "name": names[1], "action": "warming"}, rows
        else:
            assert code == 1 and f"hydra-scheduler: warm-pool {names[1]}: expected exactly one worker Pod" in text, text
        assert admitted_uid(1) == self.worker[0].encode()
        probe_claim(self.old_ip, "OBSERVE", "FOUND", phase="ACTIVE")
        probe_claim(self.successor[1], "BIND", "UNAVAILABLE")
        probe_claim(self.successor[1], "START", "UNAVAILABLE")
        assert self.overlap() == self.successor and daemon_builder() == self.builder
        self.check_claim()
        assert sql("SELECT count(*),sum(slot_held) FROM hydra_resource_reserved_grants") == "4|1"
        assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "4"

    def replace(self, worker):
        with subtest("Reconcile two overlapping Pod lifetimes while the original daemon build is charged"):
            self.worker = worker
            self.claim = lost_claim()
            assert self.claim and len(self.claim.splitlines()) == 1
            self.builder = daemon_builder()
            (old,) = pods(1)
            assert old["metadata"]["uid"] == worker[0]
            self.old_ip = old["status"]["podIP"]
            kube2.succeed(shlex.join(["k3s", "kubectl", "-n", "hydra", "delete", "pod",
                                      old["metadata"]["name"], "--wait=false"]), timeout=timeout)
            until(self.overlap)
            self.successor = self.overlap()
            assert self.successor is not None
            self.contested_turn()
            kube2.succeed(f"sleep {grace}", timeout=timeout)
            self.contested_turn()

        # Only the retained claim is known after the Pod disappears.
        until(lambda: ready_pod(1) is not None)
        uid, _, container = self.successor
        assert pod_identity(1) == (uid, container)
        wait_serving(uid, 9)
        assert admitted_uid(1) == worker[0].encode()
        self.check_claim()
        return uid


terminating = TerminatingWorker()
