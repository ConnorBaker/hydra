"""Deliver a stock zero-replica request after another scaler has readmitted its target."""

import base64


def scaler_epoch():
    rows = sql("SELECT claimant,epoch FROM hydra_resource_worker_scaler ORDER BY claimant").splitlines()
    epoch = int(rows[0].split("|")[1])
    assert epoch > 0 and rows == [f"{key}|{epoch}" for key in ("", *claimants)], rows
    return epoch


def standby_deployment():
    dep = get("deployment/" + names[1])
    assert dep["metadata"]["uid"] == deployments[1] and dep["spec"]["replicas"] == 1
    return dep


class DelayedDownscale:
    revision = "hydra.io/scale-revision"

    def __init__(self, worker):
        self.worker = worker
        delayed_pool = json.loads(kube2.succeed("cat " + pool_file))
        assert delayed_pool["kubernetes"]["k3s"] == tools["k3s"]
        delayed_pool["kubernetes"]["k3s"] = tools["delayScale"]
        config("/run/delayed-pool.json", delayed_pool)
        kube2.succeed(shlex.join(["systemd-run", "--unit=scaler-delayed", *scaler[:-1], "/run/delayed-pool.json"]))
        kube2.wait_until_succeeds("test -s /run/zero.args", timeout=timeout)
        self.epoch = scaler_epoch()
        assert admitted_uid(1) is None and pod_identity(1) == worker
        kube2.succeed("systemctl kill --signal=KILL scaler-delayed.service")
        kube2.wait_until_succeeds("systemctl is-failed --quiet scaler-delayed.service", timeout=timeout)
        raw = base64.b64decode(kube2.succeed("cat /run/zero.args").strip(), validate=True)
        args = raw.decode().split("\0")
        assert args[0] == "kubectl" and args[6:10] == ["patch", "deployment/" + names[1], "--type=merge", "-p"]
        assert args[11:] == ["-o", "json", ""]
        patch = json.loads(args[10])
        self.before = standby_deployment()
        meta = self.before["metadata"]
        assert patch["spec"] == {"replicas": 0}
        assert patch["metadata"]["uid"] == meta["uid"]
        assert patch["metadata"]["resourceVersion"] == meta["resourceVersion"]
        self.zero_revision = patch["metadata"]["labels"][self.revision]
        assert self.zero_revision != meta["labels"][self.revision]
        self.command = shlex.join([tools["k3s"], *args[:-1]])

    def reopen(self):
        # The new grant alone cannot invalidate an earlier Kubernetes write.
        assert admitted_uid(1) is None and pod_identity(1) == self.worker
        preview = json.loads(kube2.succeed(self.command + " --dry-run=server", timeout=timeout))
        assert preview["spec"]["replicas"] == 0 and preview["metadata"]["uid"] == deployments[1]
        assert preview["metadata"]["labels"][self.revision] == self.zero_revision
        assert standby_deployment()["metadata"]["resourceVersion"] == self.before["metadata"]["resourceVersion"]
        assert scaler_epoch() == self.epoch
        kube2.succeed(shlex.join(["systemd-run", "--unit=scaler-drain", *scaler]))
        until(lambda: ready(1))
        assert identity(1) == self.worker and scaler_epoch() == self.epoch + 1
        self.fenced = standby_deployment()
        meta = self.fenced["metadata"]
        assert self.fenced["spec"] == self.before["spec"]
        assert meta["resourceVersion"] != self.before["metadata"]["resourceVersion"]
        assert meta["labels"][self.revision] not in (self.zero_revision, self.before["metadata"]["labels"][self.revision])
        expect(2, "pending|1|")

    def deliver(self):
        expect(2, "pending|1|claimed")
        error = kube2.fail(self.command + " 2>&1", timeout=timeout)
        assert "Error from server (Conflict)" in error and names[1] in error, error
        # A healthy turn after grace distinguishes protected demand from a
        # stalled scaler. A Deployment update without a Pod loss also fails.
        kube2.succeed(f"sleep {grace}", timeout=timeout)
        count = len(drain_actions())
        until(lambda: "running" in drain_actions()[count:])
        assert set(drain_actions()) == {"activated", "running"}
        after = standby_deployment()
        assert after["metadata"]["generation"] == self.fenced["metadata"]["generation"]
        assert after["metadata"]["labels"][self.revision] == self.fenced["metadata"]["labels"][self.revision]
        assert scaler_epoch() == self.epoch + 1 and identity(1) == self.worker
        expect(2, "pending|1|claimed")
        assert kube3.succeed(f"cat {gates}/started").splitlines() == ["burst", "reuse"]
        kube3.fail("test -e " + quote(outputs[2]))
