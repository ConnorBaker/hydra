
class SuccessorGateways(ManagedGateways):
    def install(self):
        # Isolate writer loss from ingress loss, whichever database Pod won.
        if replication.writer[1] == "kube5":
            tools["web"]["hostnames"][1] = "kube4"
        assert replication.writer[1] not in tools["web"]["hostnames"]
        return super().install()

    def ready(self):
        retry(lambda _: len(get("pods", "-l", "app=" + gateway)["items"]) == len(self.names), timeout=timeout)
        kubectl("wait", "--for=condition=Ready", "pods", "-l", "app=" + gateway, "--timeout=120s")
        retry(lambda _: self.serving(self.names), timeout=timeout)

    def replace_peer(self):
        # Replace the peer before the archive bridge pins its clients. When the
        # answering Deployment scales to zero, only this new Pod will serve.
        name, = set(self.live) - {self.answering}
        old = self.live[name]
        deployment = "deployment/" + name
        uid = get(deployment)["metadata"]["uid"]
        kubectl("delete", "pod/" + old["name"], "--timeout=90s")
        kubectl("rollout", "status", deployment, "--timeout=150s")
        self.ready()
        current = self.identities()
        assert get(deployment)["metadata"]["uid"] == uid and current[name]["uid"] != old["uid"]
        assert current[self.answering] == self.live[self.answering]
        assert current[name]["ip"] != current[self.answering]["ip"]
        self.live = current
        self.unchanged()
        direct = url.replace(web_ip, current[name]["ip"])
        assert http("/trigger", saved(), 202, base=direct) == response | {"replayed": True}
        assert self.inserts() == [self.original_insert]


class WriterLossTransfer(AdvertisedTransfer):
    def stage(self):
        super().stage()
        # The scheduler is one-shot. Keep the local input valid but hide its
        # signed metadata again before any visit to the successor writer.
        info = quote(f"{state}/cache/{narinfo(self.input)}")
        origin.succeed(f"mv {info} {state}/removed")
        with subtest("Cut power to the current writer before any launch, keeping both gateways"):
            replicas.unchanged()
            before = replication.writer
            service_uid = get("service/hydra-db-rw")["metadata"]["uid"]
            intake = lifecycle.check(actor, 1, actor, True)
            history = replication.snapshots(self)
            former = replication.members[before[1]]
            process = former.process
            assert former.booted and process is not None and process.poll() is None
            former.crash()
            assert former.process is process and not former.booted and process.poll() is not None
            replication.writer = postgres_recover(kube2, before)
            assert replication.writer[1] in replication.members and not former.booted
            replication.check_profiles()
            replicas.ready()
            assert replicas.identities() == replicas.live
            assert http("/trigger", saved(), 202) == response | {"replayed": True}
            http("/trigger", intent | {"force": False}, 409)
            assert replicas.inserts() == [replicas.original_insert]
            assert replication.snapshots(self) == history
            assert lifecycle.check(actor, 1, actor, True) == intake
            assert former.process is process and not former.booted
            assert postgres_writer(kube2) == replication.writer

        with subtest("Require the former writer to replay both receipts and refuse a direct insert"):
            former.start()
            former.wait_for_unit("k3s.service", timeout=timedelta(seconds=120))
            postgres_rejoin(kube2, before, replication.writer)
            assert get("service/hydra-db-rw")["metadata"]["uid"] == service_uid
            replicas.unchanged()
            assert replication.snapshots(self) == history

        with subtest("Replace the peer Pod behind the original Service without starting work"):
            replicas.replace_peer()
            assert replication.snapshots(self) == history
            assert lifecycle.check(actor, 1, actor, True) == intake
            self.blocked(narinfo(self.input), [self.urls[1]])
            assert lifecycle.check(actor, 1, actor, True) == intake
            assert kube1.succeed("cat " + quote(self.input)) == "managed scheduled result\n"
            origin.succeed(f"mv {state}/removed {info}")


replicas = SuccessorGateways()
transfer = WriterLossTransfer()
