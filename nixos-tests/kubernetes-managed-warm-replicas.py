
from ipaddress import ip_network


class ManagedGateways:
    publication_id: str

    def publication_route(self):
        # The node's bridge acquires this address when its first Pod starts.
        self.bridge = str(ip_network(get("node/kube2")["spec"]["podCIDR"])[1])
        limit = 4194304
        endpoint = {"receiver": "scheduled-receiver", "host": self.bridge, "port": 18086,
                    "maxBytes": limit, "deadlineMs": 10000}
        if "publicationDirectory" in tools:
            return endpoint | {"journal": {"postgres": service("managed_ro"), "identity": self.publication_id,
                                            "directory": tools["publicationDirectory"]}}
        return endpoint | {"archive": {"host": self.bridge, "port": 18087, "maxBytes": limit}}

    def install(self):
        self.hosts = tools["web"]["hostnames"]
        self.names = [f"{gateway}-{i}" for i in range(len(self.hosts))]
        install_hydra(kube2, "scheduled", {"managedWarmGateway": tools["web"]}, timeout,
                      ["service/" + gateway, *["deployment/" + name for name in self.names]])
        obj = get("service/" + gateway)
        self.service = obj["metadata"]["uid"], obj["spec"]["clusterIP"]
        for name in self.names:
            kubectl("rollout", "status", "deployment/" + name, "--timeout=150s")
        retry(lambda _: self.serving(self.names), timeout=timeout)
        self.live = self.identities()
        assert len({v["ip"] for v in self.live.values()}) == len(self.names)
        for pod in self.live.values():
            fetch = ["exec", pod["name"], "-c", "gateway", "--", tools["curl"], "-fsS"]
            assert json.loads(kubectl(*fetch, "file:///run/hydra/gateway.json")) == {"jobsets": [job], "remote": remote}
            assert "/run/hydra-acknowledgements" not in kubectl(*fetch, "file:///proc/self/mountinfo")
        return self.service[0]

    def identities(self):
        result = {}
        for pod in get("pods", "-l", "app=" + gateway)["items"]:
            meta, status = pod["metadata"], pod["status"]
            if meta.get("deletionTimestamp"):
                continue
            index = int(meta["labels"]["hydra.io/gateway"])
            name = self.names[index]
            assert name not in result and pod["spec"]["nodeName"] == self.hosts[index]
            owner_ref, = meta["ownerReferences"]
            rs = get("replicaset/" + owner_ref["name"])
            parent, = rs["metadata"]["ownerReferences"]
            assert rs["metadata"]["uid"] == owner_ref["uid"] and parent["name"] == name
            assert parent["uid"] == get("deployment/" + name)["metadata"]["uid"]
            volume, = pod["spec"]["volumes"]
            assert volume["secret"]["secretName"] == tools["web"]["secret"]
            containers = status.get("containerStatuses", [])
            assert len(containers) == 2 and all(c["ready"] and c["restartCount"] == 0 for c in containers)
            result[name] = {"name": meta["name"], "uid": meta["uid"], "ip": status["podIP"],
                            "containers": {c["name"]: c["containerID"] for c in containers}}
        return result

    def serving(self, names):
        obj = get("service/" + gateway)
        assert (obj["metadata"]["uid"], obj["spec"]["clusterIP"]) == self.service
        pods = self.identities()
        if set(pods) != set(names):
            return False
        slices = get("endpointslices", "-l", "kubernetes.io/service-name=" + gateway)["items"]
        ready = [(e["targetRef"]["uid"], e["addresses"]) for s in slices for e in s["endpoints"]
                 if e["conditions"].get("ready")]
        return sorted(ready) == sorted((p["uid"], [p["ip"]]) for p in pods.values())

    def unchanged(self):
        assert self.identities() == self.live and self.serving(self.live)
        assert postgres_quorum_ready(kube2) == replication.writer
        replication.check_profiles()

    def before_commit(self):
        # The audit is fixture-only. It observes inserts without allocating or
        # authorizing anything. A network translation must not pass as a Pod.
        admin("source", """
            CREATE TABLE public.gateway_inserts (id bigint, token bytea, peer inet);
            GRANT INSERT ON public.gateway_inserts TO source;
            CREATE FUNCTION public.record_gateway() RETURNS trigger LANGUAGE plpgsql AS $$
            BEGIN
              INSERT INTO public.gateway_inserts VALUES (NEW.invocation, NEW.trigger_id, inet_client_addr());
              RETURN NEW;
            END $$;
            CREATE TRIGGER gateway_insert AFTER INSERT ON hydra_jobset_run_registry.runs
              FOR EACH ROW EXECUTE FUNCTION public.record_gateway()
        """)
        self.unchanged()
        assert trigger_row() == "" and self.inserts() == []
        assert grants("ledger") == grants("managed") == "0"

    def inserts(self):
        return [json.loads(line) for line in admin("source", """
            SELECT json_build_array(id, convert_from(token, 'UTF8'), host(peer))
              FROM public.gateway_inserts ORDER BY id
        """).splitlines()]

    def committed(self, request, run):
        row, = self.inserts()
        assert row[:2] == [run, request["triggerId"]]
        self.original_insert = row
        self.answering, = [name for name, pod in self.live.items() if pod["ip"] == row[2]]
        # Only this one POST has been sent. Require the same proxy to forward
        # the request and a 202, independently of the SQL peer observation.
        for name, pod in self.live.items():
            trace = kubectl("logs", pod["name"], "-c", "proxy")
            count = int(name == self.answering)
            assert trace.count(request["triggerId"]) == count
            assert trace.count("HTTP/1.1 202") == count
        self.unchanged()

    def remove_answering(self):
        self.unchanged()
        lost = self.live.pop(self.answering)
        kubectl("scale", "deployment/" + self.answering, "--current-replicas=1", "--replicas=0")
        kubectl("wait", "--for=delete", "pod/" + lost["name"], "--timeout=90s")
        retry(lambda _: self.serving(self.live), timeout=timeout)
        self.unchanged()
        assert get("deployment/" + self.answering)["spec"]["replicas"] == 0
        assert self.inserts() == [self.original_insert]


replicas = ManagedGateways()
