
class ManagedHost:
    """One production reconciler turn per observation under exclusive operator custody."""

    def provision(self):
        staging = transfer
        assert isinstance(staging, AdvertisedTransfer)
        plan = tools["setupTemplate"]
        plan["host"] = evaluation_ip
        plan["rule"]["authority"] = authority
        for name in dbs:
            plan[name] = service(name)
        setup_file = settings + "/setup.json"
        pins_file = state + "/installed.json"
        site_file = settings + "/site.json"
        write(kube2, setup_file, plan)
        command = shlex.join([tools["setup"], setup_file])
        installed = json.loads(kube2.succeed(command, timeout=timeout))
        write(kube2, pins_file, installed)
        assert "expected three distinct fresh" in kube2.fail(command + " 2>&1", timeout=timeout)
        if "publicationDirectory" in tools:
            target = settings + "/publication-service.json"
            write(kube2, target, service("managed"))
            provision = [tools["issuer"], "--provision-publication", target]
            replicas.publication_id = kube2.succeed(shlex.join(provision), timeout=timeout).strip()
            assert len(replicas.publication_id) == 36
        self.nonce = secrets.token_hex(32)
        site = {"source": source, "cache": staging.cache, "builderService": route, "system": tools["system"],
                "execution": tools["directory"] + "/execution", "unit": unit, "journal": state + "/journal",
                "installation": self.nonce, "systemctl": tools["systemctl"], "ss": tools["hostProbe"],
                "psql": tools["psql"], "iets": tools["iets"], "namedPublication": replicas.publication_route(),
                "profiles": dict.fromkeys(["gateway", "scheduler", "worker", "reconciler", "host"], tools["profile"])}
        write(kube2, site_file, site)
        render = [tools["jq"], "-esf", tools["renderer"], setup_file, pins_file, site_file]
        self.roles = json.loads(kube2.succeed(shlex.join(render)))
        return installed["managedWarmQueue"]

    def role(self, key, expected):
        assert self.roles[key] == expected, key
        return self.roles[key]

    def command(self, *args):
        return kube1.succeed(shlex.join([tools["scheduler"], *args]), timeout=timeout).strip()

    def inspect(self):
        return self.command("inspect-managed-host", self.config)

    def turn(self, expected):
        result = self.command("reconcile-managed-host", self.config, self.inspect(), "--once")
        assert result.splitlines()[-1] == expected, result

    def check(self, current, revision, intake, charged):
        obj = get("service/" + endpoint["name"])
        assert (obj["metadata"]["uid"], obj["spec"]["clusterIP"]) == self.service
        row = json.loads(admin("managed", """
            SELECT json_build_array(f.epoch, i.revision, convert_from(i.instance,'UTF8'),
                convert_from(w.instance,'UTF8'), r.revision, convert_from(r.worker,'UTF8'),
                convert_from(r.host,'UTF8'), r.port, r.draining,
                (SELECT count(*) FROM hydra_resource_reserved.slot_grants WHERE held))
            FROM hydra_resource_reserved.warm_fleet f,
                 hydra_resource_reserved.warm_intake i
                 JOIN hydra_resource_reserved.warm_workers w USING (claimant)
                 JOIN hydra_executor_directory.roles r USING (claimant)
            WHERE w.claimant=19 AND octet_length(r.journal)=0
        """))
        assert row[2:] == [intake, current, revision, current, route if current else None,
                           20070 if current else None, False, int(charged)], row
        if current:
            assert owner() == current
            kube2.succeed(shlex.join([tools["worker"], "--check-route", probe]), timeout=timeout)
        else:
            assert kube1.succeed(f"systemctl show -p ActiveState --value {unit}").strip() == "inactive"
            assert not kube1.succeed(f"{tools['ss']} -H -4 -lntp 'sport = :20070'")
        return row[:2]

    def start(self, revision):
        write(kube1, self.desired, "running")
        self.turn("pending")
        kube2.wait_until_succeeds(shlex.join([tools["worker"], "--check-route", probe]), timeout=timeout)
        live = owner()
        self.turn("running")
        self.check(live, revision, live, False)
        return live

    def install(self):
        obj = get("service/" + endpoint["name"])
        self.service = obj["metadata"]["uid"], route
        self.config = settings + "/host.json"
        path = state + "/journal"
        self.desired = path + ".desired"
        actuator = {"unit": unit, "systemctl": tools["systemctl"], "installation": self.nonce,
                    "claimant": "19", "journal": path}
        expected = fleet | {"route": address, "profile": "ci", "realizationBatch": 2,
                            "actuator": actuator, "ss": tools["hostProbe"]}
        write(kube1, self.config, self.role("host", expected))
        kube1.succeed(f"umask 077 && touch {path}.lock")
        self.command("install-managed-host", self.config)
        return self.start(1)

    def interrupt_and_settle(self):
        staging = transfer
        assert isinstance(staging, AdvertisedTransfer)
        with subtest("Suspend new grants and lose the host coordinator during the original stock build"):
            kube2.succeed(shlex.join([tools["scheduler"], "schedule-managed-warm", schedule, "--once"]),
                          timeout=timeout)
            occurrence = "-".join(staging.grant[2:5])
            suffix = "-".join(map(str, json.loads(staging.scope))) + "-" + occurrence + ".service"
            build = "hydra-build-" + suffix
            locate = shlex.join([tools["locateFIFO"], build])
            fifo = kube1.wait_until_succeeds(locate, timeout=timeout).strip()
            props = f"systemctl show -p InvocationID,MainPID,ActiveState {unit} hydra-executor-{suffix} {build}"
            units = kube1.succeed(props)
            assert units.count("ActiveState=active") == 3 and "MainPID=0" not in units
            identity = f"{staging.scope.encode().hex()}|{occurrence.encode().hex()}"
            expected_claim = f"{invocation}|0|0|81|19|t|pending|{actor}|claimed|f|{identity}|"
            record = staging.directory + "/" + occurrence

            def busy(intake):
                observation = self.check(actor, 1, intake, True)
                assert staging.assignment(False) == staging.grant and child() == expected_claim
                assert kube1.succeed(props) == units and kube1.succeed(locate).strip() == fifo
                kube1.succeed(f"test -s {record}.decision && test ! -e {record}.quiescence")
                staging.absent(kube1, output)
                return observation

            initial, policy = busy(actor)
            write(kube1, self.desired, "stopped")
            old = shlex.join([tools["scheduler"], "reconcile-managed-host", self.config, self.inspect(), "--once"])
            kube1.succeed(f"touch {state}/pause-probe && systemd-run --unit=retiring-host --service-type=exec " + old)
            kube1.wait_until_succeeds(f"test -s {state}/probing", timeout=timeout)
            assert busy(None) == [initial + 1, policy + 1]
            kube1.succeed("systemctl kill --signal=KILL retiring-host")
            kube1.wait_until_succeeds("systemctl is-failed retiring-host", timeout=timeout)
            kube1.succeed(f"rm {state}/pause-probe")
            replicas.unchanged()
            assert busy(None) == [initial + 1, policy + 1]
            self.turn("pending")
            assert "superseded worker turn" in kube1.fail(old + " 2>&1")
            assert busy(None) == [initial + 2, policy + 1]

        with subtest("Visit the held occurrence through joined settlement before permitting idle removal"):
            write(kube1, fifo, "release\n")
            kube1.wait_until_succeeds(f"test -s {record}.quiescence", timeout=timeout)
            joined = json.loads(kube1.succeed(f"cat {record}.quiescence"))
            assert joined["version"] == 2 and joined["scope"] == staging.scope
            assert joined["admission"] == kube1.succeed(f"cat {record}.decision") and joined["result"]
            self.check(actor, 1, None, True)
            self.turn("pending")
            # Keep the original issuer available until publication. A further
            # idle reconciliation would already be allowed to withdraw it.
            retry(lambda _: child().startswith(f"{invocation}|0|0|81|19|f|succeeded|{actor}|retired-claimed|t|"
                                               + identity + "|"), timeout=timeout)
            self.check(actor, 1, None, False)
            assert admin("managed", """
                SELECT convert_from(quiet_evidence,'UTF8') FROM hydra_resource_reserved.launches
            """) == "whole-action-joined"

    def replace(self):
        self.check(actor, 1, None, False)
        assert child() == receipt
        self.turn("stopped")
        self.check(None, 3, None, False)
        assert child() == receipt and observe() == confirmed
        return self.start(4)


lifecycle = ManagedHost()
