
# Production Start owns transfer. The driver controls only availability at the origin.
import runpy

cache_snapshot = runpy.run_path(tools["cacheScript"], init_globals={"json": json})["cache_snapshot"]


class AdvertisedTransfer(InputTransfer):
    def configure_worker(self, worker, address):
        worker["advertisedDerivationCaches"] = {"ci": self.cache}
        address["timeoutMs"] = 60000
        self.directory = worker["directory"]

    def assignment(self, settled):
        assert grants("managed") == "1" and owner() == actor
        row = json.loads(admin("managed", """
            SELECT json_build_array(s.held,r.state,r.success_reference IS NOT NULL,
                    convert_from(w.instance,'UTF8'),s.charges,g.request_id::text,g.generation::text,
                    g.assignment::text,g.operation::text,g.claimant::text,g.expected,encode(g.descriptor,'hex'))
              FROM hydra_realization_registration.bindings b
              JOIN hydra_resource_reserved.recoverable_grants g USING (request_id)
              JOIN hydra_resource_reserved.recoverable_requests r USING (request_id,generation)
              JOIN hydra_resource_reserved.slot_grants s USING (request_id,generation,operation)
              JOIN hydra_resource_reserved.warm_workers w ON w.claimant = g.claimant
             WHERE g.operation=r.winning_operation
        """))
        assert row[:3] == ([False, "succeeded", True] if settled else [True, "pending", False])
        assert row[3:10] == [actor, [1], str(2**63), "0", "0", "81", "19"]
        offer, = json.loads(json.loads(self.enrolled)[-1])["placements"]
        assert row[-2] is None and json.loads(bytes.fromhex(row[-1])) == {
            "work": offer["descriptor"], "demand": pins["rule"]["placements"][0]["demand"]}
        return row[3:]

    def execution(self, settled):
        scope = kube1.succeed(f"cat {self.directory}/boundary.json")
        assert json.loads(kube1.succeed(f"cat {self.directory}/ledger.json")) == [
            scope, ["hydra_resource_reserved", fleet["wireHistory"]]]
        occurrence = "-".join(self.grant[2:5])
        suffix = "-".join(map(str, json.loads(scope))) + "-" + occurrence + ".service"
        units = ["hydra-" + role + "-" + suffix for role in ("executor", "build")]
        # SD_MESSAGE_UNIT_STARTED is emitted by PID 1, including for short-lived units.
        cmd = ["journalctl", "-b", "-q", "-o", "json", "--output-fields=UNIT", "_PID=1",
               "MESSAGE_ID=39f53479d3a045ac8e11786248231fbf", *["UNIT=" + u for u in units]]
        starts = [json.loads(line)["UNIT"] for line in kube1.succeed(shlex.join(cmd)).splitlines()]
        assert sorted(starts) == (sorted(units) if settled else [])
        if settled:
            assert receipt.split("|")[10:12] == [scope.encode().hex(), occurrence.encode().hex()]
            kube1.succeed(f"cd {self.directory} && test -s {occurrence}.decision && test -s {occurrence}.quiescence")
        else:
            assert admin("managed", "SELECT count(*) FROM hydra_resource_reserved.launches") == "0"
            assert child() == ""
            assert not kube1.succeed(f"cd {self.directory} && find . -name '*.decision' -o -name '*.quiescence'")
            self.absent(kube1, output)
        return scope

    def traffic(self, expected, missing=None):
        def complete(_):
            rows = cache_snapshot(origin.succeed(f"cat {state}/http.jsonl"))
            if rows is None:
                return False
            assert all(row["address"] == worker_ip for row in rows)
            bodies = [r["url"] for r in rows if r["url"].startswith("nar/") and r["method"] == "GET"
                      and r["status"] == 200 and r["bytes"] > 0]
            assert sorted(bodies) == sorted(expected), bodies
            current = rows[self.seen:]
            if missing is not None:
                assert any(r["method"] in ("HEAD", "GET") and r["url"] == missing and r["status"] == 404
                           for r in current), current
            else:
                for path in (self.input, self.drv):
                    assert any(r["url"] == narinfo(path) and r["status"] == 200 for r in current)
            self.seen = len(rows)
            return True
        retry(complete, timeout=timeout)

    def blocked(self, missing, bodies):
        command = shlex.join([tools["scheduler"], "schedule-managed-warm", schedule, "--once"])
        error = kube2.fail(command + " 2>&1", timeout=timeout)
        assert "unconfirmed managed warm worker command" in error, error
        self.traffic(bodies, missing)
        self.still_open()
        current = self.assignment(False)
        if not self.grant:
            self.grant = current
        assert current == self.grant and self.execution(False) == self.scope
        self.absent(kube1, self.drv)

    def stage(self):
        self.expected, self.urls = self.inventory()
        self.scope = kube1.succeed(f"cat {self.directory}/boundary.json")
        self.grant = []
        self.seen = 0
        drv_url, input_url = self.urls
        with subtest("The admitted worker cannot claim without the root advertisement"):
            self.blocked(narinfo(self.drv), [])
            self.absent(kube1, self.input)
        with subtest("A missing derivation archive leaves the input valid and the grant held"):
            archive = quote(f"{state}/cache/{drv_url}")
            origin.succeed(f"mv {archive} {state}/hidden && ln -s {state}/cache {state}/next && "
                           f"mv -Tf {state}/next {state}/served-cache")
            self.blocked(drv_url, [input_url])
            kube1.succeed(shlex.join([tools["store"], "--store", "local", "--check-validity", self.input]))
        with subtest("Removing the local input's advertisement still prevents a claim"):
            info = quote(f"{state}/cache/{narinfo(self.input)}")
            origin.succeed(f"mv {info} {state}/removed && mv {state}/hidden {archive}")
            self.blocked(narinfo(self.input), [input_url])
            assert kube1.succeed("cat " + quote(self.input)) == "managed scheduled result\n"
            if replication is not None and replicas is None:
                replication.recover(self)
            origin.succeed(f"mv {state}/removed {info}")

    def preseal(self):
        super().preseal()
        assert self.assignment(True) == self.grant and self.execution(True) == self.scope
        self.traffic(self.urls)
        origin.succeed("systemctl stop scheduled-cache")
        info = json.loads(kube1.succeed(shlex.join([tools["nix"], "--store", "local", "path-info",
                                                    "--recursive", "--json", "--json-format", "1", "--", self.drv])))
        assert self.expected == {p: {k: m[k] for k in ("narHash", "narSize", "references")} for p, m in info.items()}


transfer = AdvertisedTransfer()
