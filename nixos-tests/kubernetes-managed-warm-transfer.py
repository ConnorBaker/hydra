
# This variant adds an independent evaluator. The supervisor stages the
# original selection before starting the ordinary realization scheduler.
class InputTransfer:
    guest = origin

    def configure(self, producer):
        assert len({evaluation_ip, worker_ip, tools["database"]}) == 3
        origin.start()
        origin.wait_for_unit("multi-user.target", timeout=timeout)
        origin.succeed(f"install -d -m 0700 {state} {state}/managed {state}/cache {state}/empty")
        origin.succeed(f"echo 'StoreDir: /nix/store' > {state}/empty/nix-cache-info && "
                       f"ln -s {state}/empty {state}/served-cache")
        self.cache = f"http://{evaluation_ip}:{tools['cachePort']}"
        key = state + "/cache.key"
        public = cache_signer(origin, tools["nix"], key)
        for machine, label in ((origin, "evaluator"), (kube1, "builder")):
            keys = cache_keys(machine, tools["nix"], state, label, public)
            write(machine, state + "/store-trust.conf", "extra-trusted-public-keys = " + " ".join(keys) + "\n")
            machine.succeed("systemctl restart nix-daemon.service")
            assert not machine.succeed(tools["nix"] + " config show substituters").strip()
        assert origin.succeed(tools["nix"] + " config show max-jobs").strip() == "0"
        origin.succeed("systemctl start scheduled-cache")
        kube1.wait_for_open_port(tools["cachePort"], addr=evaluation_ip, timeout=timeout)
        producer["profiles"][0]["bindingDescriptor"] = {"managedExecution": "systemd-cgroup-v2"}
        producer["managedIets"] = {"directory": state + "/managed", "systemdRun": tools["systemdRun"]}
        producer["derivationPublication"] = publication_config(
            tools["nix"], state + "/cache", key, "consumer", [{"name": ["ci", "job"], "output": "out"}])

    def absent(self, machine, *paths):
        invalid = machine.succeed(shlex.join([tools["store"], "--store", "daemon", "--check-validity",
                                              "--print-invalid", "--", *paths]))
        assert set(invalid.splitlines()) == set(paths)
        machine.succeed(" && ".join("test ! -e " + quote(path) for path in paths))

    def registration(self):
        row = admin("managed", """
            SELECT json_build_array(invocation,attempt,ordinal,convert_from(name,'UTF8'),
                                    convert_from(selection,'UTF8'),convert_from(evidence,'UTF8'))
            FROM hydra_realization_registration.bindings
        """)
        run, number, ordinal, name, selection, raw = json.loads(row)
        assert (int(run), int(number), int(ordinal)) == (invocation, 0, 0)
        assert json.loads(name) == report["attrPath"] and selection == "out"
        evidence = json.loads(raw)
        assert evidence["headlessReport"] == {
            "authority": authority, "invocation": str(invocation), "attempt": "0", "ordinal": "0",
            "binding": journal(source_query),
            "operation": "3", "assignment": "0", "name": ["ci", "job"], "output": "out",
            "derivation": self.drv, "outputs": [["out", output]], "originStore": "local",
        }
        offer, = evidence["placements"]
        assert (offer["operation"], offer["claimant"], offer["worker"]) == ("81", "19", "builder")
        descriptor = json.loads(offer["descriptor"].removeprefix("hydra-realization:1:"))
        assert descriptor == {"profile": "ci", "derivationPath": self.drv, "outputName": selection,
                              "outputPath": output, "storeDir": "/nix/store",
                              "originStore": "local", "targetStore": "local"}
        return row

    def still_open(self):
        assert journal(attempt) == f"{invocation}|0|1|1" and held() == charge + "t"
        assert trigger_row() == original and self.registration() == self.enrolled
        self.absent(origin, output)
        self.absent(kube2, self.drv, self.input, output)

    def unlaunched(self):
        self.still_open()
        assert grants("managed") == "0" and child() == ""
        assert admin("managed", "SELECT count(*) FROM hydra_resource_reserved.launches") == "0"
        self.absent(kube1, output)

    def response(self, path, status):
        requests = {}
        for line in origin.succeed(f"cat {state}/http.jsonl").splitlines():
            event, number, *data = json.loads(line)
            if event == "begin":
                requests[number] = data
            elif event == "end" and requests[number] == [worker_ip, "GET", "/" + path] and data[0] == status:
                return data[1] > 0
        return False

    def configure_worker(self, worker, address):
        # The operator provisions the inputs before admitting the grant.
        pass

    def inventory(self):
        self.drv = report["drvPath"]
        self.enrolled = self.registration()
        # PostgreSQL requires verified publication before append. Only the
        # SQLite path publishes afterwards and emits a separate log line.
        if not postgres_evaluator:
            capture = "journalctl -u 'hydra-iets-capture-*.service' --no-pager -o cat"
            verified = f"verified derivation publication for {invocation}/0 report 0"
            origin.wait_until_succeeds(capture + " | grep -Fx " + quote(verified), timeout=timeout)
        info = json.loads(origin.succeed(shlex.join([tools["nix"], "--store", "daemon", "path-info",
                                                     "--recursive", "--json", "--json-format", "1", "--", self.drv])))
        expected = {path: {k: meta[k] for k in ("narHash", "narSize", "references")} for path, meta in info.items()}
        assert self.drv in expected and tools["bash"] in expected and output not in expected
        self.input, = [p for p in expected if p.endswith("-scheduled-transfer-input")]
        assert self.input in expected[self.drv]["references"]
        origin.succeed(f"test ! -e {state}/cache/" + narinfo(output))
        urls = []
        for path in (self.drv, self.input):
            meta = origin.succeed(f"cat {state}/cache/" + narinfo(path)).splitlines()
            assert "StorePath: " + path in meta and any(line.startswith("Sig: scheduled:") for line in meta)
            url, = [line[5:] for line in meta if line.startswith("URL: nar/")]
            urls.append(url)
        self.absent(kube1, self.drv, self.input, output)
        return expected, urls

    def stage(self):
        expected, urls = self.inventory()
        report_file = state + "/selected.json"
        write(kube1, report_file, report)
        cmd = shlex.join([*tools["stage"], self.cache, f"{authority}/{invocation}/0/0", report_file])
        with subtest("A hidden cache fails operator staging before the scheduler starts"):
            kube1.fail(cmd, timeout=timeout)
            retry(lambda _: self.response(narinfo(self.drv), 404), timeout=timeout)
            self.absent(kube1, self.drv, self.input)
            self.unlaunched()
        with subtest("Stage the exact advertised derivation and input on the cold builder"):
            origin.succeed(f"ln -s {state}/cache {state}/next && mv -Tf {state}/next {state}/served-cache")
            staged = json.loads(kube1.succeed(cmd, timeout=timeout))
            assert staged == expected
            retry(lambda _: all(self.response(url, 200) for url in urls), timeout=timeout)
            kube1.succeed(shlex.join([tools["store"], "--store", "daemon", "--check-validity",
                                      "--", self.drv, self.input]))
            query = [tools["store"], "--store", "local", "--query", "--outputs", self.drv]
            assert kube1.succeed(shlex.join(query)).splitlines() == [output]
            assert kube1.succeed("cat " + quote(self.input)) == "managed scheduled result\n"
            origin.succeed("systemctl stop scheduled-cache")
            self.unlaunched()

    def preseal(self):
        self.still_open()
        assert owner() == actor and child() == receipt

    def retire(self):
        terminal = json.loads(journal(outcome_query))
        assert terminal["managedIets"] == 1 and terminal["invocation"] == str(invocation)
        assert "trustDirectSuccess" not in config
        retry(lambda _: reconcile() and held() == charge + "f", timeout=timeout)


transfer = InputTransfer()
