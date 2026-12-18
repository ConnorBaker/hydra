"""Exercise Start's cache staging and input custody through a real cold Pod."""

import os


class LiveStaging:
    guest = origin

    def __init__(self, settings):
        self.settings = settings
        self.host = settings["host"]
        self.cache = settings["cache"]
        self.published = self.cache + "/published"
        self.url = f"https://{self.host}:{settings['cachePort']}"

    def _private_file(self, machine, name, contents):
        path = self.guest.state_dir / ("hydra-staging-" + name)
        with open(path, "x", encoding="utf-8", opener=lambda name, flags: os.open(name, flags, 0o600)) as f:
            try:
                f.write(contents)
                f.flush()
                machine.copy_from_host(str(path), state + "/" + name)
            finally:
                path.unlink()

    def prepare(self, producer):
        self.guest.start()
        self.guest.wait_for_unit("postgresql-setup.service", timeout=timeout)
        evaluate("install", "-d", "-m", "0700", state, state + "/managed")
        evaluate("install", "-d", "-m", "0755", self.cache, self.published)
        self.input_contents = secrets.token_hex(16) + "\n"
        write("input", self.input_contents, self.guest)
        nginx_password = secrets.token_hex(24)
        self._private_file(self.guest, "cache-password", nginx_password + "\n")
        self._private_file(kube1, "netrc", f"machine {self.host} login worker password {nginx_password}\n")
        self.guest.succeed(
            "umask 077 && printf 'worker:%s\\n' \"$(" + shlex.join([
                self.settings["openssl"], "passwd", "-apr1", "-stdin",
            ]) + " < " + quote(state + "/cache-password") + ")\" > " + quote(self.cache + "/readers"),
            timeout=timeout,
        )
        evaluate("rm", state + "/cache-password")
        evaluate("chgrp", "nginx", self.cache + "/readers")
        evaluate("chmod", "0640", self.cache + "/readers")
        evaluate(self.settings["openssl"], "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "1",
                 "-subj", "/CN=" + self.host, "-addext", "subjectAltName=IP:" + self.host,
                 "-keyout", self.cache + "/tls.key", "-out", self.cache + "/tls.crt")
        evaluate("chgrp", "nginx", self.cache + "/tls.key", self.cache + "/tls.crt")
        evaluate("chmod", "0640", self.cache + "/tls.key", self.cache + "/tls.crt")
        write("ca.crt", evaluate("cat", self.cache + "/tls.crt"))

        nix = tools["nix"] + "/nix"
        self.key = state + "/signing.key"
        base = state + "/base.key"
        public = []
        for name, path in (("staging", self.key), ("origin-base", base)):
            self.guest.succeed("umask 077 && " + shlex.join([nix, "key", "generate-secret", "--key-name", name])
                               + " > " + quote(path), timeout=timeout)
            public.append(self.guest.succeed(shlex.join([nix, "key", "convert-secret-to-public"])
                                            + " < " + quote(path), timeout=timeout).strip())
        self.public_key = public[0]
        evaluate(nix, "--store", "local", "store", "sign", "--recursive", "--key-file", base, *self.settings["roots"])
        evaluate("rm", base)
        write("store-trust.conf", "extra-trusted-public-keys = " + " ".join(public) + "\n", self.guest)
        evaluate("systemctl", "restart", "nix-daemon.service")
        evaluate("systemctl", "start", "nginx.service")
        kube1.wait_for_open_port(self.settings["cachePort"], addr=self.host, timeout=timeout)

        producer["postgresJournal"]["serviceFile"] = self.settings["profiles"]
        producer["profiles"][0]["bindingDescriptor"] = {"managedExecution": "systemd-cgroup-v2"}
        producer["managedIets"] = {"directory": state + "/managed", "systemdRun": self.settings["systemdRun"]}
        producer["publishBeforeAppend"] = True
        producer["derivationPublication"] = {
            "nix": nix, "originStore": "daemon", "storeDir": "/nix/store", "cacheDirectory": self.published,
            "secretKey": self.key, "signer": "staging", "profile": "consumer",
            "selections": [{"name": ["ci", "job"], "output": "out"}], "timeoutMs": 60000,
        }

    def configure_worker(self, config):
        config["advertisedDerivationCaches"] = {"ci": self.url}

    def mount_credentials(self, container, workload):
        conf = write("input-cache.conf", "\n".join([
            "netrc-file = /input-cache/netrc", "ssl-cert-file = /input-cache/ca.crt",
            "extra-trusted-public-keys = " + self.public_key,
            "narinfo-cache-negative-ttl = 0", "narinfo-cache-positive-ttl = 0", "",
        ]))
        secret = worker + "-cache"
        kubectl("create", "secret", "generic", secret, "--from-file=nix.conf=" + conf,
                "--from-file=" + state + "/netrc", "--from-file=" + state + "/ca.crt")
        run("rm", state + "/netrc")
        container["env"].append({"name": "NIX_USER_CONF_FILES", "value": "/input-cache/nix.conf"})
        container["volumeMounts"].append({"name": "input-cache", "mountPath": "/input-cache", "readOnly": True})
        workload["volumes"].append({"name": "input-cache", "secret": {"secretName": secret, "defaultMode": 0o400}})

    @staticmethod
    def _narinfo(path):
        return path.removeprefix("/nix/store/").split("-", 1)[0] + ".narinfo"

    def _metadata(self, command, store):
        raw = command(tools["nix"] + "/nix", "--store", store, "path-info",
                      "--recursive", "--json", "--json-format", "1", "--", drv)
        return {path: {key: row[key] for key in ("narHash", "narSize", "references")}
                for path, row in json.loads(raw).items()}

    def _invalid(self, *paths):
        for path in paths:
            pod_exec(pod, "/bin/test", "!", "-e", path)
        invalid = pod_exec(pod, tools["nix"] + "/nix-store", "--store", "local", "--check-validity",
                           "--print-invalid", "--", *paths)
        assert set(invalid.splitlines()) == set(paths), invalid

    @staticmethod
    def _registration():
        return sql("managed", """
            SELECT encode(evidence,'hex') FROM hydra_realization_registration.bindings
        """)

    def _records(self):
        return [json.loads(line) for line in evaluate("cat", "/var/log/nginx/hydra-staging.jsonl").splitlines()]

    def _blocked(self, object_name, status, *invalid):
        before = len(self._records())
        error = kube1.fail(shlex.join(visit) + " 2>&1", timeout=timeout)
        assert "unconfirmed managed warm worker command" in error, error
        matches = [row for row in self._records()[before:] if row["reader"] == "worker"]
        assert any(row["path"] == "/" + object_name and row["status"] == status for row in matches), matches
        self._assert_pending(*invalid)

    def _assert_pending(self, *invalid):
        assert run(*self.settings["bind"], self.dispatch).strip() == "bound and pending"
        assert managed_grant() == grant and cursor() == self.cursor and self._registration() == self.registration
        assert trigger_row() == original_trigger and journal_state() == open_attempt and evaluation_held() == "t"
        assert serving(None) and sql("managed", "SELECT count(*) FROM hydra_resource_reserved.launches") == "0"
        assert pod_exec(pod, "/bin/find", self.directory, "-name", "*.decision", "-o", "-name", "*.quiescence",
                        "-o", "-name", "*.root-*").strip() == ""
        kube1.fail(shlex.join([*kube, "exec", pod, "--", tools["gate"]]), timeout=timeout)
        self._invalid(out, *invalid)

    def interrupt_staging(self):
        with subtest("Bind the original held dispatch in a Pod with no staged input"):
            self.table = self._metadata(evaluate, "daemon")
            leaf, = [path for path in self.table[drv]["references"] if path.endswith("-hydra-live-evaluation-input")]
            assert evaluate("cat", leaf) == self.input_contents
            self.leaf = leaf
            self._invalid(drv, leaf, out)
            kube1.fail("test -e " + quote(drv))
            nix = tools["nix"] + "/nix"
            evaluate(nix, "--store", "file://" + self.published, "store", "verify", "--recursive", "--", drv)
            self.registration = self._registration()
            self.cursor = cursor()
            self.directory = "/execution/pod-" + actor
            self.occurrence = "-".join(str(grant[name]) for name in ("request", "generation", "assignment"))
            self.pin = self.directory + "/inputs/" + self.occurrence
            self.dispatch = write("pending-dispatch.json", {
                "host": address, "port": worker_port, "scope": binding["scope"], "assignment": grant["assignment"],
                "descriptor": grant["descriptor"],
            } | {key: str(grant[key]) for key in ("request", "generation", "operation", "claimant")})
            assert run(*self.settings["bind"], self.dispatch).strip() == "bound and pending"
            self._invalid(drv, leaf, out)  # Bind consumes neither the cache nor the held launch.
            anonymous = run(tools["curl"], "-q", "-sS", "--cacert", state + "/ca.crt",
                            "--output", "/dev/null", "--write-out", "%{http_code}", self.url + "/" + self._narinfo(drv))
            assert anonymous == "401"

        with subtest("Authenticated missing metadata and a missing archive preserve the exact grant"):
            leaf_info = self._narinfo(leaf)
            self.root_archive, = [line.removeprefix("URL: ") for line in
                                  evaluate("cat", self.published + "/" + self._narinfo(drv)).splitlines()
                                  if line.startswith("URL: ")]
            assert self.root_archive.startswith("nar/")
            for missing, invalid in ((leaf_info, (drv, leaf)), (self.root_archive, (drv,))):
                path = self.published + "/" + missing
                hidden = self.cache + "/hidden"
                evaluate("mv", path, hidden)
                try:
                    self._blocked(missing, 404, *invalid)
                finally:
                    evaluate("mv", hidden, path)
            self.restored_at = len(self._records())

    def import_image_signatures(self):
        with subtest("An unsigned image registration cannot authorize Start after bytes arrive"):
            error = kube1.fail(shlex.join(visit) + " 2>&1", timeout=timeout)
            requests = self._records()[self.restored_at:]
            nix = tools["nix"] + "/nix"
            verify = [nix, "--store", "local", "store", "verify", "--recursive", "--", drv]
            code, trust = kube1.execute(shlex.join([*kube, "exec", pod, "--", *verify]) + " 2>&1", timeout=timeout)
            assert "unconfirmed managed warm worker command" in error, (error, requests, trust)
            assert any(row["reader"] == "worker" and row["method"] == "GET" and row["status"] == 200
                       and row["path"] == "/" + self.root_archive and row["body"] > 0 for row in requests), requests
            assert self._metadata(lambda *args: pod_exec(pod, *args), "local") == self.table
            base = set(self.table) - {drv, self.leaf}
            known_tools = pod_exec(pod, tools["nix"] + "/nix-store", "--store", "local", "--query",
                                   "--requisites", "--", *self.settings["roots"])
            assert base and base <= set(known_tools.splitlines()), base
            untrusted = {line.removeprefix("path '").removesuffix("' is untrusted") for line in trust.splitlines()
                         if line.startswith("path '/nix/store/") and line.endswith("' is untrusted")}
            assert code == 2 and untrusted and untrusted <= base, trust
            print("Untrusted stock image registrations confirmed by local Nix:", sorted(untrusted))
            self._assert_pending()

        with subtest("Import only preloaded tool signatures from the same HTTPS source"):
            pod_exec(pod, nix, "--store", "local", "store", "copy-sigs",
                     "--substituter", self.url, "--", *sorted(base))
            pod_exec(pod, *verify)
            assert self._metadata(lambda *args: pod_exec(pod, *args), "local") == self.table
            assert managed_grant() == grant and serving(None)
            self.signed_at = len(self._records())

    def check_attachment(self):
        with subtest("The same stock Pod verifies and pins the exact closure before the build"):
            requests = self._records()[self.signed_at:]
            assert any(row["reader"] == "worker" and row["status"] == 200
                       and row["path"] == "/" + self._narinfo(drv) for row in requests), requests
            assert self._metadata(lambda *args: pod_exec(pod, *args), "local") == self.table
            assert pod_exec(pod, "/bin/cat", self.leaf) == self.input_contents
            assert pod_exec(pod, "/bin/readlink", self.pin + ".root-0").strip() == drv
            retained = json.loads(pod_exec(pod, "/bin/cat", self.pin + ".json"))
            assert retained["rootPaths"] == [drv]
            assert {row["path"]: {key: row[key] for key in ("narHash", "narSize", "references")}
                    for row in retained["entries"]} == self.table
            attachment = json.loads(retained["attachment"])
            coordinates = json.loads(sql("managed", """
                SELECT json_build_array(convert_from(boundary,'UTF8'), convert_from(occurrence,'UTF8'))
                  FROM hydra_resource_reserved.launches
            """))
            assert coordinates == [attachment["boundary"], self.occurrence]
            assert attachment == (
                {key: str(grant[key]) for key in ("request", "generation", "operation", "claimant")}
                | {"history": binding["wireHistory"], "scope": binding["scope"],
                   "assignment": grant["assignment"], "descriptor": grant["descriptor"],
                   "boundary": coordinates[0], "occurrence": coordinates[1]}
            )
            assert coordinates[0] == pod_exec(pod, "/bin/cat", self.directory + "/boundary.json")
            sandbox = fifo.removesuffix("/build/release")
            pod_exec(pod, "/bin/test", "!", "-e", sandbox + "/input-cache/netrc")
            assert journal_state() == open_attempt and evaluation_held() == "t"
            # Keep the completed Pod until the driver has inspected the original local root.
            run("systemctl", "stop", "warm-jobset-scaler.service")
            kube1.fail("systemctl is-active --quiet warm-jobset-scaler.service", timeout=timeout)

    def check_cleanup(self):
        try:
            pod_exec(pod, "/bin/test", "-f", self.pin + ".released")
            pod_exec(pod, "/bin/test", "!", "-L", self.pin + ".root-0")
            assert self._registration() == self.registration and cursor() == self.cursor
        finally:
            run("systemctl", "start", "warm-jobset-scaler.service")

    def check_evaluator_join(self):
        terminal = json.loads(sql("evaluator", "SELECT convert_from(outcome,'UTF8') FROM hydra_evaluation_journal.attempts"))
        assert terminal["managedIets"] == 1 and terminal["invocation"] == str(invocation)
