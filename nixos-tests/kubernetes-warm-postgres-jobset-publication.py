"""Recover the original publication after losing the stock worker Pod."""


class PodPublication:
    def prepare(self):
        self.settings = tools["publication"]
        self.directory = state + "/publication"
        self.receiver = self.directory + "/receiver"
        self.pod_directory = "/execution/publication"
        self.listener_unit = "warm-jobset-publication-receiver"
        self.upload_unit = "warm-jobset-publication-upload"
        self.scaler_unit = "warm-jobset-scaler.service"
        self.audit = self.directory + "/listener-actions"
        self.receiver_name = "private-cache-receiver"
        self.cache = PrivatePublicationCache(cache, self.settings["cacheHost"], timeout)
        self.cache.provision()
        run("install", "-d", "-m", "0700", self.directory, self.receiver)
        self.route = {"host": tools["database"], "port": self.settings["receiverPort"],
                      "maxBytes": 1048576, "deadlineMs": 15000}

    def retain_worker(self):
        # Keep this fixture's worker alive through the handoff after its charge retires.
        run("systemctl", "is-active", "--quiet", self.scaler_unit)
        run("systemctl", "stop", self.scaler_unit)
        assert run("systemctl", "show", self.scaler_unit, "-p", "ActiveState", "--value").strip() == "inactive"

    def pod_file(self, pod, name, content):
        path = self.pod_directory + "/" + name
        data = content if isinstance(content, str) else json.dumps(content)
        pod_exec(pod, "/bin/sh", "-ec", 'umask 077; printf "%s" "$1" > "$2"', "put", data, path)
        return path

    def profile(self, warm_history):
        return {"postgres": service("managed"), "identity": self.identity, "project": project, "jobset": jobset,
                "managedWarmQueue": warm_history, "receiver": self.receiver_name, "directory": self.receiver}

    def pending(self):
        return sql("managed", "SELECT (SELECT count(*) FROM hydra_named_publication.issues) || ':' || "
                   "(SELECT count(*) FROM hydra_named_publication.confirmations)") == "1:0"

    def prepare_order(self, pod, actor, worker_config):
        pod_exec(pod, "/bin/mkdir", "-m", "0700", self.pod_directory, self.pod_directory + "/pins")
        roles = ("source", "ledger", "managed")
        host = tools["database"]
        profile = "\n".join(f"[{name}_ro]\nhost={host}\ndbname={name}\nuser=reader\n" for name in roles)
        profile += f"\n[managed]\nhost={host}\ndbname=managed\nuser=managed\n"
        pg = self.pod_file(pod, "pg_service.conf", profile)
        source_worker = self.pod_file(pod, "issuer-worker.json", worker_config | {
            "directory": f"/execution/pod-{actor}",
            "postgres": {"service": "managed", "serviceFile": pg},
        })
        pod_history = history(True)
        for ledger in ("evaluator", "destination"):
            for role in ("registry", "ledger"):
                pod_history[ledger][role] = pod_history[ledger][role] | {"serviceFile": pg}
        issuer = self.pod_file(pod, "issuer.json", {
            "worker": source_worker, "workerInstance": actor, "project": project, "jobset": jobset,
            "managedWarmQueue": pod_history, "registry": self.pod_directory + "/pins",
            "destination": {"receiver": self.receiver_name, "directory": self.receiver},
        })
        shared = self.profile(pod_history) | self.route | {"postgres": {"service": "managed", "serviceFile": pg}}
        reservation = self.pod_file(pod, "reservation.json", shared)
        order_path = self.pod_directory + "/order"
        pod_exec(pod, self.settings["issuer"], issuer, intent["triggerId"], order_path)
        pod_exec(pod, self.settings["issuer"], "--reserve-publication", reservation, intent["triggerId"], order_path)
        raw = pod_exec(pod, "/bin/cat", order_path)
        issued = json.loads(pod_exec(pod, "/bin/cat", order_path + ".issuance"))
        stored = sql("managed", "SELECT encode(event,'hex') FROM hydra_named_publication.issues")
        assert json.loads(bytes.fromhex(stored)) == issued and self.pending()
        order = json.loads(raw)
        assert issued["order"] == order and order["directory"] == self.receiver and order["receiver"] == self.receiver_name
        return order_path, write("publication/receiver-order.json", raw), order, stored

    def trust_config(self, trust):
        return ("require-sigs = true\nsubstituters =\nmax-jobs = 0\n"
                f"trusted-public-keys = {trust}\nnarinfo-cache-negative-ttl = 0")

    def launch_listener(self, order_path, trust):
        run("systemd-run", "--unit=" + self.listener_unit, "--service-type=exec",
            "--setenv=NIX_CONFIG=" + self.trust_config(trust), *self.settings["listener"],
            self.route["host"], str(self.route["port"]), tools["nix"] + "/nix", tools["nix"] + "/nix-store",
            self.receiver, order_path, self.audit)
        kube1.wait_for_open_port(int(self.route["port"]), addr=str(self.route["host"]), timeout=timeout)

    def actions(self):
        return [json.loads(line) for line in run("cat", self.audit).splitlines()]

    def publication_trust(self, pod):
        secret = self.pod_directory + "/signing-key"
        public = self.pod_directory + "/public-key"
        pod_exec(pod, tools["nix"] + "/nix-store", "--store", "local", "--generate-binary-cache-key",
                 "worker-publication", secret, public)
        return pod_exec(pod, "/bin/cat", public).strip()

    def begin_upload(self, pod, order_path, root):
        staged = self.directory + "/publisher-staging"
        self.cache.install_credentials("publisher", kube1, staged)
        sink = [*kube, "exec", "-i", pod, "--", "/bin/sh", "-ec",
                'umask 077; cat > "$1"', "put", self.pod_directory + "/publisher-credentials"]
        try:
            kube1.succeed(shlex.join(sink) + " < " + quote(staged), timeout=timeout)
        finally:
            run("rm", staged)
        sender = self.pod_file(pod, "sender.json", self.route | {
            "receiver": self.receiver_name, "directory": self.pod_directory + "/pins",
            "publisher": self.settings["uploader"],
        })
        run("systemd-run", "--unit=" + self.upload_unit, "--service-type=exec",
            *kube, "exec", pod, "--", "/bin/env",
            "HYDRA_TEST_PUBLICATION_DIRECTORY=" + self.pod_directory,
            "HYDRA_TEST_PUBLICATION_CACHE=" + self.cache.selector(),
            self.settings["sender"], "--deliver-named", sender, order_path, self.pod_directory + "/ack")
        marker = [*kube, "exec", pod, "--", "/bin/test", "-s", self.pod_directory + "/cache-committed"]
        kube1.wait_until_succeeds(shlex.join(marker), timeout=timeout)
        assert pod_exec(pod, "/bin/cat", self.pod_directory + "/cache-committed").strip() == root
        assert json.loads(pod_exec(pod, "/bin/cat", self.pod_directory + "/ack")).get("report") is None
        assert self.actions() == ["probe"] and self.pending()

    def terminal_at_receiver(self):
        return sql("managed", "SELECT encode(report,'hex') FROM hydra_named_publication.confirmations")

    def assert_cold(self, paths):
        for path in paths:
            kube1.fail(shlex.join(["test", "-e", path]), timeout=timeout)
            kube1.fail(shlex.join([tools["nix"] + "/nix-store", "--store", "local", "--query", "--hash", path]),
                       timeout=timeout)

    def assert_uninstalled(self):
        assert self.pending() and self.actions() == ["probe"]
        assert not run("find", self.receiver, "-maxdepth", "1", "-name", "*.root-*", "-print").strip()

    def lose_original_pod(self, pod, actor):
        obj = get("pod/" + pod)
        status, = obj["status"]["containerStatuses"]
        container = status["containerID"].split("://", 1)[1]
        assert obj["metadata"]["uid"] == actor and status["restartCount"] == 0
        inspect = json.loads(run(tools["k3s"], "crictl", "inspect", container))
        mount, = [mount["source"] for mount in inspect["info"]["runtimeSpec"]["mounts"]
                  if mount["destination"] == "/execution"]
        assert actor in mount and mount.endswith("/execution")
        run("test", "-d", mount)
        run("systemctl", "is-active", "--quiet", self.upload_unit)
        # The scaler is stopped and the named worker has no charged realization.
        kubectl("scale", "deployment/" + worker, "--replicas=0")
        kubectl("wait", "--for=delete", "pod/" + pod, "--timeout=100s")
        kube1.wait_until_succeeds("test ! -e " + quote(mount), timeout=timeout)
        kube1.wait_until_succeeds("! systemctl is-active --quiet " + self.upload_unit, timeout=timeout)
        assert desired() == 0 and not pods()
        self.assert_uninstalled()

    def cache_command(self, config, trust, credentials):
        return ["env", "-i", "AWS_EC2_METADATA_DISABLED=true", f"AWS_SHARED_CREDENTIALS_FILE={credentials}",
                "AWS_CONFIG_FILE=" + self.directory + "/no-aws-config", "XDG_CACHE_HOME=" + self.directory + "/cache",
                "NIX_CONFIG=" + self.trust_config(trust), self.settings["issuer"],
                "--recover-publication-from-cache", config, intent["triggerId"]]

    def install_from_cache(self, root, closure, trust, archives):
        policy = self.profile(history(True)) | {"privateS3Cache": self.cache.policy()}
        config = write("publication/recover.json", policy)
        reader = self.directory + "/receiver-credentials"
        self.cache.install_credentials("receiver", kube1, reader)
        no_access = write("publication/no-bucket-access", "[default]\naws_access_key_id = invalid-fixture-key\n"
                          "aws_secret_access_key = invalid-fixture-secret\n")
        invalid = self.cache_command(config, trust, no_access)
        failure = kube1.fail(shlex.join(invalid) + " 2>&1", timeout=timeout).casefold()
        assert any(cause in failure for cause in ("403", "access denied", "forbidden", "accessdenied",
                                                   "invalidaccesskeyid", "invalid access key"))
        self.assert_uninstalled()
        self.assert_cold(closure)

        leaf, = set(closure) - {root}
        self.cache.hide_member(archives[leaf])
        recover = self.cache_command(config, trust, reader)
        try:
            missing = kube1.fail(shlex.join(recover) + " 2>&1", timeout=timeout)
            assert archives[leaf] in missing or "404" in missing or "NoSuchKey" in missing, missing
            self.assert_uninstalled()
        finally:
            self.cache.restore_member(archives[leaf])
        assert self.cache.verify_artifact(root, closure, trust) == archives
        run(tools["nix"] + "/nix-store", "--store", "local", "--gc")
        self.assert_cold(closure)

        assert run(*recover).strip() == "confirmed"
        assert sql("managed", "SELECT count(*) FROM hydra_named_publication.confirmations") == "1"
        first = self.terminal_at_receiver()
        saved = json.loads(bytes.fromhex(first))
        assert saved["roots"][0]["path"] == root and saved["closure"] == closure, saved

        # Neither a historical replay nor a live observation uses the cache now.
        run("rm", reader, no_access)
        assert run(*recover).strip() == "skipped" and self.terminal_at_receiver() == first
        run(tools["nix"] + "/nix-store", "--store", "local", "--gc")
        for path in closure:
            run(tools["nix"] + "/nix-store", "--store", "local", "--query", "--hash", path)
        current = self.profile(history(True)) | self.route
        observer = write("publication/observe.json", current)
        token = intent["triggerId"]
        assert isinstance(token, str)
        command = shlex.join([self.settings["issuer"], "--observe-publication", observer, token])
        status, output = kube1.execute(command + " 2>&1", timeout=timeout)
        assert status == 0, (output, self.actions(), run("journalctl", "-u", self.listener_unit, "-n", "15", "-o", "cat"))
        observed = json.loads(output)
        assert observed == next(path for path in saved["roots"] if path["path"] == root)
        actions = self.actions()
        assert actions == ["probe", {"observe": {"reference": saved["reference"]}}]
        assert self.terminal_at_receiver() == first

    def recover(self, pod, actor, worker_config, terminal, receipt):
        root = receipt["result"]["path"]
        try:
            with subtest("Commit every signed NAR while the original Pod holds local source custody"):
                assert terminal["actor"] == actor and terminal["quiet"] and not terminal["held"]
                journal = write("publication/journal.json", service("managed"))
                self.identity = run(self.settings["issuer"], "--provision-publication", journal).strip()
                order_path, provisioned, order, stored = self.prepare_order(pod, actor, worker_config)
                assert all(str(order[key]) == str(terminal[key]) for key in
                           ("request", "generation", "operation", "claimant", "assignment", "descriptor"))
                source = order["receipt"]
                closure = source["closure"]
                leaf, = set(closure) - {root}
                assert closure[root]["references"] == [leaf] and closure[leaf]["references"] == []
                assert all(source["roots"][0][key] == receipt["result"][key] for key in ("path", "narHash", "narSize"))
                source_handle = json.loads(order["source"])
                retained_root = self.pod_directory + f"/pins/{source_handle['key']}.root-0"
                assert pod_exec(pod, "/bin/readlink", retained_root).strip() == root
                self.assert_cold(closure)
                trust = self.publication_trust(pod)
                self.launch_listener(provisioned, trust)
                self.begin_upload(pod, order_path, root)
                archives = self.cache.verify_artifact(root, closure, trust)
                self.cache.require_reader_write_refused()
                self.cache.revoke_publisher(root)
                self.assert_uninstalled()

            with subtest("Lose the original Pod before cache installation and re-open the exact order"):
                self.lose_original_pod(pod, actor)
                self.assert_cold(closure)
                self.install_from_cache(root, closure, trust, archives)
                assert sql("managed", "SELECT encode(event,'hex') FROM hydra_named_publication.issues") == stored
                assert managed_grant() == terminal and not pods()
                assert sql("managed", "SELECT count(*) FROM hydra_resource_reserved.launches") == "1"
        finally:
            run("systemctl", "start", self.scaler_unit)


publication = PodPublication()
