# Keep this trial on the first provider. Reuse the actual worker receipts
# after the cache receiver has retained all four selections and niks3 stops.
class DirectTrial:
    tls = "/run/direct"
    socket = "/run/direct/daemon.sock"
    directory = f"{state}/direct-receiver"
    route = {"receiver": "directreceiver", "host": "127.0.0.1",
             "port": tools["receiverPort"], "maxBytes": 4194304}

    def provision(self, host, dest, rows):
        dest.start()
        dest.wait_for_unit("multi-user.target", timeout=timeout)
        dest.succeed(f"install -d -m 0700 {state}")
        assert not dest.succeed(f"{nix} config show substituters").strip()
        # Pin each short-lived test certificate directly at the other guest.
        # Each private key stays on the guest that generated it.
        for guest, peer, name in ((host, dest, "worker"), (dest, host, "receiver")):
            guest.succeed(f"install -d -m 0700 {self.tls} && cd {self.tls} && umask 077 && "
                          f"{tools['openssl']} req -new -x509 -newkey rsa:2048 -nodes -days 1 "
                          f"-subj /CN={name} -addext subjectAltName=DNS:{name} "
                          "-keyout identity.key -out identity.crt && cat identity.crt identity.key > identity.pem")
            cert = guest.succeed(f"cat {self.tls}/identity.crt")
            peer.succeed(f"install -d -m 0700 {self.tls} && " + shlex.join(["printf", "%s", cert])
                         + f" > {self.tls}/ca.pem")
        secret = f"{self.tls}/sign"
        host.succeed(f"umask 077; {nix} key generate-secret --key-name direct > {secret}")
        public = host.succeed(f"{nix} key convert-secret-to-public < {secret}").strip()
        host.succeed(shlex.join([nix, "--store", "local", "store", "sign", "--recursive",
                                 "--key-file", secret, "--", *(row.output for row in rows)]), timeout=timeout)
        host.succeed(f"unlink {secret}")
        self.worker = ["/run/current-system/sw/bin/env", f"NIX_CONFIG=extra-trusted-public-keys = {public}",
                       tools["worker"]]
        dest.succeed(shlex.join(["systemd-run", "--unit=direct-store", "--service-type=exec",
                                 *self.worker[:-1], nix, "--extra-experimental-features", "daemon-trust-override",
                                 "daemon", "--force-untrusted", "--store", "local", "--socket-path", self.socket]))
        dest.wait_until_succeeds(f"test -S {self.socket}", timeout=timeout)
        for guest, mode, peer in ((dest, "receive", "worker"), (host, "send", "receiver")):
            guest.wait_until_succeeds(f"cd {self.tls} && {tools['openssl']} verify -CAfile ca.pem ca.pem",
                                      timeout=timeout)
            guest.succeed(shlex.join(["systemd-run", "--unit=direct-channel", "--service-type=exec",
                                      tools["channel"], mode, self.tls, peer, tools["directReceiver"],
                                      str(tools["channelPort"]), str(tools["storePort"]),
                                      str(self.route["port"]), self.socket]))
        host.wait_until_succeeds(f"test -S {self.socket}", timeout=timeout)
        for port in (tools["channelPort"], tools["storePort"]):
            dest.wait_for_open_port(port, addr=tools["directReceiver"], timeout=timeout)
        self.cache_env = host.succeed(f"cat {state}/cache.env").strip()
        self.sender = f"{state}/direct-sender.json"
        configure(host, self.sender, self.route | {"directory": f"{state}/retained",
                                                   "deadlineMs": 60000, "directSocket": self.socket})

    def deliver(self, transfer, cached, index):
        host, dest, row = transfer.host, directreceiver, cached.build
        prefix = f"{state}/direct-{index}"
        order, ack, listener = (f"{prefix}-{kind}.json" for kind in ("order", "ack", "listener"))
        raw = issue_additional(host, row, self.route, self.directory, self.cache_env, order)
        issued = json.loads(raw)
        if index < 2:
            original = transfer.order if index == 0 else transfer.sibling_order
            assert issued == original | {"receiver": self.route["receiver"], "directory": self.directory}
        dest.succeed("umask 077; " + shlex.join(["printf", "%s", raw]) + f" > {order}")
        assert dest.succeed(f"cat {order}") == raw
        configure(dest, listener, self.route | {"directory": self.directory, "preStaged": True})
        unit = f"direct-listener-{index}"
        dest.succeed(shlex.join(["systemd-run", f"--unit={unit}", "--service-type=exec",
                                 *self.worker, "--serve-named-receiver", listener, order]))
        dest.wait_for_open_port(tools["receiverPort"], addr="127.0.0.1", timeout=timeout)
        command = ["env", self.cache_env, tools["worker"], "--deliver-named", self.sender, order, ack]
        check_absent(dest, row.output)
        report = json.loads(retain_selected(host, command, row.output, row.closure))
        caller = json.loads(host.succeed(f"cat {ack}"))
        assert caller["order"] == issued and caller["report"] == report
        expected = json.loads(transfer.dest.succeed(f"cat {state}/received-{index}.json"))
        assert expected["reference"] == cached.token
        assert report["reference"] not in (cached.token, row.reference)
        for field in ("roots", "closure"):
            assert report[field] == expected[field] == issued["receipt"][field]
        root = f"{self.directory}/received-{json.loads(row.reference)['key']}.root-0"
        assert sole_root(dest, row.output) == root and selected_closure(dest, row.output) == row.closure
        dest.succeed(f"systemctl stop {unit}", timeout=timeout)
        target, saved = prefix + ".receipt", prefix + ".report"
        configure(dest, target, issued["receipt"])
        configure(dest, saved, report)
        observe = [*self.worker, "--observe-received", self.directory, target, row.reference]
        recheck = [*self.worker, "--recheck-received", self.directory, target, row.reference, saved]
        check_handover(host, row)
        return Delivery(row, observe, report["reference"], root, report["tag"], recheck)

    def compare(self, transfer, cached):
        with subtest("Repeat both revisions from the same worker over the direct channel with niks3 offline"):
            rows = [entry.build for entry in cached]
            assert len(rows) == 4 and transfer.first
            self.provision(transfer.host, directreceiver, rows)
            controls = {p for row in rows for p in row.controls}
            check_absent(directreceiver, *controls, *(p for row in rows for p in row.closure))
            self.deliveries = [self.deliver(transfer, entry, i) for i, entry in enumerate(cached)]
            assert len({entry.token for entry in self.deliveries}) == len(rows)
            check_absent(directreceiver, *controls)
            assert transfer.snapshot() == transfer.history
            transfer.host.succeed("systemctl stop direct-channel", timeout=timeout)
            directreceiver.succeed("systemctl stop direct-channel direct-store", timeout=timeout)

    def offline(self):
        with subtest("Collect and check all four direct selections after source and cache receiver shutdown"):
            check_received(directreceiver, tools["controller"], self.deliveries)
        directreceiver.shutdown()


direct_trial = DirectTrial()
