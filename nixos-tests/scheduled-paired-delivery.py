# The operator chooses one recorded trigger and segmented selection. Only
# the packaged issuer constructs the order, after worker garbage collection.
def issue_order(host, retained, receiver, directory, order, cache_env):
    row = retained[0]
    assert row.selection is not None
    request = f"{state}/issue.json"
    receipt = f"{state}/original.json"
    issue = {
        "receiver": receiver, "directory": directory, "source": row.reference,
        "history": row.grant["history"], "scope": row.grant["scope"], "selection": row.selection,
    }
    configure(host, receipt, json.loads(row.receipt))
    worker = ["env", cache_env, tools["worker"]]
    local = [f"{boundary}/worker.json", f"{state}/retained"]
    command = [*worker, "--issue-named", *local, request, receipt]
    resume = [*worker, "--resume-named", *local]

    # Both jobs exist on this run and print the same dotted spelling. The
    # other job cannot authorize this receipt, even at a fresh order path.
    job = row.selection["job"]
    (other,) = [s["name"] for s in selections if s["name"] != job]
    assert ".".join(job) == ".".join(other)
    configure(host, request, issue | {"selection": row.selection | {"job": other}})
    wrong = f"{state}/wrong-order.json"
    refused(host, [*command, wrong], "worker retention does not match the winning selection")
    for path in (wrong, f"{wrong}.issuance"):
        host.succeed(f"test ! -e {path} && test ! -L {path}")

    configure(host, request, issue)
    # Block the staging file for the public export. The first process
    # must leave the binding intact and no public order behind.
    host.succeed(f"mkdir {order}.new")
    refused(host, [*command, order], "expected a regular named delivery file")
    saved = host.succeed(f"cat {order}.issuance")
    inode = host.succeed(f"stat -c %i {order}.issuance")
    host.succeed(f"test ! -e {order} && test ! -L {order}")
    host.succeed(f"rmdir {order}.new")

    # Substitute the same job from the next run, keeping the first
    # worker receipt and reference. Retry cannot retarget the binding.
    (later,) = [r for r in retained[1:] if r.selection and r.selection["job"] == job]
    assert later.output != row.output and later.selection is not None
    trigger = later.selection["trigger"]
    assert later.selection == row.selection | {"trigger": trigger, "invocation": "2"}
    assert trigger != row.selection["trigger"]
    assert row.selection["invocation"] == "1"
    configure(host, request, issue | {"selection": row.selection | {"trigger": trigger}})
    refused(host, [*command, order], "named delivery issuance changed")
    host.succeed(f"test ! -e {order} && test ! -L {order}")
    assert host.succeed(f"cat {order}.issuance") == saved
    configure(host, request, issue | {"selection": later.selection})
    refused(host, [*command, order], "named delivery issuance changed")
    host.succeed(f"test ! -e {order} && test ! -L {order}")
    assert host.succeed(f"cat {order}.issuance") == saved
    host.succeed(f"rm {request} {receipt}")

    def recover():
        host.succeed(shlex.join([*resume, order]), timeout=timeout)
        assert host.succeed(f"cat {order}.issuance") == saved
        assert host.succeed(f"stat -c %i {order}.issuance") == inode
        return host.succeed(f"cat {order}")

    raw = recover()
    host.succeed(f"unlink {order}")
    repeated = recover()
    assert repeated == raw

    # A public copy alone cannot stand in for the local binding.
    host.succeed(f"cp {order} {wrong}")
    refused(host, [*resume, wrong], "named delivery order lacks issuance evidence")
    host.succeed(f"test ! -e {wrong}.issuance && test ! -L {wrong}.issuance")
    print(f"Resumed {job!r} for invocation 1 without issue files after rejecting invocation 2", flush=True)

    configure(host, request, issue)
    configure(host, receipt, json.loads(row.receipt))
    issue_command = shlex.join([*command, order])
    host.succeed(issue_command, timeout=timeout)
    assert host.succeed(f"cat {order}") == raw and host.succeed(f"cat {order}.issuance") == saved
    configure(host, request, issue | {"receiver": receiver + "-other"})
    refused(host, [*command, order], "named delivery issuance changed")
    assert host.succeed(f"cat {order}") == raw and host.succeed(f"cat {order}.issuance") == saved
    configure(host, request, issue)
    host.succeed(issue_command, timeout=timeout)
    assert host.succeed(f"cat {order}") == raw
    assert saved and host.succeed(f"cat {order}.issuance") == saved

    # Independently check the issued fields against the original retained
    # grant and the managed admission already linked to its jobset report.
    issued = json.loads(raw)
    record = json.loads(saved)
    assert record["request"] == issue and record["order"] == issued
    citation = record["citation"]
    assert citation["job"] == job and citation["output"] == row.selection["output"]
    assert str(citation["request"]) == row.grant["request"]
    admission, _ = builder_join(host, builder, f"{row.grant['request']}-0-0")
    assert admission["operation"] == row.grant["operation"]
    assert all(issued[key] == value for key, value in row.grant.items())
    assert issued["descriptor"] == admission["descriptor"] and issued["claimant"] == admission["claimant"]
    assert issued["source"] == row.reference and issued["receipt"] == json.loads(row.receipt)
    assert issued["receiver"] == receiver and issued["directory"] == directory
    check_handover(host, row)
    print(f"Issued the same order twice for {job!r} after rejecting {other!r}", flush=True)
    return raw


# The receiving guest gets no worker ledger or upload credentials.
class RemoteDelivery:
    def __init__(self, host, dest, source, public, retained):
        row = retained[0]
        self.host, self.dest, self.source, self.row = host, dest, source, row
        self.public = public
        self.ack = f"{state}/sender-ack.json"
        self.calls = f"{state}/publishes"
        directory = f"{state}/receiver"
        key = json.loads(row.reference)["key"]
        self.record = f"{directory}/received-{key}.delivery.json"
        first = source == output_url(tools["controller"])
        self.address = tools["receiver"] if first else tools["alternateReceiver"]
        route = {"receiver": "receiver" if first else "alternatereceiver",
                 "host": self.address, "port": tools["receiverPort"], "maxBytes": 4194304}
        order = f"{state}/order.json"
        sender = f"{state}/sender.json"
        publisher = f"{state}/publish"
        self.history = self.snapshot()
        cache_env = host.succeed(f"cat {state}/cache.env").strip()
        raw = issue_order(host, retained, route["receiver"], directory, order, cache_env)
        self.order = json.loads(raw)
        self.order_path, self.export = order, raw
        self.resume = ["env", cache_env, tools["worker"], "--resume-named", f"{boundary}/worker.json",
                       f"{state}/retained", order]
        self.first = first
        self.sender = route | {"directory": f"{state}/retained", "deadlineMs": 60000, "publisher": publisher}

        def listen(unit, path, exported, endpoint):
            listener = f"{state}/{unit}-listener.json"
            dest.succeed("umask 077; " + shlex.join(["printf", "%s", exported]) + f" > {path}")
            assert dest.succeed(f"cat {path}") == exported
            configure(dest, listener, endpoint | {"directory": directory, "cache": source})
            command = [
                "--service-type=exec", "/run/current-system/sw/bin/env",
                f"NIX_CONFIG=extra-trusted-public-keys = {public}", tools["worker"],
                "--serve-named-receiver", listener, path,
            ]
            dest.succeed(shlex.join(["systemd-run", f"--unit={unit}", *command]))
            dest.wait_for_open_port(endpoint["port"], addr=self.address, timeout=timeout)
            return command

        configure(host, sender, self.sender)
        if not first:
            # Provision before --receive-named creates a root. A listener
            # cannot adopt an existing reference without a pinned order.
            (self.later,) = [r for r in retained[2:] if r.selection["job"] == row.selection["job"]]
            self.later_path = f"{state}/later-order.json"
            self.later_ack = f"{state}/later-ack.json"
            exported = issue_additional(host, self.later, route, directory, cache_env, self.later_path)
            self.later_listener = listen("later", self.later_path, exported, route)
            dest.succeed("systemctl stop later", timeout=timeout)
        self.listener = listen("delivery", order, raw, route)
        # Complete the first real upload, then interrupt the caller before
        # installation. The worker package intentionally clears PATH.
        script = f"""#!/bin/sh
set -eu
export PATH=/run/current-system/sw/bin
printf '%s\\n' "$*" >> {self.calls}
/run/current-system/sw/bin/niks3 "$@"
if ! test -f {state}/uploaded; then
    : > {state}/uploaded
    exit 71
fi
"""
        host.succeed(shlex.join(["printf", "%s", script]) + f" > {publisher} && chmod 700 {publisher}")
        env = ["env", cache_env, "NIX_REMOTE=local", f"NIKS3_SERVER_URL={output_url('127.0.0.1')}",
               "NIKS3_AUTH_TOKEN_FILE=/run/scheduled-niks3/token", tools["worker"]]
        self.deliver = [*env, "--deliver-named", sender, order, self.ack]
        self.check = [*env, "--check-named-delivery", sender, order, self.ack]

        # Issue the sibling job from the same run. The first listener's
        # refusal leaves a real pending sender record, before publication.
        sibling = self.sibling = retained[1]
        assert sibling.selection and row.selection and sibling.selection["job"] != row.selection["job"]
        assert sibling.selection["trigger"] == row.selection["trigger"]
        assert sibling.reference != row.reference and sibling.grant["request"] != row.grant["request"]
        sibling_path = f"{state}/sibling-order.json"
        self.sibling_ack = f"{state}/sibling-ack.json"
        self.sibling_sender = f"{state}/sibling-sender.json"
        exported = issue_additional(host, sibling, route, directory, cache_env, sibling_path)
        self.sibling_order = json.loads(exported)
        refused(host, [*env, "--deliver-named", sender, sibling_path, self.sibling_ack], "named delivery refused")
        assert json.loads(host.succeed(f"cat {self.sibling_ack}")) == {"order": self.sibling_order, "report": None}
        host.succeed(f"test ! -e {self.calls}")
        # Pin the order before --receive-named establishes the sibling's
        # local retention. The timer can then probe it with niks3 offline.
        peer = {"port": tools["siblingPort"]}
        configure(host, self.sibling_sender, self.sender | peer)
        listen("sibling", sibling_path, exported, route | peer)

    def snapshot(self):
        grants = read(self.host, ledger, "SELECT request_id, generation, operation, claimant, assignment, slot_held "
                      "FROM hydra_resource_reserved_grants ORDER BY request_id")
        return grants, self.host.succeed(f"cat {state}/builds")

    def check_calls(self, count):
        assert self.host.succeed(f"cat {self.calls}").splitlines() == [f"push {self.row.output}"] * count

    def interrupt(self):
        refused(self.host, self.deliver, "named delivery cache publication failed")
        self.host.succeed(f"test -f {state}/uploaded && cp {self.ack} {self.ack}.pending")
        pending = {"order": self.order, "report": None}
        assert json.loads(self.host.succeed(f"cat {self.ack}")) == pending
        assert json.loads(self.dest.succeed(f"cat {self.record}")) == pending
        refused(self.host, self.check, "no confirmed named delivery")
        self.check_calls(1)

    def restart_listener(self, limit):
        listener = f"{state}/delivery-listener.json"
        config = json.loads(self.dest.succeed(f"cat {listener}"))
        configure(self.dest, listener, config | {"maxBytes": limit})
        self.dest.succeed("systemctl restart delivery", timeout=timeout)
        self.dest.wait_for_open_port(tools["receiverPort"], addr=self.address, timeout=timeout)

    def install(self):
        if self.first:
            # The caller gets the reply but cannot save it.
            self.host.succeed(f"mkdir {self.ack}.new")
            refused(self.host, self.deliver, "expected a regular named delivery file")
            self.host.succeed(f"rmdir {self.ack}.new")
        else:
            # For this order the JSON size admits the protobuf probe, need
            # and install. The confirmation also carries the retained report.
            self.restart_listener(len(self.export.encode()))
            refused(self.host, self.deliver, "delivery observation unconfirmed: 8 delivery reply exceeds limit")
        self.host.succeed(f"cmp {self.ack} {self.ack}.pending && test ! -e {self.ack}.new")
        self.prior = self.dest.succeed(f"cat {self.record}")
        received = json.loads(self.prior)
        assert received["order"] == self.order and received["report"] is not None
        raw = json.dumps(received["report"])
        check_receipt(raw, self.row.output, self.row.closure)
        self.check_calls(2)
        return raw

    def stop_cache(self):
        self.host.succeed("systemctl stop niks3.socket niks3.service", timeout=timeout)
        assert self.dest.execute(input_probe(self.source))[0] in (7, 28)

    def challenge(self, later_host, retained):
        # Report order varies by evaluator. Match the structured job and
        # invocation in the other controller's independent history.
        assert self.row.selection is not None
        (other,) = [r for r in retained if r.selection and r.selection["invocation"] == "1"
                    and r.selection["job"] == self.row.selection["job"]]
        assert other.output == self.row.output and other.closure == self.row.closure
        assert other.reference != self.row.reference
        assert other.grant["history"] != self.order["history"] and other.grant["scope"] != self.order["scope"]
        check_handover(later_host, other)
        check_handover(self.host, self.row)

        # Obtain a real second order naming the first receiver and directory.
        # Only the sender sees the trigger, citation and ledger.
        root = f"{state}/cross"
        request, receipt, order = (f"{root}-{part}.json" for part in ("issue", "receipt", "order"))
        config, ack = f"{root}-sender.json", f"{root}-ack.json"
        cache_env = later_host.succeed(f"cat {state}/cache.env").strip()
        worker = ["env", cache_env, tools["worker"]]
        configure(later_host, request, {
            "receiver": self.order["receiver"], "directory": self.order["directory"],
            "history": other.grant["history"], "scope": other.grant["scope"],
            "selection": other.selection, "source": other.reference,
        })
        configure(later_host, receipt, json.loads(other.receipt))
        later_host.succeed(shlex.join([*worker, "--issue-named", f"{boundary}/worker.json",
                                       f"{state}/retained", request, receipt, order]), timeout=timeout)
        issued = json.loads(later_host.succeed(f"cat {order}"))
        assert all(issued[k] == self.order[k] for k in ("receiver", "directory", "descriptor", "claimant"))
        assert all(issued[k] == v for k, v in other.grant.items())
        assert issued["receipt"] == json.loads(other.receipt) and issued["source"] == other.reference

        publisher = f"{root}-publish"
        script = f"#!/bin/sh\n: > {root}-called\nexit 1\n"
        later_host.succeed(shlex.join(["printf", "%s", script]) + f" > {publisher} && chmod 700 {publisher}")
        configure(later_host, config, self.sender | {"publisher": publisher})
        refused(later_host, [*worker, "--deliver-named", config, order, ack], "named delivery refused")
        assert json.loads(later_host.succeed(f"cat {ack}")) == {"order": issued, "report": None}
        later_host.succeed(f"test ! -e {root}-called")
        key = json.loads(other.reference)["key"]
        self.dest.succeed(f"test ! -e {issued['directory']}/received-{key}.delivery.json")
        self.dest.succeed(f"test ! -L {issued['directory']}/received-{key}.root-0")
        self.host.succeed(f"cmp {self.ack} {self.ack}.pending")
        assert self.dest.succeed(f"cat {self.record}") == self.prior
        self.check_calls(2)

    def challenge_contents(self, original):
        # Fault only the receiving guest's view of a dependency. Keep the
        # original inode untouched even if Nix deduplicated its contents.
        dest, output = self.dest, self.row.output
        (shared,) = [p for p in self.row.closure[output][2] if p.endswith("-scheduled-common-one")]
        assert dest.succeed(shlex.join(["cat", shared])) == "scheduled-common-one\n"
        fault = "/run/damaged-input"
        dest.succeed(f"echo scheduled-common-two > {fault} && chmod 0444 {fault}")
        dest.succeed(shlex.join(["mount", "--bind", fault, shared]))
        try:
            assert sole_root(dest, output) == original.root
            assert registered_closure(dest, output) == self.row.closure
            verify = [nix, "--store", "local", "--offline", "store", "verify", "--no-trust", "--"]
            dest.succeed(shlex.join([*verify, output]), timeout=timeout)
            refused(dest, [*verify, shared], "was modified")
            refused(dest, original.recheck, "was modified")
            refused(self.host, self.deliver, "delivery observation unconfirmed: 14 delivery unconfirmed")
            self.host.succeed(f"cmp {self.ack} {self.ack}.pending && test ! -e {self.ack}.new")
            assert dest.succeed(f"cat {self.record}") == self.prior
            self.check_calls(2)
        finally:
            dest.succeed(shlex.join(["umount", shared]))
        assert selected_closure(dest, output) == self.row.closure

    def replay(self, original, browser=None):
        prior = self.dest.succeed(f"cat {self.record}")
        if self.first:
            # Recover the original export only after the later issuance.
            order = self.order_path
            saved = self.host.succeed(f"cat {order}.issuance")
            self.host.succeed(f"unlink {order}")
            self.host.succeed(shlex.join(self.resume), timeout=timeout)
            assert self.host.succeed(f"cat {order}") == self.export
            assert self.host.succeed(f"cat {order}.issuance") == saved
        else:
            self.stop_cache()
        assert self.dest.execute(input_probe(self.source))[0] in (7, 28)
        self.restart_listener(self.sender["maxBytes"])
        self.host.succeed(f"cmp {self.ack} {self.ack}.pending")
        assert self.dest.succeed(f"cat {self.record}") == self.prior
        check_handover(self.host, self.row)
        if not self.first:
            self.challenge_contents(original)
        observed = json.loads(retain_selected(self.host, self.deliver, self.row.output, self.row.closure))
        assert observed["reference"] == original.token and observed["tag"] != original.tag
        caller = self.host.succeed(f"cat {self.ack}")
        assert json.loads(caller) == {"order": self.order, "report": observed}
        fresh = json.loads(retain_selected(self.host, self.check, self.row.output, self.row.closure))
        assert fresh["reference"] == original.token and fresh["tag"] not in (original.tag, observed["tag"])
        assert self.host.succeed(f"cat {self.ack}") == caller
        assert self.dest.succeed(f"cat {self.record}") == prior
        self.check_calls(2)
        assert self.snapshot() == self.history
        check_handover(self.host, self.row)
        print(f"Recovered {self.row.output} from pending sender state with niks3 offline", flush=True)
        self.reconcile(original, prior, {original.tag, observed["tag"], fresh["tag"]}, browser)

    def reconcile(self, original, prior, tags, browser):
        host, ack = self.host, self.ack
        passes = f"{state}/passes"
        inventory = f"{state}/inventory.json"
        wrong = f"{state}/other-assignment.json"

        def completed():
            return int(host.succeed(f"wc -l < {passes}"))

        def summary(line):
            return json.loads(host.succeed(f"sed -n '{line}p' {passes}"))

        def publish(entries):
            configure(host, inventory + ".new", {"entries": entries})
            host.succeed(f"mv {inventory}.new {inventory}")

        # Both orders are pending and writable. A successful timer pass
        # only accounts for the listed sibling, even with both listeners up.
        host.succeed(f"mv {ack}.pending {ack} && systemctl is-active --quiet scheduled-delivery.timer")
        pending = host.succeed(f"cat {ack}")
        assert json.loads(pending) == {"order": self.order, "report": None}
        sibling = json.loads(self.dest.succeed(f"cat {state}/received-1.json"))
        sibling_key = json.loads(self.sibling.reference)["key"]
        record = f"{state}/receiver/received-{sibling_key}.delivery.json"
        assert json.loads(self.dest.succeed(f"cat {record}")) == {"order": self.sibling_order, "report": None}
        peer = {"sender": self.sibling_sender, "ack": self.sibling_ack}
        publish([peer])
        host.wait_until_succeeds(f"test -s {passes} && test $(wc -l < {passes}) -ge 2", timeout=timeout)
        assert summary(1) == {"confirmed": 1, "skipped": 0, "unresolved": 0}
        assert summary(2) == {"confirmed": 0, "skipped": 1, "unresolved": 0}
        host.wait_until_succeeds(
            "test $(systemctl show scheduled-delivery.service -p ActiveState --value) = inactive && "
            "test $(systemctl show scheduled-delivery.service -p ExecMainStatus --value) = 0", timeout=timeout)
        saved_sibling = host.succeed(f"cat {self.sibling_ack}")
        report = json.loads(saved_sibling)["report"]
        assert json.loads(saved_sibling) == {"order": self.sibling_order, "report": report}
        assert json.loads(self.dest.succeed(f"cat {record}")) == json.loads(saved_sibling)
        check_receipt(json.dumps(report), self.sibling.output, self.sibling.closure, sibling["reference"])
        assert report["tag"] != sibling["tag"] and report["reference"] != original.token
        assert host.succeed(f"cat {ack}") == pending
        assert self.dest.succeed(f"cat {self.record}") == prior
        self.check_calls(2)
        check_handover(host, self.row)
        check_handover(host, self.sibling)
        print("The listed sibling confirmed while the omitted sender stayed pending", flush=True)

        # Block only the original sender's confirmation write.
        host.succeed(f"mkdir {ack}.new")
        refused(host, self.deliver, "expected a regular named delivery file")
        assert host.succeed(f"cat {ack}") == pending
        assert self.dest.succeed(f"cat {self.record}") == prior
        host.succeed(f"rm {state}/order.json {state}/issue.json {state}/original.json {state}/wrong-order.json")

        # Same bytes, source handle and receipt. The receiver has never
        # authorized this assignment. It must not block the original order.
        assert self.order["assignment"] == "0"
        configure(host, wrong, {"order": self.order | {"assignment": "1"}, "report": None})
        unchanged = host.succeed(f"cat {wrong}")
        entries = [{"sender": f"{state}/sender.json", "ack": path} for path in (wrong, ack)]
        publish([peer, *entries])
        # Ignore an in-flight singleton pass after the atomic inventory change.
        blocked = completed() + 2
        host.wait_until_succeeds(f"test $(wc -l < {passes}) -ge {blocked}", timeout=timeout)
        assert summary(blocked) == {"confirmed": 0, "skipped": 1, "unresolved": 2}
        assert host.succeed(f"cat {ack}") == pending and host.succeed(f"cat {wrong}") == unchanged
        if browser is not None:
            check_delivered_run(self, browser, "pending")
            assert host.succeed(f"cat {ack}") == pending
        # Restore writable storage only. The timer must launch a new
        # process, recover the order and obtain a fresh receiver report.
        host.succeed(f"rmdir {ack}.new")
        confirmed = shlex.join(["grep", "-Fq", '"confirmed":1'])
        host.wait_until_succeeds(f"head -n $(wc -l < {passes}) {passes} | tail -n +{blocked} | {confirmed}", timeout=timeout)
        saved = host.succeed(f"cat {ack}")
        report = json.loads(saved)["report"]
        assert json.loads(saved) == {"order": self.order, "report": report}
        assert isinstance(report["tag"], str) and report["tag"]
        assert report["reference"] == original.token and report["tag"] not in tags
        assert report["roots"] == self.order["receipt"]["roots"]
        closure = {path: (info["narHash"], info["narSize"], sorted(info["references"]))
                   for path, info in report["closure"].items()}
        assert closure == self.row.closure
        assert host.succeed(f"cat {wrong}") == unchanged
        assert self.dest.succeed(f"cat {self.record}") == prior
        if browser is not None:
            check_delivered_run(self, browser, "confirmed")
        self.dest.succeed("systemctl stop delivery sibling", timeout=timeout)
        if browser is not None:
            check_delivered_run(self, browser, "offline")
        # Allow any in-flight pass to finish and observe another whole
        # pass with both the receiver and the publishing cache offline.
        target = completed() + 2
        host.wait_until_succeeds(f"test $(wc -l < {passes}) -ge {target}", timeout=timeout)
        rows = [json.loads(line) for line in host.succeed(f"head -n {target} {passes}").splitlines()]
        assert rows[-1] == {"confirmed": 0, "skipped": 2, "unresolved": 1}
        assert [row for row in rows if row["confirmed"]] == [
            {"confirmed": 1, "skipped": 0, "unresolved": 0},
            {"confirmed": 1, "skipped": 1, "unresolved": 1},
        ]
        assert host.succeed(f"cat {self.sibling_ack}") == saved_sibling
        host.wait_until_succeeds(
            "test $(systemctl show scheduled-delivery.service -p ActiveState --value) = inactive && "
            "test $(systemctl show scheduled-delivery.service -p ExecMainStatus --value) = 1", timeout=timeout)

        assert host.succeed(f"cat {ack}") == saved and host.succeed(f"cat {wrong}") == unchanged
        self.check_calls(2)
        assert self.snapshot() == self.history
        check_handover(host, self.row)
        print(f"Timer recovered {self.row.output} without reissuing or republishing", flush=True)

    def recover_worker(self, browser, instance, original_worker, deliveries, foreign):
        # Reopen the same managed SQLite authority with an empty process cache.
        host, dest = self.host, self.dest
        paths = [self.ack, self.ack + ".publication", self.sibling_ack, self.sibling_ack + ".publication",
                 f"{boundary}/worker.json", f"{state}/gateway.json"]
        digest = shlex.join(["sha256sum", *paths])
        saved = host.succeed(digest)
        worker = json.loads(host.succeed(f"cat {boundary}/worker.json"))
        assert worker["managedNix"] and worker["ledger"]["backend"] == "named-sqlite"
        assert worker["ledger"]["database"] == ledger and worker["ledger"]["durableLaunches"]
        queue = json.loads(host.succeed(f"cat {state}/gateway.json"))["remote"]["namedQueue"]
        assert queue["resultWorkers"] == workers and not queue.get("readRetainedObservations")
        host.succeed(f"systemctl start {builder['unit']}", timeout=timeout)
        host.wait_for_open_port(builder["port"], addr="127.0.0.1", timeout=timeout)
        replacement = host.succeed(instance).strip()
        assert replacement and replacement != original_worker
        check_delivered_run(self, browser, "worker-restarted")

        # Reuse the provisioned order and trust key. Leave the sibling offline.
        dest.succeed(shlex.join(["systemd-run", "--unit=delivery-readback", *self.listener]))
        dest.wait_for_open_port(self.sender["port"], addr=self.address, timeout=timeout)
        check_delivered_run(self, browser, "receiver-reopened")
        trace_revisions(self, browser, deliveries, foreign)
        assert host.succeed(instance).strip() == replacement
        assert host.succeed(digest) == saved
        assert dest.succeed(f"cat {self.record}") == self.prior
        self.check_calls(2)
        assert self.snapshot() == self.history
        host.succeed(f"systemctl stop {builder['unit']}", timeout=timeout)

    def provision_family(self):
        # The operator transports immutable evidence under the original
        # locks. Authorize from the issuer independently of the ACK pair.
        host, dest = self.host, self.dest
        path = f"{state}/family"
        dest.succeed(f"install -d -m 0700 {path}")

        def snapshot(order, ack, name):
            read = """
import fcntl, json, sys
order, ack = sys.argv[1:]
def load(path, *names):
    with open(path + ".lock", "rb") as lock:
        fcntl.flock(lock, fcntl.LOCK_SH)
        for name in names:
            with open(path + name) as source:
                print(json.dumps(json.load(source)))
load(order, ".issuance")
load(ack, "", ".publication")
"""
            raw = host.succeed(shlex.join([tools["python"], "-c", read, order, ack]))
            issued, saved, companion = map(json.loads, raw.splitlines())
            assert saved["report"] and saved["order"] == issued["order"] and companion == issued
            target = f"{path}/{name}.ack"
            configure(dest, target, saved)
            configure(dest, target + ".publication", companion)
            dest.succeed(f"install -m 0600 /dev/null {target}.lock")
            return {"issued": issued, "ack": target}

        selected = snapshot(f"{state}/sibling-order.json", self.sibling_ack, "selected")
        other = snapshot(self.order_path, self.ack, "other")
        assert selected["issued"]["request"]["selection"] == self.sibling.selection
        assert other["issued"]["request"]["selection"] == self.row.selection
        assert self.sibling.selection and self.row.selection
        assert self.sibling.selection["job"] != self.row.selection["job"]
        policy = {"key": "scheduled-dev", "receiver": self.sibling_order["receiver"],
                  "directory": self.sibling_order["directory"], "first": selected, "remaining": []}
        configure(dest, f"{path}/approved.json", policy)
        configure(dest, f"{path}/crossed.json", policy | {"first": other | {"ack": selected["ack"]}})
        configure(dest, f"{path}/mixed.json", policy | {"remaining": [other]})

    def retain_family(self, delivery):
        # This job selected only dev. The other confirmed job cannot
        # supply a second output or replace the authorized issuance.
        dest, row = self.dest, self.sibling
        assert delivery.build == row and row.selection and row.selection["output"] == "dev"
        path, directory = f"{state}/family", self.sibling_order["directory"]
        run = ["env", f"NIX_CONFIG=extra-trusted-public-keys = {self.public}",
               tools["worker"], "--retain-named-family"]
        approved = [*run, f"{path}/approved.json", "scheduled-dev"]
        refused(dest, [*approved[:-1], "other"], "unexpected receiving family key")
        refused(dest, [*run, f"{path}/crossed.json", "scheduled-dev"], "conflicting scheduled publication")
        refused(dest, [*run, f"{path}/mixed.json", "scheduled-dev"], "receiving family unavailable")
        dest.succeed(f"test ! -e {directory}/scheduled-dev.json && test ! -e {directory}/other.json")
        assert sole_root(dest, row.output) == delivery.root

        def capture(source):
            reply = json.loads(dest.succeed(shlex.join(approved), timeout=timeout))
            assert reply["source"] == source
            receipt = reply["receipt"]
            check_receipt(json.dumps(receipt), row.output, row.closure)
            return receipt

        first = capture("members")
        assert first["reference"] != delivery.token
        assert json.loads(first["reference"])["key"] == "scheduled-dev"
        # After all ordinary receiver assertions, remove only this member
        # link. The family must protect the output independently through GC.
        dest.succeed(shlex.join(["unlink", delivery.root]))
        dest.succeed(shlex.join([nix_store, "--store", "local", "--gc"]), timeout=timeout)
        assert sole_root(dest, row.output) == f"{directory}/scheduled-dev.root-0"
        refused(dest, delivery.recheck, "destination retention is not active")
        replay = capture("existing")
        assert replay["tag"] != first["tag"] and replay == first | {"tag": replay["tag"]}
        assert selected_closure(dest, row.output) == row.closure
