# The operator chooses one recorded trigger and segmented selection. Only
# the packaged issuer constructs the order, after worker garbage collection.
def issue_order(host, row, receiver, directory, order, cache_env):
    assert row.selection is not None
    request = f"{state}/issue.json"
    receipt = f"{state}/original.json"
    issue = {
        "receiver": receiver, "directory": directory, "source": row.reference,
        "history": row.grant["history"], "scope": row.grant["scope"], "selection": row.selection,
    }
    configure(host, receipt, json.loads(row.receipt))
    command = ["env", cache_env, tools["worker"], "--issue-named", f"{boundary}/worker.json",
               f"{state}/retained", request, receipt]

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
    issue_command = shlex.join([*command, order])
    host.succeed(issue_command, timeout=timeout)
    raw = host.succeed(f"cat {order}")
    saved = host.succeed(f"cat {order}.issuance")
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
    def __init__(self, host, dest, source, public, row):
        self.host, self.dest, self.source, self.row = host, dest, source, row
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
        listener = f"{state}/listener.json"
        sender = f"{state}/sender.json"
        publisher = f"{state}/publish"
        self.history = self.snapshot()
        cache_env = host.succeed(f"cat {state}/cache.env").strip()
        raw = issue_order(host, row, route["receiver"], directory, order, cache_env)
        self.order = json.loads(raw)
        dest.succeed("umask 077; " + shlex.join(["printf", "%s", raw]) + f" > {order}")
        assert dest.succeed(f"cat {order}") == raw
        configure(dest, listener, route | {"directory": directory, "cache": source})
        configure(host, sender, route | {"directory": f"{state}/retained", "deadlineMs": 60000,
                                         "publisher": publisher})
        dest.succeed(shlex.join([
            "systemd-run", "--unit=delivery", "--service-type=exec", "/run/current-system/sw/bin/env",
            f"NIX_CONFIG=extra-trusted-public-keys = {public}", tools["worker"],
            "--serve-named-receiver", listener, order,
        ]))
        dest.wait_for_open_port(tools["receiverPort"], addr=self.address, timeout=timeout)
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

    def install(self):
        raw = retain_selected(self.host, self.deliver, self.row.output, self.row.closure)
        confirmed = {"order": self.order, "report": json.loads(raw)}
        assert json.loads(self.host.succeed(f"cat {self.ack}")) == confirmed
        saved = json.loads(self.dest.succeed(f"cat {self.record}"))
        assert saved == confirmed
        self.check_calls(2)
        return json.dumps(saved["report"])

    def replay(self, original):
        # Simulate lost caller confirmation by restoring only its pre-call
        # file. The worker, receiver and their registry histories never roll back.
        prior = self.dest.succeed(f"cat {self.record}")
        self.host.succeed("systemctl stop niks3.socket niks3.service", timeout=timeout)
        assert self.dest.execute(input_probe(self.source))[0] in (7, 28)
        self.dest.succeed("systemctl restart delivery", timeout=timeout)
        self.dest.wait_for_open_port(tools["receiverPort"], addr=self.address, timeout=timeout)
        self.host.succeed(f"cp {self.ack}.pending {self.ack}")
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
        self.dest.succeed("systemctl stop delivery", timeout=timeout)
        print(f"Recovered {self.row.output} after simulated caller loss with niks3 offline", flush=True)
