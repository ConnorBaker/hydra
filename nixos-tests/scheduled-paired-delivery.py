# One trusted operator order per provider. The test supplies the join to
# the grant checked against the jobset, selection and worker transcript.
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
        admission, _ = builder_join(host, builder, f"{row.grant['request']}-0-0")
        assert admission["operation"] == row.grant["operation"]
        self.order = row.grant | {
            "claimant": admission["claimant"], "descriptor": admission["descriptor"],
            "receiver": route["receiver"], "directory": directory,
            "source": row.reference, "receipt": json.loads(row.receipt),
        }
        order = f"{state}/order.json"
        listener = f"{state}/listener.json"
        sender = f"{state}/sender.json"
        publisher = f"{state}/publish"
        for machine in (host, dest):
            configure(machine, order, self.order)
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
        cache_env = host.succeed(f"cat {state}/cache.env").strip()
        env = ["env", cache_env, "NIX_REMOTE=local", f"NIKS3_SERVER_URL={output_url('127.0.0.1')}",
               "NIKS3_AUTH_TOKEN_FILE=/run/scheduled-niks3/token", tools["worker"]]
        self.deliver = [*env, "--deliver-named", sender, order, self.ack]
        self.check = [*env, "--check-named-delivery", sender, order, self.ack]
        self.history = self.snapshot()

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
