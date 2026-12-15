# Run only after the alternate scheduled delivery has finished its recovery
# checks. Use a new scoped token, signed derivation, order and sender state.
def direct_build(host, producer, dest, client):
    expression = f"""
      derivation {{
        name = "direct-managed";
        system = "{tools['system']}";
        builder = builtins.storePath "{tools['bash']}" + "/bin/bash";
        input = builtins.toFile "direct-input" "approved";
        outputs = [ "out" "dev" ];
        allowSubstitutes = false;
        args = [ "-ec" "echo $input > $dev; echo unselected > $out" ];
      }}
    """
    instantiate = ["nix-instantiate", "--store", "local", "--eval-store", "local", "--expr", expression]
    drv = producer.succeed(shlex.join(instantiate)).strip()
    paths = producer.succeed(shlex.join([nix_store, "--store", "local", "-q", "--outputs", drv])).splitlines()
    (dev,) = [path for path in paths if path.endswith("-direct-managed-dev")]
    (out,) = [path for path in paths if path.endswith("-direct-managed")]
    refs = producer.succeed(shlex.join([nix_store, "--store", "local", "-q", "--references", drv])).splitlines()
    (dependency,) = [path for path in refs if path.endswith("-direct-input")]
    check_absent(producer, dev, out)
    check_absent(host, drv, dependency, dev, out)
    check_absent(dest, drv, dependency, dev, out)
    digest = producer.succeed(shlex.join(["sha256sum", drv])).split()[0]
    producer.succeed(shlex.join([nix, "copy", "--derivation", "--from", "local", "--to",
                                 f"file://{published}?secret-key={key}", "--", drv]), timeout=timeout)
    producer.succeed(f"grep '^Sig: scheduled:' {published}/{narinfo(drv)} && systemctl start scheduled-cache")
    producer.wait_for_open_port(tools["cachePort"], timeout=timeout)

    host.succeed("systemctl stop scheduled-delivery.timer scheduled-delivery.service scheduled-web")
    host.succeed(f"systemctl start {builder['unit']}")
    host.wait_for_open_port(builder["port"], addr="127.0.0.1", timeout=timeout)
    queue = json.loads(host.succeed(f"cat {state}/queue.json"))
    pins = json.loads(host.succeed(shlex.join([tools["scheduler"], "named-pins", f"{state}/queue.json"])))
    scope = {"authority": "ci", **pins}
    identity = scope | {"token": "direct-release/dev"}
    build = {"source": "direct-managed", "inputManifestSha256": digest, "storeDir": "/nix/store",
             "derivationPath": drv, "outputName": "dev", "expectedPath": dev, "policy": "release"}
    target = {"build": build, "originStore": "local", "placements": [placement]}
    ingress = f"{state}/direct-ingress.json"
    saved = f"{state}/direct-submission.json"
    configure(host, ingress, scope | {"queue": queue, "targets": [target]})
    configure(host, saved, {"identity": identity, "build": build})
    endpoint = "127.0.0.1:18081"
    host.succeed(shlex.join(["systemd-run", "--unit=direct-ingress", "--service-type=exec",
                             tools["ingress"], ingress, endpoint]))
    host.wait_for_open_port(18081, addr="127.0.0.1", timeout=timeout)
    submit = [tools["directClient"], endpoint, saved]
    request = host.succeed(shlex.join([*submit, "registered"])).strip()
    assert request.isdecimal() and int(request) >= 2**63
    host.succeed(scheduler("reconcile"), timeout=timeout)
    host.succeed(shlex.join([*submit, "held", request]))
    check_absent(host, drv, dependency, dev, out)
    where = f"request_id='{request}' AND generation='0' AND operation='29' AND assignment='0' AND claimant='19'"
    descriptor = read(host, ledger, f"SELECT CAST(descriptor AS TEXT) FROM hydra_resource_reserved_grants "
                      f"WHERE {where} AND slot_held=1")
    assert json.loads(descriptor)["demand"] == placement["demand"]
    assert charge(host, request, "29") == f"{build_resource}|1"
    done = query(ledger, f"SELECT state FROM hydra_resource_reserved_requests WHERE request_id='{request}'")
    host.wait_until_succeeds(scheduler("execute-realizations") + " && " + done + " | grep -Fx succeeded",
                             timeout=timeout)
    released = query(ledger, f"SELECT slot_held FROM hydra_resource_reserved_grants WHERE {where}")
    host.wait_until_succeeds(released + " | grep -Fx 0", timeout=timeout)
    host.succeed("systemctl restart direct-ingress")
    host.wait_for_open_port(18081, addr="127.0.0.1", timeout=timeout)
    host.succeed(shlex.join([*submit, "released", request]))
    host.succeed("systemctl stop direct-ingress")
    admission, transcript = builder_join(host, builder, f"{request}-0-0")
    assert admission["descriptor"] == descriptor and admission["operation"] == placement["operation"]
    (result,) = json.loads(json.loads(transcript)["report"])
    assert result["drvPath"] == drv and result["outputs"] == {"dev": dev}
    assert host.succeed(shlex.join(["sha256sum", drv])).split()[0] == digest
    assert host.succeed(shlex.join(["cat", dev])).strip() == dependency
    for path in (drv, dependency):
        producer.succeed(cache_requests(client, path) + " | grep -F ' 200 '")
    check_absent(producer, dev, out)
    row = retain_build(host, request, drv, {"dev": dev, "out": out}, dependency, False)
    assert set(row.closure) == {dev, dependency}
    assert all(identity[k] == row.grant[k] for k in ("scope", "history"))
    return row, ingress, identity, build


def direct_delivery(host, producer, dest, client, transfer):
    row, ingress, identity, build = direct_build(host, producer, dest, client)
    worker = ["env", host.succeed(f"cat {state}/cache.env").strip(), tools["worker"]]
    order, receipt, request, sender, ack = (f"{state}/direct-{part}.json"
                                           for part in ("order", "receipt", "issue", "sender", "ack"))
    directory = f"{state}/receiver"
    configure(host, receipt, json.loads(row.receipt))
    issue = row.grant | identity | {"build": build, "source": row.reference,
                                    "receiver": transfer.sender["receiver"], "directory": directory}
    issue_command = [*worker, "--issue-direct", f"{boundary}/worker.json", f"{state}/retained",
                     ingress, request, receipt, order]
    configure(host, request, issue)
    host.succeed(shlex.join(issue_command), timeout=timeout)
    raw = host.succeed(f"cat {order}")
    binding = host.succeed(f"cat {order}.direct")
    issued = json.loads(raw)
    assert json.loads(binding)["request"] == issue and json.loads(binding)["order"] == issued
    assert all(issued[k] == value for k, value in row.grant.items())
    assert issued["source"] == row.reference and issued["receipt"] == json.loads(row.receipt)
    host.succeed(f"unlink {order}")
    configure(host, request, issue | {"token": "another"})
    refused(host, issue_command, "direct delivery request or receipt changed")
    host.succeed(f"test ! -e {order}")
    configure(host, request, issue)
    host.succeed(shlex.join(issue_command), timeout=timeout)
    assert host.succeed(f"cat {order}") == raw and host.succeed(f"cat {order}.direct") == binding

    # The previous listener is stopped. Keep the same trusted endpoint and
    # cache key, but provision a fresh listener with just the new order.
    check_absent(dest, *row.closure, *row.controls)
    host.succeed("systemctl start niks3.service", timeout=timeout)
    dest.wait_until_succeeds(input_probe(transfer.source), timeout=timeout)
    dest.succeed("umask 077; " + shlex.join(["printf", "%s", raw]) + f" > {order}")
    listener = [*transfer.listener[:-1], order]
    dest.succeed(shlex.join(["systemd-run", "--unit=direct-receiver", *listener]))
    dest.wait_for_open_port(transfer.sender["port"], addr=transfer.address, timeout=timeout)
    calls = f"{state}/direct-publishes"
    publisher = f"{state}/direct-publish"
    script = f"""#!/bin/sh
set -eu
export PATH=/run/current-system/sw/bin
echo "$*" >> {calls}
exec /run/current-system/sw/bin/niks3 "$@"
"""
    host.succeed(shlex.join(["printf", "%s", script]) + f" > {publisher} && chmod 700 {publisher}")
    configure(host, sender, transfer.sender | {"publisher": publisher})
    deliver = [*transfer.deliver[:-3], sender, order, ack]
    confirmed = json.loads(retain_selected(host, deliver, row.output, row.closure))
    record = f"{directory}/received-{json.loads(row.reference)['key']}.delivery.json"
    for machine, path in ((host, ack), (dest, record)):
        assert json.loads(machine.succeed(f"cat {path}")) == {"order": issued, "report": confirmed}
    assert confirmed["reference"] != row.reference
    assert selected_closure(dest, row.output) == row.closure
    check_absent(dest, *row.controls)
    assert host.succeed(f"cat {calls}").splitlines() == [f"push {row.output}"]
    host.succeed(f"systemctl stop {builder['unit']}", timeout=timeout)
    host.fail(f"systemctl is-active --quiet {builder['unit']}")
    transfer.stop_cache()
    producer.succeed("systemctl stop scheduled-cache")
    token = confirmed["reference"]
    repeated = json.loads(retain_selected(host, deliver, row.output, row.closure))
    assert repeated["reference"] == token and repeated["tag"] != confirmed["tag"]
    assert json.loads(host.succeed(f"cat {ack}"))["report"] == confirmed
    assert host.succeed(f"cat {calls}").splitlines() == [f"push {row.output}"]
    dest.succeed("systemctl stop direct-receiver")
    saved = f"{state}/direct-confirmed.json"
    configure(dest, receipt, json.loads(row.receipt))
    configure(dest, saved, confirmed)
    receiver_worker = ["/run/current-system/sw/bin/env", listener[2], tools["worker"]]
    args = [directory, receipt, row.reference]
    observe = [*receiver_worker, "--observe-received", *args]
    recheck = [*receiver_worker, "--recheck-received", *args, saved]
    root = f"{directory}/received-{json.loads(row.reference)['key']}.root-0"
    assert sole_root(dest, row.output) == root
    return Delivery(row, observe, token, root, confirmed["tag"], recheck)
