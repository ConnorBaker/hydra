# Run only after the alternate scheduled delivery has finished its recovery
# checks. Use a new scoped token, signed derivation, order and sender state.
def approved_build(host, producer, dest, client, executor, transfer=None):
    remote = executor is not host
    name = "managed-remote" if transfer else ("direct-remote" if remote else "direct-managed")
    marker = "echo $dev >> /headless/started; " if remote and not transfer else ""
    payload = "managed remote" if transfer else ("approved remote" if remote else "approved")
    expression = f"""
      derivation {{
        name = "{name}";
        system = "{tools['system']}";
        builder = builtins.storePath "{tools['bash']}" + "/bin/bash";
        input = builtins.toFile "direct-input" "{payload}";
        outputs = [ "out" "dev" ];
        allowSubstitutes = false;
        args = [ "-ec" "{marker}echo $input > $dev; echo unselected > $out" ];
      }}
    """
    instantiate = ["nix-instantiate", "--store", "local", "--eval-store", "local", "--expr", expression]
    drv = producer.succeed(shlex.join(instantiate)).strip()
    paths = producer.succeed(shlex.join([nix_store, "--store", "local", "-q", "--outputs", drv])).splitlines()
    (dev,) = [path for path in paths if path.endswith(f"-{name}-dev")]
    (out,) = [path for path in paths if path.endswith(f"-{name}")]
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

    prefix = "managed-remote" if transfer else ("foreground" if remote else "direct")
    ingress = f"{state}/{prefix}-ingress.json"
    queue_file = f"{state}/queue.json"
    queue = json.loads(host.succeed(f"cat {queue_file}"))
    pins = json.loads(host.succeed(shlex.join([tools["scheduler"], "named-pins", queue_file])))
    if remote:
        queue_file = f"{state}/foreground-queue.json"
        queue = remote_queue(host, producer, executor, pins, queue, ingress, transfer)
        configure(host, queue_file, queue)
    else:
        host.succeed("systemctl stop scheduled-delivery.timer scheduled-delivery.service scheduled-web")
        host.succeed(f"systemctl start {builder['unit']}")
        host.wait_for_open_port(builder["port"], addr="127.0.0.1", timeout=timeout)

    def once(command):
        return shlex.join([tools["scheduler"], command, queue_file, "--once"])

    scope = {"authority": "ci", **pins}
    identity = scope | {"token": f"{prefix}/dev"}
    build = {"source": name, "inputManifestSha256": digest, "storeDir": "/nix/store",
             "derivationPath": drv, "outputName": "dev", "expectedPath": dev, "policy": "release"}
    target = {"build": build, "originStore": "local", "placements": [placement]}
    saved = f"{state}/{prefix}-submission.json"
    configure(host, ingress, scope | {"queue": queue, "targets": [target]})
    configure(host, saved, {"identity": identity, "build": build})
    endpoint = "127.0.0.1:18081"
    host.succeed(shlex.join(["systemd-run", f"--unit={prefix}-ingress", "--service-type=exec",
                             tools["ingress"], ingress, endpoint]))
    host.wait_for_open_port(18081, addr="127.0.0.1", timeout=timeout)
    submit = [tools["directClient"], endpoint, saved]
    if transfer:
        host.succeed(shlex.join([*submit, "drop"]))
        host.succeed(f"systemctl restart {prefix}-ingress")
        host.wait_for_open_port(18081, addr="127.0.0.1", timeout=timeout)
    request = host.succeed(shlex.join([*submit, "recover" if transfer else "registered"])).strip()
    assert request.isdecimal() and int(request) >= 2**63
    report = host.succeed(once("reconcile"), timeout=timeout)
    if remote:
        rows = [json.loads(line) for line in report.splitlines() if line.startswith("{")]
        (plan,) = [row for row in rows if row["event"] == "planning"]
        assert plan["mode"] == "remote" and plan["status"] == "proposed" and plan["readyRequests"] == 1
        check_selection(rows, plan, "realization", placement, {request})
        check_absent(executor, drv, dependency, dev, out)
        executor.succeed("test ! -s /run/headless/started")
    host.succeed(shlex.join([*submit, "held", request]))
    check_absent(host, drv, dependency, dev, out)
    where = f"request_id='{request}' AND generation='0' AND operation='29' AND assignment='0' AND claimant='19'"
    descriptor = read(host, ledger, f"SELECT CAST(descriptor AS TEXT) FROM hydra_resource_reserved_grants "
                      f"WHERE {where} AND slot_held=1")
    assert json.loads(descriptor)["demand"] == placement["demand"]
    assert charge(host, request, "29") == f"{build_resource}|1"
    done = query(ledger, f"SELECT state FROM hydra_resource_reserved_requests WHERE request_id='{request}'")
    host.wait_until_succeeds(once("execute-realizations") + " && " + done + " | grep -Fx succeeded",
                             timeout=timeout)
    released = query(ledger, f"SELECT slot_held FROM hydra_resource_reserved_grants WHERE {where}")
    host.wait_until_succeeds(released + " | grep -Fx 0", timeout=timeout)
    assert executor.succeed(shlex.join(["sha256sum", drv])).split()[0] == digest
    assert executor.succeed(shlex.join(["cat", dev])).strip() == dependency
    for path in (drv, dependency):
        producer.succeed(cache_requests(client, path) + " | grep -F ' 200 '")
    check_absent(producer, dev, out)
    if remote:
        # Replay the submission and rerun the consumer with the worker live.
        host.succeed(shlex.join([*submit, "released", request]))
        host.succeed(once("execute-realizations"), timeout=timeout)
        assert set(selected_closure(executor, dev)) == {dev, dependency}
        if not transfer:
            assert executor.succeed("cat /run/headless/started").splitlines() == [dev]
        (invocation,) = executor.succeed(f"cat {state}/builds").splitlines()
        assert invocation.split()[-1] == f"{drv}^dev"
        check_absent(host, drv, dependency, dev, out)
        check_absent(dest, drv, dependency, dev, out)
        if transfer:
            delivery = publish_remote(host, executor, dest, transfer, request, identity, build, out,
                                      dependency, descriptor, submit, once)
        else:
            refuse_foreground_delivery(host, executor, pins, request, ingress, identity, build)
            executor.shutdown()
        host.succeed("systemctl stop direct-authority direct-planner")
        producer.succeed("systemctl stop scheduled-cache")
    host.succeed(f"systemctl restart {prefix}-ingress")
    host.wait_for_open_port(18081, addr="127.0.0.1", timeout=timeout)
    host.succeed(shlex.join([*submit, "released", request]))
    host.succeed(f"systemctl stop {prefix}-ingress")
    if transfer:
        return delivery
    return request, descriptor, ingress, identity, build, out, dependency


def direct_build(host, producer, dest, client):
    request, descriptor, ingress, identity, build, out, dependency = approved_build(host, producer, dest, client, host)
    drv, dev = build["derivationPath"], build["expectedPath"]
    admission, transcript = builder_join(host, builder, f"{request}-0-0")
    assert admission["descriptor"] == descriptor and admission["operation"] == placement["operation"]
    (result,) = json.loads(json.loads(transcript)["report"])
    assert result["drvPath"] == drv and result["outputs"] == {"dev": dev}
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


def remote_queue(host, producer, executor, pins, queue, ingress, transfer):
    # The original managed worker remains offline. Only the controller can
    # open the queue files. The executor gets its pinned authority over RPC.
    host.fail(f"systemctl is-active --quiet {builder['unit']}")
    authority = f"{state}/direct-authority.json"
    managed = json.loads(host.succeed(f"cat {boundary}/worker.json"))
    policy = {"receiver": transfer.sender["receiver"], "directory": f"{state}/receiver"} if transfer else None
    delivery = {"managedIngress": ingress, "destination": policy} if transfer else {}
    configure(host, authority, pins | {"ledger": managed["ledger"]} | delivery)
    controller_ip = tools["alternateController"]
    port = tools["authorityPort"]
    host.succeed(shlex.join(["systemd-run", "--unit=direct-authority", tools["worker"],
                             "--serve-named-authority", authority, f"{controller_ip}:{port}"]))
    executor.wait_for_open_port(port, addr=controller_ip, timeout=timeout)
    planner = {"host": "127.0.0.1", "port": tools["plannerPort"]}
    host.succeed(shlex.join(["systemd-run", "--unit=direct-planner", tools["scheduler"],
                             f"127.0.0.1:{tools['plannerPort']}"]))
    host.wait_for_open_port(tools["plannerPort"], addr="127.0.0.1", timeout=timeout)
    executor.succeed(f"install -d -m 0700 {state} && install -d -m 0755 /run/headless && "
                     "install -m 0666 /dev/null /run/headless/started")
    public = producer.succeed(f"{nix} key convert-secret-to-public < {key}").strip()
    trust = configure_trust(executor, "foreground-base", public)
    config = f"{state}/foreground-worker.json"
    if transfer:
        executor.succeed(f"install -d -m 0700 {boundary}")
        executor.succeed(shlex.join([tools["worker"], "--init-managed-nix", f"{boundary}/execution"]))
        configure(executor, f"{state}/destination.json", policy)
        executor.succeed(shlex.join(["printf", "%s", f"NIX_CONFIG={trust}"]) + f" > {state}/cache.env")
    else:
        executor.succeed(f"mv {state}/builds {state}/managed-builds")
    configure(executor, config, {
        "nix": tools["buildNix"], "nixStore": nix_store, "launchScopes": managed["launchScopes"],
        "namedAuthority": pins | {"host": controller_ip, "port": port, "claimant": placement["claimant"],
                                  "trustDirectSuccess": not transfer},
    } | ({"managedNix": managed["managedNix"]} if transfer else {}))
    worker = workers[0] | {"host": tools["executor"]}
    executor.succeed(shlex.join(["systemd-run", "--unit=direct-worker", f"--setenv=NIX_CONFIG={trust}",
                                 tools["worker"], config, f"{worker['host']}:{worker['port']}"]))
    host.wait_for_open_port(builder["port"], addr=tools["executor"], timeout=timeout)
    return queue | {"realizationWorkers": [worker], "remotePlanner": planner, "reportAuthority": pool["pool"]}


def refuse_foreground_delivery(host, executor, pins, request, ingress, identity, build):
    grant = f"{state}/foreground-grant.json"
    key = pins | {"request": request, "generation": "0", "operation": placement["operation"], "assignment": "0"}
    retained = f"{state}/retained"
    order = f"{state}/foreground-order.json"
    remote = f"{state}/foreground-worker.json"
    configure(executor, grant, key)
    refused(executor, [tools["worker"], "--retain-named", remote, retained, grant],
            "retention requires a managed named-sqlite worker")

    # Challenge the original managed worker with the exact new winning grant
    # and the genuine source reference and receipt from the prior delivery.
    # Reading the shared ledger cannot supply the missing execution claim.
    configure(host, grant, key)
    prior = json.loads(host.succeed(f"cat {state}/direct-issue.json"))
    assert prior["request"] != request and prior["token"] != identity["token"]
    challenge = f"{state}/foreground-issue.json"
    configure(host, challenge, prior | identity | key | {"build": build})
    worker = ["env", host.succeed(f"cat {state}/cache.env").strip(), tools["worker"]]
    local = f"{boundary}/worker.json"
    refused(host, [*worker, "--retain-named", local, retained, grant], "missing managed launch claim")
    refused(host, [*worker, "--issue-direct", local, retained, ingress, challenge,
                   f"{state}/direct-receipt.json", order], "missing managed launch claim")
    host.succeed(f"test ! -e {order} && test ! -e {order}.direct")


def publish_remote(host, executor, dest, transfer, request, identity, build, out, dependency, descriptor, submit, once):
    dev, drv = build["expectedPath"], build["derivationPath"]
    closure = selected_closure(executor, dev)
    assert set(closure) == {dev, dependency}
    grant = {"history": identity["history"], "scope": identity["scope"], "request": request,
             "generation": "0", "operation": placement["operation"], "assignment": "0"}
    registry = f"{state}/retained"
    provisional = f"{boundary}/execution/output-{request}-0-0/result-dev"
    assert sole_root(executor, dev) == provisional
    admission, transcript = builder_join(executor, builder, f"{request}-0-0")
    assert admission["descriptor"] == descriptor and admission["operation"] == placement["operation"]
    (result,) = json.loads(json.loads(transcript)["report"])
    assert result["drvPath"] == drv and result["outputs"] == {"dev": dev}
    executor.succeed("systemctl stop direct-worker")
    host.succeed("systemctl restart direct-authority")
    executor.wait_for_open_port(tools["authorityPort"], addr=tools["alternateController"], timeout=timeout)
    config = f"{state}/foreground-worker.json"
    env = executor.succeed(f"cat {state}/cache.env").strip()
    worker = ["env", env, tools["worker"]]
    executor.succeed(shlex.join(["systemd-run", "--unit=remote-replacement", f"--setenv={env}",
                                 tools["worker"], config, f"{tools['executor']}:{builder['port']}"]))
    host.wait_for_open_port(builder["port"], addr=tools["executor"], timeout=timeout)
    host.succeed(shlex.join([*submit, "released", request]))
    host.succeed(once("reconcile"), timeout=timeout)
    host.succeed(once("execute-realizations"), timeout=timeout)
    (invocation,) = executor.succeed(f"cat {state}/builds").splitlines()
    assert invocation.split()[-1] == f"{drv}^dev"
    grant_file = f"{state}/managed-grant.json"
    retain = [*worker, "--retain-named", config, registry, grant_file]
    configure(executor, grant_file, grant)
    receipt = retain_selected(executor, retain, dev, closure)
    permanent = f"{registry}/named-{identity['history']}-{request}-0.root-0"
    row = RetainedBuild(retain, dev, closure, receipt, {drv, out}, provisional, permanent, grant)
    check_handover(executor, row)
    retain_selected(executor, retain, dev, closure, row.reference)

    # A second, deliberately independent enrollment selects exactly the same
    # path and closure. Its real receipt must not authorize the first request.
    peer = f"{state}/peer.json"
    configure(host, peer, {"identity": identity | {"token": "peer/dev"}, "build": build})
    retry = [*submit[:-1], peer]
    other = host.succeed(shlex.join([*retry, "registered"])).strip()
    assert other != request
    host.succeed(once("reconcile"), timeout=timeout)
    host.succeed(shlex.join([*retry, "held", other]))
    host.wait_until_succeeds(once("execute-realizations") + " && " + shlex.join([*retry, "released", other]),
                             timeout=timeout)
    executor.succeed("systemctl stop remote-replacement")
    first, second = executor.succeed(f"cat {state}/builds").splitlines()
    assert first == invocation and second.split()[-1] == f"{drv}^dev"
    peer_grant = f"{state}/peer-grant.json"
    configure(executor, peer_grant, grant | {"request": other})
    foreign = json.loads(retain_selected(executor, [*retain[:-1], peer_grant], dev, closure))
    assert foreign["reference"] != row.reference
    order, original, issue, sender, ack = (f"{state}/remote-{part}.json"
                                          for part in ("order", "receipt", "issue", "sender", "ack"))
    policy = f"{state}/destination.json"
    target = json.loads(executor.succeed(f"cat {policy}"))
    selection = identity | grant | target | {"build": build, "source": row.reference}
    issue_command = [*worker, "--issue-direct", config, registry, policy, issue, original, order]
    configure(executor, original, foreign)
    configure(executor, issue, selection | {"source": foreign["reference"]})
    refused(executor, issue_command, "retention reference does not match")
    configure(executor, original, json.loads(receipt))
    configure(executor, issue, selection | {"receiver": "unapproved"})
    refused(executor, issue_command, "unexpected managed delivery destination")
    executor.succeed(f"test ! -e {order} && test ! -e {order}.direct")
    configure(executor, issue, selection)
    executor.succeed(shlex.join(issue_command), timeout=timeout)
    raw = executor.succeed(f"cat {order}")
    issued = json.loads(raw)
    assert issued["descriptor"] == descriptor and issued["receipt"] == json.loads(receipt)
    assert all(issued[k] == value for k, value in grant.items())
    assert json.loads(executor.succeed(f"cat {order}.direct"))["request"] == selection
    executor.succeed(f"unlink {order}")
    executor.succeed(shlex.join(issue_command), timeout=timeout)
    assert executor.succeed(f"cat {order}") == raw
    return receive_remote(host, executor, dest, transfer, row, order, issued, sender, ack, env)


def receive_remote(host, executor, dest, transfer, row, order, issued, sender, ack, env):
    host.succeed("systemctl start niks3.service", timeout=timeout)
    dest.wait_until_succeeds(input_probe(transfer.source), timeout=timeout)
    check_absent(dest, *row.closure, *row.controls)
    configure(dest, order, issued)
    directory = issued["directory"]
    listener = [*transfer.listener[:-1], order]
    listener_config = listener[-2]
    config = json.loads(dest.succeed(f"cat {listener_config}"))
    # The request and Need reply fit, but the final report is too large.
    # The receiving history must already identify the original order.
    configure(dest, listener_config, config | {"maxBytes": len(executor.succeed(f"cat {order}").encode())})
    dest.succeed(shlex.join(["systemd-run", "--unit=remote-receiver", *listener]))
    dest.wait_for_open_port(transfer.sender["port"], addr=transfer.address, timeout=timeout)
    token = f"{state}/upload-token"
    calls = f"{state}/remote-pushes"
    publisher = f"{state}/remote-publisher"
    script = f"""#!/bin/sh
set -eu
export PATH=/run/current-system/sw/bin
echo "$*" >> {calls}
exec /run/current-system/sw/bin/niks3 "$@"
"""
    executor.succeed(shlex.join(["printf", "%s", script]) + f" > {publisher} && chmod 700 {publisher}")
    # Disposable VM-only upload credential. The CI client and receiver
    # have neither a publisher configuration nor access to the sender state.
    secret = host.succeed("cat /run/scheduled-niks3/token").strip()
    executor.succeed("umask 077; " + shlex.join(["printf", "%s", secret]) + f" > {token}")
    configure(executor, sender, transfer.sender | {"publisher": publisher})
    deliver = ["env", env, "NIX_REMOTE=local", f"NIKS3_SERVER_URL={transfer.source}",
               f"NIKS3_AUTH_TOKEN_FILE={token}", tools["worker"], "--deliver-named", sender, order, ack]
    refused(executor, deliver, "delivery reply exceeds limit")
    assert json.loads(executor.succeed(f"cat {ack}")) == {"order": issued, "report": None}
    record = f"{directory}/received-{json.loads(row.reference)['key']}.delivery.json"
    saved = json.loads(dest.succeed(f"cat {record}"))
    assert saved["order"] == issued and saved["report"]
    check_receipt(json.dumps(saved["report"]), row.output, row.closure)
    transfer.stop_cache()
    executor.succeed(f"unlink {token}")
    configure(dest, listener_config, config)
    dest.succeed("systemctl restart remote-receiver")
    dest.wait_for_open_port(transfer.sender["port"], addr=transfer.address, timeout=timeout)
    confirmed = json.loads(retain_selected(executor, deliver, row.output, row.closure, None))
    assert confirmed["reference"] == saved["report"]["reference"]
    assert json.loads(executor.succeed(f"cat {ack}")) == {"order": issued, "report": confirmed}
    assert executor.succeed(f"cat {calls}").splitlines() == [f"push {row.output}"]
    dest.succeed("systemctl stop remote-receiver")
    receipt = f"{state}/remote-receipt.json"
    expected = f"{state}/remote-confirmed.json"
    configure(dest, receipt, json.loads(row.receipt))
    configure(dest, expected, confirmed)
    worker = ["/run/current-system/sw/bin/env", listener[2], tools["worker"]]
    args = [directory, receipt, row.reference]
    observe = [*worker, "--observe-received", *args]
    recheck = [*worker, "--recheck-received", *args, expected]
    root = f"{directory}/received-{json.loads(row.reference)['key']}.root-0"
    assert sole_root(dest, row.output) == root and selected_closure(dest, row.output) == row.closure
    check_absent(dest, *row.controls)
    return Delivery(row, observe, confirmed["reference"], root, confirmed["tag"], recheck)
