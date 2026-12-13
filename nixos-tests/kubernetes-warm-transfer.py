# One journal and three managed profiles. Only the winning worker
# should fetch payloads, even when both workers inspect the metadata.
import hashlib

locality = tools["locality"]
assert type(locality) is bool
winner = expected_worker(2)
labels = ("base", "burst", "reuse")
inputs = ("base", "burst", "burst")
sources = [source_for(path) for path in (tools["jobs"], tools["burstJobs"], tools["reuseJobs"])]
profiles = jobs
journals = (kube2,) * len(jobs)
route_index = (0,) * len(jobs)
evaluator_file = f"{directory}/evaluator.json"
settings = {
    "journal": f"{directory}/reports.sqlite", "iets": tools["iets"], "sqlite": tools["sqlite"],
    "managedIets": {"directory": f"{directory}/managed", "systemdRun": tools["systemdRun"]},
    "profiles": [src | {"key": profile, "bindingDescriptor": {"managedExecution": "systemd-cgroup-v2"}}
                 for src, profile in zip(sources, profiles, strict=True)],
}


def serve(index):
    # A listener has one publication profile. Change it only after seal.
    config(evaluator_file, settings | {"derivationPublication": publication(profiles[index], [selection])})
    kube2.succeed("systemctl start scheduled-evaluator")
    kube2.wait_for_open_port(tools["evaluatorPort"], timeout=timeout)


def planning(index, events):
    rows = [json.loads(line) for line in events.splitlines() if line.startswith("{")]
    (plan,) = [row for row in rows if row["event"] == "planning" and row["readyRequests"]]
    assert plan["authority"] == "warm-transfer" and plan["status"] == "proposed", plan
    assert type(plan["readyRequests"]) is int and plan["readyRequests"] == 1
    compare = index == 2 and locality
    assert plan["mode"] == ("forecastConfigured" if compare else "inline")
    assert plan.get("phaseAdvice") == ("changed" if compare else None), plan
    limits = plan["resources"]
    assert len(limits) == len(resources) and {r["name"] for r in limits} == set(resources)
    assert all(r["limit"] == "1" and r["held"] == "0" for r in limits), plan
    offer = choices[index][expected_worker(index)]
    assert plan["selections"] == [{
        "kind": "realization", "request": str(2**63 + index), "generation": "0",
        "machine": offer["worker"], "alternative": offer["id"], "operation": offer["operation"],
        "charges": [str(int(r["name"] == offer["worker"])) for r in limits],
    }], plan
    (receipt,) = [row for row in rows if row["event"] == "admission" and row["status"] == "grantReceipt"]
    assert receipt["stage"] == "submission" and receipt["source"] == "authority" and receipt["assignment"] == "0"
    assert all(receipt[k] == plan[k] for k in ("authority", "session", "pool", "sweep"))
    assert all(receipt[k] == plan["selections"][0][k] for k in ("request", "generation", "operation"))
    return plan


def sealed(index):
    once("execute-evaluations")
    return evaluation(index) == "17|7|0|eval|1|0|succeeded"


def open_second():
    assert journal(1, attempt + " WHERE invocation='2'") == "2|0|1|1"
    assert evaluation(1) == "17|7|0|eval|1|1|pending"


def absent(guest, *paths):
    assert missing(guest, *paths) == set(paths)
    guest.succeed(" && ".join(f"test ! -e {quote(path)}" for path in paths))


def signed(index, drv, output):
    capture = "journalctl -u 'hydra-iets-capture-*.service' --no-pager -o cat"
    verified = f"verified derivation publication for {index+1}/0 report 0"
    kube2.wait_until_succeeds(capture + " | grep -Fx " + quote(verified), timeout=timeout)
    refs = kube2.succeed(shlex.join([tools["nixStore"], "--store", "daemon", "-qR", drv])).splitlines()
    assert drv in refs and tools["bash"] in refs
    (text,) = [p for p in refs if p.endswith(f"-hydra-warm-{inputs[index]}-input")]
    assert kube2.succeed("cat " + quote(text)) == f"from {inputs[index]}\n"
    absent(kube2, output)
    kube2.succeed(f"test ! -e {published}/{narinfo(output)}")
    for i, agent in enumerate(hosts):
        for path in (drv, text, output):
            status, _ = agent.execute(f"grep -Fx {quote(path)} /run/before /run/paths")
            assert status == 1, path
        if index == 2 and i == 1:
            assert not missing(agent, text)
            absent(agent, drv, output)
        else:
            absent(agent, drv, text, output)

    # Stock Nix can accept a content address independently of signatures.
    # Require the export's configured signer on every advertised entry.
    urls = {}
    for path in refs:
        info = kube2.succeed(f"cat {published}/{narinfo(path)}").splitlines()
        assert "StorePath: " + path in info and any(line.startswith("Sig: scheduled:") for line in info)
        (url,) = [line[5:] for line in info if line.startswith("URL: ")]
        assert re.fullmatch(r"nar/[a-z0-9]+\.nar(?:\.[a-z0-9]+)?", url), url
        urls[path] = url
    # Check the signatures themselves on private metadata copies. Remove
    # only the CA assertion so Nix cannot use it instead of a signature.
    probe = f"{directory}/signatures-{index}"
    kube2.succeed(f"mkdir {probe} && cp {published}/nix-cache-info {probe}/")
    for path in (drv, text):
        info = narinfo(path)
        kube2.succeed(f"sed '/^CA:/d' {published}/{info} > {probe}/{info}")

    def check(public):
        return shlex.join([tools["nix"], "--store", "file://" + probe, "--option", "trusted-public-keys",
                           public, "store", "verify", "--no-contents", "--sigs-needed", "1", "--", drv, text])

    assert trusted is not None
    refused = kube2.fail(check("") + " 2>&1")
    assert refused.count("is untrusted") == 2, refused
    kube2.succeed(check(trusted[expected_worker(index)][0]))
    return text, urls


def totals(responses, clients):
    # Count each completed response body once, including repeats and error pages.
    result = {kind + measure: 0 for kind in ("archive", "metadata", "failed") for measure in ("Bytes", "Responses")}
    for row in responses:
        if row["address"] not in clients:
            continue
        size = row["bytes"]
        assert type(row["status"]) is int and row["status"] in (200, 404)
        assert type(size) is int and size >= 0 and row["method"] in ("GET", "HEAD")
        assert row["method"] != "HEAD" or size == 0
        if row["status"] != 200:
            kind = "failed"
        elif row["url"].startswith("nar/"):
            kind = "archive"
        else:
            kind = "metadata"
        result[kind + "Responses"] += 1
        result[kind + "Bytes"] += size
    return result


def gets(responses):
    return [(r["address"], r["url"], str(r["status"])) for r in responses if r["method"] == "GET"]


def reads():
    return gets(cache_responses())


def addresses(index):
    # Flannel may masquerade the Pod source as the agent address.
    pod = ready_pod(index)
    assert pod is not None
    return {tools[("agentA", "agentB")[index]], pod["status"]["podIP"]}


def received(index, drv, text, output):
    i = expected_worker(index)
    guest = hosts[i]
    assert missing(guest, drv, text, output) == {output}
    for path in (drv, text):
        guest.succeed(shlex.join([tools["nixStore"], "--store", "daemon", "--verify-path", path]))
    assert guest.succeed("cat " + quote(text)) == f"from {inputs[index]}\n"
    if index == 2 and i == 0:
        # B already has this input through its completed second job.
        assert not missing(kube3, text)
        absent(kube3, drv, output)
    else:
        absent(hosts[1-i], drv, text, output)


with subtest("Provision one journal and two cold worker stores"):
    for i, agent in enumerate(hosts):
        inventory(agent)
        agent.succeed(f"mkfifo -m 0666 {gates}/{labels[i]}")
        agent.succeed(f"mkfifo -m 0666 {gates}/{labels[2]}")
    kube2.succeed("mkfifo " + gate)
    config(evaluator_file, settings)
    authority = kube2.succeed(shlex.join([tools["evaluator"], "--provision-journal", evaluator_file])).strip()
    settings["prelaunchAuthority"] = authority
    serve(0)
    evaluators = [{"host": tools["server"], "port": tools["evaluatorPort"], "authority": authority}]
    offers, choices = connect(published=published)


with subtest("The first signed job occupies A without populating B"):
    first = submit("first")
    drv_a, out_a = materialize(0)
    until(lambda: sealed(0))
    text_a, urls_a = signed(0, drv_a, out_a)
    primary = planning(0, grant(0))
    assert cold() and not reads()
    clients_a = addresses(0)
    expose()
    launch(0)
    received(0, drv_a, text_a, out_a)
    assert cold() and identity(0) == baseline


with subtest("An open second evaluation supplies the standby's winning offer"):
    kube2.succeed("systemctl stop scheduled-evaluator")
    serve(1)
    second = submit("second")
    assert first != second
    drv_b, out_b = materialize(1)
    text_b, urls_b = signed(1, drv_b, out_b)
    assert drv_a != drv_b and text_a != text_b and out_a != out_b
    grant(1)
    expect(0, "pending|1|claimed")
    open_second()
    assert cold()
    kube2.succeed(shlex.join(["systemd-run", "--unit=scaler", *scaler]))
    until(lambda: ready(1))
    elastic = identity(1)
    clients_b = addresses(1)
    assert clients_a.isdisjoint(clients_b)
    expect(1, "pending|1|")
    assert not any(url in (narinfo(drv_b), narinfo(text_b), urls_b[drv_b], urls_b[text_b]) for _, url, _ in reads())
    absent(kube3, drv_b, text_b, out_b)


with subtest("A missing input archive leaves B's grant charged and unused"):
    # Keep all original metadata available. Break just the HTTP view of
    # one payload, without modifying the evaluator's published directory.
    mirror = f"{directory}/incomplete"
    kube2.succeed(f"cp -al {published} {mirror} && rm {mirror}/{urls_b[text_b]}")
    _serve_cache(mirror)
    kube2.wait_for_open_port(port, addr=services[1], timeout=timeout)
    kube2.fail(shlex.join([tools["scheduler"], "execute-realizations", queue_file, "--once"]), timeout=timeout)
    until(lambda: any(addr in clients_b and url == urls_b[text_b] and code == "404" for addr, url, code in reads()))
    failed = reads()
    assert any(addr in clients_b and url == narinfo(drv_b) and code == "200" for addr, url, code in failed)
    expect(1, "pending|1|")
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "1"
    kube3.succeed(f"test ! -s {gates}/started")
    absent(kube3, text_b, out_b)
    open_second()


with subtest("B settles before its evaluator can seal"):
    expose()
    launch(1)
    received(1, drv_b, text_b, out_b)
    open_second()
    expect(0, "pending|1|claimed")
    release(0, out_a)
    result(0, drv_a, out_a)
    absent(kube1, drv_b, text_b, out_b)
    before_b_release = float(kube2.succeed("cat /proc/uptime").split()[0])
    release(1, out_b)
    open_second()
    kube2.succeed(f"""printf '%s\\n' '"release"' > {gate}""", timeout=timeout)
    until(lambda: sealed(1))
    result(1, drv_b, out_b)
    assert identity(0) == baseline and identity(1) == elastic
    assert journal(0, attempt + " ORDER BY invocation") == "1|0|1|0\n2|0|1|0"
    assert sql("SELECT count(*),sum(slot_held) FROM hydra_resource_reserved_grants") == "4|0"
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "2"


with subtest("Each initial grant fetches only its own archives"):
    initial_responses = cache_responses()
    traffic = gets(initial_responses)
    assert all(addr in clients_a | clients_b for addr, _, _ in traffic)
    counts = []
    for i, (clients, urls, drv, text, output) in enumerate([
        (clients_a, urls_a, drv_a, text_a, out_a), (clients_b, urls_b, drv_b, text_b, out_b)
    ]):
        kube2.succeed(f"test ! -e {published}/{narinfo(output)}")
        assert not missing(hosts[i], drv, text, output)
        for path in (drv, text):
            readers = {addr for addr, url, _ in traffic if url == narinfo(path)}
            assert readers and readers <= clients, (path, readers)
        absent(hosts[1-i], drv, text, output)
        assert hosts[i].succeed(f"cat {gates}/started") == labels[i] + "\n"
        # Count HTTP responses, including retries. A 200 is not a byte count.
        archive = [(url, code) for addr, url, code in traffic if addr in clients and url.startswith("nar/")]
        ok = [url for url, code in archive if code == "200"]
        errors = [(url, code) for url, code in archive if code != "200"]
        assert set(ok) == {urls[drv], urls[text]}, archive
        bash_gets = sum(url == urls[tools["bash"]] for url, _ in archive)
        assert bash_gets == 0, archive
        assert set(errors) == ({(urls[text], "404")} if i == 1 else set()), errors
        counts.append({
            "name": names[i], "nar200": len(ok), "nar404": len(errors),
            "unique200": len(set(ok)), "bash": bash_gets,
            "drvUrl": urls[drv], "inputUrl": urls[text], "bashUrl": urls[tools["bash"]],
            "archives": [{"url": url, "status": int(code)} for url, code in archive],
        })


with subtest("A fresh derivation reuses the second job's input while both workers are idle"):
    kube2.succeed("systemctl stop scheduled-evaluator")
    serve(2)
    third = submit("third")
    assert third not in (first, second)
    drv_c, out_c = materialize(2)
    until(lambda: sealed(2))
    text_c, urls_c = signed(2, drv_c, out_c)
    assert text_c == text_b and urls_c[text_c] == urls_b[text_b]
    assert drv_c not in (drv_a, drv_b) and out_c not in (out_a, out_b)
    assert urls_c[drv_c] not in set(urls_a.values()) | set(urls_b.values())
    assert choices[2] == choices[0] and [offer["worker"] for offer in choices[2]] == list(names)
    assert sql("SELECT count(*),sum(slot_held) FROM hydra_resource_reserved_grants") == "5|0"
    assert identity(0) == baseline and identity(1) == elastic
    assert cache_responses() == initial_responses

    # Recompute expected staging costs from the publisher's recursive
    # closure and each daemon's registrations. Neither is a wire count.
    sizes = {}
    for path in (drv_c, text_c):
        lines = kube2.succeed(f"cat {published}/{narinfo(path)}").splitlines()
        (size,) = [int(line.removeprefix("NarSize: ")) for line in lines if line.startswith("NarSize: ")]
        assert size > 0
        sizes[path] = size
    gaps = [missing(agent, *urls_c) for agent in hosts]
    assert gaps == [{drv_c, text_c}, {drv_c}], gaps


with subtest("Check placement with both workers free"):
    ordinary = json.loads(kube2.succeed("cat " + queue_file))
    if locality:
        config(queue_file, ordinary | {"workerLocality": {"timeoutMs": 30000, "maxOffers": 2}})
    advised = planning(2, grant(2))
    # The inline reference must select A, as it did on the first request.
    # The other arm must change the proposed worker and select B.
    assert advised["resources"] == primary["resources"]
    assert identity(0) == baseline and identity(1) == elastic

    def inspected():
        readers = {addr for addr, url, code in reads() if url == narinfo(drv_c) and code == "200"}
        return bool(readers & clients_a) and bool(readers & clients_b)

    if locality:
        until(inspected)
        # Removing advice cannot move the committed grant.
        config(queue_file, ordinary)
    once()
    expect(2, "pending|1|")
    prelaunch = cache_responses()
    assert prelaunch[:len(initial_responses)] == initial_responses
    probes = prelaunch[len(initial_responses):]
    if not locality:
        assert not probes, probes
    assert not any(row["url"].startswith("nar/") for row in probes)
    assert [missing(agent, *urls_c) for agent in hosts] == gaps
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "2"


with subtest("The selected worker imports only the missing archives and builds the third output"):
    launch(2)
    received(2, drv_c, text_c, out_c)
    if winner == 1:
        before_b_release = float(kube2.succeed("cat /proc/uptime").split()[0])
    release(2, out_c)
    result(2, drv_c, out_c)
    assert identity(0) == baseline
    if winner == 1:
        assert identity(1) == elastic
    assert journal(0, attempt + " ORDER BY invocation") == "1|0|1|0\n2|0|1|0\n3|0|1|0"
    assert sql("SELECT count(*),sum(slot_held) FROM hydra_resource_reserved_grants") == "6|0"
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "3"
    all_responses = cache_responses()
    assert all_responses[:len(prelaunch)] == prelaunch
    execution = all_responses[len(prelaunch):]
    assert all(r["address"] in clients_a | clients_b for r in all_responses)
    assert all(r["address"] in (clients_a, clients_b)[winner] for r in execution)
    later = gets(execution)
    observed_workers = []
    for i, clients in enumerate((clients_a, clients_b)):
        bodies = [(url, code) for addr, url, code in later if addr in clients and url.startswith("nar/")]
        expected = {(urls_c[path], "200") for path in gaps[i]} if i == winner else set()
        assert set(bodies) == expected, bodies
        observed_workers.append({
            "name": names[i], "missingNarSize": sum(sizes[path] for path in gaps[i]),
            "archives": [{"url": url, "status": int(code)} for url, code in bodies],
        })


with subtest("Contraction and browser replay preserve all three jobs without further requests"):
    replay(first, second, before_b_release, third)
    result(0, drv_a, out_a)
    result(1, drv_b, out_b, available=False)
    result(2, drv_c, out_c, available=winner == 0)
    check_routes()
    assert all_responses == cache_responses()
    absent(kube2, out_a, out_b, out_c)
    kube2.succeed(f"test ! -e {published}/{narinfo(out_c)}")
    assert not missing(kube1, drv_a, text_a, out_a)
    assert not missing(kube3, drv_b, text_b, out_b)
    absent(kube1, drv_b, out_b)
    absent(kube3, drv_a, text_a, out_a)
    assert not missing(hosts[winner], drv_c, text_c, out_c)
    absent(hosts[1-winner], drv_c, out_c)
    if winner == 1:
        absent(kube1, text_b)
    for i, guest in enumerate(hosts):
        started = labels[i] + "\n" + ("reuse\n" if i == winner else "")
        assert guest.succeed(f"cat {gates}/started") == started
    print("HYDRA_WARM_TRANSFER " + json.dumps({"workers": counts}, separators=(",", ":")), flush=True)
    if locality:
        print("HYDRA_WARM_LOCALITY " + json.dumps({
            "primary": primary["selections"][0]["machine"], "selected": advised["selections"][0]["machine"],
            "phaseAdvice": advised["phaseAdvice"], "drvUrl": urls_c[drv_c], "inputUrl": urls_c[text_c],
            "drvNarSize": sizes[drv_c], "inputNarSize": sizes[text_c], "workers": observed_workers,
        }, separators=(",", ":")), flush=True)

    # The controls survive in the test output. Keep retries, body totals
    # and other run-specific observations in the log for this execution.
    output_hash = hosts[winner].succeed("sha256sum " + quote(out_c)).split()[0]
    assert output_hash == hashlib.sha256(b"reuse\n").hexdigest()
    transfer = {
        "version": 1, "locality": locality, "sources": sources, "selection": selection,
        "offers": choices[2], "resources": advised["resources"], "image": tools["imageRef"],
        "scheduler": tools["scheduler"], "evaluator": tools["evaluator"],
        "drv": drv_c, "input": text_c, "output": out_c, "outputSha256": output_hash,
        "closure": urls_c, "sizes": sizes, "gaps": [sorted(gap) for gap in gaps],
        "selected": advised["selections"][0], "phaseAdvice": advised.get("phaseAdvice"),
    }
    encoded = (json.dumps(transfer, indent=2, sort_keys=True) + "\n").encode()
    (kube2.out_dir / "transfer.json").write_bytes(encoded)
    comparison = {
        "version": 1, "locality": locality, "drv": drv_c,
        "transferSha256": hashlib.sha256(encoded).hexdigest(),
    }
    for phase, responses in (("initial", initial_responses), ("planning", probes), ("execution", execution)):
        comparison[phase] = [totals(responses, clients) for clients in (clients_a, clients_b)]
    print("HYDRA_WARM_COMPARISON " + json.dumps(comparison, separators=(",", ":")), flush=True)
