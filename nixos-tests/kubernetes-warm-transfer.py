# One journal and two managed profiles. Only the worker that receives a
# grant should read that profile's missing inputs from the evaluator.
labels = ("base", "burst")
sources = [source_for(path) for path in (tools["jobs"], tools["burstJobs"])]
profiles = jobs
journals = (kube2, kube2)
route_index = (0, 0)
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
    (text,) = [p for p in refs if p.endswith(f"-hydra-warm-{labels[index]}-input")]
    assert kube2.succeed("cat " + quote(text)) == f"from {labels[index]}\n"
    absent(kube2, output)
    kube2.succeed(f"test ! -e {published}/{narinfo(output)}")
    for agent in hosts:
        for path in (drv, text, output):
            status, _ = agent.execute(f"grep -Fx {quote(path)} /run/before /run/paths")
            assert status == 1, path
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
    kube2.succeed(check(trusted[index][0]))
    return text, urls


def reads():
    log = kube2.succeed("journalctl -u scheduled-cache --no-pager -o cat")
    rows = []
    for line in log.splitlines():
        if '"GET /' in line:
            match = re.fullmatch(r'(\S+) - - \[.*?\] "GET /(\S+) HTTP/\S+" (\d+) .*', line)
            assert match, line
            rows.append(match.groups())
    return rows


def addresses(index):
    # Flannel may masquerade the Pod source as the agent address.
    pod = ready_pod(index)
    assert pod is not None
    return {tools[("agentA", "agentB")[index]], pod["status"]["podIP"]}


def received(index, drv, text, output):
    guest = hosts[index]
    assert missing(guest, drv, text, output) == {output}
    for path in (drv, text):
        guest.succeed(shlex.join([tools["nixStore"], "--store", "daemon", "--verify-path", path]))
    assert guest.succeed("cat " + quote(text)) == f"from {labels[index]}\n"
    absent(hosts[1-index], drv, text, output)


with subtest("Provision one journal and two cold worker stores"):
    for i, agent in enumerate(hosts):
        inventory(agent)
        agent.succeed(f"mkfifo -m 0666 {gates}/{labels[i]}")
    kube2.succeed("mkfifo " + gate)
    config(evaluator_file, settings)
    authority = kube2.succeed(shlex.join([tools["evaluator"], "--provision-journal", evaluator_file])).strip()
    settings["prelaunchAuthority"] = authority
    serve(0)
    evaluators = [{"host": tools["server"], "port": tools["evaluatorPort"], "authority": authority}]
    offers, choices = connect(managed=True)


with subtest("The first signed job occupies A without populating B"):
    first = submit("first")
    drv_a, out_a = materialize(0)
    until(lambda: sealed(0))
    text_a, urls_a = signed(0, drv_a, out_a)
    grant(0)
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
    before_release = float(kube2.succeed("cat /proc/uptime").split()[0])
    release(1, out_b)
    open_second()
    kube2.succeed(f"""printf '%s\\n' '"release"' > {gate}""", timeout=timeout)
    until(lambda: sealed(1))
    result(1, drv_b, out_b)
    assert identity(0) == baseline and identity(1) == elastic
    assert journal(0, attempt + " ORDER BY invocation") == "1|0|1|0\n2|0|1|0"
    assert sql("SELECT count(*),sum(slot_held) FROM hydra_resource_reserved_grants") == "4|0"
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "2"


with subtest("Contraction and browser replay preserve both stores and do not fetch again"):
    traffic = reads()
    replay(first, second, before_release)
    result(1, drv_b, out_b, available=False)
    result(0, drv_a, out_a)
    check_routes()
    assert traffic == reads()
    absent(kube2, out_a, out_b)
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
    print("HYDRA_WARM_TRANSFER " + json.dumps({"workers": counts}, separators=(",", ":")), flush=True)
