directory = "/var/lib/hydra-evaluator"
published = f"{directory}/cache"
key = f"{directory}/cache.key"


def publication(profile, selections):
    return publication_config(tools["nix"], published, key, profile, selections)


def _serve_cache(path):
    kube2.succeed(f"ln -s {path} {directory}/next && mv -Tf {directory}/next {directory}/served-cache")


def hide():
    _serve_cache(f"{directory}/empty")


def expose():
    _serve_cache(published)


def setup_cache(producer, agents):
    for machine in (producer, *agents):
        machine.wait_for_unit("nix-daemon.socket", timeout=timeout)
        machine.succeed(f"install -d -m 0700 {directory}")
    public_key = cache_signer(producer, tools["nix"], key)

    def trust(machine, label):
        keys = cache_keys(machine, tools["nix"], directory, label, public_key)
        value = "extra-trusted-public-keys = " + " ".join(keys)
        machine.succeed(shlex.join(["printf", "%s", value]) + f" > {directory}/store-trust.conf")
        machine.succeed("systemctl restart nix-daemon.service")
        return keys

    trust(producer, "producer-base")
    agent_keys = [trust(agent, f"agent-{i}-base") for i, agent in enumerate(agents)]
    producer.succeed(
        f"install -d -m 0700 {published} {directory}/managed {directory}/empty && "
        f"printf 'StoreDir: /nix/store\\n' > {directory}/empty/nix-cache-info"
    )
    hide()
    producer.succeed("systemctl start scheduled-cache")
    producer.wait_for_open_port(tools["cachePort"], timeout=timeout)
    return agent_keys


def cache_snapshot(log):
    pending = {}
    rows = []
    for line in log.splitlines():
        event, number, *data = json.loads(line)
        assert type(number) is int and number >= 0
        if event == "begin":
            address, method, path = data
            assert number == len(rows) + len(pending) and path.startswith("/")
            pending[number] = (address, method, path[1:])
        else:
            assert event == "end", line
            address, method, url = pending.pop(number)
            status, size = data
            assert type(status) is int and 100 <= status < 600
            assert type(size) is int and size >= 0
            rows.append(dict(address=address, method=method, url=url, status=status, bytes=size))
    return None if pending else rows


def cache_responses():
    # A client may receive the last byte just before the server logs completion.
    # Refuse a cut with outstanding requests instead of splitting a response.
    for _ in range(20):
        rows = cache_snapshot(kube2.succeed(f"cat {directory}/http.jsonl"))
        if rows is not None:
            return rows
        sleep(0.05)
    raise AssertionError("incomplete cache response")
