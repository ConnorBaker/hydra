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
