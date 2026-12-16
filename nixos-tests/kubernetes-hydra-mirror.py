# Preserve the original signatures. The second HTTP server receives only the
# published cache, with no signing key, evaluator journal or worker state.
from time import monotonic

cache_unit = "hydra-kubernetes-input-cache.service"
cache_root = settings["transferState"] + "/cache"
mirror_host = servers[settings["mirrorNode"]]
cache_origin = f"http://{settings['address']}:{settings['cachePort']}"
mirror_url = f"http://{settings['nodeAddresses'][settings['mirrorNode']]}:{settings['cachePort']}"
curl_cache = [settings["cacheCurl"], "--silent", "--fail", "--max-time", "30"]


def cache_closure(machine, store, drv):
    rows = json.loads(machine.succeed(join([
        settings["nix"], "--store", store, "path-info", "--recursive", "--json", "--json-format", "1", "--", drv,
    ]), timeout=timeout))
    return {path: (row["narHash"], row["narSize"], sorted(row["references"])) for path, row in rows.items()}


def cold_worker(machine, paths):
    assert _worker_invalid(machine, settings, *paths) == set(paths)
    for path in paths:
        machine.succeed(f"test ! -e {quote(path)} && test ! -L {quote(path)}")
    machine.succeed(f"test ! -e {settings['state']}/build-invocations")


def evaluator_identity():
    (pod,) = [
        pod for pod in json.loads(web.kubectl("get", "pods", "-o", "json"))["items"]
        if pod["metadata"]["name"].startswith("hydra-evaluator-")
    ]
    (container,) = pod["status"]["containerStatuses"]
    assert container["ready"] and pod["spec"]["nodeName"] == "kube4"
    return pod["metadata"]["uid"], container["containerID"]


def offline_origin():
    kube4.succeed(f"test $(systemctl show -P ActiveState {cache_unit}) = inactive")
    for node in builder_nodes:
        assert servers[node].execute(join(curl_cache + [cache_origin + "/nix-cache-info"]))[0] == 7
    assert evaluator_identity() == evaluator_before
    assert postgres_writer(observer) == before


def source_elapsed(observation):
    print(f"Source cache stop to {observation}: {monotonic() - source_cut:.3f} s", flush=True)


with subtest("Replicate both signed derivation closures without preparing either worker"):
    evaluator_before = evaluator_identity()
    kube4.succeed(f"tar -C {cache_root} -cf /tmp/inputs.tar . && mv /tmp/inputs.tar {cache_root}/inputs.tar")
    mirror_host.succeed(f"install -d -m 0700 {cache_root}")
    mirror_host.succeed(join(curl_cache + ["-o", "/tmp/inputs.tar", cache_origin + "/inputs.tar"]), timeout=timeout)
    original_hash = kube4.succeed(f"sha256sum < {cache_root}/inputs.tar")
    assert original_hash == mirror_host.succeed("sha256sum < /tmp/inputs.tar")
    mirror_host.succeed(f"tar -C {cache_root} -xf /tmp/inputs.tar && systemctl start {cache_unit}")
    mirror_host.wait_until_succeeds(join(curl_cache + [mirror_url + "/nix-cache-info"]), timeout=timeout)
    witnesses: dict = {}
    for node, profile in zip(builder_nodes, seeded["profiles"], strict=True):
        drv = profile["derivationPath"]
        baseline = cache_closure(kube4, "local", drv)
        (text_input,) = [path for path in baseline if path.endswith(f"-hydra-kubernetes-{profile['key']}-input")]
        assert drv in baseline and profile["outputPath"] not in baseline
        assert cache_closure(mirror_host, mirror_url, drv) == baseline
        mirror_host.succeed(join([
            settings["nix"], "--store", mirror_url, "store", "verify", "--no-contents", "--sigs-needed", "1",
            "--option", "trusted-public-keys", seeded["publicKey"], "--", drv, text_input,
        ]), timeout=timeout)
        witnesses[node] = baseline, text_input
        servers[node].succeed(join(curl_cache + [cache_origin + "/nix-cache-info"]))
        cold_worker(servers[node], [drv, text_input, profile["outputPath"]])


with subtest("Stop only the evaluator cache and refuse a mirror missing the first text input"):
    source_cut = monotonic()
    kube4.succeed(f"systemctl stop {cache_unit}")
    offline_origin()
    first_profile = seeded["profiles"][0]
    first_drv = first_profile["derivationPath"]
    missing = witnesses["kube1"][1]
    info = missing.split("/")[-1].split("-")[0] + ".narinfo"
    mirror_host.succeed(f"mv {cache_root}/{info} /tmp/omitted.narinfo")
    kube1.succeed(join(curl_cache + [mirror_url + "/nix-cache-info"]))
    assert kube1.execute(join(curl_cache + [mirror_url + "/" + info]))[0] == 22
    # Isolate Nix's negative narinfo cache from the subsequent staging command.
    for index, url in enumerate((cache_origin, mirror_url)):
        error = kube1.fail(join([
            "env", f"XDG_CACHE_HOME=/tmp/refusal-{index}", settings["nix"], "copy", "--derivation",
            "--from", url, "--to", f"local?root=/tmp/refused-store-{index}", "--option", "download-attempts", "1",
            "--option", "extra-trusted-public-keys", seeded["publicKey"], first_drv,
        ]) + " 2>&1", timeout=timeout)
        if url == mirror_url:
            assert missing in error or info in error, error
        cold_worker(kube1, [first_drv, missing, first_profile["outputPath"]])
    mirror_host.succeed(f"mv /tmp/omitted.narinfo {cache_root}/{info}")
    kube1.succeed(join(curl_cache + [mirror_url + "/" + info]))
    source_elapsed("failed copies and mirror repair")
