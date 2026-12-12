start_kubernetes()
timeout = timedelta(seconds=75)
kubectl = "k3s kubectl -n hydra"
state = settings["state"]
cache_state = settings["cacheState"]
cache = f"http://{settings['cacheAddress']}:{settings['cachePort']}"
cache_key = f"{cache_state}/cache.key"
sqlite = settings["sqlite"]
nix = settings["nix"]
nix_store = settings["nixStore"]
port = settings["port"]
worker_driver = str(settings["driver"])

kube2.succeed(f"install -d -m 0700 {cache_state}")
kube2.succeed(f"umask 077; {nix} key generate-secret --key-name kube-builders-fixture > {cache_key}")
public_key = kube2.succeed(f"{nix} key convert-secret-to-public < {cache_key}").strip()

profiles = []
for label in ("alpha", "beta"):
    drv = kube2.succeed(shlex.join([
        settings["instantiate"], "--store", "local", settings["jobs"], "-A", label,
    ])).strip()
    (output,) = kube2.succeed(shlex.join([
        nix_store, "--store", "local", "--query", "--outputs", drv,
    ])).splitlines()
    kube2.succeed(shlex.join([
        nix, "copy", "--derivation", "--from", "local",
        "--to", f"file://{cache_state}/cache?secret-key={cache_key}", drv,
    ]))
    profiles.append({
        "key": "fixture",
        "derivationPath": drv,
        "outputName": "out",
        "outputPath": output,
        "originStore": "local",
        "targetStore": "local",
    })
kube2.succeed(
    f"for info in {cache_state}/cache/*.narinfo; do "
    "grep -q '^Sig: kube-builders-fixture:' \"$info\" || exit 1; done"
)
kube2.succeed("systemctl start hydra-kube-test-cache")
kube2.wait_for_open_port(settings["cachePort"], timeout=timeout)

routes = [("builder-a", kube1), ("builder-b", kube3)]
for (service, guest), profile in zip(routes, profiles, strict=True):
    database = f"{state}/{service}.sqlite"
    requisites = prepare_builder(
        guest, settings, profile,
        {"backend": "sqlite", "database": database, "pool": service, "slots": 1, "executable": sqlite},
        cache, public_key, timeout, gate=True,
    )
    assert any(path.endswith("-hydra-kubernetes-cache-input-" + ("alpha" if service == "builder-a" else "beta"))
               for path in requisites)
    guest.succeed(shlex.join([
        worker_driver, "seed", sqlite, database, service, profile["derivationPath"], profile["outputPath"],
    ]), timeout=timeout)

install_backend(kube2, timeout)
kube2.succeed(f"k3s kubectl apply -f {settings['probeManifest']}")
kube2.succeed(f"{kubectl} wait --for=condition=Ready pod/builder-probe --timeout=120s")
addresses = []
for service, _ in routes:
    kube2.wait_until_succeeds(shlex.join([
        *kubectl.split(), "exec", "builder-probe", "--", settings["health"],
        f"-addr={service}.hydra.svc.cluster.local:{port}",
    ]), timeout=timeout)
    addresses.append(kube2.succeed(f"{kubectl} get svc {service} -o=jsonpath='{{.spec.clusterIP}}'").strip())
assert addresses[0] != addresses[1], addresses


def control(mode, address, profile):
    kube2.succeed(shlex.join([
        worker_driver, mode, address, str(port), profile["derivationPath"], profile["outputPath"],
    ]), timeout=timeout)


with subtest("Kubernetes routes the exact grants to separate stock-Nix execution boundaries"):
    control("wrong", addresses[1], profiles[0])
    control("wrong", addresses[0], profiles[1])
    for address, profile in zip(addresses, profiles, strict=True):
        control("start", address, profile)
    scopes = set()
    for (service, guest), address, profile in zip(routes, addresses, profiles, strict=True):
        output = shlex.quote(profile["outputPath"])
        guest.wait_until_succeeds(f"test -f {output} && test -s {state}/descendant", timeout=timeout)
        scope = wait_builder_gate(guest, settings, "41-0-0", timeout)
        scopes.add(scope)
        control("busy", address, profile)
        sql = ("SELECT g.slot_held, CAST(e.quiet_evidence AS TEXT), "
               "CAST(e.boundary AS TEXT), CAST(e.occurrence AS TEXT) "
               "FROM hydra_reserved_grants AS g JOIN hydra_worker_executions AS e "
               "USING (request_id, generation, assignment) WHERE g.request_id = '41'")
        ledger = shlex.join([sqlite, "-readonly", "-cmd", ".timeout 5000", f"{state}/{service}.sqlite", sql])
        assert guest.succeed(ledger).strip() == f"1||{scope}|41-0-0"
        release_builder(guest, settings, timeout)
        control("finish", address, profile)
        admission, transcript = builder_join(guest, settings, "41-0-0")
        assert (admission["request"], admission["generation"], admission["assignment"]) == ("41", "0", "0")
        assert admission["operation"] == "9" and admission["claimant"] == "0"
        result = json.loads(transcript)
        work = result["work"]
        assert work["derivationPath"] == profile["derivationPath"]
        assert work["expectedPath"] == profile["outputPath"] and work["output"] == "out"
        assert work["originStore"] == work["targetStore"] == "local" and work["storeDir"] == "/nix/store"
        (report,) = json.loads(result["report"])
        assert report["drvPath"] == profile["derivationPath"]
        assert report["outputs"] == {"out": profile["outputPath"]}
        assert len(guest.succeed(f"cat {state}/build-invocations").splitlines()) == 1
        held = guest.succeed(ledger).strip()
        assert held == f"0|whole-action-joined|{scope}|41-0-0", held
        label = "alpha" if service == "builder-a" else "beta"
        assert not _worker_invalid(guest, settings, profile["outputPath"])
        guest.succeed(f"{nix_store} --store local --verify-path {output}")
        assert guest.succeed(f"cat {output}").strip() == label
    assert len(scopes) == 2
    assert _worker_invalid(kube1, settings, profiles[1]["outputPath"]) == {profiles[1]["outputPath"]}
    assert _worker_invalid(kube3, settings, profiles[0]["outputPath"]) == {profiles[0]["outputPath"]}
    assert _worker_invalid(kube2, settings, *[profile["outputPath"] for profile in profiles]) == {
        profile["outputPath"] for profile in profiles
    }
