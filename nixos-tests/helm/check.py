"""Check the chart offline, including the exact resources of each release."""

import argparse
import hashlib
import json
from copy import deepcopy
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import yaml


def resources_from(result, namespace):
    resources = {}
    for resource in yaml.safe_load_all(result):
        kind, meta = resource["kind"], resource["metadata"]
        key = kind, meta["name"]
        assert meta["namespace"] == namespace and key not in resources, (namespace, key, meta["namespace"])
        resources[key] = resource
    return resources


def pod(resources, name, host, count, pull_policy="Never"):
    deployment = resources.pop(("Deployment", name))["spec"]
    assert deployment["replicas"] == count
    template = deployment["template"]
    assert deployment["selector"]["matchLabels"] == template["metadata"]["labels"]
    spec = template["spec"]
    if host is None:
        assert "nodeSelector" not in spec
    else:
        assert spec["nodeSelector"]["kubernetes.io/hostname"] == host
    assert spec["automountServiceAccountToken"] is False
    assert all(c["imagePullPolicy"] == pull_policy for c in spec["containers"])
    return template["metadata"]["labels"], spec


def check_replicas(resources, name, options):
    assert resources["Deployment", name]["spec"]["strategy"] == {
        "type": "RollingUpdate", "rollingUpdate": {"maxSurge": 0, "maxUnavailable": 1},
    }
    selected, replica = pod(resources, name, None, options.get("replicas", 2), options.get("imagePullPolicy", "Never"))
    assert selected == {"app": name}
    rule, = replica["affinity"]["podAntiAffinity"]["requiredDuringSchedulingIgnoredDuringExecution"]
    assert rule == {"labelSelector": {"matchLabels": selected}, "topologyKey": "kubernetes.io/hostname"}
    if options.get("spreadZones"):
        assert replica["topologySpreadConstraints"] == [{
            "maxSkew": 1, "topologyKey": "topology.kubernetes.io/zone",
            "whenUnsatisfiable": "ScheduleAnyway", "labelSelector": {"matchLabels": selected},
        }]
    else:
        assert "topologySpreadConstraints" not in replica
    return replica


def check_backend(resources, values, *, builders_only=False):
    for builder in values["builders"]:
        name = builder["name"]
        service = resources.pop(("Service", name))["spec"]
        endpoints = resources.pop(("EndpointSlice", name + "-host"))
        assert "selector" not in service
        assert endpoints["metadata"]["labels"]["kubernetes.io/service-name"] == name
        port = {"name": "grpc", "port": builder["port"], "protocol": "TCP", "appProtocol": "kubernetes.io/h2c"}
        assert service["ports"] == [port | {"targetPort": builder["port"]}]
        assert endpoints["ports"] == [port] and endpoints["addressType"] == "IPv4"
        assert endpoints["endpoints"] == [{
            "nodeName": builder["node"], "addresses": [builder["address"]], "conditions": {"ready": True},
        }]
    if not builders_only:
        evaluator = values["evaluator"]
        shared = evaluator.get("postgresJournal")
        if shared:
            spec = check_replicas(resources, "hydra-evaluator", shared)
        else:
            deployment = resources["Deployment", "hydra-evaluator"]
            assert deployment["spec"]["strategy"] == {"type": "Recreate"}
            selected, spec = pod(resources, "hydra-evaluator", evaluator["hostname"], 1)
            assert selected == {"app": "hydra-evaluator"}
        service = resources.pop(("Service", "hydra-evaluator"))["spec"]
        assert service["selector"] == {"app": "hydra-evaluator"}
        container, = spec["containers"]
        port = evaluator["port"]
        assert service["ports"] == [{
            "name": "grpc", "port": port, "targetPort": "grpc", "appProtocol": "kubernetes.io/h2c",
        }]
        assert container["readinessProbe"]["grpc"]["port"] == port
        assert container["ports"] == [{"name": "grpc", "containerPort": port}]
        assert container["image"] == evaluator["image"]
        args = ["--serve-postgres"] if shared else []
        assert container["command"] == [evaluator["executable"], *args, "/etc/hydra/evaluator.json", f"0.0.0.0:{port}"]
        volumes = {v["name"]: v for v in spec["volumes"]}
        mounts = {v["name"]: v for v in container["volumeMounts"]}
        host_paths = {"daemon": "/nix/var/nix/daemon-socket", "store": "/nix/store"}
        env = {"IETS_CACHE": "false"}
        if shared:
            env.update(HOME="/tmp", TMPDIR="/tmp")
            assert volumes.pop("settings") == {"name": "settings", "secret": {
                "secretName": shared["secret"], "defaultMode": 0o400,
                "items": [{"key": k, "path": k} for k in ("evaluator.json", "pg_service.conf")],
            }}
            assert mounts.pop("settings") == {"name": "settings", "mountPath": "/etc/hydra", "readOnly": True}
            assert volumes.pop("tmp") == {"name": "tmp", "emptyDir": {}}
            assert mounts.pop("tmp") == {"name": "tmp", "mountPath": "/tmp"}
        else:
            env["TMPDIR"] = evaluator["state"] + "/tmp"
            host_paths["journal"] = evaluator["state"]
        assert container["env"] == [{"name": k, "value": v} for k, v in env.items()]
        assert len(spec["volumes"]) == len(container["volumeMounts"]) == (4 if shared else 3)
        assert volumes.keys() == mounts.keys() == host_paths.keys()
        for key, path in host_paths.items():
            assert volumes[key] == {"name": key, "hostPath": {"path": path, "type": "Directory"}}
            assert mounts[key] == {"name": key, "mountPath": path, "readOnly": key != "journal"}
    assert not resources, resources.keys()


def check_workers(resources, workers):
    assert {w["warm"] for w in workers} == {True, False}
    for worker in workers:
        name, config, port = worker["name"], worker["config"], worker["port"]
        deployment = resources["Deployment", name]
        labels, spec = pod(resources, name, worker["hostname"], int(worker["warm"]),
                           worker.get("imagePullPolicy", "Never"))
        assert labels == deployment["metadata"]["labels"] == {
            "hydra.io/worker": name, "hydra.io/autoscale": "true",
            "hydra.io/claimant": config["namedAuthority"]["claimant"],
        }
        assert deployment["metadata"]["annotations"] == {
            "hydra.io/history": config["namedAuthority"]["history"],
            "hydra.io/scope": config["namedAuthority"]["scope"],
        }
        assert deployment["spec"]["strategy"] == {"type": "Recreate"}
        service = resources.pop(("Service", name))["spec"]
        assert service["selector"] == labels
        assert service["ports"] == [{
            "name": "grpc", "port": port, "targetPort": "grpc", "appProtocol": "kubernetes.io/h2c",
        }]
        container, = spec["containers"]
        assert container["image"] == worker["image"]
        assert container["command"] == [worker["executable"], "/etc/hydra/worker.json", f"0.0.0.0:{port}"]
        assert container["readinessProbe"]["grpc"]["port"] == port
        assert container["ports"] == [{"name": "grpc", "containerPort": port}]
        volumes = {v["name"]: v for v in spec["volumes"]}
        mounts = {m["name"]: m for m in container["volumeMounts"]}
        assert volumes["config"]["configMap"] == {"name": name}
        assert mounts["config"]["mountPath"] == "/etc/hydra" and mounts["config"]["readOnly"]
        raw = resources.pop(("ConfigMap", name))["data"]["worker.json"]
        assert json.loads(raw) == config
        assert config["namedAuthority"]["warmPool"] is True
        assert [e for e in container["env"] if e["name"] == "HYDRA_WORKER_INSTANCE"] == [{
            "name": "HYDRA_WORKER_INSTANCE",
            "valueFrom": {"fieldRef": {"apiVersion": "v1", "fieldPath": "metadata.uid"}},
        }]
        annotations = deployment["spec"]["template"]["metadata"]["annotations"]
        assert annotations["checksum/config"] == hashlib.sha256(raw.encode()).hexdigest()
        # Nix reads host derivations locally. Never cover the image's runtime.
        assert mounts.keys() == volumes.keys() == {"config", "tmp", "daemon", "store"}
        assert len(container["volumeMounts"]) == len(spec["volumes"]) == 4
        assert mounts["tmp"]["mountPath"] == "/tmp" and volumes["tmp"]["emptyDir"] == {}
        socket = "/nix/var/nix/daemon-socket"
        for key, source, target in [("daemon", socket, socket), ("store", "/nix/store", "/host/nix/store")]:
            assert volumes[key]["hostPath"] == {"path": source, "type": "Directory"}
            assert mounts[key] == {"name": key, "mountPath": target, "readOnly": True}
        remote = "daemon?real=/host/nix/store"
        assert [e["value"] for e in container["env"] if e["name"] == "NIX_REMOTE"] == [remote]
        expected = ["experimental-features = nix-command", "substitute = false"]
        if any("derivationCache" in scope for scope in config["launchScopes"]):
            expected.extend(["narinfo-cache-negative-ttl = 0", "substituters ="])
        if "trustedPublicKeys" in worker:
            expected.append("extra-trusted-public-keys = " + " ".join(worker["trustedPublicKeys"]))
        assert [e["value"] for e in container["env"] if e["name"] == "NIX_CONFIG"] == ["\n".join(expected)]
        for scope in config["launchScopes"]:
            assert scope["originStore"] == scope["targetStore"] == remote
            assert scope["storeDir"] == "/nix/store"
    assert not resources, resources.keys()


def check_web(resources, web, *, concurrent):
    configs = resources.pop(("ConfigMap", "hydra-web"))["data"]
    for replica, host in web["hosts"].items():
        labels, spec = pod(resources, "hydra-web-" + replica, host, int(concurrent or replica == "primary"))
        assert labels == {"app": "hydra-web", "replica": replica}
        credentials, = spec["initContainers"]
        databases = [lane["database"] for lane in web["lanes"]]
        assert credentials["command"][-len(databases):] == databases
        volumes = {v["name"]: v for v in spec["volumes"]}
        assert volumes["credentials"]["emptyDir"]["medium"] == "Memory"
        env = {e["name"]: e for e in credentials["env"]}
        for variable, key in [("PG_FIXTURE_USER", "username"), ("PG_FIXTURE_PASSWORD", "password")]:
            assert env[variable]["valueFrom"]["secretKeyRef"] == {"name": web["databaseSecret"], "key": key}
        assert env["PG_FIXTURE_TIMEOUTS"]["value"].splitlines() == web["pgTimeouts"]
        assert env["PG_FIXTURE_HOST"]["value"] == web["databaseService"] + ".hydra.svc.cluster.local"
        containers = {c["name"]: c for c in spec["containers"]}
        for i, lane in enumerate(web["lanes"]):
            name = lane["name"]
            container = containers["web-" + name]
            assert container["command"][1:3] == [f"/etc/hydra/{name}.json", str(3000 + i)]
            mounts = {v["name"]: v for v in container["volumeMounts"]}
            assert mounts["credentials"]["readOnly"] and mounts["credentials"]["mountPath"] == "/run/hydra-credentials"
            proxy = containers["proxy-" + name]
            assert proxy["command"][-1] == f"TCP4:127.0.0.1:{3000 + i}"
            assert ("-v" in proxy["command"]) == concurrent
            assert proxy["ports"] == [{"name": "http-" + name, "containerPort": 8000 + i}]

    for i, lane in enumerate(web["lanes"]):
        name = lane["name"]
        config = json.loads(configs.pop(name + ".json"))
        remote = config["remote"]
        jobset, = config["jobsets"]
        assert jobset["evaluationArgs"] == lane["evaluator"]["evaluationArgs"]
        assert jobset["source"] == lane["evaluator"]["source"]
        assert jobset["selections"] == [{"name": lane["output"], "output": "out"}]
        assert remote["evaluator"] == lane.get("evaluatorRoute", web["evaluator"])
        assert remote["profiles"][0]["profile"] == lane["evaluator"]["key"]
        assert remote["registry"]["postgres"]["service"] == lane["database"]
        assert remote["reservations"]["pool"] == lane["pool"]
        assert remote["realizationWorker"] == lane["worker"] | {"profiles": [lane["realization"]]}
        target = "hydra-web-" + name
        route = resources.pop(("HTTPRoute", target))["spec"]
        service = resources.pop(("Service", target))["spec"]
        assert route["hostnames"] == [lane["hostname"]]
        assert route["parentRefs"] == [{"name": web["gateway"], "sectionName": web["listener"]}]
        assert route["rules"][0]["backendRefs"] == [{"name": target, "port": 8000 + i}]
        assert service["ports"] == [{"name": "http", "port": 8000 + i, "targetPort": "http-" + name}]
        selector = {"app": "hydra-web"}
        if not concurrent:
            selector["replica"] = "primary"
        assert service["selector"] == selector
    assert not configs and not resources, resources.keys()


def reject(package, values, reason, *flags):
    result = subprocess.run(
        ["helm", "template", "hydra", package, "--namespace", "hydra", "-f", "-", *flags],
        input=json.dumps(values), text=True, capture_output=True,
    )
    assert result.returncode > 0 and reason in result.stderr, (reason, result.stderr)


def check_managed_worker_bootstrap(resources, fleet, namespace):
    assert set(resources) == {
        ("ConfigMap", w["name"] + ".managed-worker-bootstrap") for w in fleet["workers"]
    }
    publication = fleet.get("publicationCache")
    claimants = [worker["claimant"] for worker in fleet["workers"]]
    limits = [{"name": item["name"], "maximum": int(item["maximum"])} for item in fleet["resourceLimits"]]
    for worker in fleet["workers"]:
        name, claimant, port = (worker[key] for key in ("name", "claimant", "port"))
        record = resources["ConfigMap", name + ".managed-worker-bootstrap"]
        assert record["metadata"]["labels"] == {"app.kubernetes.io/component": "managed-warm-worker-bootstrap"}
        bootstrap = resources_from(record["data"]["workers.yaml"], namespace)
        config, = (value for (kind, _), value in bootstrap.items() if kind == "ConfigMap")
        config_name = name
        if publication:
            data = json.dumps(config["data"], separators=(",", ":"), ensure_ascii=False).encode()
            config_name += "-" + hashlib.sha256(data).hexdigest()[:10]
        labels = {"hydra.io/worker": name, "hydra.io/claimant": claimant, "hydra.io/autoscale": "true"}
        if not fleet.get("externalServices", False):
            service = bootstrap.pop(("Service", name))["spec"]
            assert service["selector"] == labels and service["ports"] == [{
                "name": "grpc", "port": port, "targetPort": "grpc", "appProtocol": "kubernetes.io/h2c",
            }]
        assert set(bootstrap) == {("ConfigMap", config_name), ("Deployment", name)}
        assert config["immutable"] is True and set(config["data"]) == {"worker.json"}
        expected = {key: fleet[key] for key in ("history", "wireHistory", "scope", "pool")} | {
            "resourceLimits": limits, "claimants": claimants, "claimant": claimant, "port": port,
            "host": "0.0.0.0", "directory": "/execution", "launchScopes": worker["launchScopes"],
            "postgres": {"service": "managed", "serviceFile": "/run/hydra/postgres/pg_service.conf"},
        }
        caches = worker.get("advertisedDerivationCaches")
        if caches:
            expected["advertisedDerivationCaches"] = caches
        if publication:
            expected["publicationCache"] = {"privateS3Cache": publication["privateS3Cache"],
                                            "signingKey": "/run/hydra-cache/signing-key"}
            if caches:
                expected["importAdvertisedSignatures"] = True
        actual = json.loads(config["data"]["worker.json"])
        assert actual == expected
        if publication and caches:
            assert actual["importAdvertisedSignatures"] is True
        deployment = bootstrap["Deployment", name]
        assert deployment["metadata"]["annotations"] == {
            "hydra.io/history": fleet["wireHistory"], "hydra.io/scope": fleet["scope"],
        }
        spec = deployment["spec"]
        assert type(spec["replicas"]) is int and spec["replicas"] == (int(worker["baseline"]) if publication else 0)
        assert spec["strategy"] == {"type": "Recreate"}
        assert deployment["metadata"]["labels"] == spec["selector"]["matchLabels"] == labels
        assert spec["template"]["metadata"]["labels"] == labels
        annotations = spec["template"]["metadata"].get("annotations")
        spec = spec["template"]["spec"]
        assert not {"hostPID", "hostNetwork", "shareProcessNamespace", "initContainers"} & spec.keys()
        assert spec["automountServiceAccountToken"] is False
        assert spec.get("imagePullSecrets", []) == [{"name": secret} for secret in worker.get("imagePullSecrets", [])]
        container, = spec["containers"]
        if publication:
            pool = worker["builderPool"]
            assert annotations == {"cluster-autoscaler.kubernetes.io/safe-to-evict": "false"}
            assert spec["serviceAccountName"] == publication["serviceAccountName"]
            assert spec["terminationGracePeriodSeconds"] == 60
            assert spec["nodeSelector"] == {"hydra.io/builder": pool}
            assert spec["tolerations"] == [{"key": "hydra.io/builder", "operator": "Equal",
                                             "value": pool, "effect": "NoSchedule"}]
            assert spec["affinity"]["podAntiAffinity"]["requiredDuringSchedulingIgnoredDuringExecution"] == [{
                "topologyKey": "kubernetes.io/hostname", "labelSelector": {"matchLabels": {"hydra.io/autoscale": "true"}},
            }]
            assert container["resources"] == {"requests": {"cpu": "500m", "memory": "1Gi"}}
        else:
            assert annotations is None and "resources" not in container
            assert not {"serviceAccountName", "terminationGracePeriodSeconds", "affinity"} & spec.keys()
            assert spec.get("nodeSelector") == worker.get("nodeSelector")
            assert spec.get("tolerations") == worker.get("tolerations")
        assert container["image"] == worker["image"]
        assert container["imagePullPolicy"] == worker.get("imagePullPolicy", "Never")
        assert container["command"] == ["/bin/sh", "-ec", "chmod 0700 /execution && exec "
                                        "/bin/hydra-managed-warm-worker-postgres-pod /run/hydra/worker/worker.json"]
        assert container["securityContext"] == {"privileged": True, "runAsUser": 0}
        assert container["ports"] == [{"name": "grpc", "containerPort": port}]
        assert container["readinessProbe"] == {"grpc": {"port": port}, "periodSeconds": 2 if publication else 1}
        assert not {"args", "envFrom", "lifecycle"} & container.keys()
        volumes = {v["name"]: v for v in spec["volumes"]}
        mounts = {m["name"]: m for m in container["volumeMounts"]}
        assert len(volumes) == len(spec["volumes"]) and len(mounts) == len(container["volumeMounts"])
        assert volumes.pop("execution") == {"name": "execution", "emptyDir": {}}
        assert mounts.pop("execution") == {"name": "execution", "mountPath": "/execution"}
        assert volumes.pop("worker") == {"name": "worker", "configMap": {"name": config_name}}
        assert mounts.pop("worker") == {"name": "worker", "mountPath": "/run/hydra/worker", "readOnly": True}
        assert volumes.pop("postgres") == {"name": "postgres", "secret": {
            "secretName": worker["postgresSecret"], "defaultMode": 0o400,
        }}
        assert mounts.pop("postgres") == {"name": "postgres", "mountPath": "/run/hydra/postgres", "readOnly": True}
        env = {entry["name"]: entry for entry in container["env"]}
        assert len(env) == len(container["env"])
        assert env.pop("HYDRA_WORKER_INSTANCE")["valueFrom"]["fieldRef"] == {
            "apiVersion": "v1", "fieldPath": "metadata.uid",
        }

        def check_secret(volume, secret, mount, key, private=True):
            source = {"secretName": secret, "items": [{"key": key, "path": key}]}
            if private:
                source["defaultMode"] = 0o400
            assert volumes.pop(volume) == {"name": volume, "secret": source}
            assert mounts.pop(volume) == {"name": volume, "mountPath": mount, "readOnly": True}

        if publication:
            check_secret("cache-key", publication["signingKeySecret"], "/run/hydra-cache", "signing-key")
            aws = {"AWS_CA_BUNDLE": "/etc/ssl/certs/ca-bundle.crt"}
            if "credentialsSecret" in publication:
                mount = "/run/hydra/s3-credentials"
                check_secret("s3-credentials", publication["credentialsSecret"], mount, "credentials")
                aws.update(AWS_SHARED_CREDENTIALS_FILE=mount + "/credentials", AWS_CONFIG_FILE="/dev/null",
                           AWS_EC2_METADATA_DISABLED="true")
            for key, value in aws.items():
                assert env.pop(key) == {"name": key, "value": value}
        if caches:
            nix_settings = ["substitute = false", "substituters =", "require-sigs = true",
                            "trusted-public-keys = " + " ".join(worker["trustedPublicKeys"]),
                            "narinfo-cache-negative-ttl = 0", "narinfo-cache-positive-ttl = 0"]
            cache = "input-cache" if publication else "cache"
            for field, volume, key, setting in (("cacheSecret", cache, "netrc", "netrc-file"),
                                                ("cacheCASecret", cache + "-ca", "ca.crt", "ssl-cert-file")):
                if field in worker:
                    mount = f"/run/hydra/{volume}"
                    check_secret(volume, worker[field], mount, key, field == "cacheSecret")
                    nix_settings.append(f"{setting} = {mount}/{key}")
            assert env.pop("NIX_CONFIG")["value"].splitlines() == nix_settings
        assert not volumes and not mounts and not env


def check_managed_publication(package, render, example):
    fleet = yaml.safe_load(example.read_text())["managedWarmWorkers"]
    warm, = fleet["workers"]
    publication = fleet["publicationCache"]
    policy = publication["privateS3Cache"]
    records = render("bootstrap", example, namespace="fleet", example=example.name)
    check_managed_worker_bootstrap(records, fleet, "fleet")
    assert render("bootstrap", example, "--is-upgrade", namespace="fleet") == records

    # Changing only the initial baseline must not change even the embedded
    # config name or the rest of the Deployment. No live objects are rendered.
    def unpack(rendered):
        record, = rendered.values()
        return resources_from(record["data"]["workers.yaml"], "fleet")

    changed = unpack(render("bootstrap", example, "--is-upgrade", "--set",
                            "managedWarmWorkers.workers[0].baseline=false", namespace="fleet"))
    assert changed["Deployment", warm["name"]]["spec"]["replicas"] == 0
    changed["Deployment", warm["name"]]["spec"]["replicas"] = 1
    assert changed == unpack(records)

    # Signed output is fleet-wide. Import signatures only on workers with
    # trusted advertised inputs, not on a worker with preloaded inputs alone.
    cold = {key: warm[key] for key in ("port", "image", "postgresSecret", "launchScopes")}
    cold.update(name="worker-extra-1", claimant="1201", builderPool="extra", baseline=False)
    garage = dict(bucket="hydra-cache", region="garage", endpoint="http://infra:3900", compression="none")
    local = publication | dict(privateS3Cache=garage, credentialsSecret="garage-writer")
    settings = fleet | dict(publicationCache=local, workers=[warm, cold])
    result = render("bootstrap", example, "--set-json", "managedWarmWorkers=" + json.dumps(settings))
    check_managed_worker_bootstrap(result, settings, "hydra")

    # The foundation keeps all worker Services. Omitting them from the
    # bootstrap must not change the worker settings or Deployment, even on upgrade.
    external = render("bootstrap", example, "--is-upgrade", "--set-json",
                      "managedWarmWorkers=" + json.dumps(settings | dict(externalServices=True)))
    check_managed_worker_bootstrap(external, settings | dict(externalServices=True), "hydra")
    for key, record in result.items():
        expected = resources_from(record["data"]["workers.yaml"], "hydra")
        actual = resources_from(external[key]["data"]["workers.yaml"], "hydra")
        assert actual == {k: v for k, v in expected.items() if k[0] != "Service"}

    # Cross-check a separately approved placement plan, not just template shape.
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        services = [resources_from(record['data']['workers.yaml'], 'hydra')['Service', w['name']]
                    for w in (warm, cold) for record in [result['ConfigMap', w['name'] + '.managed-worker-bootstrap']]]
        placements = [dict(id=w['name'], worker=w['name'], claimant=w['claimant'], operation=str(n),
                           targetStore='local', profile='builder', demand=[dict(name='cpu', units=1)])
                      for n, w in enumerate((warm, cold), 11)]
        binding = {k: settings[k] for k in ('pool', 'resourceLimits', 'history', 'scope', 'wireHistory')}
        queue = dict(scope=binding['scope'], wireHistory=binding['wireHistory'], rule=dict(placements=placements),
                     destination=dict(pool=binding['pool'], resourceLimits=binding['resourceLimits'],
                                      ledgerHistory=binding['history']))
        approved = binding | dict(namespace='hydra', placements=placements, workers=[warm, cold])
        receipt = dict(groupedManaged=True, reserveWhileCold=True, scalerElection=True, managedWarmQueue=queue)
        (root / 'receipt').write_text(json.dumps(receipt))

        def preflight(rendered, plan=approved, existing=None, ok=False):
            (root / 'records').write_text(yaml.safe_dump_all(rendered.values()))
            (root / 'plan').write_text(json.dumps(plan))
            cmd = [sys.executable, args.verify_workers, root / 'receipt', root / 'plan', root / 'records']
            if existing is not None:
                (root / 'live').write_text(json.dumps(dict(items=existing)))
                cmd.extend(['--services', root / 'live'])
            proc = subprocess.run(cmd, capture_output=True, text=True)
            assert proc.returncode == (0 if ok else 2) and not proc.stdout, proc.stderr
            assert ok or 'worker bootstrap does not match' in proc.stderr, proc.stderr

        preflight(result, ok=True)
        preflight(external, existing=services, ok=True)
        preflight(external)
        preflight(result, existing=services)
        preflight(result, approved | dict(placements=placements[::-1]))
        preflight(result, approved | dict(resourceLimits=[dict(name='cpu', maximum=1)]))
        preflight(result, approved | dict(workers=[warm | dict(baseline=False), cold | dict(baseline=True)]))
        swapped = [warm | dict(claimant=cold['claimant']), cold | dict(claimant=warm['claimant'])]
        preflight(render('bootstrap', example, '--set-json',
                         'managedWarmWorkers=' + json.dumps(settings | dict(workers=swapped))))
        for field, key in [('labels', 'hydra.io/claimant'), ('annotations', 'hydra.io/history'),
                           ('annotations', 'hydra.io/scope')]:
            altered = deepcopy(result)
            data = altered['ConfigMap', warm['name'] + '.managed-worker-bootstrap']['data']
            nested = list(yaml.safe_load_all(data['workers.yaml']))
            nested[1]['metadata'][field][key] = 'wrong'
            data['workers.yaml'] = yaml.safe_dump_all(nested)
            preflight(altered)
        foreign = deepcopy(services)
        foreign[0]['spec'].update(type='ExternalName', externalName='wrong.example.org')
        preflight(external, existing=foreign)
        services[0]['spec']['selector'] = services[1]['spec']['selector']
        preflight(external, existing=services)

    # A change confined to the worker JSON must rotate its immutable name.
    names = set()
    for compression in ("none", "xz", "bzip2", "zstd"):
        endpoint = policy | dict(endpoint="https://[2001:db8::1]:65535", compression=compression)
        settings = fleet | dict(publicationCache=publication | dict(privateS3Cache=endpoint))
        result = render("bootstrap", example, "--set-json", "managedWarmWorkers=" + json.dumps(settings), namespace="fleet")
        check_managed_worker_bootstrap(result, settings, "fleet")
        names.update(name for kind, name in unpack(result) if kind == "ConfigMap")
    assert len(names) == 4

    def invalid(reason, *flags, target=publication, workers=(warm,)):
        settings = fleet | dict(publicationCache=target, workers=workers)
        reject(package, {"managedWarmWorkers": settings}, reason, *flags)

    for field in publication:
        invalid(field, target={k: v for k, v in publication.items() if k != field})
    invalid("publicationCache", target=None)
    invalid("Incomplete managed worker publicationCache", "--skip-schema-validation", target={})
    invalid("endpoint", target=publication | {"credentialsSecret": "garage-writer"})
    for field in ("bucket", "region"):
        invalid(field, target=publication | {"privateS3Cache": {k: v for k, v in policy.items() if k != field}})
    for field, values in {
        "bucket": ("xx", "x" * 64, "UPPER", "bad..bucket", "bad-.bucket", "a.-bad", "bad?secret-key=/x"),
        "region": ("", "us east", "garage&profile=other"), "compression": (None, "lz4"),
        "endpoint": ("s3://bucket", "https://user@cache", "http://infra:3900/prefix", "https://cache?key=x",
                     "https://cache#fragment", "http://[abc]", "https://cache:123456", "https://$(hostname)"),
        "profile": ("other",), "accessKey": ("inline",),
    }.items():
        for value in values:
            invalid(field, target=publication | {"privateS3Cache": policy | {field: value}})
    for port in ("0", "65536", "99999"):
        invalid("cache port", target=local | {"privateS3Cache": garage | {"endpoint": "http://infra:" + port}})
    for field, value in (("signingKey", "/run/custom"), ("signingKeySecret", "not a secret"),
                         ("credentialsSecret", ""), ("cache", "file:///tmp"), ("serviceAccountName", "default"),
                         ("serviceAccountName", "hydra-managed-warm-scaler")):
        invalid(field, target=local | {field: value})
    for secret in (warm["postgresSecret"], warm["cacheSecret"], warm["cacheCASecret"], local["credentialsSecret"]):
        invalid("Use separate", target=local | {"signingKeySecret": secret})
    invalid("Use separate", target=local | {"credentialsSecret": warm["cacheSecret"]})
    invalid("Use separate", workers=[warm, cold | {"imagePullSecrets": [publication["signingKeySecret"]]}])
    # Sharing a Secret in its own role is fine. No single worker below
    # aliases two fields; detecting these conflicts needs the whole roster.
    first = warm | dict(imagePullSecrets=["pull-a", "pull-b"])
    second = first | cold
    shared = fleet | dict(workers=[first, second])
    check_managed_worker_bootstrap(render("bootstrap", example, "--set-json",
                                          "managedWarmWorkers=" + json.dumps(shared)), shared, "hydra")
    for changed in (dict(postgresSecret="other-pg", cacheSecret=first["postgresSecret"]),
                    dict(cacheSecret="other-netrc", cacheCASecret=first["cacheSecret"]),
                    dict(cacheCASecret="other-ca", imagePullSecrets=["pull-a", first["cacheCASecret"]]),
                    dict(imagePullSecrets=["pull-c"], postgresSecret="pull-b")):
        invalid("Use separate", workers=[first, second | changed])
        invalid("Use separate", workers=[second | changed, first])
    for field in ("builderPool", "baseline"):
        invalid(field, workers=[warm, {k: v for k, v in cold.items() if k != field}])
    for field, value in (("baseline", 1), ("builderPool", ""), ("nodeSelector", {}), ("tolerations", []),
                         ("importAdvertisedSignatures", False), ("trustedPublicKeys", ["key:bad\nrequire-sigs = false"])):
        invalid(field, workers=[warm | {field: value}])
    invalid("baseline", "--skip-schema-validation", workers=[warm | {"baseline": "false"}])
    invalid("trustedPublicKeys", "--skip-schema-validation",
            workers=[warm | {"trustedPublicKeys": ["key:bad\nrequire-sigs = false"]}])
    invalid("trustedPublicKeys", workers=[{k: v for k, v in warm.items() if k != "trustedPublicKeys"}])
    invalid("require advertisedDerivationCaches", workers=[cold | {"trustedPublicKeys": warm["trustedPublicKeys"]}])
    keys = warm["trustedPublicKeys"]
    invalid("Duplicate managed worker public key name", workers=[warm | {"trustedPublicKeys": keys + [
        keys[0].replace(":" + "A", ":B")]}])
    reject(package, {"managedWarmWorkers": {k: v for k, v in fleet.items() if k != "publicationCache"}},
           "require publicationCache")


def check(chart, directory, fixture):
    backend, web, fleet = (chart / "examples" / name for name in ("backend.yaml", "web.yaml", "workers.yaml"))
    shared = chart / "examples/evaluator-postgres.yaml"
    managed = chart / "examples/evaluator-managed.yaml"
    bootstrap = chart / "examples/managed-warm-workers.yaml"
    publication = chart / "examples/managed-warm-publication.yaml"
    for profile in (backend, web, fleet, shared, managed, bootstrap, publication):
        subprocess.run(["helm", "lint", "--strict", chart, "-f", profile], check=True)
    subprocess.run(["helm", "package", chart, "--destination", directory], check=True)
    package, = Path(directory).glob("hydra-*.tgz")
    examples = {}

    def render(role, values, *flags, namespace="hydra", example=None):
        def template(source):
            return subprocess.check_output([
                "helm", "template", f"hydra-{role}", source, "--namespace", namespace, "-f", values, *flags,
            ])

        result = template(package)
        if fixture:
            assert template(fixture) == result, ("K3s fixture differs from package", role, namespace, flags)
        if example:
            examples[example] = result
        return resources_from(result, namespace)

    values = yaml.safe_load(backend.read_text())
    frontend = yaml.safe_load(web.read_text())["web"]
    # Only the assigned Service IPs are learned between the two example releases.
    workers = [lane["worker"] for lane in frontend["lanes"]]
    assert {(w["name"], w["port"]) for w in workers} == {(b["name"], b["port"]) for b in values["builders"]}
    assert frontend["evaluator"]["port"] == values["evaluator"]["port"]
    check_backend(render("backend", backend, example="backend.yaml"), values)
    evaluator = yaml.safe_load(shared.read_text())["evaluator"]
    pg = evaluator["postgresJournal"]
    check_backend(render("shared", shared, example="evaluator-postgres.yaml"), {"evaluator": evaluator, "builders": []})
    changes = {"spreadZones": True, "imagePullPolicy": "IfNotPresent", "secret": "other-settings"}
    flags = "evaluator.postgresJournal=" + json.dumps(pg | changes)
    check_backend(render("shared", shared, "--set-json", flags),
                  {"evaluator": evaluator | {"postgresJournal": pg | changes}, "builders": []})
    for bad in ({"hostname": "a"}, {"state": "/tmp"}, {"replicas": 2}, {"postgresJournal": {}}):
        reject(package, {"evaluator": evaluator | bad}, "evaluator")
    for bad in ({"secret": ""}, {"password": "x"}, {"replicas": 1}, {"spreadZones": 1}, {"imagePullPolicy": "x"}):
        reject(package, {"evaluator": evaluator | {"postgresJournal": pg | bad}}, next(iter(bad)))
    for field in ("state", "hostname"):
        reject(package, {"evaluator": {k: v for k, v in values["evaluator"].items() if k != field}}, field)
    pair = yaml.safe_load(managed.read_text())["managedEvaluator"]
    peers = pair["peers"]
    assert not any(peer["ready"] for peer in peers)
    port = {"name": "grpc", "port": pair["port"], "protocol": "TCP", "appProtocol": "kubernetes.io/h2c"}
    for active_peers in ([], [0], [1], [0, 1]):
        # Helm --set replaces the entire list, so supply the complete verified pair.
        selected = [peer | {"ready": i in active_peers} for i, peer in enumerate(peers)]
        flags = ["--set-json", "managedEvaluator.peers=" + json.dumps(selected)] if active_peers else []
        routes = render("managed", managed, *flags, example=None if flags else managed.name)
        assert routes.pop(("Service", "hydra-evaluator"))["spec"] == {
            "ipFamilies": ["IPv4"], "ports": [port | {"targetPort": pair["port"]}],
        }
        endpoints = routes.pop(("EndpointSlice", "hydra-evaluator-hosts"))
        assert not routes and endpoints["addressType"] == "IPv4" and endpoints["ports"] == [port]
        assert endpoints["metadata"]["labels"]["kubernetes.io/service-name"] == "hydra-evaluator"
        assert endpoints["endpoints"] == [
            {"addresses": [peers[i]["address"]], "conditions": {"ready": True}} for i in active_peers
        ]
    for peer in ({"ready": "true"}, {"address": "127.0.0.1"}, {"address": "224.0.0.1"}, {"journal": "/tmp/db"}):
        reject(package, {"managedEvaluator": pair | {"peers": [peers[0] | peer, peers[1]]}}, next(iter(peer)))
    reject(package, {"managedEvaluator": pair | {"peers": peers[:1]}}, "peers")
    reject(package, {"managedEvaluator": pair | {"peers": [peers[0], peers[0] | {"ready": True}]}}, "Duplicate")
    for local in (values["evaluator"], evaluator):
        reject(package, {"managedEvaluator": pair, "evaluator": local}, "cannot share")
    builders = render("backend", backend, "--set", "evaluator.enabled=false")
    check_backend(builders, values, builders_only=True)
    check_web(render("web", web, example="web.yaml"), frontend, concurrent=False)
    active = render("web", web, "--set", "web.concurrent=true", example="web-concurrent.yaml")
    check_web(active, frontend, concurrent=True)

    first, second = values["builders"]
    reject(package, {}, "Enable the evaluator")
    reject(package, {"builders": [first, second | {"name": first["name"]}]}, "Duplicate builder name")
    reject(package, {"builders": [first | {"name": "hydra-evaluator"}]}, "Reserved Service")
    reject(package, {"builders": [first | {"port": 65536}]}, "port")
    reject(package, {"web": frontend | {"password": "forbidden"}}, "password")
    a, b = frontend["lanes"]
    # In the builder-loss VM either lane can use a second evaluator. Its
    # Service has the same name in another namespace. Stand in for its
    # assigned ClusterIP, and also vary the port to catch partial overrides.
    test_web = Path(directory) / "split.json"
    assert values["evaluator"]["hostname"] != "kube4"
    for port in (values["evaluator"]["port"], 50061):
        evaluator = values["evaluator"] | {"hostname": "kube4", "port": port, "state": "/var/lib/hydra-peer"}
        resources = render("peer", backend, "--set-json", "builders=[]", "--set-string",
                           f"evaluator.hostname=kube4,evaluator.state={evaluator['state']}",
                           "--set", f"evaluator.port={port}", namespace="hydra-peer")
        service_port, = resources["Service", "hydra-evaluator"]["spec"]["ports"]
        check_backend(resources, {"builders": [], "evaluator": evaluator})
        peer = {"authority": "peer-evaluator", "host": "10.43.0.20", "port": service_port["port"]}
        assert peer["host"] != frontend["evaluator"]["host"]
        assert peer["authority"] != frontend["evaluator"]["authority"]
        for index in range(2):
            lanes = frontend["lanes"].copy()
            lanes[index] = lanes[index] | {"evaluatorRoute": peer}
            split = frontend | {"lanes": lanes}
            test_web.write_text(json.dumps({"web": split}))
            check_web(render("web", test_web), split, concurrent=False)
    for field in peer:
        partial = {k: v for k, v in peer.items() if k != field}
        reject(package, {"web": frontend | {"lanes": [a, b | {"evaluatorRoute": partial}]}}, field)
    # The gateway uses Lean's trimAscii. It leaves form feed and vertical
    # tab intact. Check the default and per-lane routes independently.
    for authority in ("", " \t\r\n"):
        invalid = frontend["evaluator"] | {"authority": authority}
        reject(package, {"web": frontend | {"evaluator": invalid}}, "authority")
        invalid_lane = b | {"evaluatorRoute": peer | {"authority": authority}}
        reject(package, {"web": frontend | {"lanes": [a, invalid_lane]}}, "authority")
    controls = frontend | {
        "evaluator": frontend["evaluator"] | {"authority": "\f"},
        "lanes": [a, b | {"evaluatorRoute": peer | {"authority": "\v"}}],
    }
    test_web.write_text(json.dumps({"web": controls}))
    check_web(render("web", test_web), controls, concurrent=False)
    for field, value in (("host", "10.43.0.256"), ("port", 65536)):
        invalid = b | {"evaluatorRoute": peer | {field: value}}
        reject(package, {"web": frontend | {"lanes": [a, invalid]}}, field)
    lanes = [a, b | {"database": a["database"]}]
    reject(package, {"web": frontend | {"lanes": lanes}}, "Duplicate web lane database")
    hosts = frontend["hosts"] | {"replacement": frontend["hosts"]["primary"]}
    reject(package, {"web": frontend | {"hosts": hosts}}, "Web hosts must be distinct")

    gateway = {"image": "hydra-scheduled:fixture", "hostname": "kube2", "secret": "scheduled-settings",
               "executable": "/bin/hydra-web-gateway", "curl": "/bin/curl", "socat": "/bin/socat"}
    managed = {"managedWarmGateway": gateway}
    test_web.write_text(json.dumps(managed))
    resources = render("scheduled", test_web)
    name = "hydra-managed-warm-gateway"
    labels, spec = pod(resources, name, gateway["hostname"], 1)
    service = resources.pop(("Service", name))["spec"]
    assert service["selector"] == labels and not resources
    assert service["ports"] == [{"name": "http", "port": 8080, "targetPort": "http"}]
    listener, proxy = spec["containers"]
    assert listener["command"] == [gateway["executable"], "/run/hydra/gateway.json", "8089"]
    probe = listener["readinessProbe"]["exec"]["command"]
    assert probe[0] == gateway["curl"] and probe[-1] == "http://127.0.0.1:8089/api/v1/ready" and "--fail" in probe
    assert proxy["command"] == [gateway["socat"], "TCP4-LISTEN:8080,reuseaddr,fork", "TCP4:127.0.0.1:8089"]
    assert "volumeMounts" not in proxy
    assert listener["volumeMounts"] == [{"name": "settings", "mountPath": "/run/hydra", "readOnly": True}]
    assert spec["volumes"] == [{"name": "settings", "secret": {
        "secretName": gateway["secret"], "defaultMode": 0o400,
        "items": [{"key": k, "path": k} for k in ("gateway.json", "pg_service.conf")],
    }}]
    claim = "scheduled-acknowledgements"
    test_web.write_text(json.dumps({"managedWarmGateway": gateway | {"acknowledgementClaim": claim}}))
    resources = render("scheduled", test_web)
    _, published = pod(resources, name, gateway["hostname"], 1)
    assert resources.pop(("Service", name))["spec"] == service and not resources
    mount = {"name": "acknowledgements", "mountPath": "/run/hydra-acknowledgements", "readOnly": True}
    volume = {"name": "acknowledgements", "persistentVolumeClaim": {"claimName": claim, "readOnly": True}}
    assert published["containers"][0]["volumeMounts"].pop() == mount
    assert published["volumes"].pop() == volume and published == spec
    reject(package, {"managedWarmGateway": gateway | {"acknowledgementClaim": "/host"}}, "acknowledgementClaim")
    reject(package, {"managedWarmGateway": gateway | {"password": "forbidden"}}, "password")
    reject(package, {"managedWarmGateway": {k: v for k, v in gateway.items() if k != "secret"}}, "secret")
    reject(package, managed | {"builders": [first | {"name": name}]}, "Duplicate builder name")

    hosts = ["kube2", "kube5", "kube4"]
    multi = {k: v for k, v in gateway.items() if k != "hostname"} | {"hostnames": hosts}
    test_web.write_text(json.dumps({"managedWarmGateway": multi}))
    replicas = render("scheduled", test_web)
    assert replicas.pop(("Service", name))["spec"] == service
    for index, hostname in enumerate(hosts):
        deployment = f"{name}-{index}"
        assert replicas["Deployment", deployment]["spec"]["strategy"] == {"type": "Recreate"}
        selected, replica = pod(replicas, deployment, hostname, 1)
        assert selected == labels | {"hydra.io/gateway": str(index)}
        rule, = replica.pop("affinity")["podAntiAffinity"]["requiredDuringSchedulingIgnoredDuringExecution"]
        assert rule == {"labelSelector": {"matchLabels": labels}, "topologyKey": "kubernetes.io/hostname"}
        assert replica == spec | {"nodeSelector": {"kubernetes.io/hostname": hostname}}
    assert not replicas
    for invalid in ([], ["one"], ["one", "one"], ["one", ""], ["one", "Bad label"]):
        reject(package, {"managedWarmGateway": multi | {"hostnames": invalid}}, "hostnames")
    for extra in ({"hostname": "other"}, {"acknowledgementClaim": claim}, {"replicas": 2}):
        reject(package, {"managedWarmGateway": multi | extra}, "managedWarmGateway")
    reject(package, {"managedWarmGateway": multi, "builders": [first | {"name": name + "-1"}]},
           "Duplicate builder name")

    movable = {k: v for k, v in gateway.items() if k != "hostname"} | {"replicas": 2}
    for changes in ({}, {"replicas": 3, "spreadZones": True, "imagePullPolicy": "IfNotPresent"},
                    {"replicas": 2147483647, "spreadZones": False, "imagePullPolicy": "Always"}):
        options = movable | changes
        test_web.write_text(json.dumps({"managedWarmGateway": options}))
        resources = render("scheduled", test_web)
        replica = check_replicas(resources, name, options)
        assert resources.pop(("Service", name))["spec"] == service and not resources
        expected = dict(spec)
        expected.pop("nodeSelector")
        expected["containers"] = [c | {"imagePullPolicy": options.get("imagePullPolicy", "Never")}
                                  for c in spec["containers"]]
        assert {k: v for k, v in replica.items() if k not in ("affinity", "topologySpreadConstraints")} == expected
    for bad in ({"hostname": "kube2"}, {"hostnames": hosts}, {"acknowledgementClaim": claim},
                {"spreadZones": 1}, {"imagePullPolicy": "sometimes"}, {"replicas": 0}, {"replicas": 1},
                {"replicas": 2.5}, {"replicas": 2147483648}):
        reject(package, {"managedWarmGateway": movable | bad}, "managedWarmGateway")
    for fixed in (gateway, multi):
        reject(package, {"managedWarmGateway": fixed | {"spreadZones": False}}, "managedWarmGateway")
    reject(package, {"managedWarmGateway": {k: v for k, v in movable.items() if k != "replicas"}},
           "managedWarmGateway")

    workers = yaml.safe_load(fleet.read_text())["workers"]
    check_workers(render("workers", fleet, example="workers.yaml"), workers)
    scaler_name = "hydra-managed-warm-scaler"
    a = dict(name="builder-a", claimant="19", uid="pinned-a", baseline=False)
    b = dict(name="builder-b", claimant="20", uid="pinned-b", baseline=False)
    scaler = dict(image=gateway["image"], executable="/bin/scaler", kubectl="/bin/kubectl", secret="writer",
                  history="1" * 32, wireHistory="2" * 64, scope="3" * 64, workers=[a, b],
                  intervalMs=500, electionQuietMs=30000, graceMs=90000)
    for changes in ({}, {"replicas": 3, "spreadZones": True, "imagePullPolicy": "IfNotPresent"}):
        test_web.write_text(json.dumps({"managedWarmScaler": scaler | changes}))
        resources = render("scaler", test_web, namespace="scale")
        replica = check_replicas(resources, scaler_name, changes)
        assert replica["serviceAccountName"] == scaler_name
        assert resources.pop(("ServiceAccount", scaler_name))["automountServiceAccountToken"] is False
        role = resources.pop(("Role", scaler_name))
        assert role["rules"] == [
            dict(apiGroups=["apps"], resources=["deployments"], resourceNames=["builder-a", "builder-b"],
                 verbs=["get", "patch"]),
            dict(apiGroups=["apps"], resources=["replicasets"], verbs=["list"]),
            dict(apiGroups=[""], resources=["pods"], verbs=["list"]),
        ]
        binding = resources.pop(("RoleBinding", scaler_name))
        assert binding["subjects"] == [dict(kind="ServiceAccount", name=scaler_name, namespace="scale")]
        assert binding["roleRef"] == dict(apiGroup="rbac.authorization.k8s.io", kind="Role", name=scaler_name)
        config = resources.pop(("ConfigMap", scaler_name))
        assert not resources and config["immutable"]
        kube = yaml.safe_load(config["data"]["kubeconfig"])
        assert kube["users"][0]["user"] == {"tokenFile": "/run/hydra/token"}
        assert kube["clusters"][0]["cluster"] == {
            "server": "https://kubernetes.default.svc", "certificate-authority": "/run/hydra/ca.crt"}
        settings = json.loads(config["data"]["scaler.json"])
        expected = {k: v for k, v in scaler.items() if k not in ("image", "secret", "executable", "kubectl")}
        assert settings == expected | dict(
            pool="warm", resourceLimits=[dict(name="cpu", maximum=1)],
            postgres=dict(service="managed", serviceFile="/run/hydra/pg_service.conf"),
            kubernetes=dict(kubectl="/bin/kubectl", namespace="scale", kubeconfig="/run/hydra/kubeconfig"))
        cache, projection = replica["volumes"]
        assert cache == dict(name="cache", emptyDir={})
        assert projection["projected"] == dict(defaultMode=0o440, sources=[
            dict(configMap=dict(name=scaler_name)),
            dict(configMap=dict(name="kube-root-ca.crt", items=[dict(key="ca.crt", path="ca.crt")])),
            dict(serviceAccountToken=dict(path="token")),
            dict(secret=dict(name="writer", items=[dict(key="pg_service.conf", path="pg_service.conf")])),
        ])
        container, = replica["containers"]
        assert container["command"] == ["/bin/scaler", "/run/hydra/scaler.json"]
        assert container["image"] == scaler["image"] and container["securityContext"]["readOnlyRootFilesystem"]
        assert container["volumeMounts"] == [dict(name="settings", mountPath="/run/hydra", readOnly=True),
                                                dict(name="cache", mountPath="/tmp")]
    limits = [dict(name="memory", maximum="9223372036854775807"), dict(name="cpu", maximum=4),
              dict(name="gpu", maximum=0), dict(name="disk", maximum=9007199254740991)]
    custom = scaler | dict(pool="parallel builds", resourceLimits=limits, parallelism=2,
                           workers=[b, a | {"baseline": True}])
    for vector in (limits, []):
        test_web.write_text(json.dumps({"managedWarmScaler": custom | {"resourceLimits": vector}}))
        resources = render("scaler", test_web)
        rendered = json.loads(resources["ConfigMap", scaler_name]["data"]["scaler.json"])
        assert rendered["pool"] == custom["pool"] and rendered["parallelism"] == 2
        assert rendered["resourceLimits"] == [limit | dict(maximum=int(limit["maximum"])) for limit in vector]
        assert all(type(limit["maximum"]) is int for limit in rendered["resourceLimits"])
        assert rendered["workers"] == custom["workers"]
        assert resources["Role", scaler_name]["rules"][0]["resourceNames"] == ["builder-b", "builder-a"]
    for partial in ({"pool": "other"}, {"resourceLimits": []}):
        reject(package, {"managedWarmScaler": scaler | partial}, "both pool and resourceLimits")
    for bad in (None, " ", 1):
        reject(package, {"managedWarmScaler": custom | {"pool": bad}}, "pool")
    for bad in (None, 0, 1.5, "2", 9007199254740992):
        reject(package, {"managedWarmScaler": custom | {"parallelism": bad}}, "parallelism")
    for bad in (None, {}, [dict(name=" ", maximum=2)], [dict(name="cpu")],
                [limits[1], dict(name="cpu", maximum=1)], [limits[1] | {"units": 1}]):
        reject(package, {"managedWarmScaler": custom | {"resourceLimits": bad}}, "resourceLimits")
    for bad in (None, True, -1, 1.5, 9007199254740992, 9007199254740993, "9223372036854775808", "01", "1e3"):
        reject(package, {"managedWarmScaler": custom | {"resourceLimits": [dict(name="cpu", maximum=bad)]}},
               "resourceLimits")
    for bad in ({"workers": []}, {"replicas": 1}, {"hostnames": hosts}, {"kubectl": "relative"},
                {"history": "short"}, {"workers": [a | {"claimant": 19}]}, {"electionQuietMs": 500}):
        reject(package, {"managedWarmScaler": scaler | bad}, next(iter(bad)))
    reject(package, {"managedWarmScaler": {k: v for k, v in scaler.items() if k != "electionQuietMs"}}, "electionQuietMs")
    for key in ("name", "uid", "claimant"):
        reject(package, {"managedWarmScaler": scaler | {"workers": [a, b | {key: a[key]}]}}, "Duplicate scaler worker")
    for bad in ({"name": scaler_name}, {"claimant": "18446744073709551616"}):
        reject(package, {"managedWarmScaler": scaler | {"workers": [a | bad]}}, "Invalid scaler worker")
    reject(package, {"managedWarmScaler": scaler, "builders": [first | {"name": scaler_name}]},
           "Duplicate builder name")

    controllers = {"image": gateway["image"], "scheduler": "/bin/scheduler",
                   "reconciler": "/bin/reconciler", "secret": "coordinator-settings"}
    pair = {"managedWarmCoordinators": controllers}
    local_pair = pair | {"evaluator": values["evaluator"]}
    reject(package, local_pair, "missing property 'postgresJournal'")
    reject(package, local_pair, "managedWarmCoordinators requires evaluator.postgresJournal",
           "--skip-schema-validation")
    prefix = "hydra-managed-warm-coordinator"
    for changes in ({}, {"replicas": 3, "spreadZones": True, "imagePullPolicy": "IfNotPresent"}):
        def render_pair(**options):
            test_web.write_text(json.dumps({"managedWarmCoordinators": controllers | changes | options}))
            return render("coordinators", test_web)

        resources = render_pair()
        assert render("coordinators", test_web, "-f", shared) == resources | render("shared", shared)
        assert render_pair(advertisePlainRoute=False) == resources
        assert render_pair(groupedManaged=False) == resources
        replica = check_replicas(resources, prefix, changes)
        assert not resources
        assert replica["volumes"] == [{"name": "settings", "secret": {
            "secretName": controllers["secret"], "defaultMode": 0o400,
            "items": [{"key": k, "path": k} for k in ("schedule.json", "reconcile.json", "pg_service.conf")],
        }}]
        scheduler, reconciler = replica["containers"]
        assert scheduler["command"] == [controllers["scheduler"], "schedule-managed-warm", "/run/hydra/schedule.json"]
        assert reconciler["command"] == [controllers["reconciler"], "--poll-roster", "/run/hydra/reconcile.json"]
        for container in replica["containers"]:
            assert container["image"] == controllers["image"] and container["securityContext"]["readOnlyRootFilesystem"]
            assert container["volumeMounts"] == [{"name": "settings", "mountPath": "/run/hydra", "readOnly": True}]

        advertised = render_pair(advertisePlainRoute=True)
        assert render_pair(groupedManaged=False, advertisePlainRoute=True) == advertised
        enabled = check_replicas(advertised, prefix, changes)
        observer = scheduler | {"name": "observer", "command": [
            controllers["scheduler"], "advertise-managed-warm", "/run/hydra/schedule.json"]}
        assert not advertised and enabled == replica | {"containers": [scheduler, reconciler, observer]}

        grouped = render_pair(groupedManaged=True)
        assert render_pair(groupedManaged=True, advertisePlainRoute=False) == grouped
        group = check_replicas(grouped, prefix, changes)
        group_scheduler = scheduler | {"command": [
            controllers["scheduler"], "schedule-managed-warm-group", "/run/hydra/schedule.json"]}
        assert not grouped and group == replica | {"containers": [group_scheduler, reconciler]}

        combined = render_pair(groupedManaged=True, advertisePlainRoute=True)
        enabled_group = check_replicas(combined, prefix, changes)
        group_observer = observer | {"command": [
            controllers["scheduler"], "advertise-managed-warm-group", "/run/hydra/schedule.json"]}
        assert not combined and enabled_group == group | {"containers": [group_scheduler, reconciler, group_observer]}
    for field in ("groupedManaged", "advertisePlainRoute"):
        malformed = controllers | {"groupedManaged": True, "advertisePlainRoute": True, field: "false"}
        reject(package, {"managedWarmCoordinators": malformed}, field)
        reject(package, {"managedWarmCoordinators": malformed}, field, "--skip-schema-validation")
    for bad in ({"advertisePlainRoute": "true"}, {"advertisePlainRoute": 1},
                {"groupedManaged": "true"}, {"groupedManaged": 1},
                {"hostnames": hosts}, {"replicas": 1}, {"password": "x"},
                {"scheduler": "relative"}, {"reconciler": ""}, {"imagePullPolicy": "sometimes"}):
        reject(package, {"managedWarmCoordinators": controllers | bad}, next(iter(bad)))
    reject(package, pair | {"workers": [workers[0] | {"name": prefix}]}, "Duplicate worker Service")
    warm, cold = workers
    reject(package, managed | {"workers": [warm | {"name": name}]}, "Duplicate worker Service")
    for worker in workers:
        assert worker["executable"] == "/bin/hydra-realization-worker"
        assert worker["config"]["nix"] == "/bin/nix" and worker["config"]["nixStore"] == "/bin/nix-store"
    image = "registry.example.org:5000/hydra/worker@sha256:" + "a" * 64
    for i, policy in enumerate(("IfNotPresent", "Always")):
        registry = workers.copy()
        registry[i] = workers[i] | {"image": image, "imagePullPolicy": policy}
        flags = f"workers[{i}].image={image},workers[{i}].imagePullPolicy={policy}"
        check_workers(render("workers", fleet, "--set-string", flags), registry)
    reject(package, {"workers": [warm | {"imagePullPolicy": "Sometimes"}]}, "imagePullPolicy")
    reject(package, {"workers": [warm | {"image": "invalid tag"}]}, "image")
    for key in ("originStore", "targetStore"):
        config = warm["config"]
        stale = config | {"launchScopes": [config["launchScopes"][0] | {key: "daemon"}]}
        reject(package, {"workers": [warm | {"config": stale}]}, key)
    reject(package, {"workers": [warm | {"replicas": 2}]}, "replicas")
    reject(package, {"workers": [warm], "builders": [first | {"name": warm["name"]}]}, "Duplicate worker Service")
    config = warm["config"]
    # One worker has additional trust anchors, the other is unchanged.
    test_fleet = Path(directory) / "cache.json"
    keys = ["demo-1:" + "A" * 43 + "=", "guest_base:" + "B" * 42 + "8="]

    def with_cache(url):
        scope = config["launchScopes"][0] | {"derivationCache": url}
        return warm | {"trustedPublicKeys": keys, "config": config | {"launchScopes": [scope]}}

    for url in ("http://192.0.2.2:50061", "https://cache.example.org/ci/"):
        selected = [with_cache(url), cold]
        test_fleet.write_text(json.dumps({"workers": selected}))
        check_workers(render("workers", test_fleet), selected)
    cached = with_cache("https://cache.example.org/ci/")

    def probed(scope):
        return cached | {"config": cached["config"] | {"footprintScope": scope}}

    selected = [probed("é" * 128), cold]
    test_fleet.write_text(json.dumps({"workers": selected}))
    check_workers(render("workers", test_fleet), selected)
    for scope in (None, 1, "", " \t\r\n", "a\x00b", "x" * 257, "é" * 129):
        reject(package, {"workers": [probed(scope)]}, "footprintScope")
    partial = probed("store-a-1")
    partial["config"]["launchScopes"] = [
        *partial["config"]["launchScopes"], config["launchScopes"][0] | {"key": "uncached"},
    ]
    reject(package, {"workers": [partial]}, "requires derivationCache")
    for url in ("file:///cache", "http://", "https://user@cache", "http://cache?trusted=1", "https://cache/#x"):
        reject(package, {"workers": [with_cache(url)]}, "derivationCache")
    for key in ("", "no-colon", "k:AAAA", keys[0][:-2] + "B=", keys[0] + "\nrequire-sigs = false"):
        reject(package, {"workers": [warm | {"trustedPublicKeys": [key]}]}, "trustedPublicKeys")
    clash = [keys[0], keys[1].replace("guest_base", "demo-1")]
    reject(package, {"workers": [warm | {"trustedPublicKeys": clash}]}, "Duplicate worker public key name")
    repeated = config | {"launchScopes": config["launchScopes"] * 2}
    reject(package, {"workers": [warm | {"config": repeated}]}, "duplicate worker launch scope")
    route = cold["config"]["namedAuthority"]
    omitted = {key: value for key, value in route.items() if key != "warmPool"}
    reject(package, {"workers": [cold | {"config": cold["config"] | {"namedAuthority": omitted}}]}, "warmPool")
    # Vary one worker's pins to detect accidental reuse of its peer's identity.
    pins = {"history": "1" * 64, "scope": "0" * 64}
    changed = cold | {"config": cold["config"] | {"namedAuthority": route | pins}}
    flags = [f"workers[1].config.namedAuthority.{key}={value}" for key, value in pins.items()]
    check_workers(render("workers", fleet, "--set-string", ",".join(flags)), [warm, changed])
    for override, reason in [
        ({"claimant": "019"}, "claimant"), ({"claimant": "18446744073709551616"}, "UInt64"),
        ({"claimant": warm["config"]["namedAuthority"]["claimant"]}, "Duplicate worker claimant"),
        ({"port": warm["config"]["namedAuthority"]["port"]}, "Duplicate worker claimant"),
        ({"scope": ""}, "scope"),
        ({"warmPool": False}, "warmPool"), ({"warmPool": "true"}, "warmPool"),
        ({"instance": "static"}, "instance"),
    ]:
        config = cold["config"] | {"namedAuthority": route | override}
        reject(package, {"workers": [warm, cold | {"config": config}]}, reason)
    managed_fleet = yaml.safe_load(bootstrap.read_text())["managedWarmWorkers"]
    worker, = managed_fleet["workers"]
    rendered = render("bootstrap", bootstrap, namespace="fleet", example=bootstrap.name)
    check_managed_worker_bootstrap(rendered, managed_fleet, "fleet")
    # Even an upgrade can only render bootstrap records. It cannot apply the
    # embedded replicas value to a Deployment that the scaler has since woken.
    assert render("bootstrap", bootstrap, "--is-upgrade", namespace="fleet") == rendered
    assert render("bootstrap", bootstrap, "--set", "managedWarmWorkers.externalServices=false", namespace="fleet") == rendered
    external = managed_fleet | dict(externalServices=True)
    check_managed_worker_bootstrap(render("bootstrap", bootstrap, "--set", "managedWarmWorkers.externalServices=true"),
                                   external, "hydra")
    for value in ("false", "true", 1, None):
        malformed = {"managedWarmWorkers": managed_fleet | dict(externalServices=value)}
        reject(package, malformed, "externalServices")
        reject(package, malformed, "externalServices must be a boolean", "--skip-schema-validation")
    reject(package, {"managedWarmWorkers": external, "workers": [warm | {"name": worker["name"]}]},
           "Duplicate worker Service")
    cold_managed = {key: worker[key] for key in ("port", "image", "postgresSecret", "launchScopes")}
    cold_managed.update(name="cold-builder", claimant="18446744073709551615")
    multi = managed_fleet | {"workers": [worker, cold_managed], "resourceLimits": [
        {"name": "cpu", "maximum": "9007199254740993"}, {"name": "reserved", "maximum": 0},
    ]}
    check_managed_worker_bootstrap(render("bootstrap", bootstrap, "--set-json",
                                          "managedWarmWorkers=" + json.dumps(multi)), multi, "hydra")
    mixed = cold_managed | {"postgresSecret": worker["cacheSecret"]}
    reject(package, {"managedWarmWorkers": external | {"workers": [worker, mixed]}}, "Use separate")
    for url in ("https://cache.example.org:65535/ci/", "https://192.0.2.1:0443/ci/", "https://[2001:db8::1]:443/ci/"):
        updated = managed_fleet | {"workers": [worker | {"advertisedDerivationCaches": {"ci": url}}]}
        check_managed_worker_bootstrap(render("bootstrap", bootstrap, "--set-json",
                                              "managedWarmWorkers=" + json.dumps(updated)), updated, "hydra")
    for bad, reason in (
        ({"config": warm["config"]}, "config"), ({"replicas": 1}, "replicas"), ({"warm": True}, "warm"),
        ({"volumes": [{"name": "daemon", "hostPath": {"path": "/nix/var/nix/daemon-socket"}}]}, "volumes"),
        ({"launchScopes": [worker["launchScopes"][0] | {"originStore": "daemon"}]}, "originStore"),
        ({"advertisedDerivationCaches": {"wrong": "https://cache.example.org"}}, "No managed worker launch scope"),
        ({"advertisedDerivationCaches": {"ci": "https://user:pass@cache.example.org"}}, "advertisedDerivationCaches"),
        ({"trustedPublicKeys": []}, "trustedPublicKeys"), ({"claimant": "18446744073709551616"}, "UInt64"),
    ):
        reject(package, {"managedWarmWorkers": managed_fleet | {"workers": [worker | bad]}}, reason)
    for address in ("cache.example.org:0", "192.0.2.1:65536", "[2001:db8::1]:99999"):
        invalid = worker | {"advertisedDerivationCaches": {"ci": f"https://{address}/ci/"}}
        reject(package, {"managedWarmWorkers": managed_fleet | {"workers": [invalid]}}, "cache port")
    for bad, reason in (({"name": worker["name"]}, "Duplicate worker Service"),
                        ({"claimant": worker["claimant"]}, "Duplicate managed worker claimant")):
        reject(package, {"managedWarmWorkers": managed_fleet | {"workers": [worker, cold_managed | bad]}}, reason)
    reject(package, {"managedWarmWorkers": managed_fleet, "workers": [warm | {"name": worker["name"]}]},
           "Duplicate worker Service")
    check_managed_publication(package, render, publication)
    assert set(examples) == {
        "managed-warm-publication.yaml",
        "backend.yaml", "evaluator-postgres.yaml", "evaluator-managed.yaml",
        "web.yaml", "web-concurrent.yaml", "workers.yaml", "managed-warm-workers.yaml",
    }
    return examples, package


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("chart", type=Path)
parser.add_argument("--archive", type=Path, help="retain the exact checked Helm archive")
parser.add_argument("--fixture", type=Path, help="compare packaged renders with the K3s chart")
parser.add_argument("output", nargs="?", type=Path, help="new directory for the checked example manifests")
parser.add_argument("--verify-workers", type=Path,
                    default=Path(__file__).resolve().parents[2] / "deploy/helm/verify-workers.py")
args = parser.parse_args()
if not __debug__:
    parser.error("chart checks require enabled assertions")
with TemporaryDirectory() as directory:
    examples, archive = check(args.chart, directory, args.fixture)
    if args.archive:
        args.archive.write_bytes(archive.read_bytes())
if args.output:
    args.output.mkdir()
    for name, manifest in examples.items():
        (args.output / name).write_bytes(manifest)
