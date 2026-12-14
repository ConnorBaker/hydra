"""Check Linux package isolation in the pinned Lean shell without building anything."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from lean_workspace import executables, packages


# Consumers whose names differ from their executable. Linux embeds the managed
# build helper in the worker's NixExecutionBoundary module.
local = {"hydra-local", "hydra", "default"}
direct_site = {"hydra-local-direct"}
web = local | {"hydra-local-web"}
gateways = web | {"hydra-web", "hydra-web-grpc-store"}
headless = {"hydra-headless-example"}
users = {
    "hydra-trigger-registry": {"hydra-trigger-registry-sqlite", "hydra-trigger-registry-postgres"},
    "hydra-scheduler": local | headless | {"hydra-init-two-hosts"},
    "hydra-scheduler-highs": local,
    "hydra-web-gateway": gateways,
    "hydra-direct-gateway": direct_site,
    "hydra-lean-evaluator": local | {
        "hydra-evaluator-worker", "hydra-init-two-hosts", "hydra-init-evaluator-comparison",
    },
    "hydra-worker": local | headless | {"hydra-realization-worker", "hydra-realization-worker-grpc-store"},
    "hydra-headless-register": headless,
    "hydra-managed-build": {"hydra-cpu-arbitration", "cpu-arbitration-test"},
}
# Change the provider again after adding or removing an import. Editing
# the reader itself cannot show whether the dependency actually changed.
after = {
    "new-reader": "imports",
    "forecast-api": "forecast-local",
    "sqlite-api": "sqlite-local",
    "former-reader": "forecast-remove",
}
mathlib = "Mathlib.Data.Nat.Prime.Basic"
shared_mathlib = "Mathlib.Data.List.SplitLengths"
additions = {
    "imports": "HydraCompletionSession",
    "forecast-local": "HydraStore.DerivationFootprint",
    "sqlite-local": "HydraStore.DerivationFootprint",
    "forecast-math": mathlib,
    "direct-math": shared_mathlib,
    "sqlite-math": mathlib,
}
other = {
    **dict.fromkeys(
        ("private", "docs", "forecast-api", "sqlite-api", "sqlite-local", "sqlite-math", "former-reader"),
        {"hydra-design-manual"},
    ),
    "package-options": {"hydra-design-manual"},
    "observation": {"hydra-design-manual"},
    "worker-recovery-sqlite": {"hydra-design-manual"},
    "rust": {"hydra-ws"},
    "cpu-policy": {"hydra-cpu-policy", "hydra-cpu-arbitration", "cpu-policy-test", "cpu-arbitration-test"},
    "cpu-policy-test": {"cpu-policy-test"},
    "cpu-arbitration-test": {"cpu-arbitration-test"},
    "nar-transfer": {"hydra-nar-transfer", "nar-transfer-test"},
    "nar-transfer-test": {"nar-transfer-test"},
    "transfer-probe": {"tribuchet-transfer-probe", "tribuchet-transfer-benchmark"},
    "transfer-runner": {"tribuchet-transfer-benchmark"},
    "remote": {"hydra-design-manual"},
    "http": {"hydra-design-manual"},
    "wrapper": web | direct_site,
    "perl": gateways | direct_site | {
        "hydra-perl", "hydra-server", "hydra-gateway-server", "hydra-admin", "hydra-notify", "hydra-evaluator-helpers",
    },
    "admin": {"hydra-perl", "hydra-admin"},
    "revision": {"hydra-admin"},
    "notify": {"hydra-perl", "hydra-notify"},
    "fetch": {"hydra-perl", "hydra-evaluator-helpers"},
}


def verify(results, roots, cases):
    baseline = results.pop("base")
    if results.keys() != cases.keys() | {"revision"}:
        raise SystemExit("Missing or unexpected source variants")
    if not {"hydra", "hydra-local-web", "hydra-local-direct"} <= baseline["apps"].keys():
        raise SystemExit("Missing local hydra app")
    if not {"hydra-admin", "hydra-perl"} <= baseline["wrapped"].keys():
        raise SystemExit("Missing admin or unwrapped Perl package")
    # An unlisted consumer would disappear from every intersection below.
    expected = set().union(*users.values(), *other.values())
    missing = expected - baseline["wrapped"].keys() - baseline["apps"].keys()
    if missing:
        raise SystemExit(f"Missing isolation consumers: {sorted(missing)}")
    for case, state in {"base": baseline, **results}.items():
        if state["raw"].keys() != roots.keys() or state["outputs"].keys() != roots.keys():
            raise SystemExit(f"{case}: component names differ from lakefile.toml")
        if state["apps"].get("default") != state["apps"]["hydra"]:
            raise SystemExit("The default app must launch hydra")
        if state["apps"]["hydra-run"] != state["outputs"]["hydra-run"] + "/bin/hydra-run":
            raise SystemExit("hydra-run must directly select its own binary")
        direct = cases.get(case, (None, set()))[1]
        affected = direct.union(other.get(case, set()), *(users.get(n, set()) for n in direct))
        reference = results[after[case]] if case in after else baseline
        for section, paths in reference.items():
            current = state[section]
            if current.keys() != paths.keys():
                raise SystemExit(f"{case}: unexpected {section} inventory")
            if section in ("raw", "outputs"):
                if len(set(current.values())) != len(roots):
                    raise SystemExit(f"{case}: shared executable {section}")
                wanted = direct
            else:
                wanted = affected & paths.keys()
            changed = {k for k in paths if current[k] != paths[k]}
            if changed != wanted:
                raise SystemExit(f"{case} {section}: expected {sorted(wanted)}, changed {sorted(changed)}")
    print(f"Checked {len(roots)} Lean executables and their consumers across {len(results)} variants")


def imports(tree):
    return subprocess.check_output(["lean", "-DwarningAsError=true", "--run", "packaging/LeanImports.lean"], cwd=tree)


def derivations(paths, opts):
    data = subprocess.check_output(["nix", "derivation", "show", "--offline", *opts, *sorted(paths)])
    return json.loads(data)["derivations"]


def check_laws(states, expected, opts):
    state = states["base"]
    laws = state.pop("laws")
    for case in ("hydra-check-nix-store", "verifier-options"):
        if states[case].pop("laws") != laws:
            raise SystemExit("VM verifier edit changed lean-laws")
    paths = set(subprocess.check_output(["nix-store", *opts, "-qR", laws["check"]], text=True).splitlines())
    if not {laws["library"], laws["farm"]} <= paths:
        raise SystemExit("lean-laws must use the production library and executables")
    products = {name for name, drv in state["raw"].items() if drv in paths}
    if products != expected:
        raise SystemExit(f"Unexpected lean-laws closure: {sorted(products ^ expected)}")
    # GrpcRegistrations imports the executable modules. Inspect actual outputs.
    info = derivations({laws["library"], laws["farm"]}, opts)
    for key, output in (("library", "modules"), ("farm", "out")):
        deps = info[Path(laws[key]).name]["inputs"]["drvs"]
        used = {name for name, drv in state["raw"].items() if output in deps.get(Path(drv).name, {}).get("outputs", [])}
        if used != expected:
            raise SystemExit(f"Unexpected lean-laws {output}: {sorted(used ^ expected)}")


def closure(graph, roots):
    seen, pending = set(), list(roots)
    while pending:
        file = pending.pop()
        if file not in seen:
            seen.add(file)
            pending.extend(graph[file]["local"])
    return seen


def check_component_imports(graph):
    worker_providers = (
        "packages/worker-server/", "packages/nix-execution/", "packages/store/",
        "packages/worker-recovery-sqlite/", "packages/sql/",
    )
    realization_adapters = (
        "packages/nix/HydraNix/Realization.lean",
        "packages/store-api/HydraStoreApi/Realization.lean",
        "packages/store/HydraStore/VerifiedTransfer.lean",
    )
    evaluator_server = (
        "packages/evaluation-rpc/HydraEvaluationRpc/Grpc/Start.lean",
        "packages/evaluation/HydraEvaluation/Capture.lean",
        "packages/evaluation/HydraEvaluation/IetsInventoryJournal.lean",
        "packages/evaluation/HydraEvaluation/IetsInventoryLive.lean",
        "packages/evaluation/HydraEvaluation/IetsJournal.lean",
        "packages/evaluation/HydraEvaluation/InputStaging.lean",
        "packages/evaluation/HydraEvaluation/Profiles.lean",
        "packages/nix/HydraNix/Iets.lean", "packages/nix/HydraNix/IetsContext.lean",
    )
    named_sweep_providers = (
        "packages/completion/", "packages/sql/", "packages/transport/",
        "packages/evaluation-rpc/",
        "packages/evaluation/HydraEvaluation/JournalAuthority/SQLite.lean",
        "packages/evaluation/HydraEvaluation/PostgresJournal.lean",
        "packages/evaluation/HydraEvaluation/SQLiteJournal.lean",
        "packages/nix-execution/", "packages/worker-recovery-postgres/",
        "packages/worker-recovery-sqlite/", "packages/worker-rpc/", "packages/worker-server/",
    ) + realization_adapters + evaluator_server
    boundaries = {
        "packages/worker-rpc/HydraWorkerRpc/Grpc.lean": worker_providers,
        "packages/worker-rpc/HydraWorkerRpc/Grpc/RouteCheck.lean": worker_providers,
        "packages/worker-rpc/HydraWorkerRpc/WorkerDispatch/Grpc.lean": worker_providers,
        "packages/registry/HydraRegistry/EvaluationWork.lean": (
            "packages/evaluation/", "packages/evaluation-rpc/",
        ),
        "packages/registry/HydraRegistry/RealizationHandoff.lean": ("packages/ingestion/",),
        "packages/queue/HydraQueue/NamedEvaluationConsumer.lean": named_sweep_providers,
        "packages/queue/HydraQueue/NamedRealizationConsumer.lean": named_sweep_providers,
        "packages/directory/HydraDirectory/ExecutorDirectory/Named.lean": (
            "packages/queue/HydraQueue/DurableQueue.lean", "packages/sql/",
        ),
        "packages/directory/HydraDirectory/ExecutorDirectory/Kubernetes.lean": (
            "packages/directory/HydraDirectory/ExecutorDirectory/Postgres.lean",
            "packages/queue/", "packages/sql/",
        ),
        "packages/directory/HydraDirectory/ExecutorDirectory/Postgres.lean": (
            "packages/registry-sql/",
        ),
        "packages/queue/HydraQueue/DurableQueue/RealizationEnrollment.lean": (
            "packages/registry-sql/",
        ),
        "packages/notifications/HydraNotifications/Notifications/BuildDecisions.lean": (
            "packages/notifications-sqlite/", "packages/sql/", "packages/web/",
        ),
        "packages/completion/HydraCompletion/PromotionRoute/Store.lean": ("packages/sql/",),
        "packages/forecast/HydraForecast/RecordingForecast/Coverage.lean": ("packages/sql/",),
        "packages/forecast/HydraForecast/HeldLoad.lean": ("packages/sql/",),
        "packages/store/HydraStore/ArtifactTransfer.lean": realization_adapters,
        "packages/store/HydraStore/NamedReceipt.lean": realization_adapters,
        "services/lean-evaluator/HydraEvaluatorMain.lean": realization_adapters,
        "services/scheduler/HydraSchedulerMain.lean": evaluator_server,
        "services/web-gateway/HydraWebMain.lean": (
            "packages/evaluation-rpc/HydraEvaluationRpc/Grpc/Start.lean",
        ),
        "packages/evaluation-shards/HydraEvaluationShards/ParallelEvaluation.lean": evaluator_server,
        "packages/evaluation-shards/HydraEvaluationShards/ParallelEvaluation/Grpc.lean": evaluator_server,
        "services/phase-forecast/HydraPhaseForecastMain.lean": (
            "packages/placement/HydraPlacement/Model.lean",
            "packages/placement/HydraPlacement/Placement",
            "packages/placement/HydraPlacement/Snapshot.lean",
            "packages/completion/", "packages/sql/HydraSql/Sql.lean",
            "packages/forecast/HydraForecast/PhaseTelemetry/Advice.lean",
        ),
        "services/phase-collect/HydraPhaseCollectMain.lean": (
            "packages/placement/", "packages/placement-api/",
            "packages/forecast/HydraForecast/HeldLoad.lean",
            "packages/forecast/HydraForecast/PhaseAdvice.lean",
            "packages/forecast/HydraForecast/RecordingForecast.lean",
        ),
    }
    component_roots = {
        "packages/admission/": (
            "packages/admission-rpc/", "packages/evaluation-rpc/", "packages/registry-sql/",
        ),
        "packages/directory-api/": (
            "packages/directory/", "packages/queue/", "packages/sql/", "packages/worker-rpc/",
        ),
        "packages/registry/": (
            "packages/registry-colocated/", "packages/registry-rpc/", "packages/registry-sql/",
            "packages/completion/", "packages/sql/", "packages/transport/",
        ),
        "packages/registry-rpc/": (
            "packages/registry/", "packages/registry-colocated/", "packages/registry-sql/",
            "packages/sql/",
        ),
        "packages/registry-sql/": (
            "packages/registry-colocated/", "packages/registry-rpc/", "packages/transport/",
        ),
        "packages/planning/": ("packages/elasticity/", "packages/transport/"),
    }
    for root, providers in component_roots.items():
        for file in graph:
            if file.startswith(root):
                boundaries[file] = boundaries.get(file, ()) + providers
    for root, providers in boundaries.items():
        imports = sorted(path for path in closure(graph, [root]) if path.startswith(providers))
        if imports:
            raise SystemExit(f"{root}: unexpected provider imports: {imports}")


def check_sources(state, graph, roots, directories, opts):
    selected = state.pop("libraries")
    raw = state["raw"]
    all_drvs = {drv for deps in selected.values() for drv in deps.values()}
    standalone = state.pop("standalone")
    info = derivations(all_drvs | set(raw.values()) | set(standalone.values()), opts)
    # Consider every local library, even ones used only in the manual.
    versions = {spec.get("structuredAttrs", spec["env"])["version"] for spec in info.values()}
    owners = {f"{p}-{version}.drv": p for p in directories for version in versions}
    store = Path(next(iter(raw.values()))).parent

    # Walk actual local dependencies, including different builds of the
    # same library pulled through separate branches of a diamond.
    def dependencies(drv):
        seen, pending = set(), [Path(drv).name]
        while pending:
            current = pending.pop()
            for path in info[current]["inputs"]["drvs"]:
                if path not in seen and path.partition("-")[2] in owners:
                    seen.add(path)
                    pending.append(path)
        return seen

    # Discover dependencies of standalone libraries in batches.
    while missing := {
        store / path for spec in info.values() for path in spec["inputs"]["drvs"]
        if path not in info and path.partition("-")[2] in owners
    }:
        info.update(derivations(missing, opts))

    cache = {}

    def staged(drv, directory):
        spec = info[Path(drv).name]
        src = spec.get("structuredAttrs", spec["env"])["src"]
        if src not in cache:
            query = ["nix", "store", "ls", "--offline", *opts, "-R", src]
            files = subprocess.check_output(query, text=True).splitlines()
            cache[src] = {Path(f) for f in files if f.endswith(".lean")}
        return {str(directory / f) for f in cache[src]}

    def sources(drv, directory, deps):
        if len({owners[path.partition("-")[2]] for path in deps}) != len(deps):
            raise SystemExit(f"{drv}: multiple variants of a library")
        actual = staged(drv, directory)
        for path in deps:
            package = owners[path.partition("-")[2]]
            files = staged(path, directories[package])
            if not files:
                raise SystemExit(f"Empty library {package}")
            actual.update(files)
        return actual

    # Standalone libraries expose every owned module but should only
    # inherit the parts of sibling packages those modules actually use.
    libraries = {name for name, path in directories.items() if path.is_relative_to("packages")}
    if standalone.keys() != libraries:
        raise SystemExit(f"Standalone library names differ: {sorted(standalone.keys() ^ libraries)}")
    for name, drv in standalone.items():
        directory = directories[name]
        expected = closure(graph, (f for f in graph if Path(f).is_relative_to(directory)))
        actual = sources(drv, directory, dependencies(drv))
        if not expected or actual != expected:
            raise SystemExit(f"{name}: incorrect standalone sources: {sorted(actual ^ expected)}")

    for name, root in roots.items():
        expected = closure(graph, [root])
        wanted = {Path(drv).name for drv in selected[name].values()}
        used = dependencies(raw[name])
        if wanted != used:
            raise SystemExit(f"{name}: inconsistent library inputs: {sorted(wanted ^ used)}")
        actual = sources(raw[name], Path(root).parent, used)
        if actual != expected:
            raise SystemExit(f"{name}: files differ from import closure: {sorted(actual ^ expected)}")

    # The web gateway uses many more packages than the direct gateway.
    # Identical API inputs must still share their compiled library.
    direct = selected["hydra-direct-gateway"]["hydra-lib-jobset-api"]
    if direct != selected["hydra-web-gateway"]["hydra-lib-jobset-api"]:
        raise SystemExit("Gateways rebuilt the same jobset interface separately")


def check_registry_clients(state, opts):
    for suffix, expected in [
        ("", {"postgresql", "sqlite"}),
        ("-sqlite", {"sqlite"}),
        ("-postgres", {"postgresql"}),
    ]:
        package = "hydra-trigger-registry" + suffix
        query = ["nix-store", *opts, "--query", "--references", state["wrapped"][package]]
        refs = subprocess.check_output(query, text=True).splitlines()
        clients = {Path(ref).name.split("-")[1] for ref in refs} & {"postgresql", "sqlite"}
        if clients != expected:
            raise SystemExit(f"{package}: expected {sorted(expected)}, found {sorted(clients)}")


def check_direct(state, graph, root, opts):
    launcher = state["wrapped"]["hydra-local-direct"]
    paths = subprocess.check_output(["nix-store", *opts, "-qR", launcher], text=True).splitlines()
    products = {name for name, drv in state["raw"].items() if drv in paths}
    if products != {"hydra-direct-gateway"} or any(p.endswith("-hydra-lean-grpc-dependencies.drv") for p in paths):
        raise SystemExit(f"Unexpected direct gateway or gRPC dependency: {sorted(products)}")

    # SQLite can occur transitively (e.g. through Nix). Reject explicit service tools.
    wrappers = [launcher] + [p for p in paths if p.endswith("-hydra-web.drv")]
    if len(wrappers) != 2:
        raise SystemExit("Expected one direct web wrapper")
    query = ["nix-store", *opts, "--query", "--references", *wrappers]
    refs = subprocess.check_output(query, text=True).splitlines()
    tools = ("postgresql-", "sqlite-", "grpc-health-probe-", "highs-")
    if any(Path(p).name.partition("-")[2].startswith(tools) for p in refs):
        raise SystemExit("Direct launcher unexpectedly depends on a service tool")

    expected = closure(graph, [root])
    forbidden = {
        "HydraWeb.Jobsets.Remote", "HydraWeb.Jobsets.NativeWorker", "HydraWeb.Jobsets.Durable",
        "HydraWeb.Jobsets.PostgresMode", "HydraWeb.Jobsets.SQLiteMode", "HydraEvaluation.Remote",
        "HydraEvaluationApi.Remote", "HydraEvaluationApi.Capture",
        "HydraPlacementRpc.Grpc", "HydraPlacement.Highs", "HydraNixExecution.Agent", "HydraStore.DerivationReplica",
        "HydraStore.PublicationEvidence", "HydraWebLaws.Protocol.JobsetGateway", "HydraCompletionApi.Capacity",
        "HydraStoreApi.Availability", "HydraPlacement.Placement", "HydraPlacement.Snapshot",
    }
    unknown = forbidden.difference(row["module"] for row in graph.values())
    if unknown:
        raise SystemExit(f"Unrecognized isolation controls: {sorted(unknown)}")
    unexpected = forbidden.intersection(graph[f]["module"] for f in expected)
    if unexpected:
        raise SystemExit(f"Unexpected modules in the direct gateway: {sorted(unexpected)}")

    # Check every layer of the Mathlib prebuild, including inherited caches.
    # packaging/lean/prebuilt.nix generates one import per requested root in buildCommand.
    family = ("Batteries", "Cslib", "Mathlib")
    needed = {m for f in expected for m in graph[f]["external"] if m.partition(".")[0] in family}
    layers = [p for p in paths if p.endswith("-hydra-lean-mathlib-dependencies.drv")]
    prepared = set()
    if layers:
        query = ["nix-store", *opts, "--query", "--binding", "buildCommand", *layers]
        commands = subprocess.check_output(query, text=True)
        prepared = {line.removeprefix("import ") for line in commands.splitlines() if line.startswith("import ")}
    if prepared != needed:
        raise SystemExit(f"Direct Mathlib prebuild differs from imports: {sorted(prepared ^ needed)}")


def target_options(text, kind, name):
    # Scope a real compiler option to one target, even in the multi-target root.
    marker = f"[[{kind}]]"
    parts = text.split(marker)
    (index,) = (i for i, target in enumerate(tomllib.loads(text)[kind], 1) if target["name"] == name)
    parts[index] = '\nmoreLeanArgs = ["-Dpp.universes=true"]' + parts[index]
    return marker.join(parts)


def require(package, dep):
    config = package.read_text()
    if any(req["name"] == dep["name"] for req in tomllib.loads(config).get("require", [])):
        return
    fields = "".join(f"{key} = {json.dumps(value)}\n" for key, value in dep.items())
    package.unlink()  # Break the hard link to the unmodified package.
    package.write_text(config + "\n[[require]]\n" + fields)


def check(base):
    manifest = "packaging/lean-imports.json"
    if not (base / "flake.lock").is_file():
        raise SystemExit("Missing flake.lock")
    if (base / manifest).read_bytes() != imports(base):
        raise SystemExit("Stale imports. Run python3 scripts/check-lean.py --update-imports.")
    graph = json.loads((base / manifest).read_bytes())
    check_component_imports(graph)
    if any(mathlib in row["external"] for row in graph.values()):
        raise SystemExit(f"Choose a fresh Mathlib import to replace {mathlib}")
    entries = list(executables(base))
    roots = {
        t["name"]: str(directory / t.get("srcDir", ".") / (t.get("root", t["name"]).replace(".", "/") + ".lean"))
        for _, directory, t in entries
    }
    programs = {t["name"] for _, directory, t in entries if directory != Path(".")}
    verifiers = {t["name"] for _, _, t in entries if t.get("srcDir") == "nixos-tests"}
    if len(roots) != len(entries):
        raise SystemExit("Duplicate Lake executable name")
    cases = {name: (path, {name}) for name, path in roots.items()}
    cases["hydra-managed-build"][1].add("hydra-worker")
    forecast = "hydra-phase-forecast"
    direct = "hydra-direct-gateway"
    # An existing import with one reader must not become a shared external
    # cache input solely because a second reader starts to import it.
    readers = {name for name in programs
               if any(shared_mathlib in graph[f]["external"] for f in closure(graph, [roots[name]]))}
    if len(readers) != 1 or direct in readers:
        raise SystemExit(f"Choose a single-reader import for this case instead of {shared_mathlib}")
    libraries = {
        config["name"]: directory for directory, config in packages(base)
        if directory.is_relative_to("packages")
    }
    workspace = tomllib.loads((base / "lakefile.toml").read_text())
    libraries.update({
        lib["name"]: Path(lib["srcDir"]) for lib in workspace["lean_lib"] if lib.get("srcDir") == "nixos-tests"
    })
    placement = libraries["hydra-lib-placement"]
    placement_users = {name for name, root in roots.items()
                       if any(Path(f).is_relative_to(placement) for f in closure(graph, [root]))}
    config = tomllib.loads((base / placement / "lakefile.toml").read_text())
    pin = next(req for req in config["require"] if req["name"] == "mathlib")
    replica = "packages/store/HydraStore/DerivationReplica/SQLite.lean"
    footprint = "packages/store/HydraStore/DerivationFootprint.lean"
    private = "hydra-scheduler-highs"
    service = Path(roots[private]).with_name("lakefile.toml")
    verifier = "hydra-check-nix-store"
    cases.update({
        "service-options": (service, {private}),
        "service-comment": (service, set()),
        "verifier-options": ("lakefile.toml", {verifier}),
        "package-options": (placement / "lakefile.toml", placement_users),
        "observation": ("packages/worker-server/HydraWorkerServer/NamedObservationSQLite.lean",
                        {"hydra-web-gateway", "hydra-worker"}),
        "worker-recovery-sqlite": (
            "packages/worker-recovery-sqlite/HydraWorkerRecoverySQLite/Recovery/WarmSQLite.lean",
            {"hydra-build-ingress", "hydra-check-managed-nix-evidence", "hydra-headless-register",
             "hydra-scheduler", "hydra-web-gateway", "hydra-worker"},
        ),
        "forecast-local": (roots[forecast], {forecast}),
        "forecast-math": (roots[forecast], {forecast}),
        "direct-math": (roots[direct], {direct}),
        "forecast-remove": (roots[forecast], {forecast}),
        "former-reader": (
            "packages/forecast/HydraForecast/RecordingForecast/Coverage.lean",
            {"hydra-scheduler", "hydra-worker", "hydra-headless-register", "hydra-build-ingress"},
        ),
        "forecast-api": (footprint, {"hydra-worker", forecast}),
        "sqlite-local": (replica, {"hydra-run"}),
        "sqlite-math": (replica, {"hydra-run"}),
        "sqlite-api": (footprint, {"hydra-worker", "hydra-run"}),
        "fixture": ("nixos-tests/HydraCompletionSession.lean", {"hydra-lean-grpc-server"}),
        "imports": (roots["hydra-check-nix-store"], {"hydra-check-nix-store"}),
        "new-reader": ("nixos-tests/HydraCompletionSession.lean", {"hydra-lean-grpc-server", "hydra-check-nix-store"}),
        "remote": ("packages/web/HydraWeb/Jobsets/Remote.lean", {"hydra-web-gateway"}),
        "http": ("packages/web-local/HydraWebLocal/Http.lean", {"hydra-web-gateway", "hydra-direct-gateway"}),
        "private": ("packages/placement/HydraPlacement/Highs.lean", {"hydra-scheduler-highs"}),
        "docs": ("docs/manual/HydraDocs.lean", set()),
        "rust": ("subprojects/hydra-ws/src/main.rs", set()),
        "cpu-policy": ("subprojects/hydra-cpu-policy/src/main.rs", set()),
        "cpu-policy-test": ("subprojects/hydra-cpu-policy/src/tests.rs", set()),
        "cpu-arbitration-test": ("subprojects/hydra-cpu-arbitration/test.py", set()),
        "nar-transfer": ("subprojects/nar-transfer/src/lib.rs", set()),
        "nar-transfer-test": ("subprojects/nar-transfer/tests/transfer.rs", set()),
        "transfer-probe": ("benchmarks/tribuchet-transfer/probe/probe.rs", set()),
        "transfer-runner": ("benchmarks/tribuchet-transfer/run.py", set()),
        "wrapper": ("deploy/local/lean-local.py", set()),
        "perl": ("subprojects/hydra/lib/Hydra/Helper/JobsetGateway.pm", set()),
        "admin": ("subprojects/hydra/script/hydra-create-user", set()),
        "notify": ("subprojects/hydra/script/hydra-notify", set()),
        "fetch": ("subprojects/hydra/script/hydra-fetch-input", set()),
    })
    for name, (path, _) in cases.items():
        source = base.parent / after.get(name, "base")
        tree = shutil.copytree(source, base.parent / name, symlinks=True, copy_function=os.link)
        file = tree / path
        text = file.read_text()
        file.unlink()  # Break the hard link before writing a variant.
        if name in additions or name == "forecast-remove":
            if name == "forecast-remove":
                file.write_text("def main : IO Unit := pure ()\n")
                # This service now has no imports or direct package requirements.
                package = file.with_name("lakefile.toml")
                config = package.read_text()
                package.unlink()
                package.write_text(config[:config.index("[[require]]")] + config[config.index("[[lean_exe]]"):])
            else:
                header = "module\n" if text.startswith("module\n") else ""
                file.write_text(header + f"import {additions[name]}\n" + text.removeprefix(header))
            if name == "forecast-local":
                require(file.with_name("lakefile.toml"), {"name": "hydra-lib-store", "path": "../../packages/store"})
            if name in ("forecast-math", "direct-math"):
                require(file.with_name("lakefile.toml"), pin)
            if name == "sqlite-math":
                require(tree / libraries["hydra-lib-store"] / "lakefile.toml", pin)
            updated = imports(tree)
            if updated == (tree / manifest).read_bytes():
                raise SystemExit(f"{name}: import graph did not change")
            (tree / manifest).unlink()
            (tree / manifest).write_bytes(updated)
        elif name == "service-comment":
            file.write_text(text + "\n# changed\n")
        elif name == "package-options":
            file.write_text(target_options(text, "lean_lib", "HydraPlacement"))
        elif name in ("service-options", "verifier-options"):
            file.write_text(target_options(text, "lean_exe", private if name == "service-options" else verifier))
        elif path == footprint:
            file.write_text(text + "\npublic def Hydra.Store.DerivationFootprint.isolationProbe : Nat := 1\n")
        else:
            edit = dict.fromkeys(("wrapper", "perl", "admin", "notify", "fetch"), "# changed")
            edit.update(docs="-- changed")
            if Path(path).suffix in {".rs", ".py"}:
                edit[name] = "// changed" if Path(path).suffix == ".rs" else "# changed"
            file.write_text(text + "\n" + edit.get(name, "example : True := True.intro") + "\n")

        shutil.copymode(source / path, file)

    result = subprocess.check_output(
        ["nix", "eval", "--offline", "--json", "--impure", "--file", Path(__file__).with_name("isolation.nix")],
        env=dict(os.environ, CASES=str(base.parent)),
    )
    states = json.loads(result)
    # Ask the evaluation store, which may differ from the build store.
    store = subprocess.check_output(["nix", "config", "show", "eval-store"], text=True).strip()
    opts = ["--store", store] if store else []
    for case, state in states.items():
        if state.pop("profiles") != {"programs": sorted(programs), "verifiers": sorted(verifiers)}:
            raise SystemExit(f"{case}: Linux target profiles differ from Lake packages")
    check_laws(states, programs, opts)
    check_sources(states["base"], graph, roots, libraries, opts)
    check_registry_clients(states["base"], opts)
    check_direct(states["base"], graph, roots["hydra-direct-gateway"], opts)
    verify(states, roots, cases)


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    tmp = root / ".lake/tmp"
    tmp.mkdir(parents=True, exist_ok=True)
    os.environ["TMPDIR"] = str(tmp)
    with tempfile.TemporaryDirectory(dir=tmp) as work:
        base = Path(work) / "base"
        files = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).decode().split("\0")
        for path in filter(None, files):
            (base / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(root / path, base / path, follow_symlinks=False)
        check(base)
