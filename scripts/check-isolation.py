"""Check Linux package isolation in the pinned Lean shell without building anything."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib


# Consumers whose names differ from their executable. Linux embeds the managed
# build helper in the shared Nix execution boundary.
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
    "hydra-managed-warm-executor": {
        "hydra-managed-warm-worker-postgres", "hydra-managed-warm-worker-postgres-local",
        "hydra-managed-warm-worker-postgres-pod",
    },
    "hydra-managed-warm-worker-postgres": {
        "hydra-managed-warm-worker-postgres-local", "hydra-managed-warm-worker-postgres-pod",
    },
    "hydra-headless-register": headless,
    "hydra-managed-build": {"hydra-cpu-arbitration", "cpu-arbitration-test"},
}
# Change the provider again after adding or removing an import. Editing
# the reader itself cannot show whether the dependency actually changed.
after = {
    "new-reader": "imports",
    "forecast-footprint": "forecast-local",
    "sqlite-footprint": "sqlite-local",
    "former-reader": "forecast-remove",
}
mathlib = "Mathlib.Data.Nat.Prime.Basic"
shared_mathlib = "Mathlib.Data.Finset.Basic"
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
        ("private", "docs", "forecast-footprint", "sqlite-footprint", "sqlite-local", "sqlite-math", "former-reader"),
        {"hydra-design-manual"},
    ),
    "package-options": {"hydra-design-manual"},
    "observation": {"hydra-design-manual"},
    "worker-recovery-sqlite": {"hydra-design-manual"},
    "registry-sqlite": {"hydra-design-manual"},
    "registry-postgres": {"hydra-design-manual"},
    "registry-grpc": {"hydra-design-manual"},
    "rust": {"hydra-ws"},
    "local-build-manager": {
        "hydra-local-build-manager", "hydra-managed-warm-worker-postgres-local",
        "hydra-managed-warm-worker-postgres-pod",
    },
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


def imports(tree, *args):
    return subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", "packaging/LeanImports.lean", *args], cwd=tree
    )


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


def module_path(graph, name):
    # Script roots can share a module name. Never silently pick one.
    paths = [path for path, row in graph.items() if row["module"] == name]
    if len(paths) != 1:
        raise SystemExit(f"Expected one source for {name}, found {paths}")
    return paths[0]


def check_core_requirements(base, libraries):
    # An unused sibling module can bring a provider into the whole Lake package.
    # Check local require edges across all abstract packages as well as core queues below.
    abstract = [
        name for name, directory in libraries.items()
        if directory.parts[:1] == ("packages",)
        and "implementations" not in directory.parts
        and directory.name != "system-laws"
    ]
    for core in sorted(abstract):
        pending, seen = [core], set()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            directory = libraries[name]
            if "implementations" in directory.parts or (
                core in ("hydra-lib-admission", "hydra-lib-queue") and name == "hydra-lib-evaluation"
            ):
                raise SystemExit(f"{core}: unexpected Lake dependency on {name}")
            config = tomllib.loads((base / directory / "lakefile.toml").read_text())
            pending.extend(req["name"] for req in config.get("require", []) if "path" in req)


def check_component_imports(graph, roots, libraries):
    completion_providers = (
        "hydra-lib-completion-postgres", "hydra-lib-completion-sqlite", "hydra-lib-completion-routing",
        "hydra-lib-completion-postgres-laws",
    )
    completion_laws = (
        "hydra-lib-completion-laws", "hydra-lib-completion-sql-laws",
        "hydra-lib-completion-sqlite-laws", "hydra-lib-completion-postgres-laws",
    )
    completion_sql = ("hydra-lib-completion-sql", *completion_providers)
    sql = (
        "hydra-lib-sql",
        "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi",
        "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi",
        *completion_sql,
    )
    worker_providers = (
        "hydra-lib-worker-filesystem",
        "hydra-lib-worker-server", "hydra-lib-nix-execution", "hydra-lib-store",
        "hydra-lib-worker-recovery-sqlite", "hydra-lib-worker-recovery-postgres", *sql,
    )
    realization_adapters = (
        "HydraNix.Realization",
        "HydraStoreApi.Realization",
        "HydraStore.VerifiedTransfer",
    )
    evaluator_service = (
        "hydra-lib-evaluation-linux",
        "HydraEvaluationRpc.Grpc",
        "HydraEvaluationRpc.Grpc.Start",
        "HydraEvaluation.Capture",
        "HydraEvaluationNixCache.IetsInventoryJournal",
        "HydraEvaluationNixCache.IetsInventoryLive",
        "HydraEvaluationNixCache.IetsJournal",
        "HydraEvaluationNixCache.InputStaging",
        "HydraEvaluationNixCache.Profiles",
        "HydraEvaluationNixCache.NixEvalJobs",
    )
    # The gateway still supports local jobsets via the direct Iets controller.
    evaluator_launch = (*evaluator_service, "HydraEvaluationNixCache.IetsBackend", "HydraNix.Iets", "HydraNix.IetsContext")
    shard_storage = ("hydra-lib-registry-shard-sqlite", *sql)
    shard_peers = (
        "hydra-lib-admission",
        "hydra-lib-evaluation-rpc", "hydra-lib-evaluation-postgres", "hydra-lib-evaluation-sqlite",
    )
    named_sweep_providers = (
        "hydra-lib-worker-filesystem",
        *sql, "hydra-lib-transport",
        "hydra-lib-evaluation-rpc",
        "hydra-lib-evaluation-postgres",
        "hydra-lib-evaluation-sqlite",
        "hydra-lib-nix-execution", "hydra-lib-worker-recovery-postgres",
        "hydra-lib-worker-recovery-sqlite", "hydra-lib-worker-rpc", "hydra-lib-worker-server",
    ) + realization_adapters + evaluator_launch
    registry_storage = (
        "hydra-lib-registry-storage", "hydra-lib-registry-sqlite", "hydra-lib-registry-postgres",
    )
    registry_peers = (
        "hydra-lib-registry-colocated", "hydra-lib-registry-rpc", "hydra-lib-transport",
        *completion_sql,
    )
    registry_implementations = (
        "hydra-lib-registry-colocated", "hydra-lib-registry-rpc", *registry_storage,
    )
    registry_adapters = (*registry_implementations, *sql, "hydra-lib-transport")
    directory_storage = ("hydra-lib-directory-memory", "hydra-lib-directory-postgres")
    directory_consumers = (
        "hydra-lib-elasticity-runtime", "hydra-lib-elasticity-kubernetes",
        "hydra-lib-directory-scheduler", "hydra-lib-elasticity-scheduler",
        "hydra-lib-elasticity-scheduler-postgres",
    )
    boundaries = {
        "hydra-lean-grpc-server": (
            "hydra-lib-authority-laws", "hydra-lib-evaluation-laws", "hydra-lib-store-laws", "hydra-lib-system-laws",
        ),
        "hydra-check-iets-reports": (
            "hydra-lib-authority-laws", "hydra-lib-evaluation-laws", "hydra-lib-system-laws", "hydra-lib-store-laws",
        ),
        "hydra-lib-jobset-laws": (
            "hydra-lib-direct", "hydra-lib-web", "hydra-lib-web-local",
            "hydra-lib-web-laws-gateway", "hydra-lib-web-laws-local",
            "hydra-lib-transport", *sql,
        ),
        "hydra-lib-evaluation-laws": (
            "hydra-lib-evaluation-shards", "hydra-lib-registry-shard-sqlite-laws", "hydra-lib-registry-shard-sqlite",
            "hydra-lib-evaluation-sqlite", "hydra-lib-evaluation-rpc", "hydra-lib-transport", *sql,
        ),
        "HydraEvaluation.ShardAuthority.*": (
            "hydra-lib-evaluation-shards", "hydra-lib-registry-shard-sqlite-laws", "hydra-lib-registry-shard-sqlite",
            "hydra-lib-evaluation-sqlite", "hydra-lib-evaluation-rpc", "hydra-lib-transport", *sql,
        ),
        "hydra-lib-registry-shard-sqlite-laws": (
            "hydra-lib-evaluation-sqlite", "hydra-lib-evaluation-rpc", "hydra-lib-transport",
            "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi",
        ),
        "HydraEvaluation.ReportRanges*": (
            "hydra-lib-evaluation-rpc", "hydra-lib-evaluation-sqlite", "hydra-lib-transport", *sql,
        ),
        "HydraEvaluationLaws.ReportRanges*": (
            "hydra-lib-evaluation-rpc", "hydra-lib-evaluation-sqlite", "hydra-lib-transport", *sql,
        ),
        "hydra-lib-evaluation-rpc-laws": ("hydra-lib-evaluation-sqlite", "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi"),
        "hydra-lib-evaluation-sqlite-laws": ("hydra-lib-evaluation-rpc", "hydra-lib-transport"),
        "hydra-lib-store-api": ("hydra-lib-store", "hydra-lib-nix"),
        "hydra-lib-store": ("hydra-lib-store-replica-sqlite", *sql),
        "hydra-lib-nix-execution": (
            "hydra-lib-nix-execution-recovery", "hydra-lib-worker-recovery-postgres",
            "hydra-lib-worker-recovery-sqlite", *sql,
        ),
        "hydra-lib-store-laws": ("hydra-lib-delivery", "hydra-lib-delivery-laws", "hydra-lib-nix-execution"),
        "hydra-lib-delivery": (
            "hydra-lib-store-laws", "hydra-lib-delivery-laws", "hydra-lib-delivery-session",
            "hydra-lib-delivery-files", "hydra-lib-delivery-nix", "hydra-lib-delivery-nix-laws",
            "hydra-lib-delivery-sqlite", "hydra-lib-delivery-postgres", "hydra-lib-delivery-rpc",
            "hydra-lib-transport", *sql,
        ),
        "hydra-lib-delivery-session": (
            "hydra-lib-delivery-laws", "hydra-lib-delivery-rpc", "hydra-lib-delivery-sqlite",
            "hydra-lib-delivery-postgres", "hydra-lib-nix-execution", "hydra-lib-transport", *sql,
        ),
        "hydra-lib-delivery-rpc": (
            "hydra-lib-delivery-laws", "hydra-lib-delivery-session", "hydra-lib-delivery-nix-laws",
            "hydra-lib-delivery-sqlite", *sql,
        ),
        "HydraDelivery.NamedDelivery.Direct*": (
            "hydra-lib-delivery-sqlite", "hydra-lib-queue-sqlite", "hydra-lib-transport", *sql,
        ),
        "hydra-lib-worker-laws": (
            "hydra-lib-worker-filesystem", "hydra-lib-worker-rpc", "hydra-lib-worker-server",
            "hydra-lib-worker-rpc-laws", "hydra-lib-transport",
        ),
        "hydra-lib-worker-rpc": ("hydra-lib-worker-rpc-laws",),
        "hydra-lib-worker-server": ("hydra-lib-worker-rpc-laws",),
        "hydra-lib-worker": ("hydra-lib-worker-filesystem",),
        "hydra-lib-sql": (
            "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi",
            "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi", *completion_sql,
            "hydra-lib-completion-api",
        ),
        "hydra-lib-sql-postgres": (
            "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi", *completion_sql, "hydra-lib-completion-api",
        ),
        "hydra-lib-sql-postgres-ffi": (
            "hydra-lib-sql-postgres", "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi", *completion_sql,
            "hydra-lib-completion-api",
        ),
        "hydra-lib-sql-sqlite": (
            "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi", *completion_sql, "hydra-lib-completion-api",
        ),
        "hydra-lib-sql-sqlite-ffi": (
            "hydra-lib-sql-sqlite", "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi", *completion_sql,
            "hydra-lib-completion-api",
        ),
        "hydra-lib-completion-api": ("hydra-lib-completion-laws", *sql),
        "hydra-lib-completion-sql": (
            *completion_providers,
            "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi",
            "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi",
            "hydra-lib-completion-laws",
        ),
        "hydra-lib-completion-sqlite": (
            "hydra-lib-completion-postgres", "hydra-lib-completion-routing",
            "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi",
            *completion_laws,
        ),
        "hydra-lib-completion-postgres": (
            "hydra-lib-completion-sqlite", "hydra-lib-completion-routing",
            "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi",
            *completion_laws,
        ),
        "hydra-lib-completion-postgres-laws": (
            "hydra-lib-completion-sqlite", "hydra-lib-completion-routing",
            "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi",
            "HydraCompletionLaws.Promotion*",
        ),
        "hydra-lib-completion-routing": (
            "HydraCompletionSql.Codec", "HydraCompletionSQLite.History",
            "HydraCompletionPostgres.Gate", "HydraCompletionPostgres.Store", *completion_laws,
        ),
        "HydraAuthority.ProposalRetirement.Ledger": sql,
        "HydraAdmission.RetiringAdmission": sql,
        "HydraAdmission.SharedRealization": (*sql, "hydra-lib-worker-recovery-sqlite"),
        "hydra-lib-admission-sqlite": ("hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi", "hydra-lib-completion-postgres"),
        "hydra-lib-admission-postgres": (*completion_providers, "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi"),
        "HydraWorkerLaws.WorkerDispatch.Retirement": (
            *worker_providers, "hydra-lib-worker-rpc", "hydra-lib-transport", "hydra-lib-queue",
        ),
        "HydraWorkerRpc.Grpc": worker_providers,
        "HydraWorkerRpc.Grpc.RouteCheck": worker_providers,
        "HydraWorkerRpc.NamedObservation": worker_providers,
        "HydraWorkerRpc.WorkerDispatch.Grpc": worker_providers,
        "HydraRegistry.EvaluationWork": (
            "hydra-lib-evaluation", "hydra-lib-evaluation-rpc",
        ),
        "HydraRegistry.RealizationHandoff": ("hydra-lib-ingestion",),
        "HydraQueueNix.NamedPlacement.Offer": sql,
        "HydraQueue.NamedEvaluationConsumer": named_sweep_providers,
        "HydraQueue.NamedRealizationConsumer": named_sweep_providers,
        "HydraQueue.DurableQueue.RealizationEnrollment": (
            *registry_storage,
        ),
        "HydraNotifications.Notifications.BuildDecisions": (
            "hydra-lib-notifications-json", "hydra-lib-notifications-postgres",
            "hydra-lib-notifications-sqlite", *sql, "hydra-lib-web",
        ),
        "hydra-lib-notifications-sqlite": (
            "hydra-lib-notifications-postgres", "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi", *completion_sql, "hydra-lib-web",
        ),
        "hydra-lib-notifications-postgres": (
            "hydra-lib-notifications-sqlite", "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi", *completion_sql, "hydra-lib-web",
        ),
        "hydra-lib-notifications-json": (
            "hydra-lib-notifications-postgres", "hydra-lib-notifications-sqlite", *sql, "hydra-lib-web",
        ),
        "HydraNotificationsJson.Occurrence": ("HydraNotifications.Notifications.BuildDecisions",),
        "hydra-lib-completion-promotion": ("hydra-lib-completion-laws", *sql),
        "hydra-lib-completion-laws": sql,
        "HydraPlanning.RecordingForecast.Coverage": sql,
        "HydraPlanning.HeldLoad": sql,
        "HydraStore.ArtifactTransfer": realization_adapters,
        "HydraStore.NamedReceipt": realization_adapters,
        "HydraDelivery.RetainedPublication": ("hydra-lib-store", "hydra-lib-nix"),
        "HydraDelivery.PublicationDispatch": ("hydra-lib-store", "hydra-lib-nix"),
        "hydra-lib-queue": (
            "hydra-lib-queue-nix", "hydra-lib-nix-execution", "hydra-lib-nix",
            "hydra-lib-queue-postgres", "hydra-lib-queue-sqlite", "hydra-lib-queue-rpc",
            "hydra-lib-worker-rpc", "hydra-lib-registry-shards", *registry_adapters,
        ),
        "hydra-lib-queue-nix": (
            "hydra-lib-queue-postgres", "hydra-lib-queue-sqlite", "hydra-lib-queue-rpc",
            "hydra-lib-worker-rpc", *registry_adapters,
        ),
        "hydra-lib-queue-postgres": (
            "hydra-lib-transport", "hydra-lib-queue-rpc", "hydra-lib-worker-rpc",
            "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi", "hydra-lib-queue-sqlite", "hydra-lib-registry-sqlite",
        ),
        "hydra-lib-queue-sqlite": (
            "hydra-lib-transport", "hydra-lib-queue-rpc", "hydra-lib-worker-rpc",
            "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi", "hydra-lib-registry-postgres",
        ),
        "HydraQueue.BuildIngress": ("hydra-lib-transport", "hydra-lib-queue-rpc", *sql),
        "HydraQueueLaws.BuildIngress": ("hydra-lib-transport", "hydra-lib-queue-rpc", *sql),
        "hydra-lib-queue-rpc": (
            "hydra-lib-queue-nix", "hydra-lib-queue-postgres", "hydra-lib-queue-sqlite",
            "hydra-lib-queue-laws", *sql,
            "hydra-lib-nix", "hydra-lib-nix-execution", "hydra-lib-nix-api", "hydra-lib-nix-activity-api",
        ),
        "HydraQueueRpc.BuildIngress*": ("HydraQueueRpc.Planning.WorkerLocality", "hydra-lib-worker-rpc"),
        "HydraQueueRpc.Planning.WorkerLocality": ("HydraQueueRpc.BuildIngress*",),
        "HydraQueueRpc.BuildIngress.Receive": ("HydraQueueRpc.BuildIngress",),
        "hydra-build-ingress": (
            "HydraQueueRpc.BuildIngress.Receive", "hydra-lib-queue-laws",
            "HydraQueueSQLite.DurableQueue", "HydraQueueSQLite.DurableQueue.Capacity",
            "HydraAdmission.LiveAdmission", "hydra-lib-planning", "hydra-lib-planning-files",
            "hydra-lib-placement", "hydra-lib-placement-api",
            "HydraQueue.NamedEvaluationMaterialization*", "HydraQueueSQLite.NamedEvaluationMaterialization*",
            "HydraQueue.NamedRealizationConsumer",
            "HydraQueueNix.Planning.WorkerLocality",
            "HydraQueue.ReportMaterialization*",
            "HydraWorker.WorkerDispatch*",
            "hydra-lib-evaluation",
            "hydra-lib-metering", "hydra-lib-metering-linux",
        ),
        "hydra-worker": (
            "HydraQueueSQLite.DurableQueue", "HydraQueueSQLite.DurableQueue.Capacity",
            "HydraQueueSQLite.DurableQueue.Config", "HydraQueueSQLite.DurableQueue.Pins",
        ),
        "hydra-lean-evaluator": realization_adapters,
        "hydra-postgres-promote": (
            "hydra-lib-worker-recovery-postgres", "HydraCompletionPostgres.Store", "HydraCompletionPostgres.Evidence",
            "HydraCompletionPostgres.Launch", "HydraCompletionPostgres.Publication",
            "HydraCompletionPostgres.Reserved", "HydraCompletionSql.Codec", "HydraCompletionSQLite.History",
        ),
        "hydra-scheduler": (*evaluator_launch, "hydra-lib-metering-linux", "hydra-lib-queue-postgres"),
        "hydra-evaluation-reconciler-postgres": (
            "hydra-lib-queue-sqlite", "hydra-lib-registry-sqlite", "hydra-lib-worker-server",
            "hydra-lib-worker-rpc", "hydra-lib-nix-execution",
        ),
        "hydra-publication-archive": (
            "HydraDeliveryFiles.NamedDelivery.Command", "hydra-lib-delivery-postgres",
            "hydra-lib-delivery-sqlite", "hydra-lib-worker-server", "hydra-lib-worker-rpc",
            "hydra-lib-nix-execution", *sql,
        ),
        "hydra-managed-warm-scaler-postgres": (
            "hydra-lib-elasticity-sqlite", "hydra-lib-elasticity-systemd",
            "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi",
            "hydra-lib-worker-rpc", "hydra-lib-transport", "hydra-lib-nix-execution",
        ),
        "hydra-managed-warm-setup-postgres": (
            "hydra-lib-queue-sqlite", "hydra-lib-registry-sqlite", "hydra-lib-worker-server",
            "hydra-lib-worker-rpc", "hydra-lib-nix-execution", "hydra-lib-elasticity-systemd",
        ),
        "hydra-managed-warm-issuer-postgres": (
            "hydra-lib-queue-sqlite", "hydra-lib-registry-sqlite", "hydra-lib-worker-server",
            "hydra-lib-worker-rpc", "HydraStore.DerivationFootprint",
            "HydraNixExecution.NixExecutionBoundary.Core",
            "HydraNixExecution.NixExecutionBoundary.SystemdUnit",
            "HydraManagedBuild.NixExecutionBoundary.Build",
        ),
        "hydra-scheduler-postgres": (
            "hydra-lib-admission-rpc", "hydra-lib-evaluation-rpc",
            "hydra-lib-queue-sqlite", "hydra-lib-registry-sqlite", "hydra-lib-worker-server",
        ),
        "HydraNixExecution.LaunchScope.Preparation": ("HydraStore.DerivationFootprint",),
        "hydra-managed-admission-postgres": (
            "hydra-lib-worker-recovery-sqlite", "hydra-lib-worker-server",
            "hydra-lib-queue-postgres", "hydra-lib-queue-sqlite", "hydra-lib-nix-execution",
        ),
        "hydra-managed-warm-executor": (
            "hydra-lib-nix-execution-recovery", "hydra-lib-worker-recovery-postgres",
            "hydra-lib-worker-recovery-sqlite", "hydra-lib-worker-server",
            "HydraStore.DerivationFootprint", *sql,
        ),
        "hydra-managed-warm-worker-postgres": (
            "hydra-lib-nix-execution-recovery", "hydra-lib-completion-sqlite",
            "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi", "hydra-lib-worker-recovery-sqlite",
            "hydra-lib-queue-sqlite", "hydra-lib-registry-sqlite",
            "HydraStore.DerivationFootprint",
        ),
        "hydra-trigger-registry": (
            *completion_sql, "hydra-lib-registry-realization-api",
        ),
        "hydra-web-gateway": (
            *evaluator_service, "hydra-lib-worker-server", "HydraDeliveryFiles.NamedDelivery.Command",
        ),
        "HydraEvaluationRpc.Grpc.Client": ("HydraEvaluationRpc.Grpc",),
        "HydraEvaluationLaws.Remote.*": ("hydra-lib-evaluation-rpc", "hydra-lib-transport"),
        "HydraEvaluation.Profiles.LaunchBinding": evaluator_launch,
        "HydraEvaluationNixCache.DerivationPublication.Repair": evaluator_launch,
        "HydraEvaluationSQLite.DerivationPublication.Repair": evaluator_launch,
        "HydraWeb.Jobsets.IetsDurableEvaluator": evaluator_launch,
        "HydraQueueLaws.Registry.RemoteJobset": evaluator_launch,
        "HydraEvaluationShards.ParallelEvaluation": evaluator_launch,
        "hydra-lib-evaluation-api": (
            "hydra-lib-evaluation-sqlite", "hydra-lib-evaluation-linux", "hydra-lib-metering-linux",
        ),
        "hydra-lib-evaluation": (
            "hydra-lib-evaluation-postgres", "hydra-lib-evaluation-sqlite",
            "hydra-lib-evaluation-linux", "hydra-lib-metering-linux",
        ),
        "hydra-lib-evaluation-shards": (*shard_peers, *shard_storage),
        "hydra-lib-registry-shard-sqlite": shard_peers,
        "HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery": shard_storage,
        "hydra-lib-evaluation-sqlite": (
            "hydra-lib-evaluation-postgres", "hydra-lib-evaluation-rpc", "hydra-lib-evaluation-shards",
        ),
        "hydra-lib-evaluation-postgres": (
            "hydra-lib-evaluation", "hydra-lib-evaluation-rpc", "hydra-lib-evaluation-shards",
        ),
        "hydra-phase-forecast": (
            "HydraPlacement.Model",
            "HydraPlacement.Placement*",
            "HydraPlacement.Snapshot",
            *completion_sql,
            "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi",
            "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi",
            "HydraPlanning.PhaseTelemetry.Advice", "hydra-lib-metering-linux",
        ),
        "hydra-phase-collect": (
            "hydra-lib-placement", "hydra-lib-placement-api",
            "HydraPlanning.HeldLoad",
            "HydraPlanning.PhaseAdvice",
            "HydraPlanning.RecordingForecast",
        ),
        "hydra-lib-admission": (
            "hydra-lib-admission-postgres", "hydra-lib-admission-rpc", "hydra-lib-evaluation-rpc", "hydra-lib-nix",
            "hydra-lib-admission-sqlite", "hydra-lib-worker-recovery-sqlite",
            "hydra-lib-registry-shards", *sql, *registry_storage,
        ),
        "hydra-lib-directory-api": (
            "hydra-lib-directory-session", "hydra-lib-sessions",
            *directory_storage, *directory_consumers, "hydra-lib-queue", "hydra-lib-queue-sqlite",
            "hydra-lib-elasticity", *sql, "hydra-lib-worker-rpc",
        ),
        "hydra-lib-directory-session": (
            *directory_storage, *directory_consumers, "hydra-lib-queue", "hydra-lib-queue-sqlite",
            "hydra-lib-elasticity", *sql, "hydra-lib-worker-rpc",
        ),
        "hydra-lib-directory-memory": (
            "hydra-lib-directory-session", "hydra-lib-sessions",
            "hydra-lib-directory-postgres", *directory_consumers, "hydra-lib-queue", "hydra-lib-queue-sqlite",
            "hydra-lib-elasticity", *sql, "hydra-lib-worker-rpc",
        ),
        "hydra-lib-directory-postgres": (
            "hydra-lib-directory-session",
            "hydra-lib-directory-memory", *directory_consumers, "hydra-lib-queue", "hydra-lib-queue-sqlite",
            "hydra-lib-elasticity", "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi",
            *registry_storage, *completion_providers,
        ),
        "hydra-lib-authority": (
            "hydra-lib-registry-realization-api",
            "hydra-lib-authority-laws", "hydra-lib-evaluation-laws", "hydra-lib-store-laws", "hydra-lib-system-laws",
        ),
        "hydra-lib-notifications": ("hydra-lib-authority",),
        "HydraWeb.Jobsets.NotificationSource": (
            "HydraWeb.Jobsets.Durable", "hydra-lib-notifications", "hydra-lib-notifications-json",
            "hydra-lib-notifications-sqlite", "hydra-lib-notifications-postgres", *registry_adapters,
        ),
        "HydraWeb.Jobsets.NotificationBinding": (
            "hydra-lib-notifications-json", "hydra-lib-notifications-sqlite",
            "hydra-lib-notifications-postgres", *registry_adapters,
        ),
        "HydraWeb.Jobsets.Durable": registry_adapters,
        "HydraWeb.Jobsets.DurableEvaluator": registry_adapters,
        # Native admission and dispatch use SQL and worker RPC directly.
        # The gateway opens the registry and passes the selected work.
        "HydraWeb.Jobsets.NativeAdmission": registry_implementations,
        "HydraWeb.Jobsets.NativeWorker": registry_implementations,
        "HydraWeb.Jobsets.PostgresMode": registry_implementations,
        "HydraQueue.ReportMaterialization.Core": registry_adapters,
        "hydra-lib-registry": ("hydra-lib-registry-shards", *registry_adapters),
        "hydra-lib-registry-shards": (
            *registry_adapters, *shard_storage, "hydra-lib-evaluation-rpc",
            "hydra-lib-evaluation-postgres", "hydra-lib-evaluation-sqlite",
        ),
        "hydra-lib-registry-api": (
            "hydra-lib-registry", "hydra-lib-registry-realization-api", *registry_adapters,
        ),
        "hydra-lib-registry-realization-api": (
            "hydra-lib-registry", "hydra-lib-registry-api", *registry_adapters,
        ),
        "HydraQueueLaws.Registry.PositiveDiscovery": ("hydra-lib-nix",),
        "HydraQueueNixLaws.ReportMaterialization.Derivation": ("HydraNix.Direct",),
        "hydra-lib-registry-laws": (
            "HydraNix.Direct", "HydraNix.Realization",
            "hydra-lib-admission-rpc", "hydra-lib-evaluation-rpc", *registry_adapters,
        ),
        "hydra-lib-registry-rpc": (
            "hydra-lib-registry", "hydra-lib-registry-colocated", *registry_storage,
            "hydra-lib-registry-realization-api", *sql,
        ),
        "HydraRegistryStorageLaws.RealizationInventory.Projection": (
            "hydra-lib-registry-sqlite", "hydra-lib-registry-postgres",
            "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi",
            "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi",
        ),
        "HydraRegistryStorageLaws.RealizationInventory.Postgres": (
            "hydra-lib-registry-laws", "hydra-lib-registry-sqlite", "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi",
        ),
        "HydraRegistryStorageLaws.RealizationInventory.SQLite": (
            "hydra-lib-registry-laws", "hydra-lib-registry-postgres", "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi",
        ),
        "hydra-lib-registry-storage": (
            *registry_peers, "hydra-lib-registry-sqlite", "hydra-lib-registry-postgres",
            "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi",
            "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi",
        ),
        "hydra-lib-registry-sqlite": (
            *registry_peers, "hydra-lib-registry-postgres", "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi",
        ),
        "hydra-lib-registry-postgres": (
            *registry_peers, "hydra-lib-registry-sqlite", "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi",
        ),
        "hydra-lib-elasticity": (
            "hydra-lib-elasticity-files", "hydra-lib-elasticity-kubernetes", "hydra-lib-elasticity-scheduler",
            "hydra-lib-elasticity-postgres", "hydra-lib-elasticity-sqlite", "hydra-lib-elasticity-rpc",
            "hydra-lib-elasticity-systemd", "hydra-lib-transport", *sql,
        ),
        "hydra-lib-elasticity-files": (
            "hydra-lib-elasticity-kubernetes", "hydra-lib-elasticity-rpc", "hydra-lib-transport", *sql,
        ),
        "hydra-lib-elasticity-kubernetes": (
            "hydra-lib-elasticity-files", "hydra-lib-elasticity-systemd",
            "hydra-lib-elasticity-runtime", "hydra-lib-elasticity-scheduler",
            "hydra-lib-directory-session", *directory_storage, "hydra-lib-queue", "hydra-lib-queue-sqlite", *sql,
        ),
        "hydra-lib-elasticity-systemd": (
            "hydra-lib-elasticity-files", "hydra-lib-elasticity-kubernetes", "hydra-lib-elasticity-postgres",
            "hydra-lib-elasticity-sqlite", "hydra-lib-transport", *sql,
        ),
        "hydra-lib-elasticity-postgres": (
            "hydra-lib-elasticity-files", "hydra-lib-elasticity-kubernetes", "hydra-lib-elasticity-sqlite",
            "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi",
        ),
        "hydra-lib-elasticity-sqlite": (
            "hydra-lib-elasticity-files", "hydra-lib-elasticity-kubernetes", "hydra-lib-elasticity-postgres",
        ),
        "hydra-lib-elasticity-runtime": (
            "hydra-lib-elasticity-files", "hydra-lib-elasticity-kubernetes", "hydra-lib-elasticity-scheduler",
            "hydra-lib-elasticity-postgres", "hydra-lib-elasticity-sqlite",
            "hydra-lib-directory-session", *directory_storage, "hydra-lib-queue-sqlite", *sql,
        ),
        "hydra-lib-directory-scheduler": (
            "hydra-lib-directory-memory", "hydra-lib-directory-session", "HydraQueueSQLite.DurableQueue",
        ),
        "hydra-lib-elasticity-scheduler": (
            "hydra-lib-elasticity-sqlite", "hydra-lib-elasticity-postgres",
            "hydra-lib-directory-memory", "hydra-lib-directory-session", "HydraQueueSQLite.DurableQueue", *sql,
        ),
        "hydra-lib-elasticity-scheduler-postgres": (
            "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi", "hydra-lib-queue-sqlite", "hydra-lib-elasticity-sqlite",
        ),
        "hydra-lib-elasticity-laws": ("hydra-lib-elasticity-rpc", "hydra-lib-transport"),
        "hydra-lib-placement-session": ("hydra-lib-planning", "hydra-lib-planning-files", "hydra-lib-placement-rpc", "hydra-lib-transport"),
        "hydra-lib-planning-files": (
            "hydra-lib-sql-postgres", "hydra-lib-sql-postgres-ffi",
            "hydra-lib-sql-sqlite", "hydra-lib-sql-sqlite-ffi", *completion_sql,
        ),
        "hydra-lib-planning": ("hydra-lib-planning-files", "hydra-lib-elasticity", "hydra-lib-transport", "hydra-lib-metering-linux", *sql),
    }

    # Resolve both sides of every rule against the current Lake workspace.
    # An empty set on either side would let a stale rule silently pass.
    def sources(name):
        if name in libraries:
            prefix = f"{libraries[name]}/"
            paths = {path for path in graph if path.startswith(prefix)}
        elif name in roots:
            paths = {roots[name]} & graph.keys()
        elif name.endswith("*"):
            paths = {path for path, row in graph.items() if row["module"].startswith(name[:-1])}
        else:
            return {module_path(graph, name)}
        if not paths:
            raise SystemExit(f"No sources for isolation control {name}")
        return paths

    for component, providers in boundaries.items():
        forbidden = {path for provider in providers for path in sources(provider)}
        for root in sorted(sources(component)):
            imports = sorted(closure(graph, [root]) & forbidden)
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

    # A downstream client selects individual modules, even when their whole
    # libraries need other providers. Check both sides of the gRPC boundary.
    clients = state.pop("clients")
    info.update(derivations([p["drvPath"] for p in clients.values()], opts))
    for client in ("pure", "rpc"):
        drv = clients[client]["drvPath"]
        requested = {module_path(graph, module) for module in clients[client]["roots"]}
        if client == "pure" and any(graph[path]["external"] != ["Init"] for path in requested):
            raise SystemExit("Expected only Init in the pure interface")
        expected = requested if client == "pure" else closure(graph, requested)
        actual = staged(drv, Path("."))
        if actual != expected:
            raise SystemExit(f"{client} interface: unexpected sources {sorted(actual ^ expected)}")
        inputs = {path.partition("-")[2] for path in info[Path(drv).name]["inputs"]["drvs"]}
        grpc = "hydra-lean-grpc-dependencies.drv" in inputs
        ssl = any(name.startswith("openssl-") for name in inputs)
        if grpc != (client == "rpc") or ssl != grpc:
            raise SystemExit(f"{client} interface: unexpected gRPC or OpenSSL inputs {sorted(inputs)}")
        if client == "pure" and any(
            name.startswith("hydra-lib-") or name.endswith(("-dependencies.drv", "-shared.drv")) for name in inputs
        ):
            raise SystemExit(f"Pure client pulled in a provider: {sorted(inputs)}")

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
        "HydraWeb.Jobsets.PostgresMode", "HydraWeb.Jobsets.SQLiteMode", "HydraIngestion.Remote",
        "HydraEvaluationApi.Remote", "HydraEvaluationApi.Capture",
        "HydraPlacementRpc.Grpc", "HydraPlacementHighs.Highs", "HydraNixExecution.Agent", "HydraStore.DerivationReplica",
        "HydraStore.PublicationEvidence", "HydraJobsetSession.Protocol.JobsetGateway", "HydraCompletionApi.Capacity",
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
    targets = json.loads(imports(base, "--targets"))
    graph = json.loads((base / manifest).read_bytes())
    if any(mathlib in row["external"] for row in graph.values()):
        raise SystemExit(f"Choose a fresh Mathlib import to replace {mathlib}")
    roots = targets["roots"]
    libraries = {name: Path(path) for name, path in targets["libraries"].items()}
    check_core_requirements(base, libraries)
    check_component_imports(graph, roots, libraries)
    programs = {name for name, path in roots.items() if path.startswith("services/")}
    verifiers = {name for name, path in roots.items() if path.startswith("nixos-tests/")}
    cases = {name: (path, {name}) for name, path in roots.items()}
    # The evidence verifier starts a joint build through the same packaged helper.
    cases["hydra-managed-build"][1].update({
        "hydra-check-managed-nix-evidence", "hydra-worker",
        "hydra-managed-warm-executor", "hydra-managed-warm-worker-postgres",
    })
    forecast = "hydra-phase-forecast"
    direct = "hydra-direct-gateway"
    # An existing import with one reader must not become a shared external
    # cache input solely because a second reader starts to import it.
    readers = {name for name in programs
               if any(shared_mathlib in graph[f]["external"] for f in closure(graph, [roots[name]]))}
    if len(readers) != 1 or direct in readers:
        raise SystemExit(f"Choose a single-reader import for this case instead of {shared_mathlib}")
    placement = libraries["hydra-lib-placement"]
    placement_users = {name for name, root in roots.items()
                       if any(Path(f).is_relative_to(placement) for f in closure(graph, [root]))}
    config = tomllib.loads((base / placement / "lakefile.toml").read_text())
    pin = next(req for req in config["require"] if req["name"] == "mathlib")
    fixture = module_path(graph, "HydraCompletionSession")
    replica = module_path(graph, "HydraStoreReplicaSQLite.Registry")
    footprint = module_path(graph, "HydraStore.DerivationFootprint")
    # The evaluator measures staged input artifacts and the worker measures derivations.
    footprint_readers = {"hydra-lean-evaluator", "hydra-worker"}
    private = "hydra-scheduler-highs"
    service = Path(roots[private]).with_name("lakefile.toml")
    verifier = "hydra-check-nix-store"
    cases.update({
        "service-options": (service, {private}),
        "service-comment": (service, set()),
        "verifier-options": ("lakefile.toml", {verifier}),
        "package-options": (placement / "lakefile.toml", placement_users),
        "observation": (module_path(graph, "HydraWorkerRpc.NamedObservation"),
                        {"hydra-web-gateway", "hydra-worker"}),
        "observation-writer": (module_path(graph, "HydraWorkerServer.NamedObservationSQLite"),
                               {"hydra-worker"}),
        "worker-recovery-sqlite": (
            module_path(graph, "HydraWorkerRecoverySQLite.Recovery.WarmSQLite"),
            {"hydra-check-managed-nix-evidence", "hydra-check-nixpkgs-release-journal",
             "hydra-headless-register", "hydra-scheduler", "hydra-web-gateway", "hydra-worker"},
        ),
        "registry-sqlite": (
            module_path(graph, "HydraRegistrySQLite.JobsetRunRegistry"),
            {"hydra-check-managed-nix-evidence", "hydra-check-nixpkgs-release-journal",
             "hydra-headless-register", "hydra-scheduler",
             "hydra-trigger-registry", "hydra-web-gateway", "hydra-worker"},
        ),
        "registry-postgres": (
            module_path(graph, "HydraRegistryPostgres.RealizationRegistration"),
            {"hydra-web-gateway", "hydra-scheduler-postgres", "hydra-evaluation-reconciler-postgres",
             "hydra-managed-warm-issuer-postgres", "hydra-managed-warm-setup-postgres"},
        ),
        "registry-grpc": (
            module_path(graph, "HydraRegistryRpc.JobsetRunRegistry.Grpc"),
            {"hydra-trigger-registry", "hydra-web-gateway"},
        ),
        "forecast-local": (roots[forecast], {forecast}),
        "forecast-math": (roots[forecast], {forecast}),
        "direct-math": (roots[direct], {direct}),
        "forecast-remove": (roots[forecast], {forecast}),
        "former-reader": (
            module_path(graph, "HydraPlanning.RecordingForecast.Coverage"),
            {"hydra-scheduler", "hydra-headless-register"},
        ),
        "forecast-footprint": (footprint, footprint_readers | {forecast}),
        "sqlite-local": (replica, {"hydra-run"}),
        "sqlite-math": (replica, {"hydra-run"}),
        "sqlite-footprint": (footprint, footprint_readers | {"hydra-run"}),
        "fixture": (fixture, {"hydra-lean-grpc-server"}),
        "imports": (roots["hydra-check-nix-store"], {"hydra-check-nix-store"}),
        "new-reader": (fixture, {"hydra-lean-grpc-server", "hydra-check-nix-store"}),
        "remote": (module_path(graph, "HydraWeb.Jobsets.Remote"), {"hydra-web-gateway"}),
        "http": (module_path(graph, "HydraWebLocal.Http"), {"hydra-web-gateway", "hydra-direct-gateway"}),
        "private": (module_path(graph, "HydraPlacementHighs.Highs"), {"hydra-scheduler-highs"}),
        "docs": (module_path(graph, "HydraDocs"), set()),
        "rust": ("subprojects/hydra-ws/src/main.rs", set()),
        "local-build-manager": ("packages/substrates/nix/implementations/linux-process/manager.c", set()),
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
                store = "hydra-lib-store"
                relative = os.path.relpath(tree / libraries[store], file.parent)
                require(file.with_name("lakefile.toml"), {"name": store, "path": relative})
            if name in ("forecast-math", "direct-math"):
                require(file.with_name("lakefile.toml"), pin)
            if name == "sqlite-math":
                require(tree / libraries["hydra-lib-store-replica-sqlite"] / "lakefile.toml", pin)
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
            if Path(path).suffix in {".c", ".rs", ".py"}:
                edit[name] = "# changed" if Path(path).suffix == ".py" else "// changed"
            file.write_text(text + "\n" + edit.get(name, "example : True := True.intro") + "\n")

        shutil.copymode(source / path, file)

    result = subprocess.check_output(
        ["nix", "eval", "--offline", "--json", "--impure", "--file", Path(__file__).with_name("isolation.nix")],
        env=dict(os.environ, CASES=str(base.parent)),
    )
    states = json.loads(result)
    # Ask the evaluation store, which may differ from the build store.
    config = json.loads(subprocess.check_output(["nix", "config", "show", "--json"]))
    store = config.get("eval-store", {}).get("value")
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
            if not os.path.lexists(root / path):  # Deleted in the working tree.
                continue
            (base / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(root / path, base / path, follow_symlinks=False)
        check(base)
