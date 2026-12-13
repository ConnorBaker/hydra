"""Check Linux package isolation in the pinned Lean shell without building anything."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from lean_workspace import executables


# Consumers whose names differ from their executable. Linux embeds the managed
# build helper in NixExecutionBoundary, imported by both worker and collector.
local = {"hydra-local", "hydra", "default"}
direct_site = {"hydra-local-direct"}
web = local | {"hydra-local-web"}
gateways = web | {"hydra-web", "hydra-web-grpc-store"}
headless = {"hydra-headless-example"}
users = {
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
additions = {
    "imports": "HydraCompletionSession",
    "forecast-local": "Hydra.Store.DerivationFootprint",
    "sqlite-local": "Hydra.Store.DerivationFootprint",
    "forecast-math": mathlib,
    "sqlite-math": mathlib,
}
other = {
    **dict.fromkeys(
        ("private", "docs", "forecast-api", "sqlite-api", "sqlite-local", "sqlite-math", "former-reader"),
        {"hydra-design-manual"},
    ),
    "core-options": {"hydra-design-manual"},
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
    for kind, names in (("closure", products), ("modules", laws["modules"]), ("binaries", laws["binaries"])):
        if set(names) != expected:
            raise SystemExit(f"Unexpected lean-laws {kind}: {sorted(set(names) ^ expected)}")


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

    # Match the imported files to the sources in the actual Nix build graph.
    staged = set()
    for path in paths:
        if path.endswith("-source"):
            files = subprocess.check_output(["nix", "store", "ls", "--offline", *opts, "-R", path], text=True)
            staged.update(
                str(Path(f)) for f in files.splitlines()
                if f.startswith(("./lean/", "./services/")) and f.endswith(".lean")
            )
    expected, pending = set(), [root]
    while pending:
        file = pending.pop()
        if file not in expected:
            expected.add(file)
            pending.extend(graph[file]["local"])
    if staged != expected:
        raise SystemExit(f"Direct launcher differs from import closure: {sorted(staged ^ expected)}")
    forbidden = {
        "Hydra.Web.Jobsets.Remote", "Hydra.Web.Jobsets.NativeWorker", "Hydra.Web.Jobsets.Durable",
        "Hydra.Web.Jobsets.PostgresMode", "Hydra.Web.Jobsets.SQLiteMode", "Hydra.Evaluator.Remote",
        "Hydra.Scheduler.Grpc", "Hydra.Scheduler.Highs",
        "Hydra.Agent", "Hydra.Store.DerivationReplica", "Hydra.Store.PublicationEvidence",
        "Hydra.Protocol.JobsetGateway", "Hydra.Denotation.Capacity", "Hydra.Denotation.Availability",
        "Hydra.Scheduler.Placement", "Hydra.Scheduler.Snapshot",
    }
    unexpected = forbidden.intersection(graph[f]["module"] for f in staged)
    if unexpected:
        raise SystemExit(f"Unexpected modules in the direct gateway: {sorted(unexpected)}")

    # Check every layer of the Mathlib prebuild, including inherited caches.
    # lean-prebuilt.nix generates one import per requested root in buildCommand.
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


def require_mathlib(tree, package):
    # A direct service import needs the same pinned requirement as the core.
    config = package.read_text()
    if any(dep["name"] == "mathlib" for dep in tomllib.loads(config)["require"]):
        return
    core = tomllib.loads((tree / "lean/lakefile.toml").read_text())
    dep = next(req for req in core["require"] if req["name"] == "mathlib")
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
    cases["hydra-managed-build"][1].update({"hydra-phase-collect", "hydra-worker"})
    forecast = "hydra-phase-forecast"
    replica = "lean/Hydra/Store/DerivationReplica/SQLite.lean"
    footprint = "lean/Hydra/Store/DerivationFootprint.lean"
    private = "hydra-scheduler-highs"
    service = Path(roots[private]).with_name("lakefile.toml")
    verifier = "hydra-check-nix-store"
    cases.update({
        "service-options": (service, {private}),
        "service-comment": (service, set()),
        "verifier-options": ("lakefile.toml", {verifier}),
        "core-options": ("lean/lakefile.toml", set(roots)),
        "forecast-local": (roots[forecast], {forecast}),
        "forecast-math": (roots[forecast], {forecast}),
        "forecast-remove": (roots[forecast], {forecast}),
        "former-reader": (
            "lean/Hydra/Scheduler/RecordingForecast/Coverage.lean",
            {"hydra-scheduler", "hydra-web-gateway", "hydra-worker", "hydra-headless-register"},
        ),
        "forecast-api": (footprint, {"hydra-worker", forecast}),
        "sqlite-local": (replica, {"hydra-run"}),
        "sqlite-math": (replica, {"hydra-run"}),
        "sqlite-api": (footprint, {"hydra-worker", "hydra-run"}),
        "fixture": ("nixos-tests/HydraCompletionSession.lean", {"hydra-lean-grpc-server"}),
        "imports": (roots["hydra-check-nix-store"], {"hydra-check-nix-store"}),
        "new-reader": ("nixos-tests/HydraCompletionSession.lean", {"hydra-lean-grpc-server", "hydra-check-nix-store"}),
        "remote": ("lean/Hydra/Web/Jobsets/Remote.lean", {"hydra-web-gateway"}),
        "http": ("lean/Hydra/Web/Http.lean", {"hydra-web-gateway", "hydra-direct-gateway"}),
        "private": ("lean/Hydra/Scheduler/Highs.lean", {"hydra-scheduler-highs"}),
        "docs": ("docs/manual/HydraDocs.lean", set()),
        "rust": ("subprojects/hydra-ws/src/main.rs", set()),
        "cpu-policy": ("subprojects/hydra-cpu-policy/src/main.rs", set()),
        "cpu-policy-test": ("subprojects/hydra-cpu-policy/src/tests.rs", set()),
        "cpu-arbitration-test": ("subprojects/hydra-cpu-arbitration/test.py", set()),
        "nar-transfer": ("subprojects/nar-transfer/src/lib.rs", set()),
        "nar-transfer-test": ("subprojects/nar-transfer/tests/transfer.rs", set()),
        "transfer-probe": ("benchmarks/tribuchet-transfer/probe/probe.rs", set()),
        "transfer-runner": ("benchmarks/tribuchet-transfer/run.py", set()),
        "wrapper": ("packaging/lean-local.py", set()),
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
            else:
                header = "module\n" if text.startswith("module\n") else ""
                file.write_text(header + f"import {additions[name]}\n" + text.removeprefix(header))
            if name == "forecast-math":
                require_mathlib(tree, file.with_name("lakefile.toml"))
            updated = imports(tree)
            if updated == (tree / manifest).read_bytes():
                raise SystemExit(f"{name}: import graph did not change")
            (tree / manifest).unlink()
            (tree / manifest).write_bytes(updated)
        elif name == "service-comment":
            file.write_text(text + "\n# changed\n")
        elif name == "core-options":
            file.write_text(target_options(text, "lean_lib", "Hydra"))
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
