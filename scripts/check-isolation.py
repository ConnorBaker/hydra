"""Check Linux package isolation in the pinned Lean shell without building anything."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib


# Consumers whose names differ from their executable. Linux embeds the managed
# build helper in NixExecutionBoundary, imported by both worker and collector.
local = {"hydra-local", "hydra", "default"}
web = local | {"hydra-local-web"}
gateways = web | {"hydra-web", "hydra-web-grpc-store"}
headless = {"hydra-headless-example"}
users = {
    "hydra-scheduler": local | headless | {"hydra-init-two-hosts"},
    "hydra-scheduler-highs": local,
    "hydra-web-gateway": gateways,
    "hydra-lean-evaluator": local | {
        "hydra-evaluator-worker", "hydra-init-two-hosts", "hydra-init-evaluator-comparison",
    },
    "hydra-worker": local | headless | {"hydra-realization-worker", "hydra-realization-worker-grpc-store"},
    "hydra-headless-register": headless,
    "hydra-managed-build": {"hydra-cpu-arbitration"},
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
    "rust": {"hydra-ws"},
    "wrapper": web,
    "perl": gateways | {
        "hydra-perl", "hydra-server", "hydra-gateway-server", "hydra-admin", "hydra-notify", "hydra-evaluator-helpers",
    },
    "admin": {"hydra-perl", "hydra-admin"},
    "notify": {"hydra-perl", "hydra-notify"},
    "fetch": {"hydra-perl", "hydra-evaluator-helpers"},
}


def verify(results, roots, cases):
    baseline = results.pop("base")
    if results.keys() != cases.keys():
        raise SystemExit("Missing or unexpected source variants")
    if not {"hydra", "hydra-local-web"} <= baseline["apps"].keys():
        raise SystemExit("Missing local hydra app")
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
    print(f"Checked {len(roots)} Lean executables and their consumers across {len(cases)} edits")


def imports(tree):
    return subprocess.check_output(["lean", "-DwarningAsError=true", "--run", "packaging/LeanImports.lean"], cwd=tree)


def check(base):
    manifest = "packaging/lean-imports.json"
    if not (base / "flake.lock").is_file():
        raise SystemExit("Missing flake.lock")
    if (base / manifest).read_bytes() != imports(base):
        raise SystemExit("Stale imports. Run python3 scripts/check-lean.py --update-imports.")
    if any(mathlib in row["external"] for row in json.loads((base / manifest).read_bytes()).values()):
        raise SystemExit(f"Choose a fresh Mathlib import to replace {mathlib}")
    entries = tomllib.loads((base / "lakefile.toml").read_text())["lean_exe"]
    roots = {
        t["name"]: t["srcDir"] + "/" + t.get("root", t["name"]).replace(".", "/") + ".lean"
        for t in entries
    }
    if len(roots) != len(entries):
        raise SystemExit("Duplicate Lake executable name")
    cases = {name: (path, {name}) for name, path in roots.items()}
    cases["hydra-managed-build"][1].update({"hydra-phase-collect", "hydra-worker"})
    forecast = "hydra-phase-forecast"
    replica = "lean/Hydra/Store/DerivationReplica/SQLite.lean"
    footprint = "lean/Hydra/Store/DerivationFootprint.lean"
    cases.update({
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
        "private": ("lean/Hydra/Scheduler/Highs.lean", {"hydra-scheduler-highs"}),
        "docs": ("docs/manual/HydraDocs.lean", set()),
        "rust": ("subprojects/hydra-ws/src/main.rs", set()),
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
            updated = imports(tree)
            if updated == (tree / manifest).read_bytes():
                raise SystemExit(f"{name}: import graph did not change")
            (tree / manifest).unlink()
            (tree / manifest).write_bytes(updated)
        elif path == footprint:
            file.write_text(text + "\npublic def Hydra.Store.DerivationFootprint.isolationProbe : Nat := 1\n")
        else:
            edit = dict.fromkeys(("wrapper", "perl", "admin", "notify", "fetch"), "# changed")
            edit.update(rust="// changed", docs="-- changed")
            file.write_text(text + "\n" + edit.get(name, "example : True := True.intro") + "\n")

        shutil.copymode(source / path, file)

    result = subprocess.check_output(
        ["nix", "eval", "--offline", "--json", "--impure", "--file", Path(__file__).with_name("isolation.nix")],
        env=dict(os.environ, CASES=str(base.parent)),
    )
    verify(json.loads(result), roots, cases)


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
