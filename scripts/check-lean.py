"""Check Lean source filters, build Lake targets and check standalone NixOS fixtures."""

import argparse
import subprocess
from pathlib import Path

from lean_workspace import targets

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
mode = parser.add_mutually_exclusive_group()
mode.add_argument(
    "--check-imports", action="store_true", help="Check package boundaries and the import graph without building."
)
mode.add_argument(
    "--update-imports", action="store_true", help="Regenerate the Nix import graph and exit."
)
args = parser.parse_args()
manifest = root / "packaging/lean-imports.json"
checker = ["lean", "-DwarningAsError=true", "--run", "packaging/LeanImports.lean"]
imports = subprocess.check_output(checker, cwd=root)
if args.update_imports:
    manifest.write_bytes(imports)
    raise SystemExit(0)
if not manifest.is_file() or manifest.read_bytes() != imports:
    raise SystemExit(
        "Stale packaging/lean-imports.json. Run python3 scripts/check-lean.py --update-imports."
    )

if args.check_imports:
    raise SystemExit(0)

# Explicit package qualifiers disambiguate library and service targets.
build = []
built = set()
for package, directory, target in targets(root):
    owner = "" if directory == Path(".") else package
    name = target["name"]
    build.append(f"@{owner}/{name}")
    module = target.get("root", name).replace(".", "/")
    built.add(root / directory / target.get("srcDir", ".") / f"{module}.lean")
subprocess.run(["lake", "build", *build], cwd=root, check=True)
subprocess.run([*checker, "--check-visibility"], cwd=root, check=True)

for source in sorted(set((root / "nixos-tests").glob("*.lean")) - built):
    # Its #eval needs the SQLite executable substituted by lean-denotation.nix.
    if source.name == "lean-denotation.lean":
        print(f"Deferred to the Linux VM check: {source.name}", flush=True)
        continue
    path = source.relative_to(root)
    print(f"Checking {path}", flush=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", path], cwd=root, check=True)
