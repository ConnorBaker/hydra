"""Check Lean source filters, build Lake targets and check standalone NixOS fixtures."""

import argparse
import subprocess
from pathlib import Path

from lean_workspace import packages

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument(
    "--update-imports", action="store_true", help="Regenerate the Nix import graph and exit."
)
args = parser.parse_args()
manifest = root / "packaging/lean-imports.json"
imports = subprocess.check_output(
    ["lean", "-DwarningAsError=true", "--run", "packaging/LeanImports.lean"], cwd=root
)
if args.update_imports:
    manifest.write_bytes(imports)
    raise SystemExit(0)
if not manifest.is_file() or manifest.read_bytes() != imports:
    raise SystemExit(
        "Stale packaging/lean-imports.json. Run python3 scripts/check-lean.py --update-imports."
    )

# Qualify dependency targets explicitly. The workspace also has root
# libraries and executable fixtures outside the packages under services/.
targets = []
built = set()
for directory, config in packages(root):
    for target in config.get("lean_lib", []) + config.get("lean_exe", []):
        name = target["name"]
        targets.append(name if directory == Path(".") else f"{config['name']}/{name}")
        module = target.get("root", name).replace(".", "/")
        built.add(root / directory / target.get("srcDir", ".") / f"{module}.lean")
subprocess.run(["lake", "build", *targets], cwd=root, check=True)

for source in sorted(set((root / "nixos-tests").glob("*.lean")) - built):
    # Its #eval needs the SQLite executable substituted by lean-denotation.nix.
    if source.name == "lean-denotation.lean":
        print(f"Deferred to the Linux VM check: {source.name}", flush=True)
        continue
    path = source.relative_to(root)
    print(f"Checking {path}", flush=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", path], cwd=root, check=True)
