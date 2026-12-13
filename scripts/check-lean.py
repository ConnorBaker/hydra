"""Check Lean source filters, build Lake targets and check standalone NixOS fixtures."""

import argparse
import subprocess
import tomllib
from pathlib import Path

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

config = tomllib.loads((root / "lakefile.toml").read_text())
targets = config["lean_lib"] + config["lean_exe"]
subprocess.run(["lake", "build", *(t["name"] for t in targets)], cwd=root, check=True)

# Match the fixture roots used by packaging/lean-runtime.nix.
built = {
    root / t.get("srcDir", ".") / (t.get("root", t["name"]).replace(".", "/") + ".lean")
    for t in targets
}
for source in sorted(set((root / "nixos-tests").glob("*.lean")) - built):
    # Its #eval needs the SQLite executable substituted by lean-denotation.nix.
    if source.name == "lean-denotation.lean":
        print(f"Deferred to the Linux VM check: {source.name}", flush=True)
        continue
    path = source.relative_to(root)
    print(f"Checking {path}", flush=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", path], cwd=root, check=True)
