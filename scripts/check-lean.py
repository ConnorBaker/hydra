"""Build every Lake library and executable, then check standalone NixOS fixtures."""

import subprocess
import tomllib
from pathlib import Path

root = Path(__file__).resolve().parents[1]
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
