"""Read the workspace targets without fetching or configuring Lake packages."""

import tomllib
from pathlib import Path


def packages(root: Path):
    config = tomllib.loads((root / "lakefile.toml").read_text())
    yield Path("."), config
    for dep in config["require"]:
        if "path" in dep:
            directory = Path(dep["path"])
            yield directory, tomllib.loads((root / directory / "lakefile.toml").read_text())


def executables(root: Path):
    for directory, config in packages(root):
        for target in config.get("lean_exe", []):
            yield config["name"], directory, target
