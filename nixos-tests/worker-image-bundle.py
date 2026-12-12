"""Check the pinned dockerTools archive before exposing it to the transfer VM."""

import json
from pathlib import Path, PurePosixPath
import sys
import tarfile


archive, expected = sys.argv[1:]
bundle = Path(expected)
contents = bundle.read_bytes()
assert bundle.is_absolute() and b"-----BEGIN CERTIFICATE-----" in contents
configs = {}
matches = []
with tarfile.open(archive, "r|gz") as image:
    for member in image:
        if not member.isfile():
            continue
        stream = image.extractfile(member)
        assert stream is not None
        if member.name.endswith(".json"):
            configs[member.name] = json.load(stream)
        elif member.name.endswith("/layer.tar"):
            with tarfile.open(fileobj=stream, mode="r|") as layer:
                for entry in layer:
                    if PurePosixPath("/", entry.name) == bundle:
                        assert entry.isfile()
                        data = layer.extractfile(entry)
                        assert data is not None and data.read() == contents
                        matches.append(member.name)

manifest, = configs["manifest.json"]
env = configs[manifest["Config"]]["config"]["Env"]
assert [line for line in env if line.startswith("NIX_SSL_CERT_FILE=")] == [f"NIX_SSL_CERT_FILE={bundle}"], env
assert len(matches) == 1 and matches[0] in manifest["Layers"], matches
