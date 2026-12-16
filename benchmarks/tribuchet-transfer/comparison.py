"""Compare two packers with one independent NAR identity and one receiver."""

import hashlib
import os
import random
import shutil
import subprocess
import sys
from pathlib import Path


def interrupt_copy(source: Path, cache: Path, first: str, second: str) -> None:
    """Stop the carrier after one complete frame and part of the next."""
    pid = os.fork()
    if pid == 0:
        shutil.copyfile(source / first, cache / first)
        frame = (source / second).read_bytes()
        (cache / second).write_bytes(frame[: len(frame) // 2])
        os._exit(75)
    assert os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1]) == 75


def trial(name: str, packer: str, receiver: str, tree: Path, reference: bytes) -> None:
    root = Path(name)
    cache = root / "cache"
    cache.mkdir(parents=True)
    source = root / "source"
    manifest = root / "manifest"
    output = root / "result.nar"
    digest = hashlib.sha256(reference).hexdigest()
    length = str(len(reference))
    packed = subprocess.check_output(
        [packer, "pack", tree, manifest, source], text=True
    )
    assert packed.split() == [digest, length]
    args = [manifest, cache, digest, length]

    def need() -> list[str]:
        return subprocess.check_output(
            [receiver, "need", *args], text=True
        ).splitlines()

    def reject() -> None:
        result = subprocess.run(
            [receiver, "restore", *args, output], check=False, capture_output=True
        )
        assert result.returncode == 1 and not output.exists(), result

    missing = need()
    assert len(missing) > 2 and len(set(missing)) == len(missing)
    assert set(missing) == {frame.name for frame in source.iterdir()}
    interrupt_copy(source, cache, *missing[:2])
    first, second = missing[:2]
    assert (cache / first).read_bytes() == (source / first).read_bytes()
    full = (source / second).read_bytes()
    partial = (cache / second).read_bytes()
    assert 0 < len(partial) < len(full) and full.startswith(partial)
    assert set(need()) == set(missing[1:])
    reject()

    # Isolate the truncated frame after every other frame has arrived.
    for frame in missing[2:]:
        shutil.copyfile(source / frame, cache / frame)
    assert need() == [missing[1]]
    reject()
    (cache / second).unlink()
    assert need() == [second]
    reject()
    shutil.copyfile(source / first, cache / second)
    assert need() == [second]
    reject()
    shutil.copyfile(source / second, cache / second)
    shutil.rmtree(source)
    assert not need()

    # A complete cache still cannot authorize a different whole NAR.
    wrong = [manifest, cache, "0" * 64, length, output]
    result = subprocess.run(
        [receiver, "restore", *wrong], check=False, capture_output=True
    )
    assert result.returncode == 1 and not output.exists(), result
    subprocess.run([receiver, "restore", *args, output], check=True)
    assert output.read_bytes() == reference
    replay = root / "replay.nar"
    assert not need()
    subprocess.run([receiver, "restore", *args, replay], check=True)
    assert replay.read_bytes() == reference
    result = subprocess.run(
        [receiver, "restore", *args, output], check=False, capture_output=True
    )
    assert result.returncode == 1 and output.read_bytes() == reference, result
    print(
        f"{name} cut at {len(partial)}/{len(full)} bytes of frame 2, restored and replayed {length} bytes from {len(missing)} distinct frames"
    )


def main() -> None:
    _, nix_store, hydra, upstream = sys.argv
    assert hydra != upstream
    tree = Path("tree")
    tree.mkdir()
    data = tree / "payload"
    data.write_bytes(random.Random(42).randbytes(2**20))
    data.chmod(0o755)
    (tree / "alias").symlink_to("payload")
    reference = subprocess.check_output([nix_store, "--dump", tree])
    for name, packer in [("hydra", hydra), ("tribuchet", upstream)]:
        trial(name, packer, hydra, tree, reference)


if __name__ == "__main__":
    main()
