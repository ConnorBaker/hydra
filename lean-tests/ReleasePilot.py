"""Negative controls for the release pilot's live observations."""
from io import BytesIO
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

pilot = runpy.run_path(sys.argv[1])

marker = b"hello> Running phase: unpackPhase\n"
for split in range(len(marker)):
    stream = BytesIO(b"building 'hello'...\n" + marker[:split])
    assert not pilot["phase_seen"](stream)
    offset = stream.tell()
    stream.seek(0, 2)
    stream.write(marker[split:])
    stream.seek(offset)
    assert pilot["phase_seen"](stream)
assert not pilot["phase_seen"](BytesIO(b"other> Running phase: unpackPhase\n"))

with TemporaryDirectory() as tmp:
    directory = Path(tmp)
    (directory / "cpu.stat").write_text("usage_usec 0\n")
    assert pilot["meters"](directory) == {"cpuUsec": 0}
    (directory / "memory.peak").write_text("999\n")
    (directory / "cpu.stat").write_text("unknown\n")
    assert pilot["meters"](directory) == {"peakBytes": 999}

    (directory / "nar").mkdir()
    (directory / "nar/a").write_bytes(b"abc")
    (directory / "nar/b").write_bytes(b"de")
    first = dict(path="/nar/a", bytes=3)
    second = dict(path="/nar/b", bytes=2)
    measure = pilot["compressed_bytes"]
    assert measure(directory, [second, dict(path="/a.narinfo", bytes=1), first]) == 5
    for bad in ([], [first], [first, second, first], [dict(first, bytes=2), second]):
        assert measure(directory, bad) is None
