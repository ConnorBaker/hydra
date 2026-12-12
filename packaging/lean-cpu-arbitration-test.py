"""Exercise the adapter against ordinary files, pipes and a fake manager."""
from contextlib import ExitStack
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import fcntl
import io
import os
import runpy
import sys
import time

adapter = runpy.run_path(sys.argv[1])["watchdog"].__globals__
hold = adapter["hold"]
lease = adapter["run_watchdog"]
unit = "hydra-build-" + "1-" * 16 + "8-0-0.service"
args = adapter["PREFIX"] + ["--unit=" + unit] + adapter["SANDBOX"] + [
    "--", adapter["HELPER"], "--run-managed-nix-build", adapter["NIX"], unit,
    "/nix/store/" + "c" * 32 + "-mock.drv^out"]
assert adapter["dedicated"](args) == unit
for i in range(len(args)):
    assert adapter["dedicated"](args[:i] + args[i + 1:]) is None


def test(case):
    with TemporaryDirectory() as temp, ExitStack() as resources:
        root = Path(temp)
        cgroups = root / "mock-cgroups"
        records = root / "records"
        records.mkdir()
        responses = {}
        owners = []
        for n in (1, 2):
            name = unit.replace("8-0-0", f"{n}-0-0")
            group = cgroups / "system.slice" / name
            group.mkdir(parents=True)
            (group / "cgroup.freeze").write_text("0")
            owner = resources.enter_context((records / (name + ".registration")).open("x"))
            owners.append(owner)
            fcntl.flock(owner, fcntl.LOCK_EX)
            nonce = str(n) * 32
            owner.write(nonce)
            owner.flush()
            responses[name] = (f"Id={name}\nDescription=hydra-cpu-{nonce}\n"
                               f"InvocationID={str(n + 4) * 32}\nActiveState=active\n"
                               f"ControlGroup=/system.slice/{name}\nExecMainStartTimestampMonotonic=1\n")

        def show(args, **kw):
            assert args[-3:] == ["--", *responses]
            if case == "aged during recheck" and manager.call_count == 2:
                resources.enter_context(patch("time.monotonic", return_value=issued + adapter["FRESH"]))
            return "\n".join(reversed(responses.values()))

        with patch.dict(adapter, ROOT=records, CGROUPS=cgroups, private_directory=lambda: None), \
                patch("subprocess.check_output", side_effect=show) as manager:
            old, peer = adapter["pair"]()
            assert manager.call_count == 1
            manager.reset_mock()
            if case == "aged during recheck":
                resources.enter_context(patch("time.monotonic", return_value=1.0))
            issued = time.monotonic()
            calls = []
            path = old.path / "cgroup.freeze"

            def control(fd, _, __, deadline):
                def pipe():
                    r, w = os.pipe()
                    return (resources.enter_context(os.fdopen(r, "rb", buffering=0)),
                            resources.enter_context(os.fdopen(w, "wb", buffering=0)))
                reader, writer = pipe()
                ack, sender = pipe()
                if case == "lost ack":
                    ack.close()
                if case == "already closed":
                    writer.close()
                write = os.pwrite

                def effect(handle, b, offset):
                    calls.append(b)
                    result = write(handle, b, offset)
                    if b == b"1":
                        assert path.read_text() == "1"
                        if case == "lost write":
                            raise OSError("uncertain write")
                        if case == "expired wrapper":
                            owners[0].close()
                        if case == "lost arbiter":
                            writer.close()
                        if case == "replaced":
                            old.path.rename(root / "original")
                            old.path.mkdir()
                            path.write_text("1")
                    return result

                with patch("os.pwrite", side_effect=effect):
                    return hold(fd, reader.fileno(), sender.fileno(), min(deadline, time.monotonic() + 0.03))

            def run():
                stream = io.StringIO()
                with patch.dict(adapter, hold=control), patch("sys.stderr", stream):
                    lease("0", str(issued), old.token(), peer.token())
                report = stream.getvalue()
                assert report.startswith(f"hydra-cpu-watchdog invocation={old.invocation} ")
                assert report.count("\n") == 1
                return dict(field.split("=") for field in report.split()[1:])

            if case == "stale":
                issued -= 1
            if case == "foreign":
                path.write_text("1")
            if case == "orphan":
                owners[0].close()
            if case == "restarted":
                responses[peer.unit] = responses[peer.unit].replace("6" * 32, "7" * 32)
            report = run()
            reason = {
                "stale": "stale", "aged during recheck": "stale",
                "lost ack": "control-error", "lost write": "write-error",
                "expired wrapper": "deadline", "lost arbiter": "control-closed",
                "deadline": "deadline", "replaced": "deadline", "already closed": "withdrawn",
            }.get(case, "unavailable")
            assert report["reason"] == reason, report
            if reason in {"stale", "withdrawn", "unavailable"}:
                assert not calls and report["requested"] == "0" and report["release"] == "none"
                if reason == "stale":
                    assert int(report["age_ms"]) >= 500
                    assert manager.call_count == (0 if case == "stale" else 2)
                    assert old.record.read_text() == old.nonce
            else:
                assert manager.call_count == 2  # Before and after pinning the group
                assert report["requested"] == ("uncertain" if case == "lost write" else "1")
                assert report["release"] == "cleared"
                assert run()["requested"] == "0"
                assert calls == [b"1", b"0"]
            assert path.read_text() == ("1" if case in {"foreign", "replaced"} else "0")
            if case == "replaced":
                assert (root / "original/cgroup.freeze").read_text() == "0"
            assert (peer.path / "cgroup.freeze").read_text() == "0"
            print(case, calls)


for scenario in ("deadline", "stale", "aged during recheck", "restarted", "orphan",
                 "already closed", "foreign",
                 "expired wrapper", "lost ack", "lost write", "lost arbiter", "replaced"):
    test(scenario)
