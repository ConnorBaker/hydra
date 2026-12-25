"""Exercise the adapter against ordinary files, pipes and a fake manager."""
from contextlib import ExitStack
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import Mock, patch
import errno
import fcntl
import io
import os
import runpy
import select
import signal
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


def kill_after_ack(old, peer, owners):
    # The child owns both the open freezer and the lease lock. Block
    # immediately after sending the real acknowledgement, before cleanup.
    reader, controller = os.pipe()
    ack, sender = os.pipe()
    pid = os.fork()
    if not pid:
        try:
            for owner in owners:
                owner.close()
            os.close(controller)
            os.close(ack)
            os.dup2(reader, 0)
            os.dup2(sender, 1)
            write = os.write

            def block(fd, value):
                count = write(fd, value)
                if fd == 1 and value == b"+":
                    select.select([0], [], [], 10)
                return count

            with patch("os.write", side_effect=block):
                adapter["watchdog"](0, time.monotonic(), old.token(), peer.token())
        finally:
            os._exit(1)

    os.close(reader)
    os.close(sender)
    try:
        assert select.select([ack], [], [], 5)[0] and os.read(ack, 1) == b"+"
        assert old.record.read_text() == old.nonce + "+"
        assert (old.path / "cgroup.freeze").read_text() == "1"
        with (old.record.parent / "lease").open("a") as contender:
            try:
                fcntl.flock(contender, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                pass
            else:
                raise AssertionError("watchdog dropped the lease before restoring")
    finally:
        os.kill(pid, signal.SIGKILL)
        _, status = os.waitpid(pid, 0)
        os.close(controller)
        os.close(ack)
    assert os.waitstatus_to_exitcode(status) == -signal.SIGKILL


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
            delay = {"slow preflight": 0.25, "expired in preflight": 0.5, "expired in poll": 0.5}.get(case)
            if delay or case == "blocked freeze":
                clock = resources.enter_context(patch("time.monotonic", return_value=8.0))
            if case == "aged during recheck":
                resources.enter_context(patch("time.monotonic", return_value=1.0))
            issued = time.monotonic()
            calls = []
            path = old.path / "cgroup.freeze"

            def control(fd, _, __, sampled, deadline):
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
                read, write = os.pread, os.pwrite

                def readback(handle, size, offset):
                    if delay and not calls and case != "expired in poll":
                        clock.return_value = issued + delay
                    if case == "thaw retry" and calls == [b"1", b"0", b"0"]:
                        raise OSError(errno.EIO, "thaw verification failed")
                    return read(handle, size, offset)

                def replace_group():
                    old.path.rename(root / "original")
                    old.path.mkdir()
                    path.write_text("1")

                def effect(handle, b, offset):
                    calls.append(b)
                    if case == "thaw retry" and calls == [b"1", b"0"]:
                        replace_group()
                        raise OSError(errno.EIO, "thaw write failed")
                    result = write(handle, b, offset)
                    if b == b"1":
                        assert path.read_text() == "1"
                        if case == "blocked freeze":
                            # Keep the pipe open. A write past expiry must not
                            # start another wait for the controller.
                            clock.return_value = issued + 2.25
                        if case == "lost write":
                            raise OSError("uncertain write")
                        if case == "expired wrapper":
                            owners[0].close()
                        if case == "lost arbiter" or delay:
                            writer.close()
                        if case == "replaced":
                            replace_group()
                    return result

                with patch("os.pwrite", side_effect=effect), patch("os.pread", side_effect=readback):
                    if delay or case == "blocked freeze":
                        wait = select.select

                        def poll(readers, writers, errors, timeout):
                            if case == "expired in poll":
                                clock.return_value = issued + delay
                            assert timeout == (adapter["LEASE"] - delay if calls and delay else 0)
                            return wait(readers, writers, errors, timeout)

                        with patch("select.select", poll):
                            return hold(fd, reader.fileno(), sender.fileno(), sampled, deadline)
                    return hold(fd, reader.fileno(), sender.fileno(), sampled,
                                min(deadline, time.monotonic() + 0.03))

            def run():
                stream = io.StringIO()
                with patch.dict(adapter, hold=control), patch("sys.stderr", stream):
                    lease("0", str(issued), old.token(), peer.token())
                report = stream.getvalue()
                assert report.startswith(f"hydra-cpu-watchdog invocation={old.invocation} ")
                assert report.count("\n") == 1
                return dict(field.split("=") for field in report.split()[1:])

            if case == "watchdog killed":
                kill_after_ack(old, peer, owners)
                issued = time.monotonic()
                assert run()["reason"] == "unavailable" and not calls
                assert path.read_text() == "1"  # A replacement did not restore it.
                path.write_text("0")  # Independently clear the mock freezer.
                issued = time.monotonic()
                assert run()["reason"] == "unavailable" and not calls
                # Break the trusted history on the same locked record.
                # The same invocation can now spend a second time.
                owners[0].truncate(len(old.nonce))
                assert adapter["pair"]() == (old, peer)
                issued = time.monotonic()
                assert run()["release"] == "cleared" and calls == [b"1", b"0"]
                assert old.record.read_text() == old.nonce + "+" and path.read_text() == "0"
                print(case, "spent marker retained, no restore, rearmed only after rollback")
                return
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
                "slow preflight": "control-closed", "expired in preflight": "stale",
                "expired in poll": "stale", "thaw retry": "deadline",
                "lost ack": "control-error", "lost write": "write-error",
                "expired wrapper": "deadline", "lost arbiter": "control-closed",
                "deadline": "deadline", "blocked freeze": "deadline",
                "replaced": "deadline", "already closed": "withdrawn",
            }.get(case, "unavailable")
            assert report["reason"] == reason, report
            if reason in {"stale", "withdrawn", "unavailable"}:
                assert not calls and report["requested"] == "0" and report["release"] == "none"
                if reason == "stale":
                    assert int(report["age_ms"]) >= 500
                    assert manager.call_count == (0 if case == "stale" else 2)
                    if delay:
                        assert old.record.read_text() == old.nonce + "+"
                        issued = time.monotonic()
                        assert run()["reason"] == "unavailable" and not calls
                    else:
                        assert old.record.read_text() == old.nonce
            else:
                assert manager.call_count == 2  # Before and after pinning the group
                assert report["requested"] == ("uncertain" if case == "lost write" else "1")
                assert report["release"] == "cleared"
                if delay:
                    assert int(report["age_ms"]) == 250
                if case == "blocked freeze":
                    assert int(report["age_ms"]) == 0 and old.record.read_text() == old.nonce + "+"
                assert run()["requested"] == "0"
                assert calls == [b"1"] + [b"0"] * (3 if case == "thaw retry" else 1)
            assert path.read_text() == ("1" if case in {"foreign", "replaced", "thaw retry"} else "0")
            if case in {"replaced", "thaw retry"}:
                assert (root / "original/cgroup.freeze").read_text() == "0"
            assert (peer.path / "cgroup.freeze").read_text() == "0"
            print(case, calls)


for scenario in ("deadline", "blocked freeze", "stale", "aged during recheck", "restarted", "orphan",
                 "already closed", "foreign", "expired in preflight", "expired in poll",
                 "slow preflight", "thaw retry",
                 "expired wrapper", "lost ack", "lost write", "lost arbiter", "replaced", "watchdog killed"):
    test(scenario)


def restore_after_replacement(case):
    # Keep the old object open while its name points at a different one.
    # Model 130 prompt failures, then success or a provider losing the pin.
    with TemporaryDirectory() as temp, ExitStack() as resources:
        path = Path(temp) / "control"
        original = Path(temp) / "old"
        path.write_bytes(b"1")
        fd = resources.enter_context(path.open("r+b", buffering=0)).fileno()
        path.rename(original)
        path.write_bytes(b"1")
        replacement = resources.enter_context(path.open("r+b", buffering=0))
        write = os.pwrite
        attempts = []

        def restore(handle, value, offset):
            assert (handle, value, offset) == (fd, b"0", 0)
            attempts.append(os.fstat(handle).st_ino)
            if len(attempts) <= 130:
                raise OSError(errno.EIO, "temporary failure")
            if case == "false disappearance":
                raise OSError(errno.ENODEV, "untrustworthy provider")
            return write(handle, value, offset)

        def retry(delay):
            assert delay == 0.02 and len(attempts) <= 130
            assert original.read_bytes() == path.read_bytes() == b"1"
            if case == "reused number" and len(attempts) == 130:
                # Deliberately break open-file identity without changing fd.
                os.dup2(replacement.fileno(), fd)

        with patch("os.pwrite", side_effect=restore), patch("time.sleep", side_effect=retry) as sleep:
            result = adapter["restore"](fd)
        assert sleep.call_count == 130 and sleep.call_count * 0.02 > adapter["LEASE"]
        assert attempts[:130] == [original.stat().st_ino] * 130
        assert attempts[130:] == [(path if case == "reused number" else original).stat().st_ino]
        assert (result, original.read_bytes(), path.read_bytes()) == {
            "pinned": ("cleared", b"0", b"1"),
            "false disappearance": ("gone", b"1", b"1"),
            "reused number": ("cleared", b"1", b"0"),
        }[case]


for scenario in ("pinned", "false disappearance", "reused number"):
    restore_after_replacement(scenario)


def standby_frames():
    # An abandoned passive service cannot acquire the lease, spend a
    # registration or touch the freezer. Treat partial frames as cancellation.
    frame = adapter["REQUEST"].pack
    message = frame(1, 20.0)
    for data in [None, b"", message[:-1], message + b"+", frame(2, 20.0),
                 frame(0, float("nan")), frame(0, 21.0), message]:
        wait, run = Mock(return_value=data is not None), Mock()
        with patch("os.write", return_value=1) as write, patch("os.read", return_value=data) as read, \
                patch("time.monotonic", return_value=20.1), patch.dict(adapter, ready=wait, run_watchdog=run):
            adapter["standby"]("a", "b")
            write.assert_called_once_with(1, b"R")
            wait.assert_called_once_with(0, 15.0)
            assert read.call_count == int(data is not None)
            if data == message:
                run.assert_called_once_with(1, 20.0, "a", "b")
            else:
                run.assert_not_called()

    # An expired sample must not even be sent to a ready watchdog.
    child = Mock()
    with patch("time.monotonic", return_value=20.5):
        assert not adapter["request"](child, 1, 20.0)
    child.stdin.write.assert_not_called()


def delayed(case):
    # The fake service takes four ticks to announce readiness. The old
    # decision would be too old. Only a later, independently authorized
    # decision may reach its control pipe.
    pair = tuple(adapter["Target"](unit.replace("8-0-0", f"{i}-0-0"),
                                   str(i) * 32, str(i + 2) * 32, 1, 1, i)
                 for i in (1, 2))
    policy, child = Mock(), Mock()
    policy.stdin.write.side_effect = len
    child.stdin = io.BytesIO()
    child.stdout = io.BytesIO(b"R+")
    child.poll.return_value = None
    hold_first = b"hold\t" + pair[0].invocation.encode() + b"\n"
    hold_second = b"hold\t" + pair[1].invocation.encode() + b"\n"
    tick = 0
    frames = []

    def sample(held):
        assert held == (pair[1] if case == "fresh" and tick >= 7 else None)
        if tick == 0 or tick == 8 or (case == "missing" and tick == 2):
            raise ValueError
        if case == "changed" and tick == 6:
            return pair[0], pair[1]._replace(ino=99)
        return pair

    def ready(stream, timeout):
        if stream is policy.stdout:
            return True
        assert stream is child.stdout
        if not timeout:
            return tick == 5
        assert timeout == adapter["FRESH"]
        frames.append(adapter["REQUEST"].unpack(child.stdin.getvalue()))
        return True

    def sleep(_):
        nonlocal tick
        tick += 1
        if tick == 1:
            assert popen.call_count == 1  # no standby for the empty inventory
        if tick == 2:
            assert popen.call_count == 2  # prestarted before any hold suggestion
        if tick == 9:
            raise StopIteration

    def response(_):
        if tick == 2 and case == "missing":
            return b"clear\n"
        if 2 <= tick < 5:
            return hold_first
        if 6 <= tick < 8:
            return hold_second
        return b"clear\n"

    policy.stdout.read.side_effect = response
    with patch.dict(adapter, active_targets=sample, ready=ready, private_directory=lambda: None), \
            patch("time.sleep", sleep), patch("time.monotonic", lambda: 10.0 + 0.2 * tick), \
            patch("subprocess.Popen", side_effect=[policy, child]) as popen:
        try:
            adapter["arbitrate"]("2")
        except StopIteration:
            pass
    assert tick == 9 and popen.call_count == 2
    assert popen.call_args.args[0][-3:] == ["watchdog", *map(adapter["Target"].token, pair)]
    assert child.stdin.closed
    assert frames == ([(1, 11.2)] if case == "fresh" else [])
    assert child.wait.call_count == int(case == "fresh")
    print("late ready", case, frames)


standby_frames()
for scenario in ("fresh", "missing", "changed"):
    delayed(scenario)


def three_targets():
    with TemporaryDirectory() as temp, ExitStack() as resources:
        root = Path(temp)
        cgroups = root / "mock-cgroups"
        records = root / "records"
        records.mkdir()
        responses = {}
        for n in (1, 2, 3):
            name = unit.replace("8-0-0", f"{n}-0-0")
            group = cgroups / "system.slice" / name
            group.mkdir(parents=True)
            (group / "cgroup.freeze").write_text("0")
            owner = resources.enter_context((records / (name + ".registration")).open("x"))
            fcntl.flock(owner, fcntl.LOCK_EX)
            nonce = str(n) * 32
            owner.write(nonce)
            owner.flush()
            responses[name] = (f"Id={name}\nDescription=hydra-cpu-{nonce}\n"
                               f"InvocationID={str(n + 4) * 32}\nActiveState=active\n"
                               f"ControlGroup=/system.slice/{name}\nExecMainStartTimestampMonotonic=1\n")

        def show(args, **kw):
            assert args[-4:] == ["--", *responses]
            return "\n".join(reversed(responses.values()))

        with patch.dict(adapter, ROOT=records, CGROUPS=cgroups, private_directory=lambda: None), \
                patch("subprocess.check_output", side_effect=show):
            targets = adapter["active_targets"]()
            assert len(targets) == 3
            assert adapter["pair"]() == targets
            tokens = [t.token() for t in targets]

            # Reject duplicate invocation IDs across the 3-member set.
            third = targets[2].unit
            saved = responses[third]
            responses[third] = saved.replace("7" * 32, "5" * 32)
            try:
                adapter["active_targets"]()
            except ValueError:
                pass
            else:
                raise AssertionError("accepted duplicate invocation across 3 targets")
            responses[third] = saved

            # Standby accepts index 2 for 3 tokens and rejects index 3.
            frame = adapter["REQUEST"].pack
            for idx, should_run in ((2, True), (3, False)):
                wait, run = Mock(return_value=True), Mock()
                with patch("os.write", return_value=1), patch("os.read", return_value=frame(idx, 20.0)), \
                        patch("time.monotonic", return_value=20.1), patch.dict(adapter, ready=wait, run_watchdog=run):
                    adapter["standby"](*tokens)
                    if should_run:
                        run.assert_called_once_with(2, 20.0, *tokens)
                    else:
                        run.assert_not_called()

            # Watchdog freezes index 2 (third unit), leaves 0 and 1 at 0, and clears on deadline.
            def control(fd, _, __, sampled, deadline):
                r, w = os.pipe()
                ar, aw = os.pipe()
                try:
                    return hold(fd, r, aw, sampled, min(deadline, time.monotonic() + 0.03))
                finally:
                    for pipe_fd in (r, w, ar, aw):
                        os.close(pipe_fd)

            stream = io.StringIO()
            with patch.dict(adapter, hold=control), patch("sys.stderr", stream):
                lease(2, str(time.monotonic()), *tokens)
            report = stream.getvalue()
            assert report.startswith(f"hydra-cpu-watchdog invocation={targets[2].invocation} ")
            fields = dict(field.split("=") for field in report.split()[1:])
            assert fields["reason"] == "deadline" and fields["requested"] == "1" and fields["release"] == "cleared"
            for t in targets:
                assert (t.path / "cgroup.freeze").read_text() == "0"
    print("three-targets ok")


three_targets()


def multi_hold_arbitration():
    triple = tuple(adapter["Target"](unit.replace("8-0-0", f"{i}-0-0"),
                                     str(i) * 32, str(i + 2) * 32, 1, 1, i)
                   for i in (1, 2, 3))
    inv1 = triple[1].invocation.encode()
    inv2 = triple[2].invocation.encode()
    policy = Mock()
    rows = []
    policy.stdin.write.side_effect = lambda data: (rows.append(data), len(data))[1]
    children = []

    def make_child():
        child = Mock()
        child.stdin = io.BytesIO()
        child.stdout = io.BytesIO(b"R+")
        child.poll.return_value = None
        children.append(child)
        return child

    child_iter = iter([make_child() for _ in range(4)])
    tick = 0
    frames = []
    seen_held = []

    def sample(held):
        seen_held.append(held)
        return triple

    def ready(stream, timeout):
        if stream is policy.stdout:
            return True
        if not timeout:
            return tick == 1 and stream in (children[0].stdout, children[1].stdout)
        assert timeout == adapter["FRESH"]
        for i, child in enumerate(children):
            if stream is child.stdout:
                frames.append((tick, i, adapter["REQUEST"].unpack(child.stdin.getvalue())))
                return True
        raise AssertionError("unexpected stream")

    def response(_):
        if tick == 0:
            return b"clear\n"
        if tick in (1, 2):
            return b"hold\t" + inv1 + b"\t" + inv2 + b"\n"
        if tick == 3:
            return b"hold\t" + inv1 + b"\n"
        return b"clear\n"

    def sleep(_):
        nonlocal tick
        tick += 1
        if tick == 1:
            assert popen.call_count == 3  # policy + 2 pre-armed standbys for N=3
        if tick == 2:
            assert popen.call_count == 3  # both standbys requested, none left to replace
        if tick == 4:
            # Partial thaw on tick 3 retired only index 2 (children[1]) and kept index 1 (children[0]).
            assert children[0].wait.call_count == 0 and not children[0].stdin.closed
            assert children[1].wait.call_count == 1 and children[1].stdin.closed
        if tick == 5:
            raise StopIteration

    policy.stdout.read.side_effect = response

    def popen_side_effect(*args, **kwargs):
        if popen.call_count == 1:
            return policy
        return next(child_iter)

    with patch.dict(adapter, active_targets=sample, ready=ready, private_directory=lambda: None), \
            patch("time.sleep", sleep), patch("time.monotonic", lambda: 20.0 + 0.2 * tick), \
            patch("subprocess.Popen", side_effect=popen_side_effect) as popen:
        try:
            adapter["arbitrate"]("2")
        except StopIteration:
            pass

    assert tick == 5
    # Both followers requested on tick 1 at indices 1 and 2.
    assert frames == [(1, 0, (1, 20.2)), (1, 1, (2, 20.2))]
    # Partial thaw retired children[1] on tick 3; full clear retired children[0] on tick 4.
    assert children[0].wait.call_count == 1 and children[0].stdin.closed
    assert children[1].wait.call_count == 1 and children[1].stdin.closed
    # Verify owned flags reported to policy on each tick.
    owned = [[int(row.decode().split("\t")[3 + 4 * j]) for j in range(3)] for row in rows]
    assert owned == [[0, 0, 0], [0, 0, 0], [0, 1, 1], [0, 1, 1], [0, 1, 0]], owned
    assert seen_held[0] is None and seen_held[1] is None
    assert set(seen_held[2]) == {triple[1], triple[2]}
    assert set(seen_held[3]) == {triple[1], triple[2]}
    assert seen_held[4] == triple[1]
    print("multi-hold arbitration ok")


def multi_hold_edge_cases():
    # (a) When policy requests 2 new holds but only 1 standby is armed, skip
    # issuing any request() so we avoid a wasted freeze/thaw cycle.
    triple = tuple(
        adapter["Target"](
            unit.replace("8-0-0", f"{n}-0-0"), str(n) * 32, str(n + 4) * 32, 1, 1, n
        )
        for n in (1, 2, 3)
    )
    inv1, inv2 = triple[1].invocation.encode(), triple[2].invocation.encode()
    policy = Mock()
    policy.stdin.write.side_effect = len
    children = [Mock() for _ in range(2)]
    for child in children:
        child.stdin = io.BytesIO()
        child.poll.return_value = None
    child_iter = iter(children)
    frames = []
    tick = 0

    def ready(stream, timeout):
        if stream is policy.stdout:
            return True
        if not timeout:
            # Arm only the first standby on tick 1; leave the second unarmed.
            return tick == 1 and stream is children[0].stdout
        raise AssertionError(f"unexpected blocking request() call at tick {tick}")

    def response(_):
        return b"hold\t" + inv1 + b"\t" + inv2 + b"\n" if tick == 1 else b"clear\n"

    def sleep(_):
        nonlocal tick
        tick += 1
        if tick == 2:
            raise StopIteration

    policy.stdout.read.side_effect = response

    def popen_side_effect(*args, **kwargs):
        return policy if popen.call_count == 1 else next(child_iter)

    with patch.dict(adapter, active_targets=lambda held=None: triple, ready=ready,
                    private_directory=lambda: None), \
            patch("time.sleep", sleep), patch("time.monotonic", lambda: 30.0 + 0.2 * tick), \
            patch("subprocess.Popen", side_effect=popen_side_effect) as popen:
        try:
            adapter["arbitrate"]("2")
        except StopIteration:
            pass
    assert tick == 2 and frames == []
    assert all(child.wait.call_count == 0 for child in children)

    # (b) read_policy_line accepts a >4096-byte multi-chunk line within one TICK
    # deadline and rejects a slow trickle that exhausts that single deadline.
    payload = b"hold\t" + b"\t".join(f"{i:032x}".encode() for i in range(130)) + b"\n"
    assert len(payload) > 4096
    stream = Mock()
    stream.read.side_effect = [payload[:4096], payload[4096:]]
    timeouts = []
    clock = iter([10.0, 10.05])
    with patch("time.monotonic", lambda: next(clock)), \
            patch.dict(adapter, ready=lambda _, t: (timeouts.append(t), True)[1]):
        assert adapter["read_policy_line"](stream) == payload
    assert len(timeouts) == 1 and abs(timeouts[0] - 0.15) < 1e-9

    slow_stream = Mock()
    slow_stream.read.side_effect = [b"hold\t", b"a" * 32]
    slow_clock = iter([10.0, 10.25])
    with patch("time.monotonic", lambda: next(slow_clock)), \
            patch.dict(adapter, ready=lambda _, t: True):
        try:
            adapter["read_policy_line"](slow_stream)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted slow trickle past TICK deadline")
    print("multi-hold edge-cases ok")


multi_hold_arbitration()
multi_hold_edge_cases()
