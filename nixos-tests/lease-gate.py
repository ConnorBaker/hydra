"""Linux VM fixture. Hold the second regular-file import until a checked release."""

import argparse
import fcntl
import os
from pathlib import Path
import select
import signal
import time


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def mark(directory, name, value=""):
    pending = directory / f".{name}"
    pending.write_text(value + "\n")
    pending.replace(directory / name)
    print(name, value, flush=True)


def waiting_reader(directory, label):
    # F_GETLEASE reports the requested downgrade as soon as a break starts.
    # Check both the breaking lease and the opener still queued behind it.
    owner = (directory / "ready").read_text().strip()
    require(label in ("one", "two"), "unknown gate")
    stat = (directory / f"{label}.nix").stat()
    key = f"{os.major(stat.st_dev):02x}:{os.minor(stat.st_dev):02x}:{stat.st_ino}"
    rows = [line.split() for line in Path("/proc/locks").read_text().splitlines()]
    locks = [row[0] for row in rows if row[1:6] == ["LEASE", "BREAKING", "READ", owner, key]]
    require(len(locks) == 1, "missing breaking lease")
    readers = [row[5] for row in rows if row[:5] == [locks[0], "->", "LEASE", "BREAKER", "READ"]]
    if not readers:
        return None
    require(len(readers) == 1, "expected one waiting reader")
    pid = readers[0]
    # /proc/PID/stat field 22 is the process start time, after the command in parentheses.
    started = Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[19]
    return f"{pid} {started}"


def check_blocked(directory):
    label = (directory / "blocked").read_text().strip()
    original = (directory / "reader").read_text().strip()
    require(waiting_reader(directory, label) == original, "original reader no longer waiting")
    return original.split()[0]


def release(directory):
    check_blocked(directory)
    fd = os.open(directory / "control", os.O_WRONLY | os.O_NONBLOCK)
    try:
        os.write(fd, b"R")
    finally:
        os.close(fd)


def run(directory, timeout):
    directory.mkdir(mode=0o700)
    try:
        limit = int(Path("/proc/sys/fs/lease-break-time").read_text())
        require(0 < timeout < limit, "gate timeout must be below fs.lease-break-time")
        deadline = time.monotonic() + timeout

        def remaining():
            left = deadline - time.monotonic()
            require(left > 0, "gate timed out")
            return left

        signal.pthread_sigmask(signal.SIG_BLOCK, [signal.SIGIO])
        with (directory / "one.nix").open("x+") as one, (directory / "two.nix").open("x+") as two:
            files = {"one": one, "two": two}
            for file in files.values():
                file.write('"release"\n')
                file.flush()
                fcntl.fcntl(file, fcntl.F_SETLEASE, fcntl.F_WRLCK)

            def next_open():
                require(signal.sigtimedwait([signal.SIGIO], remaining()), "missing open")
                pending = [name for name, file in files.items()
                           if fcntl.fcntl(file, fcntl.F_GETLEASE) != fcntl.F_WRLCK]
                require(len(pending) == 1, "expected one serial importer")
                return pending[0]

            mark(directory, "ready", str(os.getpid()))
            first = next_open()
            fcntl.fcntl(files.pop(first), fcntl.F_SETLEASE, fcntl.F_UNLCK)
            mark(directory, "first", first)
            second = next_open()
            # The kernel can deliver SIGIO before it queues the opener.
            while (reader := waiting_reader(directory, second)) is None:
                remaining()
                os.sched_yield()
            mark(directory, "reader", reader)
            os.mkfifo(directory / "control", 0o600)
            control = os.open(directory / "control", os.O_RDWR | os.O_NONBLOCK)
            try:
                mark(directory, "blocked", second)
                require(select.select([control], [], [], remaining())[0], "release timed out")
                require(os.read(control, 2) == b"R", "invalid release")
                check_blocked(directory)
                remaining()
                fcntl.fcntl(files[second], fcntl.F_SETLEASE, fcntl.F_UNLCK)
            finally:
                os.close(control)
        mark(directory, "done", second)
    except Exception as error:
        mark(directory, "failed", str(error))
        raise


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--timeout", type=int, default=180)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check-blocked", action="store_true")
    action.add_argument("--release", action="store_true")
    args = parser.parse_args()
    if args.check_blocked:
        print(check_blocked(args.directory))
    elif args.release:
        release(args.directory)
    else:
        run(args.directory, args.timeout)
