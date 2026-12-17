"""Locate the gated sandbox through the exact scoped worker's process tree."""

from pathlib import Path
import pwd
import sys


def parent(process):
    for line in (process / "status").read_text().splitlines():
        if line.startswith("PPid:"):
            return Path("/proc") / line.split()[1]
    raise ValueError("missing parent PID")


def argv(process):
    return (process / "cmdline").read_bytes().decode().rstrip("\0").split("\0")


def check(builder, fifo, worker, unit, supervisor, executor, manager, helper, nix):
    uid = fifo.stat().st_uid
    if uid == 0 or not pwd.getpwuid(uid).pw_name.startswith("nixbld"):
        return False
    status = (builder / "status").read_text().splitlines()
    if not any(line.split()[:3] == ["Uid:", str(uid), str(uid)] for line in status):
        return False
    if (builder / "ns/mnt").samefile(worker / "ns/mnt"):
        return False

    # A sandbox can have an intermediate init. Locate the local Nix command
    # before testing the immediate links back to the supervisor.
    command = parent(builder)
    while command.name not in ("0", "1") and command != worker:
        if (command / "exe").samefile(nix) and (parent(command) / "exe").samefile(helper):
            args = argv(command)
            if args[1:3] == ["--store", "local"] and "build" in args:
                break
        command = parent(command)
    else:
        return False

    report = parent(command)
    owner = parent(report)
    admission = parent(owner)
    if parent(admission) != worker:
        return False
    for process, executable in (
        (worker, supervisor),
        (admission, executor),
        (owner, manager),
        (report, helper),
    ):
        if not (process / "exe").samefile(executable):
            return False
    build = argv(report)
    return (
        argv(worker)[1] == "--scoped"
        and argv(admission)[1] == "--execute-scoped-warm-nix"
        and argv(owner)[1:] == ["join", *build]
        and build[1:4] == ["--run-managed-nix-rooted-build", nix, unit]
        and build[4] == args[-1]
    )


if __name__ == "__main__":
    pid, *profile = sys.argv[1:]
    worker = Path("/proc") / pid
    for process in Path("/proc").glob("[0-9]*"):
        fifo = process / "root/build/release"
        try:
            if fifo.is_fifo() and check(process, fifo, worker, *profile):
                print(fifo)
                sys.exit(0)
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    sys.exit(1)
