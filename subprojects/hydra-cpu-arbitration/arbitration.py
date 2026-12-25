"""Optional Linux adapter for at least two managed local build services.

Only the transient watchdog writes cgroup.freeze. Its control pipe has one
writer (the arbiter). Losing that writer requests early release. No other
component is needed for deadline release. Require exclusive freezer ownership,
trusted root-only /run, a live scheduled watchdog and writable cgroup v2.
"""
import errno
import fcntl
import os
from pathlib import Path
import re
import secrets
import select
import stat
import struct
import subprocess
import sys
import time
from typing import NamedTuple

RUN = "@systemd@/bin/systemd-run"
CTL = "@systemd@/bin/systemctl"
POLICY = "@policy@/bin/hydra-cpu-policy"
HELPER = "@managedBuild@"
NIX = "@nix@/bin/nix"
ROOT = Path("/run/hydra-cpu")
CGROUPS = Path("/sys/fs/cgroup")
LEASE = 2.0
FRESH = 0.5
TICK = 0.2
STANDBY = 15.0  # Limit passive service lifetime even if the arbiter stops polling.
REQUEST = struct.Struct("!Id")  # active-set index and original monotonic sample time

# The package's ExecutionConfig.joinBuild and buildHelper? interface. Any other
# command (including the outer executor) remains an ordinary systemd-run.
PREFIX = ["--quiet", "--wait", "--pipe", "--collect", "--property=Type=exec"]
SANDBOX = [
    "--property=ExitType=cgroup", "--property=KillMode=control-group",
    "--property=ProtectControlGroups=yes", "--property=PrivateNetwork=yes",
    "--property=NoNewPrivileges=yes",
    "--property=InaccessiblePaths=-/nix/var/nix/daemon-socket -/run/dbus/system_bus_socket",
    "--property=UnsetEnvironment=PGPASSWORD NIX_CONFIG NIX_REMOTE NIX_STORE_DIR NIX_STATE_DIR NIX_USER_CONF_FILES NIX_CONF_DIR",
]


def require(ok):
    if not ok:
        raise ValueError("CPU arbitration unavailable")


def valid(unit):
    # Boundary.freshNonce plus Binding.occurrence
    if not re.fullmatch(r"hydra-build-(?:[0-9]{1,3}-){16}(?:[0-9]{1,20}-){2}[0-9]{1,20}\.service", unit):
        return False
    fields = unit.removeprefix("hydra-build-").removesuffix(".service").split("-")
    return all(str(int(v)) == v and int(v) < (256 if i < 16 else 2**64)
               for i, v in enumerate(fields))


def dedicated(args):
    if "--" not in args:
        return None
    i = args.index("--")
    payload = args[i + 1:]
    if len(payload) not in (5, 6):
        return None
    helper, flag, nix, unit, target, *link = payload
    kind = "rooted-" if link else ""
    if (valid(unit) and args[:i] == PREFIX + ["--unit=" + unit] + SANDBOX
            and helper == HELPER and nix == NIX and target.startswith("/nix/store/")
            and (not link or os.path.isabs(link[0]))
            and flag in [f"--run-managed-nix-{kind}{ca}build" for ca in ("", "ca-")]):
        return unit
    return None


def private_directory():
    ROOT.mkdir(mode=0o700, exist_ok=True)
    s = ROOT.lstat()
    require(s.st_uid == 0 and stat.S_ISDIR(s.st_mode) and stat.S_IMODE(s.st_mode) == 0o700)


def register(args):
    unit = dedicated(args)
    if unit is not None:
        try:
            private_directory()
            nonce = secrets.token_hex(16)
            record = ROOT / (unit + ".registration")
            owner = record.open("x")
        except (OSError, ValueError):
            pass
        else:
            try:
                with owner:
                    try:
                        fcntl.flock(owner, fcntl.LOCK_EX | fcntl.LOCK_NB)
                        owner.write(nonce)
                        owner.flush()
                    except OSError:
                        return subprocess.call([RUN, *args])
                    return subprocess.call([RUN, "--description=hydra-cpu-" + nonce, *args])
            finally:
                try:
                    record.unlink()
                except OSError:
                    pass  # No live lock. A stale record cannot authorize a request.
    os.execv(RUN, [RUN, *args])


class Target(NamedTuple):
    unit: str
    nonce: str
    invocation: str
    start: int
    dev: int
    ino: int

    def token(self):
        return ":".join(map(str, self))

    @property
    def path(self):
        return CGROUPS / "system.slice" / self.unit

    @property
    def record(self):
        return ROOT / (self.unit + ".registration")


def registration(record, held):
    unit = record.name.removesuffix(".registration")
    require(valid(unit))
    held_units = {held.unit: held} if isinstance(held, Target) else {t.unit: t for t in (held or ())}
    with record.open() as stream:
        # Only the wrapper holds an exclusive lock. A crash loses it.
        try:
            fcntl.flock(stream, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            pass
        else:
            raise ValueError("expired registration")
        nonce = stream.read()
    if unit in held_units:
        require(nonce == held_units[unit].nonce + "+")
        nonce = held_units[unit].nonce
    require(re.fullmatch("[0-9a-f]{32}", nonce))
    return unit, nonce


def manager(units):
    # A single process per observation, still one distinct reply per exact
    # unit. Never infer simultaneity or use position to attribute a reply.
    fields = ["Id", "Description", "InvocationID", "ControlGroup",
              "ActiveState", "ExecMainStartTimestampMonotonic"]
    data = subprocess.check_output(
        [CTL, "show", "--property=" + ",".join(fields), "--", *units],
        text=True, timeout=0.15)
    replies = {}
    for block in data.rstrip("\n").split("\n\n"):
        lines = block.splitlines()
        info = dict(line.split("=", 1) for line in lines)
        require(len(lines) == len(fields) and set(info) == set(fields))
        unit = info["Id"]
        require(unit in units and unit not in replies)
        replies[unit] = info
    require(len(replies) == len(units))
    return replies


def identify(unit, nonce, info):
    invocation = info["InvocationID"]
    start = int(info["ExecMainStartTimestampMonotonic"])
    require(info["Id"] == unit and info["Description"] == "hydra-cpu-" + nonce
            and info["ControlGroup"] == "/system.slice/" + unit
            and info["ActiveState"] == "active" and 0 < start <= time.monotonic_ns() // 1000
            and re.fullmatch("[0-9a-f]{32}", invocation) and int(invocation, 16))
    s = (CGROUPS / "system.slice" / unit).lstat()
    require(stat.S_ISDIR(s.st_mode))
    return Target(unit, nonce, invocation, start, s.st_dev, s.st_ino)


def active_targets(held=None):
    held_units = (held,) if isinstance(held, Target) else tuple(held or ())
    records = sorted(ROOT.glob("*.registration"))
    require(len(records) >= 2)
    inputs = [registration(p, held_units) for p in records]
    replies = manager([unit for unit, _ in inputs])
    targets = tuple(identify(unit, nonce, replies[unit]) for unit, nonce in inputs)
    require(len({t.invocation for t in targets}) == len(targets)
            and len({t.ino for t in targets}) == len(targets)
            and len({t.nonce for t in targets}) == len(targets))
    return targets


pair = active_targets


def restore(fd):
    # Retain the exact open file even across manager or path changes.
    while True:
        try:
            if os.pwrite(fd, b"0", 0) == 1 and os.pread(fd, 16, 0).strip() == b"0":
                return "cleared"
        except OSError as e:
            if e.errno in (errno.ENOENT, errno.ENODEV):  # The pinned kernel object is gone.
                return "gone"
        time.sleep(0.02)


def hold(fd, control, ack, sampled, deadline):
    # No manager call, log sink, child or runtime lookup in the release path.
    os.set_blocking(ack, False)
    require(os.pread(fd, 16, 0).strip() == b"0")
    withdrawn = select.select([control], [], [], 0)[0]
    # Reading the freezer and polling the pipe can outlive the sample.
    # This last userspace check cannot bound scheduling or kernel latency.
    at = fresh(sampled)
    if withdrawn or at >= deadline:
        return "withdrawn", "0", "none", at
    requested = "uncertain"
    try:
        require(os.pwrite(fd, b"1", 0) == 1)
        requested = "1"
        require(os.write(ack, b"+") == 1)
        ready = select.select([control], [], [], max(0, deadline - time.monotonic()))[0]
        reason = "control-closed" if ready else "deadline"
    except (OSError, ValueError):
        reason = "control-error" if requested == "1" else "write-error"
    finally:
        release = restore(fd)
    return reason, requested, release, at


class Stale(ValueError):
    pass


def fresh(sampled):
    now = time.monotonic()
    if not 0 <= now - sampled < FRESH:
        raise Stale
    return now


def watchdog(index, sampled, *tokens):
    require(len(tokens) >= 2)
    index = int(index)
    require(0 <= index < len(tokens))
    sampled = float(sampled)
    fresh(sampled)
    private_directory()
    with (ROOT / "lease").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        targets = active_targets()
        fresh(sampled)
        require([t.token() for t in targets] == list(tokens))
        target = targets[index]
        group = os.open(target.path, os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            status = os.fstat(group)
            require((status.st_dev, status.st_ino) == (target.dev, target.ino))
            fd = os.open("cgroup.freeze", os.O_RDWR | os.O_NOFOLLOW, dir_fd=group)
        finally:
            os.close(group)
        with os.fdopen(fd, "r+b", buffering=0):
            # Recheck all active targets after opening. A reused name cannot redirect a write.
            require(active_targets() == targets)
            fresh(sampled)
            with target.record.open("r+") as spent:
                require(spent.read() == target.nonce)
                spent.write("+")
            deadline = fresh(sampled) + LEASE
            return hold(fd, 0, 1, sampled, deadline)


def run_watchdog(index, sampled, *tokens):
    # An expected miss sends no acknowledgement. Only the control pipe
    # carries an acknowledgement, never a process exit code or a log line.
    require(len(tokens) >= 2)
    idx = int(index)
    require(0 <= idx < len(tokens))
    parts = tokens[idx].split(":")
    require(len(parts) >= 3)
    invocation = parts[2]
    require(re.fullmatch("[0-9a-f]{32}", invocation))
    requested, release = "0", "none"
    try:
        reason, requested, release, at = watchdog(idx, sampled, *tokens)
    except Stale:
        reason, at = "stale", time.monotonic()
    except (ValueError, BlockingIOError, subprocess.SubprocessError):
        reason, at = "unavailable", time.monotonic()
    except OSError:
        reason, at = "io-error", time.monotonic()
        requested, release = "unknown", "unknown"
    # No logging while holding the freezer or lease lock. Report requests,
    # never an inference about how long any task was physically stopped.
    try:
        age = int(1000 * (at - float(sampled)))
        print(f"hydra-cpu-watchdog invocation={invocation} reason={reason} "
              f"requested={requested} release={release} age_ms={age}", file=sys.stderr)
    except OSError:
        pass


def ready(stream, timeout):
    return bool(select.select([stream], [], [], timeout)[0])


def standby(*tokens):
    # No lease, registration consumption or freezer access until one
    # complete request arrives. Keep the same pipe for withdrawal.
    if len(tokens) < 2:
        return
    try:
        if os.write(1, b"R") != 1 or not ready(0, STANDBY):
            return
        message = os.read(0, REQUEST.size + 1)
    except OSError:
        return
    if len(message) != REQUEST.size:
        return
    index, sampled = REQUEST.unpack(message)
    if 0 <= index < len(tokens) and 0 <= sampled <= time.monotonic():
        run_watchdog(index, sampled, *tokens)


def request(lease, index, sampled):
    # One writer, one unbuffered frame smaller than PIPE_BUF. A successful
    # write is not a freeze acknowledgement. Never retry this request.
    try:
        fresh(sampled)
        return (lease.stdin.write(REQUEST.pack(index, sampled)) == REQUEST.size
                and ready(lease.stdout, FRESH) and lease.stdout.read(1) == b"+")
    except (OSError, Stale, struct.error):
        return False


def retire(lease):
    lease.stdin.close()
    lease.wait(timeout=3)
    lease.stdout.close()


def read_policy_line(stream):
    buf = bytearray()
    deadline = time.monotonic() + TICK
    while True:
        chunk = stream.read(4096)
        require(bool(chunk))
        buf.extend(chunk)
        if buf.endswith(b"\n"):
            require(b"\n" not in buf[:-1])
            return bytes(buf)
        remaining = deadline - time.monotonic()
        require(b"\n" not in buf and len(buf) < 65536 and remaining > 0 and ready(stream, remaining))


def arbitrate(cpus):
    private_directory()
    policy = subprocess.Popen([POLICY, cpus], stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0)
    held_leases = {}
    standbys = []
    try:
        while True:
            # A delayed startup can only serve a subsequent sample. Never
            # wait for readiness with an outstanding policy decision.
            next_standbys = []
            for entry in standbys:
                proc, bound, armed = entry
                if proc.stdin.closed:
                    # Cancellation during slow startup. Reap without
                    # blocking the sampler or starting a replacement service.
                    if proc.poll() is not None:
                        proc.stdout.close()
                    else:
                        next_standbys.append(entry)
                elif ready(proc.stdout, 0):
                    if armed or proc.stdout.read(1) != b"R":
                        proc.stdin.close()
                    else:
                        entry[2] = True
                    next_standbys.append(entry)
                else:
                    next_standbys.append(entry)
            standbys = next_standbys
            sampled = time.monotonic()
            if not held_leases:
                held_arg = None
            elif len(held_leases) == 1:
                held_arg = next(iter(held_leases))
            else:
                held_arg = tuple(held_leases)
            try:
                targets = active_targets(held_arg)
                require(all(t in targets for t in held_leases))
            except (OSError, ValueError, subprocess.SubprocessError):
                targets = ()
            row = "\t".join(f"{t.invocation}\t{t.start}\t{t.path}\t{int(t in held_leases)}"
                            for t in targets).encode() + b"\n"
            require(policy.stdin.write(row) == len(row) and ready(policy.stdout, TICK))
            response = read_policy_line(policy.stdout)
            if response == b"clear\n":
                wanted = ()
            else:
                parts = response[:-1].split(b"\t")
                require(parts[0] == b"hold")
                keys = parts[1:]
                require(1 <= len(keys) < len(targets) and len(set(keys)) == len(keys))
                by_invocation = {t.invocation.encode(): t for t in targets}
                require(all(k in by_invocation for k in keys))
                wanted = tuple(by_invocation[k] for k in keys)
            for t in list(held_leases):
                proc, bound = held_leases[t]
                if targets != bound or t not in wanted or ready(proc.stdout, 0):
                    retire(proc)
                    del held_leases[t]
            for proc, bound, _ in standbys:
                if not proc.stdin.closed and targets != bound:
                    proc.stdin.close()
            needed = [t for t in wanted if t not in held_leases]
            armed_standbys = [
                i for i, (proc, bound, armed) in enumerate(standbys)
                if armed and not proc.stdin.closed and bound == targets
            ]
            if len(armed_standbys) >= len(needed):
                for t in needed:
                    idx = next(
                        (i for i, (proc, bound, armed) in enumerate(standbys)
                         if armed and not proc.stdin.closed and bound == targets),
                        None,
                    )
                    if idx is None:
                        break
                    proc, _, _ = standbys.pop(idx)
                    if request(proc, targets.index(t), sampled):
                        held_leases[t] = (proc, targets)
                    else:
                        retire(proc)
            while targets and len(held_leases) + len(standbys) < len(targets) - 1:
                # Start outside the eventual decision window. Bind all active
                # identities now and recheck them after the fresh decision.
                proc = subprocess.Popen([
                    RUN, "--quiet", "--pipe", "--wait", "--collect", "--property=Type=exec",
                    "--", sys.executable, "-I", __file__, "watchdog", *map(Target.token, targets),
                ], stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0)
                standbys.append([proc, targets, False])
            time.sleep(max(0, sampled + TICK - time.monotonic()))
    finally:
        for proc, _ in held_leases.values():
            proc.stdin.close()
        for proc, _, _ in standbys:
            proc.stdin.close()
        policy.stdin.close()


if __name__ == "__main__":
    mode, *arguments = sys.argv[1:]
    if mode == "register":
        sys.exit(register(arguments))
    elif mode == "arbitrate":
        arbitrate(*arguments)
    elif mode == "watchdog":
        standby(*arguments)
    else:
        raise ValueError("unknown adapter")
