{
  system,
  nixpkgs,
  iets,
  leanRuntime,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  state = "/var/lib/hydra-managed-iets-retry";
  postgres = pkgs.postgresql;
  leanPrograms = leanRuntime.programs;
  retryInterpreter = leanRuntime.interpreterFor [ "lean-tests/control/PostgresEvaluationTurnover.lean" ];
  reconciler = pkgs.callPackage leanPrograms.hydra-evaluation-reconciler-postgres.wrap { };
  input = pkgs.writeText "retry-input.nix" "{}";
  python = "${pkgs.python3}/bin/python3";

  # The successor alone leaves a helper behind. It has no manager pipes,
  # separate session membership and the original command's cgroup.
  descendant = pkgs.writeText "retry-descendant.py" ''
    import os
    import time
    from pathlib import Path

    root = Path("${state}")
    for _ in range(3600):
        if (root / "allow-exit").exists():
            (root / "leaving").write_text(str(os.getpid()))
            break
        time.sleep(0.05)
    else:
        raise SystemExit("no release for the detached process")
  '';
  launcher = pkgs.writeScript "retry-iets" ''
    #!${python}
    import json
    import os
    import subprocess
    import sys
    from pathlib import Path

    root = Path("${state}")
    detach = (root / "detach").exists()
    record = dict(pid=os.getpid(), helper=os.getppid(), group=Path("/proc/self/cgroup").read_text().strip())
    if detach:
        record["child"] = subprocess.Popen(
            [sys.executable, "${descendant}"], stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True,
        ).pid
    with (root / "launches").open("a") as log:
        print(json.dumps(record), file=log)
    executable = "${pkgs.lib.getExe iets}"
    os.execv(executable, [executable, *sys.argv[1:]])
  '';

  # Read only kernel, manager and command evidence. The Lean driver
  # independently reads the protected journal, join archive and ledger.
  probe = pkgs.writeScript "check-retry-command" ''
    #!${python}
    import json
    import os
    import subprocess
    import sys
    import time
    from pathlib import Path

    root = Path("${state}")
    phase, invocation, attempt, source = sys.argv[1:]
    index = int(json.loads(attempt))
    assert index == (0 if phase == "first" else 1)

    def observe():
        launches = (root / "launches").read_text().splitlines()
        if len(launches) < index + 1:
            return None
        assert len(launches) == index + 1, launches
        record = json.loads(launches[index])
        if any(Path(f"/proc/{record[k]}").exists() for k in ("pid", "helper")):
            return None
        group = record["group"].removeprefix("0::")
        unit = Path(group).name
        assert unit.startswith("hydra-iets-") and unit.endswith(".service"), unit
        nonce = unit.removeprefix("hydra-iets-").removesuffix(".service")
        receipt = json.loads((root / f"{nonce}.exit.json").read_text())
        assert receipt["reports"] == 0 and receipt["exitCode"] == 2, receipt
        assert receipt["command"] == dict(
            invocation=json.loads(invocation), attempt=json.loads(attempt), source=json.loads(source),
            provider="iets", executable="${launcher}", directory=str(root), nonce=nonce,
            argv=["eval-jobs", "--invalid-hydra-test-option", "--eval-store", "daemon", "--option",
                  "allow-import-from-derivation", "false", "--max-jobs", "0", "${input}"],
        ), receipt
        if phase == "first":
            assert "child" not in record
            return unit
        child = record["child"]
        proc = Path(f"/proc/{child}")
        cgroup = Path("/sys/fs/cgroup" + group)
        if phase == "empty":
            if proc.exists() or (cgroup.exists() and "populated 0" not in (cgroup / "cgroup.events").read_text().splitlines()):
                return None
            assert int((root / "leaving").read_text()) == child
            return unit
        assert phase == "held"
        current = subprocess.check_output([
            "${pkgs.systemd}/bin/systemctl", "show", "--property=ControlGroup", "--value", unit
        ], text=True, timeout=5).strip()
        assert group == current and (proc / "cgroup").read_text().strip() == "0::" + group
        assert (cgroup / "cgroup.procs").read_text().splitlines() == [str(child)]
        assert "populated 1" in (cgroup / "cgroup.events").read_text().splitlines()
        assert os.getsid(child) == child
        assert [os.readlink(proc / "fd" / str(fd)) for fd in range(3)] == ["/dev/null"] * 3
        return unit

    for _ in range(600):
        try:
            unit = observe()
        except FileNotFoundError:
            unit = None
        if unit is not None:
            print(unit)
            break
        time.sleep(0.05)
    else:
        raise SystemExit(f"timed out checking {phase} command evidence")
  '';
  driver = pkgs.writeShellScript "managed-iets-retry" ''
    set -eu
    install -d -m 0700 ${state}
    export TMPDIR=${state} PGHOST=/run/postgresql PGDATABASE=retry_ledger PGUSER=root
    exec ${pkgs.lib.getExe retryInterpreter} -DwarningAsError=true --run \
      ${../lean-tests/control/PostgresEvaluationTurnover.lean} stock \
      ${postgres}/bin/psql retry_registry ${pkgs.sqlite.bin}/bin/sqlite3 ${state} \
      ${pkgs.lib.getExe reconciler} ${pkgs.lib.getExe leanPrograms.hydra-lean-evaluator} \
      ${pkgs.systemd}/bin/systemd-run ${launcher} ${input} ${probe}
  '';
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-managed-iets-retry";

  nodes.machine = {
    virtualisation.memorySize = 3072;
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    services.postgresql = {
      enable = true;
      package = postgres;
      initialScript = pkgs.writeText "retry-databases.sql" ''
        CREATE ROLE root LOGIN;
        CREATE DATABASE retry_registry OWNER root;
        CREATE DATABASE retry_ledger OWNER root;
      '';
    };
  };

  testScript = ''
    from datetime import timedelta

    machine.start()
    machine.wait_for_unit("postgresql-setup.service")
    result = machine.succeed("${driver}", timeout=timedelta(seconds=240))
    assert "Stock Iets retry held the occupied successor" in result, result
  '';
}
