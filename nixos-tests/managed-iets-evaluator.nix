{
  system,
  nixpkgs,
  iets,
  leanRuntime,
  webServer,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  leanPrograms = leanRuntime.programs;
  interpreter = leanRuntime.interpreterFor [
    "nixos-tests/ManagedIetsStart.lean"
    "nixos-tests/ManagedIetsUsage.lean"
  ];
  name = "hydra-managed-iets";
  state = "/var/lib/${name}";
  sqlite = "${pkgs.sqlite}/bin/sqlite3";
  systemdRun = "${pkgs.systemd}/bin/systemd-run";
  gatedSource = "${./iets-jobs.nix}";
  # Force work inside Iets after the public evaluator restart. The second
  # FIFO keeps that same process alive through the end of the recording.
  burst = pkgs.writeText "managed-iets-burst.nix" ''
    let
      step = hash: _: builtins.hashString "sha256" hash;
      digest = builtins.foldl' step "seed" (builtins.genList (i: i) 200000);
    in
    builtins.seq digest (import "${state}/finish.nix")
  '';
  # A second reader in the capture cgroup brackets each command-meter
  # reading. Open cpu.stat relative to the observed directory and compare
  # the path to the descriptor again after the read.
  meterSystemctl = pkgs.writeTextFile {
    name = "managed-iets-meter-systemctl";
    executable = true;
    text = ''
      #!${pkgs.python3}/bin/python3
      import json, os, subprocess, sys, time
      from pathlib import Path

      reply = subprocess.run(["${pkgs.systemd}/bin/systemctl", *sys.argv[1:]],
                             check=True, stdout=subprocess.PIPE, timeout=2).stdout
      fields = dict(line.split("=", 1) for line in reply.decode().splitlines())
      group = fields["ControlGroup"]
      unit = sys.argv[-1]
      if not group.startswith("/") or not group.endswith("/" + unit):
          raise ValueError("unexpected command cgroup")
      directory = "/sys/fs/cgroup" + group
      boot = Path("/proc/sys/kernel/random/boot_id").read_text().strip()
      fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
      try:
          opened = os.fstat(fd)
          with os.fdopen(os.open("cpu.stat", os.O_RDONLY, dir_fd=fd)) as stream:
              values = dict(line.split() for line in stream)
          clock = time.monotonic_ns() // 1000
          if not os.path.samestat(opened, os.stat(directory)):
              raise ValueError("command cgroup changed during independent read")
      finally:
          os.close(fd)
      row = {"unit": unit, "invocation": fields["InvocationID"], "group": group,
             "epoch": f"{boot}:{opened.st_dev}:{opened.st_ino}",
             "clockUsec": clock, "cpuUsec": int(values["usage_usec"])}
      with open("${state}/meter-reads", "a") as log:
          print(json.dumps(row), file=log)
      sys.stdout.buffer.write(reply)
    '';
  };
  fastSource = pkgs.writeText "managed-evaluation-empty.nix" "{}";
  largeSource = pkgs.writeText "managed-evaluation-large.nix" ''
    { long }:
    assert builtins.stringLength long == 40000;
    {}
  '';
  reportSource = pkgs.writeText "managed-evaluation-report.nix" ''
    let
      report = name: derivation {
        inherit name;
        system = "${system}";
        builder = "${pkgs.bash}/bin/bash";
      };
    in {
      first = report "hydra-managed-evaluation-report-first";
      second = report "hydra-managed-evaluation-report-second";
    }
  '';
  # A separate session, with no report or manager pipe to hold open.
  descendant = pkgs.writeText "managed-iets-descendant.py" ''
    import os
    import time
    from pathlib import Path

    root = Path("${state}")
    pid = str(os.getpid())
    (root / "descendant").write_text(pid)
    for _ in range(6000):
        if (root / "allow-exit").exists():
            (root / "leaving").write_text(pid)
            break
        time.sleep(0.05)
    else:
        raise SystemExit("no descendant release")
  '';
  launcher = pkgs.writeTextFile {
    name = "stream-gated-pinned-iets";
    executable = true;
    text = ''
      #!${pkgs.python3}/bin/python3
      import os, subprocess, sys
      from pathlib import Path

      args = ["${pkgs.lib.getExe iets}", *sys.argv[1:]]
      if args[-1] != "${gatedSource}":
          os.execv(args[0], args)
      subprocess.Popen([sys.executable, "${descendant}"], stdin=subprocess.DEVNULL,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
      worker = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                stderr=subprocess.DEVNULL, start_new_session=True)
      with Path("${state}/producer-launches").open("a") as launches:
          launches.write(f"{worker.pid}\n")
      Path("${state}/launcher").write_text(str(os.getpid()))
      Path("${state}/iets").write_text(str(worker.pid))
      sys.stdout.buffer.write(worker.stdout.readline())
      sys.stdout.buffer.flush()
      sys.exit(worker.wait())
    '';
  };
  delayFirstBegin = pkgs.writeTextFile {
    name = "delay-managed-iets-first-begin-reply";
    executable = true;
    text = ''
      #!${pkgs.python3}/bin/python3
      import subprocess, sys
      from pathlib import Path

      sql = sys.stdin.buffer.read()
      result = subprocess.run(["${sqlite}", *sys.argv[1:]], input=sql, capture_output=True, check=False)
      committed = Path("${state}/first-begin-committed")
      if b"INSERT INTO hydra_eval_attempts" in sql and result.stdout.splitlines() == [b"created", b"hydra-batch-finished"] and not committed.exists():
          committed.touch()
          Path("${state}/begin-reply").read_bytes()
      sys.stdout.buffer.write(result.stdout)
      sys.stderr.buffer.write(result.stderr)
      sys.exit(result.returncode)
    '';
  };
  holdFirstSubmission = pkgs.writeShellScript "hold-first-managed-iets-submission" ''
    for argument in "$@"; do
      if test "$argument" = --capture-managed-iets && test ! -e "${state}/allow-submission"; then
        (set -C; printf '%s\n' "$$" > "${state}/first-submission-withheld") || true
        while ! test -e "${state}/allow-submission"; do
          ${pkgs.coreutils}/bin/sleep .05
        done
      fi
    done
    exec ${systemdRun} "$@"
  '';
  loseManagerReply = pkgs.writeShellScript "drop-managed-iets-join" ''
    ${systemdRun} "$@"
    exit 37
  '';
  truncateManagedStream = pkgs.writeShellScript "drop-managed-iets-report" ''
    ${systemdRun} "$@" | ${pkgs.coreutils}/bin/tail -n +2
    exit 37
  '';
  publication = "${state}/publication";
  publicationSource = pkgs.writeText "managed-publication.nix" ''
    {
      job = derivation {
        name = "hydra-managed-publication";
        system = "${system}";
        builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
        dependency = builtins.toFile "fixture-input" "dependency bytes";
        allowSubstitutes = false;
        args = [ "-ec" "printf 'hydra-fresh-first\\n%s' \"$dependency\" > \"$out\"" ];
      };
      waitForVerification = assert import ${publication}/seal == "release"; { };
    }
  '';
  publicationProducer = pkgs.writeShellScript "managed-publication-iets" ''
    echo launch >> ${publication}/producers
    exec ${pkgs.lib.getExe iets} "$@"
  '';
  testSettings = builtins.toJSON {
    inherit
      state
      system
      sqlite
      systemdRun
      ;
    builder = "${pkgs.bash}";
    curl = "${pkgs.curl}/bin/curl";
    timeout = "${pkgs.coreutils}/bin/timeout";
    nix = "${pkgs.nix}/bin/nix";
    nixStore = "${pkgs.nix}/bin/nix-store";
    evaluator = pkgs.lib.getExe leanPrograms.hydra-lean-evaluator;
    forecast = pkgs.lib.getExe leanPrograms.hydra-phase-forecast;
    gateway = pkgs.lib.getExe leanPrograms.hydra-web-gateway;
    launcher = toString launcher;
    burst = toString burst;
    meterSystemctl = toString meterSystemctl;
    delayFirstBegin = toString delayFirstBegin;
    holdFirstSubmission = toString holdFirstSubmission;
    inherit gatedSource;
    fastSource = toString fastSource;
    reportSource = toString reportSource;
    largeSource = toString largeSource;
    driver = pkgs.lib.getExe interpreter;
    audit = "${./ManagedIetsUsage.lean}";
    stat = "${pkgs.coreutils}/bin/stat";
    python = "${pkgs.python3}/bin/python3";
    systemctl = "${pkgs.systemd}/bin/systemctl";
    largeDriver = "${./ManagedIetsStart.lean}";
    loseManagerReply = toString loseManagerReply;
    truncateManagedStream = toString truncateManagedStream;
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;
  nodes.machine = {
    virtualisation = {
      writableStore = true;
      memorySize = 2048;
      additionalPaths = [ pkgs.bash ];
    };
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.package = pkgs.nix;
    nix.settings.experimental-features = [ "nix-command" ];
  };
  testScript = ''
    settings = ${testSettings}
    ${builtins.readFile ./managed-iets-evaluator.py}

    with subtest("Recover the native publication of a real job before the managed evaluator seals"):
        machine.succeed("install -d -m 0700 ${publication}")
        machine.succeed(shlex.join([
            "${pkgs.python3}/bin/python3", "${../lean-tests/control/NativeWorkerGateway.py}",
            "--managed-published", "${publicationProducer}", "${publicationSource}", "${systemdRun}",
            "${webServer}/bin/hydra-server",
            settings["gateway"], settings["evaluator"], "${pkgs.lib.getExe leanPrograms.hydra-worker}",
            settings["sqlite"], settings["nix"], settings["nixStore"],
            "${pkgs.bash}/bin/bash", "${system}", "${publication}",
        ]), timeout=timedelta(seconds=180))
  '';
}
