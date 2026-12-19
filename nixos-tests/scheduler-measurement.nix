# Opt-in paired measurement, independent of the scheduler correctness checks.
{
  system,
  nixpkgs,
  leanPrograms,
  iets,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  python = "${pkgs.python3}/bin/python3";
  driver = ./scheduler-measurement.py;
  # Each service is the whole background population for one fixture worker.
  # Only the live trials start these units, after the paired benchmark.
  meter = worker: {
    serviceConfig.Type = "exec";
    script = ''
      read -r busy < /run/hydra-busy-worker
      if [ "$busy" = "${worker}" ]; then
        while :; do :; done
      fi
      exec ${pkgs.coreutils}/bin/sleep infinity
    '';
  };
  # The private local store runs a single fixed shell builtin in this guest.
  localConfig = pkgs.writeTextDir "nix.conf" ''
    experimental-features = nix-command
    sandbox = false
    use-cgroups = false
    require-drop-supplementary-groups = false
    max-jobs = 1
    build-users-group =
    builders =
    substituters =
    plugin-files =
  '';
  producer = pkgs.writeShellScript "meter-iets" ''
    exec ${python} ${driver} --meter ${pkgs.lib.getExe iets} "$@"
  '';
  pairedProducer = pkgs.writeShellScript "timed-iets" ''
    exec ${python} ${driver} --evaluation "$HYDRA_IETS_TRACE" ${pkgs.lib.getExe iets} "$@"
  '';
  pairedBuilder = pkgs.writeShellScript "timed-builder" ''
    exec ${python} ${driver} --physical "$1" ${pkgs.bash}/bin/bash -c 'printf realized > "$out"'
  '';
  iterations = 40000;
  source = pkgs.writeText "scheduler-measurement.nix" ''
    let
      digest = builtins.foldl' (value: _: builtins.hashString "sha256" value)
        "seed" (builtins.genList (i: i) ${toString iterations});
    in {
      job = derivation {
        name = "measured-" + digest;
        system = "${system}";
        builder = "${pkgs.bash}/bin/bash";
      };
    }
  '';
  settings = pkgs.writeText "scheduler-measurement.json" (
    builtins.toJSON {
      inherit iterations system;
      source = toString source;
      producer = toString producer;
      iets = pkgs.lib.getExe iets;
      scheduler = pkgs.lib.getExe leanPrograms.hydra-scheduler;
      evaluator = pkgs.lib.getExe leanPrograms.hydra-lean-evaluator;
      lean = pkgs.lib.getExe leanPrograms.hydra-lean;
      seed = "${./SchedulerMeasurement.lean}";
      sqlite = "${pkgs.sqlite.bin}/bin/sqlite3";
    }
  );
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-scheduler-measurement";
  nodes.machine = {
    virtualisation = {
      memorySize = 3072;
      writableStore = true;
    };
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.settings.substitute = false;
    systemd.services.hydra-meter-a = meter "a";
    systemd.services.hydra-meter-b = meter "b";
  };
  testScript = ''
    import json
    import os
    import shlex
    from datetime import timedelta
    from pathlib import Path

    machine.wait_for_unit("multi-user.target")
    result = machine.succeed(
        "${python} ${driver} ${settings} /var/lib/measurement",
        timeout=timedelta(seconds=240),
    )
    # Variable observations belong in the build log. Keep only reproducible
    # workload metadata, placements and confirmed outcomes in the store.
    metrics = json.loads(result)
    print("HYDRA_SCHEDULER_MEASUREMENT " + json.dumps(metrics, separators=(",", ":")), flush=True)
    fields = ("trial", "forecast", "worker", "operation", "assignment", "phaseAdvice")
    metrics["trials"] = [{key: trial[key] for key in fields} for trial in metrics["trials"]]
    output = Path(os.environ["out"])
    output.mkdir(exist_ok=True)
    (output / "measurement.json").write_text(json.dumps(metrics, indent=2, sort_keys=True) + "\n")

    mixed = "/var/lib/hydra-mixed"
    paired = shlex.join([
        "env", f"HOME={mixed}/current/home", f"XDG_CACHE_HOME={mixed}/current/cache",
        f"HYDRA_IETS_TRACE={mixed}/current", "NIX_CONF_DIR=${localConfig}",
        "NIX_USER_CONF_FILES=", "NIX_CONFIG=", "IETS_CACHE=false", "IETS_OFFLINE=1",
        "${pkgs.lib.getExe leanPrograms.hydra-lean}", "-DwarningAsError=true", "--run",
        "${../lean-tests/gateways/MeasuredQueue.lean}", "--paired", "${pkgs.sqlite.bin}/bin/sqlite3",
        "${pairedProducer}", "${pkgs.nix}/bin", "${pairedBuilder}", "${system}", mixed,
        "${pkgs.highs}/bin/highs", "${pkgs.coreutils}/bin/timeout",
    ])
    machine.succeed(paired, timeout=timedelta(seconds=240))
    print(machine.succeed(f"${python} ${driver} --summarize {mixed}"), flush=True)

    # Capture identities independently of the Lean telemetry adapter.
    def witness(unit: str) -> list[str]:
        machine.succeed(f"systemctl is-active --quiet {unit}")
        invocation = machine.succeed(f"systemctl show -p InvocationID --value {unit}").strip()
        group = machine.succeed(f"systemctl show -p ControlGroup --value {unit}").strip()
        assert invocation and group == f"/system.slice/{unit}", (unit, invocation, group)
        return [unit, invocation, group]

    boot = machine.succeed("cat /proc/sys/kernel/random/boot_id").strip()
    assert boot
    a, b = "hydra-meter-a.service", "hydra-meter-b.service"
    # A and B are logical destinations. Both actions run locally, outside
    # the two services measuring background CPU.
    live = []
    for mode, busy, expected in [
        ("busy-a", "a", ("B", 12, "changed", [0, 1, 1])),
        ("busy-b", "b", ("A", 11, "preserved", [1, 0, 1])),
        ("restart-a", "a", ("A", 11, "unavailable", [1, 0, 1])),
    ]:
        trial_root = f"/var/lib/hydra-measure-{mode}"
        machine.succeed(f"mkdir {trial_root} && mkdir {trial_root}/home")
        machine.succeed(f"echo {busy} > /run/hydra-busy-worker && systemctl restart {a} {b}")
        first, second = witness(a), witness(b)
        assert first[1] != second[1]
        command = shlex.join([
            "env", f"HOME={trial_root}/home", "NIX_CONF_DIR=${localConfig}",
            "NIX_USER_CONF_FILES=", "NIX_CONFIG=", "IETS_CACHE=false", "IETS_OFFLINE=1",
            "${pkgs.lib.getExe leanPrograms.hydra-lean}", "-DwarningAsError=true", "--run",
            "${../lean-tests/gateways/MeasuredQueue.lean}", "--live", "${pkgs.sqlite.bin}/bin/sqlite3",
            "${pkgs.lib.getExe iets}", "${pkgs.systemd}/bin/systemctl", "/sys/fs/cgroup",
            boot, mode, *first, *second, "${pkgs.nix}/bin", "${pkgs.bash}/bin/bash", "${system}", trial_root,
        ])
        trial_output = machine.succeed(command, timeout=timedelta(seconds=120))
        print(trial_output, flush=True)
        assert (witness(a)[1] != first[1]) == (mode == "restart-a")
        assert witness(b) == second
        machine.succeed(f"systemctl stop {a} {b}")
        observation = json.loads(trial_output.strip().splitlines()[-1])
        print("HYDRA_LIVE_PLACEMENT " + json.dumps(observation), flush=True)
        assert observation["mode"] == mode
        held_a, held_b = observation["held"]
        if mode == "restart-a":
            assert held_a is None and 0 <= held_b <= 100
        else:
            loaded, idle = (held_a, held_b) if busy == "a" else (held_b, held_a)
            assert 100 < loaded <= 2000 and 0 <= idle <= 100
        assert tuple(observation[key] for key in ("worker", "operation", "effect", "charges")) == expected
        outcomes = {
            "evaluationWorker": expected[0], "evaluationReports": 1,
            "buildOperation": 21, "buildCharges": [1, 0, 1], "finalCharges": [0, 0, 0],
        }
        assert {key: observation[key] for key in outcomes} == outcomes
        machine.succeed(
            f"set -- {trial_root}/store/*-measured-queue; "
            'test "$#" = 1 && test -f "$1" && printf realized | ${pkgs.diffutils}/bin/cmp - "$1"'
        )
        live.append({key: observation[key] for key in ("mode", "worker", "operation", "effect", "charges", *outcomes)})
    (output / "live-placement.json").write_text(json.dumps(live, indent=2, sort_keys=True) + "\n")
  '';
}
