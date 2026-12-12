# Opt-in paired measurement, independent of the scheduler correctness checks.
{
  system,
  nixpkgs,
  leanLibrary,
  iets,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  python = "${pkgs.python3}/bin/python3";
  driver = ./scheduler-measurement.py;
  producer = pkgs.writeShellScript "meter-iets" ''
    exec ${python} ${driver} --meter ${pkgs.lib.getExe iets} "$@"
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
      scheduler = "${leanLibrary}/bin/hydra-scheduler";
      evaluator = "${leanLibrary}/bin/hydra-lean-evaluator";
      lean = "${leanLibrary}/bin/hydra-lean";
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
  };
  testScript = ''
    import json
    import os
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
  '';
}
