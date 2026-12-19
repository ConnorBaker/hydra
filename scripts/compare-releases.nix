{
  pkgs,
  iets,
  nix-eval-jobs,
}:

let
  pilot = pkgs.runCommand "release-pilot" { } ''
    mkdir "$out"
    cp ${./compare-releases.py} "$out/compare-releases.py"
    cp ${./release_reports.py} "$out/release_reports.py"
    cp ${./release_pilot.py} "$out/release_pilot.py"
    ${pkgs.python3}/bin/python3 -I ${../lean-tests/compute/ReleasePilot.py} "$out/release_pilot.py"
  '';
  pins = import ../nixos-tests/nixpkgs-release-inputs.nix { inherit pkgs; };
  config = pkgs.writeText "hydra-compare-releases.json" (
    builtins.toJSON {
      iets = pkgs.lib.getExe iets;
      nixEvalJobs = "${nix-eval-jobs}/bin/nix-eval-jobs";
      shell = pkgs.runtimeShell;
      releaseJobs = import ../examples/nixpkgs-release/builds.nix;
      fincore = pkgs.lib.optionalString pkgs.stdenv.hostPlatform.isLinux "${pkgs.util-linux}/bin/fincore";
      time = "${pkgs.time}/bin/time";
      timeout = "${pkgs.coreutils}/bin/timeout";
      comparator = "${./release_reports.py}";
      revisions = builtins.mapAttrs (_: pin: {
        inherit (pin) rev shortRev;
        source = toString pin.source;
      }) pins;
    }
  );
in
pkgs.writeShellApplication {
  name = "hydra-compare-releases";
  passthru = { inherit config pilot; };
  inheritPath = false;
  runtimeInputs = [ pkgs.coreutils ];
  text = ''
    mkdir -p .lake/tmp
    export TMPDIR="$PWD/.lake/tmp"
    ${pkgs.lib.optionalString (pkgs.stdenv.hostPlatform.system == "x86_64-linux") ''
      if [[ "''${1:-}" == --pilot ]]; then
        shift
        export PATH=${
          pkgs.lib.makeBinPath [
            pkgs.nix
            pkgs.coreutils
          ]
        }
        exec ${pkgs.systemd}/bin/systemd-run --user --scope --quiet -p Delegate=yes \
          ${pkgs.python3}/bin/python3 -I ${pilot}/release_pilot.py ${config} "$@"
      fi
    ''}
    exec ${pkgs.python3}/bin/python3 -I ${./compare-releases.py} "$@" --config ${config}
  '';
}
