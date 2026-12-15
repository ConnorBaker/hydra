{
  pkgs,
  iets,
  nix-eval-jobs,
}:

let
  pins = import ../nixos-tests/nixpkgs-release-inputs.nix { inherit pkgs; };
  config = pkgs.writeText "hydra-compare-releases.json" (
    builtins.toJSON {
      iets = pkgs.lib.getExe iets;
      nixEvalJobs = "${nix-eval-jobs}/bin/nix-eval-jobs";
      shell = pkgs.runtimeShell;
      releaseJobs = import ../examples/nixpkgs-release/builds.nix;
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
  inheritPath = false;
  runtimeInputs = [ pkgs.coreutils ];
  text = ''
    mkdir -p .lake/tmp
    export TMPDIR="$PWD/.lake/tmp"
    exec ${pkgs.python3}/bin/python3 -I ${./compare-releases.py} "$@" --config ${config}
  '';
}
