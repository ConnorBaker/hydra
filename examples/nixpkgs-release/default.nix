{ pkgs, hydra-local }:
let
  inherit (pkgs) lib;
  system = "x86_64-linux";
  pins = import ../../nixos-tests/nixpkgs-release-inputs.nix { inherit pkgs; };
  project = "nixpkgs";
  release = pin: "${pin.source}/pkgs/top-level/release.nix";
  builds = [
    "coreutils"
    "diffutils"
    "findutils"
    "gawk"
    "gnugrep"
    "gnused"
    "hello"
  ];
  selections = map (name: {
    name = [
      name
      system
    ];
    output = "out";
  }) builds;
  deployment =
    full:
    let
      state = if full then "full" else "bounded";
      input = pin: {
        source = release pin;
        evaluationArgs = [
          "--impure"
          "--workers"
          "1"
          "--force-recurse"
          "--eval-store"
          "daemon"
          "--option"
          "allow-import-from-derivation"
          "false"
          "--argstr"
          "system"
          system
          "--arg"
          "supportedSystems"
          (builtins.toJSON [ system ])
          "--arg"
          "nixpkgs"
          ''{ outPath = builtins.storePath "${pin.source}"; revCount = 1; shortRev = "${pin.shortRev}"; rev = "${pin.rev}"; revision = "${pin.rev}"; }''
        ]
        ++ lib.optionals (!full) [
          "--select"
          "jobs: { inherit (jobs) ${lib.concatStringsSep " " builds} tarball; }"
        ];
      };
      gateway = {
        jobsets = lib.mapAttrsToList (name: pin: input pin // { inherit name project selections; }) pins;
        remote = {
          readGrants = true;
          evaluator.host = "127.0.0.1";
          registry.backend = "sqlite";
          profiles = lib.mapAttrsToList (name: _: {
            inherit project;
            jobset = name;
            profile = name;
          }) pins;
        };
      };
      evaluator.profiles = lib.mapAttrsToList (key: pin: input pin // { inherit key; }) pins;
      configs = import ../evaluator-comparison/scheduled.nix {
        inherit
          pkgs
          state
          gateway
          evaluator
          ;
        systems = [ system ];
      };
    in
    pkgs.writeText "nixpkgs-${state}.json" (
      builtins.toJSON {
        stateDirectory = state;
        gateway = configs."scheduled-gateway.json";
        evaluator = configs."scheduled-evaluator.json";
        worker = configs."scheduled-worker.json";
        scheduler = configs."scheduled-queue.json";
        allowUnsettledWorker = true;
        readSchedulerRoster = true;
        webPort = 3002;
        gatewayPort = 8091;
      }
    );
in
pkgs.writeShellApplication {
  name = "hydra-nixpkgs-release";
  runtimeInputs = [ pkgs.coreutils ];
  inheritPath = false;
  text = ''
    usage="Usage: hydra-nixpkgs-release [--full | --check | --help]"
    if [[ $# == 0 ]]; then
      config=${deployment false}
      mode=bounded
    elif [[ $# == 1 && $1 == --full ]]; then
      config=${deployment true}
      mode=full
      echo "Full traversal instantiates release derivations and retains all reports." >&2
    elif [[ $# == 1 && $1 == --check ]]; then
      ${lib.getExe pkgs.curl} -q -fsS --noproxy '*' --max-time 30 -H 'Accept: application/json' \
        'http://127.0.0.1:3002/jobset/nixpkgs/{earlier,later}' |
        ${lib.getExe pkgs.jq} -ers \
          --argjson sources ${
            lib.escapeShellArg (builtins.toJSON (builtins.mapAttrs (_: release) pins))
          } \
          --argjson selections ${lib.escapeShellArg (builtins.toJSON selections)} \
          -f ${./check.jq}
      exit 0
    elif [[ $# == 1 && $1 == --help ]]; then
      echo "$usage"
      echo "Start the bounded release example, traverse the full release, or check both latest runs."
      exit 0
    else
      echo "$usage" >&2
      exit 2
    fi
    umask 077
    directory=_out/nixpkgs-release
    mkdir -p "$directory"
    install -m600 -T "$config" "$directory/$mode.json"
    exec ${lib.getExe hydra-local} "$directory/$mode.json"
  '';
}
