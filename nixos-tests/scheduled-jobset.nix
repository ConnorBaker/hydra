# Exercise the scheduled gateway with a remote evaluator. The named queue has
# one SQLite writer domain, so its web, scheduler and worker roles share a host.
{
  system,
  nixpkgs,
  leanRuntime,
  web,
  evaluator,
  worker,
  iets,
  sharedSlot ? false,
  repair ? false,
}:

assert !(repair && sharedSlot);
let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  state = "/var/lib/hydra-scheduled";
  evaluatorPort = 50060;
  cachePort = 50080;
  builder = import ./kubernetes/managed-builder.nix { inherit pkgs worker; };
  jobs = pkgs.writeText "scheduled-jobs.nix" ''
    let input = builtins.toFile "hydra-scheduled-input" "from the evaluator\n";
    in {
      ci.job = derivation {
        name = "hydra-scheduled-artifact";
        system = "${system}";
        builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
        inherit input;
        allowSubstitutes = false;
        args = [ "-c" "IFS= read -r value < \"$input\"; printf '%s\\n' \"$value\" > \"$out\"" ];
      };
      ci.waitForVerification = assert import ${state}/release.nix == "release"; { };
    }
  '';
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name =
    "hydra-scheduled-jobset"
    + lib.optionalString sharedSlot "-shared-slot"
    + lib.optionalString repair "-repair";
  nodes.controller = {
    imports = [ builder.node ];
    virtualisation.memorySize = 3072;
    # The first missing narinfo must be retried when the HTTP view catches up.
    nix.settings.narinfo-cache-negative-ttl = 0;
    systemd.services.${builder.settings.unit}.serviceConfig.EnvironmentFile = "${state}/cache.env";
    systemd.services.scheduled-web = {
      environment.HYDRA_WEB_STATE_DIR = state;
      serviceConfig = {
        Type = "exec";
        ExecStart = "${lib.getExe web} ${state}/gateway.json 3000 8089";
      };
    };
  };
  nodes.producer = {
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    virtualisation = {
      memorySize = 2048;
      writableStore = true;
      additionalPaths = [ pkgs.bash ];
    };
    networking.firewall.allowedTCPPorts = [
      evaluatorPort
      cachePort
    ];
    nix.package = pkgs.nix;
    # The detached Iets capture also needs the producer's local trust policy.
    nix.extraOptions = "!include ${state}/store-trust.conf";
    nix.settings = {
      experimental-features = [ "nix-command" ];
      substitute = false;
    };
    systemd.services.scheduled-evaluator = {
      environment.IETS_CACHE = "false";
      serviceConfig = {
        Type = "exec";
        ExecStart = "${lib.getExe evaluator} ${state}/evaluator.json 0.0.0.0:${toString evaluatorPort}";
      };
    };
    systemd.services.scheduled-cache.serviceConfig = {
      Type = "exec";
      ExecStart = "${lib.getExe pkgs.python3} -m http.server --bind 0.0.0.0 --directory ${state}/served-cache ${toString cachePort}";
    };
  };
  testScript =
    { nodes, ... }:
    let
      tools = {
        inherit
          state
          system
          evaluatorPort
          cachePort
          ;
        producer = nodes.producer.networking.primaryIPAddress;
        controller = nodes.controller.networking.primaryIPAddress;
        jobs = toString jobs;
        bash = toString pkgs.bash;
        evaluator = lib.getExe evaluator;
        scheduler = "${leanRuntime}/bin/hydra-scheduler";
        curl = lib.getExe pkgs.curl;
        sqlite = "${pkgs.sqlite.bin}/bin/sqlite3";
        iets = lib.getExe iets;
      };
    in
    builtins.readFile ./kubernetes/managed-builder.py
    + ''
      shared_slot = ${if sharedSlot then "True" else "False"}
      repair = ${if repair then "True" else "False"}
      tools = ${builtins.toJSON tools}
      builder = ${builtins.toJSON builder.settings}
    ''
    + builtins.readFile ./scheduled-jobset.py;
}
