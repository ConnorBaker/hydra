{
  system,
  nixpkgs,
  leanPrograms,
  iets,
  journalLoss ? false,
  sourceLoss ? false,
  retainedWorkerLoss ? false,
}:
assert
  nixpkgs.lib.count (x: x) [
    sourceLoss
    journalLoss
    retainedWorkerLoss
  ] <= 1;
let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  postgres = pkgs.postgresql_17;
  roles = import ./retained-roles.nix {
    inherit
      pkgs
      leanPrograms
      iets
      system
      ;
  };
  inherit (roles) state origin;
  services = pkgs.writeText "routed-retained-services.conf" ''
    [writer]
    host=controller
    dbname=hydra
    user=hydra
    [authority]
    host=routes
    dbname=hydra
    user=hydra
  '';
  jobs = pkgs.writeText "routed-retained.nix" ''
    {
      ci.job = derivation {
        name = "routed-retained";
        system = "${system}";
        builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
        input = builtins.toFile "routed-input" "input bytes";
        allowSubstitutes = false;
        args = [ "-ec" "printf 'built with %s\\n' \"$input\" > \"$out\"" ];
      };
    }
  '';
  database = {
    networking.firewall.allowedTCPPorts = [ 5432 ];
    services.postgresql = {
      enable = true;
      enableTCPIP = true;
      package = postgres;
      ensureDatabases = [ "hydra" ];
      ensureUsers = [
        {
          name = "hydra";
          ensureDBOwnership = true;
        }
      ];
      authentication = lib.mkForce ''
        local hydra postgres trust
        local all all peer
        host hydra hydra samenet trust
      '';
    };
  };
  gatedIets = pkgs.writeShellScript "gated-iets" ''
    set -eu
    ${lib.getExe iets} "$@"
    if [[ -e ${state}/hold ]]; then
      exec ${pkgs.coreutils}/bin/sleep infinity
    fi
  '';
  tools =
    roles.tools
    // {
      services = toString services;
      jobs = toString jobs;
      promoter = lib.getExe leanPrograms.hydra-postgres-promote;
    }
    // lib.optionalAttrs journalLoss {
      evaluator = lib.getExe leanPrograms.hydra-lean-evaluator;
      gatedIets = toString gatedIets;
    };
  routed = ../examples/nixos-ha/routed;
  scenario =
    if journalLoss then
      builtins.readFile (routed + "/journal_loss.py")
    else
      lib.concatStrings [
        (lib.optionalString sourceLoss (builtins.readFile (routed + "/source_loss.py")))
        (builtins.readFile (routed + "/retained_register.py"))
        "\n\n"
        (lib.optionalString sourceLoss "evaluator_id = cut_source()\n")
        (builtins.readFile ./routed-retained.py)
        "\n\n"
        (lib.optionalString sourceLoss "check_staging(evaluator_id)\n")
        (builtins.readFile (
          if retainedWorkerLoss then routed + "/retained_worker_loss.py" else routed + "/retained_replay.py"
        ))
      ];
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name =
    if journalLoss then
      "hydra-routed-journal-loss"
    else if retainedWorkerLoss then
      "hydra-routed-retained-worker-loss"
    else if sourceLoss then
      "hydra-routed-source-loss"
    else
      "hydra-routed-retained";
  nodes = {
    routes = database;
    controller.imports = [
      database
      roles.controller
    ]
    ++ lib.optional sourceLoss origin;
    inherit (roles) evaluator worker;
  };
  testScript = ''
    import json
    tools = json.loads(${builtins.toJSON (builtins.toJSON tools)})
    ${builtins.readFile ./scheduled-cache.py}
    ${builtins.readFile ../examples/nixos-ha/routed/retained_setup.py}
    ${scenario}
  '';
}
