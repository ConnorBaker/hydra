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
  state = "/var/lib/hydra-retained";
  gateway = lib.getExe leanPrograms.hydra-web-gateway;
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
  host = memorySize: {
    virtualisation = {
      inherit memorySize;
      writableStore = true;
      additionalPaths = [ pkgs.bash ];
    };
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.extraOptions = "!include /run/retained-trust.conf";
    nix.settings = {
      experimental-features = [ "nix-command" ];
      require-sigs = true;
      sandbox = true;
      sandbox-build-dir = "/build";
      substitute = false;
    };
    systemd.tmpfiles.rules = [ "d ${state} 0700 root root -" ];
  };
  origin = {
    services.nix-serve = {
      enable = true;
      package = pkgs.nix-serve-ng;
      secretKeyFile = "${state}/cache.key";
      openFirewall = true;
    };
    # Generate the signing key on its own guest before activation.
    systemd.services.nix-serve.wantedBy = lib.mkForce [ ];
  };
  gatedIets = pkgs.writeShellScript "gated-iets" ''
    set -eu
    ${lib.getExe iets} "$@"
    if [[ -e ${state}/hold ]]; then
      exec ${pkgs.coreutils}/bin/sleep infinity
    fi
  '';
  tools = {
    inherit state system;
    services = toString services;
    jobs = toString jobs;
    bash = toString pkgs.bash;
    nix = "${pkgs.nix}/bin/nix";
    nixStore = "${pkgs.nix}/bin/nix-store";
    psql = "${postgres}/bin/psql";
    sqlite = "${pkgs.sqlite.bin}/bin/sqlite3";
    pgAdmin = "${pkgs.util-linux}/bin/runuser";
    curl = lib.getExe pkgs.curl;
    jq = lib.getExe pkgs.jq;
    systemdRun = "${pkgs.systemd}/bin/systemd-run";
    promoter = lib.getExe leanPrograms.hydra-postgres-promote;
    worker = lib.getExe leanPrograms.hydra-worker;
    iets = lib.getExe iets;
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
    controller = {
      imports = [
        database
        (host 2304)
        ../nixos-modules/reconciler.nix
      ]
      ++ lib.optional sourceLoss origin;
      services.hydra-reconciler = {
        enable = true;
        package = leanPrograms.hydra-web-gateway;
        configFile = "${state}/gateway.json";
        user = "root";
        startAtBoot = false;
      };
      systemd.services.hydra-reconciler.serviceConfig.Restart = "no";
      systemd.services.listener.serviceConfig = {
        Type = "exec";
        ExecStart = "${gateway} ${state}/gateway.json 18090";
      };
    };
    evaluator = {
      imports = [
        (host 2048)
        origin
      ];
      networking.firewall.allowedTCPPorts = [ 20060 ];
      systemd.services.evaluator = {
        environment.IETS_CACHE = "false";
        serviceConfig = {
          Type = "exec";
          ExecStart = "${lib.getExe leanPrograms.hydra-lean-evaluator} ${state}/evaluator.json 0.0.0.0:20060";
        };
      };
    };
    worker = {
      imports = [
        (host 2304)
        origin
      ];
      networking.firewall.allowedTCPPorts = [ 20070 ];
      systemd.services.worker.serviceConfig = {
        Type = "exec";
        ExecStart = "${tools.worker} ${state}/worker.json 0.0.0.0:20070";
      };
    };
  };
  testScript = ''
    import json
    tools = json.loads(${builtins.toJSON (builtins.toJSON tools)})
    ${builtins.readFile ./scheduled-cache.py}
    ${builtins.readFile ../examples/nixos-ha/routed/retained_setup.py}
    ${scenario}
  '';
}
