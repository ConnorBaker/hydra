{
  pkgs,
  leanPrograms,
  iets,
  system,
}:
let
  inherit (pkgs) lib;
  postgres = pkgs.postgresql_17;
  state = "/var/lib/hydra-retained";
  gateway = lib.getExe leanPrograms.hydra-web-gateway;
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
  tools = {
    inherit state system;
    bash = toString pkgs.bash;
    nix = "${pkgs.nix}/bin/nix";
    nixStore = "${pkgs.nix}/bin/nix-store";
    psql = "${postgres}/bin/psql";
    sqlite = "${pkgs.sqlite.bin}/bin/sqlite3";
    pgAdmin = "${pkgs.util-linux}/bin/runuser";
    curl = lib.getExe pkgs.curl;
    jq = lib.getExe pkgs.jq;
    systemdRun = "${pkgs.systemd}/bin/systemd-run";
    worker = lib.getExe leanPrograms.hydra-worker;
    iets = lib.getExe iets;
  };
in
{
  inherit
    tools
    state
    origin
    host
    ;
  controller = {
    imports = [
      (host 2304)
      ../nixos-modules/reconciler.nix
    ];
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
}
