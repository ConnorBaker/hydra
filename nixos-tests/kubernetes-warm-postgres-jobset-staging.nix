{
  pkgs,
  state,
  jobs,
  programs,
  evaluatorPort,
  leanRuntime,
  pg,
}:
let
  inherit (pkgs) lib;
  cachePort = 18443;
  cache = "/var/lib/hydra-input-cache";
  profiles = pkgs.writeText "eval-origin-services.conf" ''
    [evaluator]
    host=/run/postgresql
    dbname=evaluator
    user=evaluator
  '';
  probe = leanRuntime.interpreterFor [ "nixos-tests/KubernetesWarmPostgresJobsetStaging.lean" ];
in
{
  node =
    { config, ... }:
    {
      boot.kernel.sysctl."vm.overcommit_memory" = 1;
      virtualisation = {
        memorySize = 2048;
        writableStore = true;
        additionalPaths = [
          jobs
          pkgs.bash
          pkgs.coreutils
        ];
      };
      networking.firewall.allowedTCPPorts = [
        evaluatorPort
        cachePort
      ];
      nix = {
        package = pkgs.nix;
        distributedBuilds = false;
        settings = {
          substitute = false;
          max-jobs = 0;
          experimental-features = [ "nix-command" ];
        };
      };
      # Configure trust in a separate file populated before the first evaluator invocation.
      nix.extraOptions = "!include ${state}/store-trust.conf";
      services.postgresql = {
        enable = true;
        package = pg;
        ensureDatabases = [ "evaluator" ];
        ensureUsers = [
          {
            name = "evaluator";
            ensureDBOwnership = true;
          }
        ];
        authentication = lib.mkForce ''
          local all postgres peer
          local evaluator evaluator trust
        '';
      };
      services.nginx = {
        enable = true;
        commonHttpConfig = ''
          log_format hydra_staging escape=json
            '{"reader":"$remote_user","method":"$request_method","path":"$uri","status":$status,"body":$body_bytes_sent}';
        '';
        virtualHosts."input-cache" = {
          onlySSL = true;
          listen = [
            {
              addr = "0.0.0.0";
              port = cachePort;
              ssl = true;
            }
          ];
          sslCertificate = "${cache}/tls.crt";
          sslCertificateKey = "${cache}/tls.key";
          locations."/" = {
            root = "${cache}/published";
            basicAuthFile = "${cache}/readers";
            extraConfig = "access_log /var/log/nginx/hydra-staging.jsonl hydra_staging;";
          };
        };
      };
      # The driver generates the isolated CA and read credential before startup.
      systemd.services.nginx.wantedBy = lib.mkForce [ ];
      systemd.services.warm-jobset-evaluator = {
        environment.IETS_CACHE = "false";
        serviceConfig = {
          Type = "exec";
          ExecStart = "${programs.evaluator} --serve-postgres ${state}/evaluator.json ${config.networking.primaryIPAddress}:${toString evaluatorPort}";
        };
      };
    };
  tools = nodes: {
    host = nodes.origin.networking.primaryIPAddress;
    inherit cachePort cache profiles;
    openssl = lib.getExe pkgs.openssl;
    systemdRun = "${pkgs.systemd}/bin/systemd-run";
    roots = [
      "${pkgs.bash}"
      "${pkgs.coreutils}"
    ];
    bind = [
      (lib.getExe probe)
      "-DwarningAsError=true"
      "--run"
      "${./KubernetesWarmPostgresJobsetStaging.lean}"
    ];
  };
}
