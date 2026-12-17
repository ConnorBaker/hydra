{
  system,
  nixpkgs,
  iets,
  leanRuntime,
  hostLoss ? false,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  postgres = pkgs.postgresql_17;
  interpreter = leanRuntime.interpreterFor [ "nixos-tests/ManagedIetsPostgres.lean" ];
  state = "/var/lib/managed-iets-postgres";
  # Keep Iets itself behind the FIFO after it publishes the job.
  source =
    key:
    pkgs.writeText "managed-${key}.nix" ''
      {
        job = derivation {
          name = "managed-${key}";
          system = "${system}";
          ${
            if hostLoss then
              ''
                builder = "/bin/sh";
                input = builtins.toFile "managed-input" "surviving dependency";
              ''
            else
              ''builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";''
          }
          args = [ "-ec" "echo result > $out" ];
        };
        ${pkgs.lib.optionalString (key == "gated") ''
          waitForRelease = assert import ${state}/release.nix == "release"; { };
        ''}
      }
    '';
  launcher = pkgs.writeShellScript "count-managed-iets" ''
    printf '%s %s\n' "$$" "$PPID" >> ${state}/launches
    exec ${pkgs.lib.getExe iets} "$@"
  '';
  connection = pkgs.writeText "capture-service.conf" ''
    [capture]
    host=${if hostLoss then "journal" else "/run/postgresql"}
    dbname=capture
    user=capture
  '';
  settings = builtins.toJSON {
    inherit state;
    driver = pkgs.lib.getExe interpreter;
    client = "${./ManagedIetsPostgres.lean}";
    evaluator = pkgs.lib.getExe leanRuntime.programs.hydra-lean-evaluator;
    config = builtins.toJSON (
      {
        iets = toString launcher;
        psql = "${postgres}/bin/psql";
        postgresJournal = {
          service = "capture";
          serviceFile = toString connection;
          epoch = 0;
        };
        reportAdmissionBytes = 65536;
        reportReconstructionBytes = 65536;
        profiles =
          map
            (key: {
              inherit key;
              source = toString (source key);
              evaluationArgs = [
                "--impure"
                "--workers"
                "1"
                "--force-recurse"
              ];
              bindingDescriptor.managedExecution = "systemd-cgroup-v2";
            })
            [
              "gated"
              "fresh"
            ];
      }
      // lib.optionalAttrs hostLoss {
        publishBeforeAppend = true;
        derivationPublication = {
          nix = "${pkgs.nix}/bin/nix";
          originStore = "daemon";
          storeDir = "/nix/store";
          cacheDirectory = "/tmp/shared/closures";
          secretKey = "${state}/secret";
          signer = "producer";
          profile = "gated";
          selections = [
            {
              name = [ "job" ];
              output = "out";
            }
          ];
          timeoutMs = 60000;
        };
      }
    );
    manager = "${pkgs.systemd}/bin/systemd-run";
  };
  evaluatorNode = {
    virtualisation = {
      writableStore = true;
      memorySize = 2048;
      additionalPaths = [ pkgs.bash ];
    };
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.package = pkgs.nix;
    nix.settings.experimental-features = [ "nix-command" ];
  };
  journalNode = {
    networking.firewall.allowedTCPPorts = lib.optional hostLoss 5432;
    services.postgresql = {
      enable = true;
      package = postgres;
      ensureDatabases = [ "capture" ];
      ensureUsers = [
        {
          name = "capture";
          ensureDBOwnership = true;
        }
      ];
      enableTCPIP = hostLoss;
      authentication = lib.mkBefore (
        "local capture capture trust" + lib.optionalString hostLoss "\nhost capture capture samenet trust"
      );
    };
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-managed-iets-postgres${lib.optionalString hostLoss "-loss"}";
  nodes =
    if hostLoss then
      {
        machine = evaluatorNode;
        journal = {
          imports = [
            evaluatorNode
            journalNode
          ];
          environment.systemPackages = [ pkgs.openssl ];
        };
      }
    else
      {
        machine.imports = [
          evaluatorNode
          journalNode
        ];
      };
  testScript = ''
    settings = ${settings}
    database = ${if hostLoss then "journal" else "machine"}
    ${builtins.readFile ./managed-iets-postgres.py}
    ${if hostLoss then builtins.readFile ./managed-iets-postgres-loss.py else "listener_loss()"}
  '';
}
