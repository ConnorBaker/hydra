{
  system,
  nixpkgs,
  iets,
  leanRuntime,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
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
          builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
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
    host=/run/postgresql
    dbname=capture
    user=capture
  '';
  settings = builtins.toJSON {
    inherit state;
    driver = pkgs.lib.getExe interpreter;
    client = "${./ManagedIetsPostgres.lean}";
    evaluator = pkgs.lib.getExe leanRuntime.programs.hydra-lean-evaluator;
    config = builtins.toJSON {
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
    };
    manager = "${pkgs.systemd}/bin/systemd-run";
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-managed-iets-postgres";
  nodes.machine =
    { lib, ... }:
    {
      virtualisation = {
        writableStore = true;
        memorySize = 2048;
        additionalPaths = [ pkgs.bash ];
      };
      boot.kernel.sysctl."vm.overcommit_memory" = 1;
      nix.package = pkgs.nix;
      nix.settings.experimental-features = [ "nix-command" ];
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
        authentication = lib.mkBefore "local capture capture trust";
      };
    };
  testScript = ''
    settings = ${settings}
    ${builtins.readFile ./managed-iets-postgres.py}
  '';
}
