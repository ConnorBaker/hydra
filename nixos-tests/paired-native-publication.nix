{
  system,
  nixpkgs,
  webServer,
  iets,
  leanPrograms,
  handoff ? false,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  work = "/var/lib/hydra-paired-publication";
  postgres = pkgs.postgresql_17;
  files = lib.fileset.toSource {
    root = ../lean-tests;
    fileset = lib.fileset.unions (
      [
        ../lean-tests/PairedNativePublication.py
        ../lean-tests/ObserveJobset.pm
        ../lean-tests/NativeWorkerGateway.py
        ../lean-tests/PostgresNativeWorkerGateway.py
      ]
      ++ lib.optionals handoff [
        ../lean-tests/ManagedPublicationHandoff.py
        ../lean-tests/PostgresPromotion.py
      ]
    );
  };
  service = pkgs.writeText "paired-services" ''
    [paired]
    host=/run/postgresql
    dbname=paired
    user=paired
  '';
  settings = pkgs.writeText "paired-settings.json" (
    builtins.toJSON (
      {
        inherit work system;
        service = toString service;
        sqlite = "${pkgs.sqlite.bin}/bin/sqlite3";
        psql = "${postgres}/bin/psql";
        systemdRun = "${pkgs.systemd}/bin/systemd-run";
        server = "${webServer}/bin/hydra-server";
        scheduler = lib.getExe leanPrograms.hydra-scheduler;
        oracle = toString (import ./planner-gate.nix { inherit pkgs; });
        worker = lib.getExe leanPrograms.hydra-worker;
        gateway = lib.getExe leanPrograms.hydra-web-gateway;
        evaluator = lib.getExe leanPrograms.hydra-lean-evaluator;
        nix = "${pkgs.nix}/bin/nix";
        nixStore = "${pkgs.nix}/bin/nix-store";
        bash = "${pkgs.bash}/bin/bash";
        iets = lib.getExe iets;
        source = toString (
          pkgs.writeText "paired-jobs.nix" ''
            {
              job = derivation {
                name = "paired-release";
                system = "${system}";
                builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
                dependency = builtins.toFile "paired-input" "dependency bytes";
                allowSubstitutes = false;
                args = [ "-ec" "printf 'paired output\\n%s' \"$dependency\" > \"$out\"" ];
              };
              waitForVerification = assert import ${work}/seal == "release"; { };
            }
          ''
        );
      }
      // lib.optionalAttrs handoff {
        pg = "${postgres}/bin";
        successor = toString (
          pkgs.writeText "paired-next.nix" ''
            {
              job = derivation {
                name = "paired-next";
                system = "${system}";
                builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
                dependency = builtins.toFile "paired-next-input" "second dependency";
                allowSubstitutes = false;
                args = [ "-ec" "printf 'second output\\n%s' \"$dependency\" > \"$out\"" ];
              };
            }
          ''
        );
      }
    )
  );
  guest = {
    virtualisation = {
      writableStore = true;
      additionalPaths = [ pkgs.bash ];
      memorySize = 3072;
    };
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      substitute = false;
    };
    systemd.tmpfiles.rules = [ "d ${work} 0700 root root -" ];
    systemd.globalEnvironment.TMPDIR = work;
    services.postgresql = {
      enable = true;
      package = postgres;
      ensureDatabases = [ "paired" ];
      ensureUsers = [
        {
          name = "paired";
          ensureDBOwnership = true;
        }
      ];
      authentication = lib.mkForce ''
        local paired paired trust
        local all all peer
      '';
    };
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-paired-native-publication" + lib.optionalString handoff "-handoff";
  nodes.left = guest;
  nodes.right = guest;
  testScript = ''
    import json
    from datetime import timedelta

    def observe(guest, backend):
        guest.start()
        guest.wait_for_unit("postgresql-setup.service")
        guest.wait_for_unit("nix-daemon.socket")
        guest.succeed(f"TMPDIR=${work} ${pkgs.python3}/bin/python3 ${files}/PairedNativePublication.py ${settings} {backend}",
                      timeout=timedelta(seconds=${if handoff then "420" else "240"}))
        result = json.loads(guest.succeed("cat ${work}/observation.json"))
        guest.shutdown()
        return result

    sqlite = observe(left, "sqlite")
    postgres = observe(right, "postgres")
    assert sqlite == postgres, (sqlite, postgres)
  '';
}
