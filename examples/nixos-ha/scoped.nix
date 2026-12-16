# One logical registration owner with a separately retained direct evaluation pool.
{
  hydra,
  system ? "x86_64-linux",
}:
let
  pkgs = hydra.inputs.nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  packages = hydra.packages.${system};
  programs = packages.hydra-lean-runtime.components;
  registry = lib.getExe packages.hydra-trigger-registry-postgres;
  virtualIP = "192.168.1.200";
  authority = "shared-trigger-history";
  # A scripted direct producer holds the original journal open across the handoff.
  producer = pkgs.writeShellScript "scoped-producer" ''
    set -eu
    test "$1" = eval-jobs
    echo launched >> /var/lib/scoped/launches
    for ((i=0; i<1800; i++)); do
      if test -e /var/lib/scoped/release; then
        echo '{"attrPath":["sample"],"drvPath":"test.drv","outputs":{"out":null}}'
        exit 0
      fi
      ${pkgs.coreutils}/bin/sleep 1
    done
    exit 1
  '';
in
pkgs.testers.runNixOSTest (
  { nodes, ... }:
  let
    address = role: nodes.${role}.networking.primaryIPAddress;
    fleet = import ./. {
      inherit hydra virtualIP authority;
      interface = "eth1";
      primary = address "primary";
      standby = address "standby";
      first = address "first";
      second = address "second";
    };
    host = role: {
      imports = [ fleet.${role} ];
      virtualisation.memorySize = 1024;
      boot.kernel.sysctl."vm.overcommit_memory" = 1;
    };
    # Keep the fleet's writer order and read-write selection. Only the
    # listener configuration needs the identity of the newly created pool.
    serviceFile = pkgs.writeText "scoped-registry.conf" ''
      [registry]
      host=${address "primary"},${address "standby"}
      connect_timeout=2
      target_session_attrs=read-write
      dbname=hydra_registry
      user=hydra_registry
    '';
    edge =
      role:
      host role
      // {
        systemd.services.hydra-registry = {
          wantedBy = lib.mkForce [ ];
          serviceConfig.ExecStart = lib.mkForce "${registry} /run/scoped-registry.json 127.0.0.1:50080";
        };
      };
    tools = {
      inherit
        virtualIP
        authority
        serviceFile
        registry
        producer
        ;
      old = address "primary";
      psql = "${pkgs.postgresql_17}/bin/psql";
      sqlite = "${pkgs.sqlite.bin}/bin/sqlite3";
      gateway = lib.getExe programs.hydra-web-gateway;
      evaluator = lib.getExe programs.hydra-lean-evaluator;
      curl = lib.getExe pkgs.curl;
    };
  in
  {
    name = "hydra-nixos-ha-scoped-registry";
    nodes = {
      primary = host "primary";
      standby = host "standby";
      first = edge "first";
      second = edge "second";
      caller = {
        virtualisation.memorySize = 1536;
        boot.kernel.sysctl."vm.overcommit_memory" = 1;
      };
    };
    testScript = ''
      import json
      tools = json.loads(r'${builtins.toJSON tools}')
      ${builtins.readFile ./scoped.py}
    '';
  }
)
