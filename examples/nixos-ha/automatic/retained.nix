{
  hydra,
  system ? "x86_64-linux",
}:
let
  pkgs = hydra.inputs.nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  roles = import ../../../nixos-tests/retained-roles.nix {
    inherit pkgs system;
    leanPrograms = hydra.packages.${system}.hydra-lean-runtime.components;
    iets = hydra.inputs.iets.packages.${system}.default;
  };
  # Different sources and dependencies prevent the second execution from
  # reusing the already valid derivation, input or output of the first.
  jobs = lib.genAttrs [ "original" "fresh" ] (
    name:
    toString (
      pkgs.writeText "patroni-${name}.nix" ''
        {
          ci.job = derivation {
            name = "patroni-${name}";
            system = "${system}";
            builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
            input = builtins.toFile "patroni-input" "${name}";
            allowSubstitutes = false;
            args = [ "-ec" "printf '${name} with %s\\n' \"$input\" > \"$out\"" ];
          };
        }
      ''
    )
  );
  services = pkgs.writeText "patroni-retained.conf" ''
    [writer]
    host=127.0.0.1
    dbname=hydra_registry
    user=hydra_registry
    connect_timeout=5
    target_session_attrs=read-write
  '';
  browser = pkgs.writeText "patroni-forms.py" (
    builtins.readFile ../routed/RoutedBrowser.py + "\n" + builtins.readFile ./forms.py
  );
  tools = roles.tools // {
    inherit jobs;
    services = toString services;
    client = "${pkgs.python3}/bin/python ${browser}";
  };
in
pkgs.testers.runNixOSTest (
  { nodes, ... }:
  let
    ip = name: nodes.${name}.networking.primaryIPAddress;
    members = lib.genAttrs [ "db1" "db2" "db3" ] ip;
    # Only the voters and the two authorized SQL clients are needed. The
    # separate gRPC registry and its VRRP address are never instantiated.
    fleet = import ./. (
      members
      // {
        inherit hydra;
        interface = "eth1";
        authority = "retained";
        first = ip "controller";
        second = ip "worker";
        virtualIP = "192.168.1.200";
        environmentFiles = {
          PATRONI_REPLICATION_PASSWORD = pkgs.writeText "fixture-replication" "fixture-replication";
          PATRONI_SUPERUSER_PASSWORD = pkgs.writeText "fixture-postgres" "fixture-postgres";
        };
      }
    );
    proxy.services.haproxy.config = import ./writer-proxy.nix { inherit lib members; };
  in
  {
    name = "hydra-nixos-ha-patroni-retained";
    nodes =
      lib.mapAttrs (name: _: {
        imports = [ fleet.${name} ];
        virtualisation.memorySize = 1280;
        boot.kernel.sysctl."vm.overcommit_memory" = 1;
        environment.systemPackages = [
          pkgs.curl
          pkgs.jq
        ];
      }) members
      // {
        controller.imports = [
          roles.controller
          proxy
          (import ../browser/frontend.nix {
            inherit lib pkgs;
            server = hydra.packages.${system}.hydra-gateway-server;
            gateway = "http://127.0.0.1:18090";
            caller = ip "evaluator";
            interface = "eth1";
            virtualIP = ip "controller";
            logRequests = true;
          })
        ];
        inherit (roles) evaluator;
        worker = {
          imports = [
            roles.worker
            proxy
          ];
          services.haproxy = {
            enable = true;
            config = ''
              defaults
                mode tcp
                timeout connect 2s
                timeout client 30s
                timeout server 30s
            '';
          };
        };
      };
    testScript = ''
      import json
      addresses = json.loads(${builtins.toJSON (builtins.toJSON members)})
      tools = json.loads(${builtins.toJSON (builtins.toJSON tools)})
      browser = "http://${ip "controller"}:3003"
      session = "${import ./stale.nix { inherit pkgs; }}"
      hook = "${nodes.db1.services.patroni.settings.postgresql.pre_promote}"
    ''
    + builtins.readFile ../../../nixos-tests/scheduled-cache.py
    + builtins.readFile ./cluster.py
    + builtins.readFile ./retained.py;
  }
)
