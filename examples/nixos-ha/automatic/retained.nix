{
  hydra,
  applicationLoss ? false,
  workerReboot ? false,
  system ? "x86_64-linux",
}:
assert !(applicationLoss && workerReboot);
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
    appAddress = if applicationLoss then "192.168.1.240" else ip "controller";
    members = lib.genAttrs [ "db1" "db2" "db3" ] ip;
    # Only the voters and the two authorized SQL clients are needed. The
    # separate gRPC registry and its VRRP address are never instantiated.
    fleet = import ./. (
      members
      // {
        inherit hydra;
        interface = "eth1";
        authority = "retained";
        first = appAddress;
        second = ip "worker";
        virtualIP = "192.168.1.200";
        environmentFiles = {
          PATRONI_REPLICATION_PASSWORD = pkgs.writeText "fixture-replication" "fixture-replication";
          PATRONI_SUPERUSER_PASSWORD = pkgs.writeText "fixture-postgres" "fixture-postgres";
        };
      }
    );
    proxy.services.haproxy.config = import ./writer-proxy.nix { inherit lib members; };
    application.imports = [
      roles.controller
      (
        if applicationLoss then
          {
            services.haproxy.config = import ./writer-proxy.nix {
              inherit lib members;
              source = appAddress;
            };
            # Explicitly start after mounting the exclusive receiver volume
            # and assigning the /32. The cold host has no access before that.
            systemd.services.haproxy.wantedBy = lib.mkForce [ ];
            environment.systemPackages = [
              pkgs.e2fsprogs
              pkgs.util-linux
              pkgs.iproute2
            ];
            virtualisation.emptyDiskImages = [
              {
                size = 512;
                driveConfig.deviceExtraOpts.serial = "application";
              }
            ];
          }
        else
          proxy
      )
      (import ../browser/frontend.nix {
        inherit lib pkgs;
        server = hydra.packages.${system}.hydra-gateway-server;
        gateway = "http://127.0.0.1:18090";
        caller = ip "evaluator";
        interface = "eth1";
        virtualIP = appAddress;
        logRequests = true;
      })
    ];
  in
  {
    name =
      if applicationLoss then
        "hydra-nixos-ha-patroni-application-loss"
      else if workerReboot then
        "hydra-nixos-ha-patroni-worker-reboot"
      else
        "hydra-nixos-ha-patroni-retained";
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
        inherit (roles) evaluator;
        worker = {
          virtualisation.writableStoreUseTmpfs = lib.mkIf workerReboot false;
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
      }
      // (
        if applicationLoss then
          {
            primary = application;
            spare = application;
          }
        else
          { controller = application; }
      );
    testScript = ''
      import json
      addresses = json.loads(${builtins.toJSON (builtins.toJSON members)})
      tools = json.loads(${builtins.toJSON (builtins.toJSON tools)})
      browser = "http://${appAddress}:3003"
      session = "${import ./stale.nix { inherit pkgs; }}"
      hook = "${nodes.db1.services.patroni.settings.postgresql.pre_promote}"
    ''
    + builtins.readFile ../../../nixos-tests/scheduled-cache.py
    + (
      if applicationLoss then
        ''
          app_address = "${appAddress}"
          controller = primary
        ''
        +
          builtins.replaceStrings
            [ "start_all()" ]
            [ "for node in (*dbs.values(), primary, worker, evaluator):\n    node.start()" ]
            (builtins.readFile ./cluster.py)
        + builtins.readFile ./application_start.py
      else
        builtins.readFile ./cluster.py
    )
    + builtins.readFile ./retained.py
    + "\n"
    + builtins.readFile (
      if applicationLoss then
        ./application_loss.py
      else if workerReboot then
        ./worker_reboot.py
      else
        ./writer_loss.py
    );
  }
)
