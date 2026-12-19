{
  system,
  nixpkgs,
  leanPrograms,
  iets,
  routed ? false,
  evidenced ? false,
  namedChild ? false,
  childScheduler ? false,
  childReplay ? false,
  interruptStart ? false,
  headless ? false,
  controllerLoss ? false,
  planned ? false,
  beforeDetachedRead ? false,
  externalRoute ? false,
  browserServer ? null,
  redundantBrowser ? false,
  managedRoute ? false,
  replaceExecution ? false,
  roleLoss ? null,
  builderReboot ? false,
}:

assert
  roleLoss == null
  || (
    replaceExecution
    && builtins.elem roleLoss [
      "evaluator"
      "builder"
    ]
  );
assert !builderReboot || roleLoss == "builder";
assert !replaceExecution || redundantBrowser;
assert !managedRoute || (browserServer != null && !headless && !redundantBrowser);
assert !redundantBrowser || browserServer != null;
assert browserServer == null || (externalRoute && !evidenced);
assert !evidenced || (!beforeDetachedRead && (!headless || planned));
assert !planned || headless;
assert !controllerLoss || (headless && routed);
assert !headless || !routed || (browserServer != null && !planned && !redundantBrowser);
assert !childScheduler || namedChild;
assert !childReplay || childScheduler;
assert !interruptStart || childReplay;
assert !namedChild || (evidenced && !routed && !headless && !planned);
assert !beforeDetachedRead || routed;
assert !externalRoute || (routed && !beforeDetachedRead);
let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  postgres = pkgs.postgresql;
  # Dynamic preparation and receiving roots use this guest's local store.
  routedController = headless && routed;
  peerController = headless && !evidenced && !routed;
  browser = browserServer != null;
  browserAddress =
    nodes: if redundantBrowser then "192.168.1.200" else nodes.frontend.networking.primaryIPAddress;
  frontendHosts =
    nodes:
    lib.concatStringsSep " " (
      [ nodes.frontend.networking.primaryIPAddress ]
      ++ lib.optional redundantBrowser nodes.backup.networking.primaryIPAddress
    );
  frontendNode =
    local: peer: priority:
    { nodes, ... }:
    import ../examples/nixos-ha/browser/frontend.nix {
      inherit pkgs lib;
      server = browserServer;
      caller = nodes.machine.networking.primaryIPAddress;
      gateway = "http://${nodes.machine.networking.primaryIPAddress}:18094";
      virtualIP = browserAddress nodes;
      interface = "eth1";
      logRequests = redundantBrowser;
      election =
        if redundantBrowser then
          {
            inherit priority;
            local = nodes.${local}.networking.primaryIPAddress;
            peer = nodes.${peer}.networking.primaryIPAddress;
            routerId = 65;
          }
        else
          null;
    };
  routeRoles =
    nodes:
    import ../examples/nixos-ha/routed/authority.nix {
      inherit lib;
      interface = "eth1";
      primary = nodes.routes.networking.primaryIPAddress;
      standby = nodes.routesreplica.networking.primaryIPAddress;
      promoter = nodes.machine.networking.primaryIPAddress;
      readers = [ nodes.machine.networking.primaryIPAddress ];
    };
  split = roleLoss != null;
  executionIP = "192.168.1.201";
  evaluatorIP = if split then "192.168.1.202" else executionIP;
  name =
    if builderReboot then
      "hydra-nixos-ha-routed-builder-reboot"
    else if split then
      "hydra-nixos-ha-routed-${roleLoss}"
    else if replaceExecution then
      "hydra-nixos-ha-routed-execution"
    else if managedRoute then
      "hydra-nixos-ha-route-authority"
    else if controllerLoss then
      "hydra-nixos-ha-routed-controller-loss"
    else if routedController then
      "hydra-nixos-ha-routed-headless"
    else if redundantBrowser then
      "hydra-nixos-ha-routed-frontends"
    else if browser then
      "hydra-nixos-ha-routed-browser"
    else if planned && evidenced then
      "hydra-postgres-planned-evidenced-worker-gateway"
    else if evidenced && externalRoute then
      "hydra-postgres-external-evidenced-worker-gateway"
    else if evidenced && routed then
      "hydra-postgres-routed-evidenced-worker-gateway"
    else if interruptStart then
      "hydra-postgres-named-child-scheduler-interrupted"
    else if childReplay then
      "hydra-postgres-named-child-scheduler-replay"
    else if childScheduler then
      "hydra-postgres-named-child-scheduler"
    else if namedChild then
      "hydra-postgres-named-child"
    else if evidenced then
      "hydra-postgres-evidenced-worker-gateway"
    else if planned then
      "hydra-postgres-planned-reconciliation"
    else if headless then
      "hydra-postgres-headless-reconciliation"
    else if externalRoute then
      "hydra-postgres-external-route-gateway"
    else if beforeDetachedRead then
      "hydra-postgres-routed-worker-first-read"
    else if routed then
      "hydra-postgres-routed-worker-gateway"
    else
      "hydra-postgres-native-worker-gateway";
  executionNode = memorySize: {
    virtualisation = {
      inherit memorySize;
      writableStore = true;
      additionalPaths = [
        pkgs.bash
        pkgs.coreutils
      ];
    };
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      sandbox = true;
      sandbox-build-dir = "/build";
      substitute = false;
    };
  };
  gatewayProxy = { nodes, ... }: {
    # Keep the Lean listener private. Only web guests can reach its forwarded port.
    networking.firewall.interfaces.eth1.allowedTCPPorts = lib.mkIf browser [ 18094 ];
    services.haproxy = lib.mkIf browser {
      enable = true;
      config = ''
        defaults
          mode http
          timeout connect 2s
          timeout client 30s
          timeout server 30s
          retries 0
        frontend jobsets
          bind :18094
          http-request deny unless { src ${frontendHosts nodes} }
          default_backend lean
        backend lean
          server local 127.0.0.1:18093
      '';
    };
  };
  state = if builderReboot then "/var/lib/${name}" else "/run/${name}";
  database = "hydra_gateway_fixture";
  replicator = "hydra_gateway_replication";
  service =
    nodes:
    pkgs.writeText "hydra-postgres-native-worker.conf" ''
      ${
        if routed then
          lib.concatMapStringsSep "\n"
            (writer: ''
              [${database}_${writer}]
              host=${writer}
              dbname=${database}
              user=${database}
              [${database}_admin_${writer}]
              host=${writer}
              dbname=${database}
              user=postgres
            '')
            [
              "primary"
              "replica"
            ]
        else
          ''
            [${database}]
            host=${if peerController then "machine" else "/run/postgresql"}
            dbname=${database}
            user=${database}
          ''
      }
      ${lib.optionalString managedRoute ''
        ${(routeRoles nodes).readerService}
        ${(routeRoles nodes).ownerService}
      ''}
      ${lib.optionalString (externalRoute && !managedRoute) ''
        [${database}_route]
        host=routesreplica,routes
        target_session_attrs=read-write
        dbname=${database}
        user=postgres
      ''}
    '';
  driver =
    if peerController || (routed && !evidenced && !externalRoute) then
      ../lean-tests/control/PostgresNativeWorkerGateway.py
    else
      let
        files = lib.fileset.toSource {
          root = ../lean-tests/control;
          fileset = lib.fileset.unions [
            ../lean-tests/control/PostgresNativeWorkerGateway.py
            (
              if evidenced then
                ../lean-tests/control/PostgresWorkerEvidence.py
              else
                ../lean-tests/control/PostgresSharedCapacity.py
            )
          ];
        };
      in
      "${files}/PostgresNativeWorkerGateway.py";
  afterControllerCut =
    writerLoss:
    if controllerLoss then
      ''
        finish_controller_loss("${state}")
      ''
    else
      writerLoss;
  browserFiles =
    if replaceExecution || controllerLoss then
      lib.fileset.toSource {
        root = ../examples/nixos-ha/routed;
        fileset = lib.fileset.unions (
          [
            ../examples/nixos-ha/routed/RoutedBrowser.py
            ../examples/nixos-ha/routed/Replacement.py
          ]
          ++ lib.optional controllerLoss ../examples/nixos-ha/routed/ControllerLoss.py
        );
      }
    else
      pkgs.writeTextDir "RoutedBrowser.py" (
        builtins.readFile ../examples/nixos-ha/routed/RoutedBrowser.py
      );
  python =
    if evidenced then
      pkgs.python3.withPackages (p: [
        p.grpcio
        p.protobuf
      ])
    else
      pkgs.python3;
  workerControl =
    let
      generator = pkgs.python3.withPackages (p: [ p.grpcio-tools ]);
    in
    pkgs.runCommand "hydra-worker-control-probe" { nativeBuildInputs = [ generator ]; } ''
      mkdir -p "$out"
      cp ${../packages/compute/worker/implementations/grpc/HydraWorkerRpc/Grpc/control.proto} control.proto
      python -m grpc_tools.protoc --proto_path=. --python_out="$out" --grpc_python_out="$out" control.proto
    '';
  plannerOracle = import ./planner-gate.nix { inherit pkgs; };
  childDatabases = [
    "named_admission"
    "named_other"
    "named_source"
    "named_child"
  ];
  childService = pkgs.writeText "named-child.conf" ''
    [child]
    host=/run/postgresql
    dbname=named_child
    user=${database}
  '';
  # Keep the producer open until the controller has retained the child.
  childProducer = pkgs.writeShellScript "named-child-producer" ''
    set -eu
    drv=$(<${state}/drv)
    printf '{"attrPath":["early"],"drvPath":"%s","outputs":{"out":null}}\n' "$drv"
    for arg in "$@"; do
      case "$arg" in
        */release.nix)
          for ((i=0; i<1200; i++)); do
            if test -f "$arg"; then exit 0; fi
            ${pkgs.coreutils}/bin/sleep 0.1
          done
          ;;
      esac
    done
    exit 1
  '';
  scheduler = pkgs.callPackage leanPrograms.hydra-scheduler-postgres.wrap { };
  childMode =
    if interruptStart then
      "interrupted"
    else if childReplay then
      "replay"
    else
      "dispatch";
  dispatchChild = pkgs.writeShellScript "dispatch-child" ''
    set -euo pipefail
    exec ${lib.getExe leanPrograms.hydra-lean} -DwarningAsError=true --run ${../lean-tests/compute/NamedRound.lean} \
      ${childMode} ${lib.getExe scheduler} ${postgres}/bin/psql ${state}/producer "$1" ${system}
  '';
  childRun = pkgs.writeShellScript "named-child" ''
    set -euo pipefail
    if [[ "$1" == seed ]]; then
      for db in ${lib.concatStringsSep " " childDatabases}; do
        ${pkgs.util-linux}/bin/runuser -u postgres -- ${postgres}/bin/createdb --owner=${database} "$db"
      done
      ${pkgs.nix}/bin/nix-instantiate --store local --expr '
        derivation {
          name = "named-child";
          system = "${system}";
          builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
          args = [ "-c" "printf named-child-result > $out" ];
        }' > ${state}/drv
      output=$(${pkgs.nix}/bin/nix-store --store local --query --outputs "$(<${state}/drv)")
      test ! -e "$output"
    fi
    export TMPDIR=${state} PGHOST=/run/postgresql PGDATABASE=named_admission PGUSER=${database}
    exec ${lib.getExe leanPrograms.hydra-lean} -DwarningAsError=true --run ${../lean-tests/gateways/NamedAdmission.lean} \
      "$1" ${postgres}/bin/psql named_source named_other ${pkgs.sqlite.bin}/bin/sqlite3 \
      ${state}/producer ${lib.getExe leanPrograms.hydra-lean-evaluator} ${childProducer} \
      ${childService} ${lib.getExe leanPrograms.hydra-worker} ${pkgs.coreutils}/bin/false ${system} \
      execute ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.systemd}/bin/systemd-run${lib.optionalString childScheduler " ${dispatchChild}"}${lib.optionalString childReplay " ${childMode} ${lib.getExe scheduler}"}
  '';
  childScript = ''
    from datetime import timedelta
    machine.start()
    machine.wait_for_unit("postgresql-setup.service")
    machine.wait_for_unit("systemd-tmpfiles-setup.service")
    machine.wait_for_unit("nix-daemon.socket")
    machine.succeed("${childRun} seed", timeout=timedelta(seconds=180))
    machine.succeed("systemctl restart postgresql.service")
    machine.wait_for_unit("postgresql.service")
    result = machine.succeed("${childRun} recover", timeout=timedelta(seconds=300))
    ${
      if childReplay then
        ''
          assert "Installed scheduler recovered the charged success and released it offline" in result, result
        ''
      else
        ''
          assert "Named child realized, drained and settled after both lost source replies" in result, result
        ''
    }
    ${lib.optionalString interruptStart ''
      assert "Original worker activated the delayed claim before scheduler replacement" in result, result
      assert "Only one matching claim insertion was attempted through retirement" in result, result
    ''}
    ${lib.optionalString childScheduler ''
      assert "Installed scheduler consumed the child permission and replay retained its occurrence" in result, result
    ''}
  '';
  provisionDatabase = {
    ensureDatabases = [ database ];
    ensureUsers = [
      {
        name = database;
        ensureDBOwnership = true;
      }
    ];
  };
  postgresNode = {
    networking.firewall.allowedTCPPorts = [ 5432 ];
    services.postgresql = {
      enable = true;
      enableTCPIP = true;
      package = postgres;
      settings = {
        synchronous_commit = "on";
        wal_level = "replica";
      };
      authentication = lib.mkForce ''
        local all all peer
        host ${database} ${database} samenet trust
        host ${database} postgres samenet trust
        host replication ${replicator} samenet trust
      '';
    };
  };
  writerNode = {
    imports = [ postgresNode ];
    services.postgresql = provisionDatabase // {
      initialScript = pkgs.writeText "hydra-gateway-replication.sql" ''
        CREATE ROLE ${replicator} WITH REPLICATION LOGIN;
      '';
    };
  };
  standbyNode = {
    imports = [ postgresNode ];
    services.postgresql.settings.recovery_target_timeline = "current";
    systemd.targets.postgresql.wantedBy = lib.mkForce [ ];
  };
  test = (import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest;
  runTest = spec: test (spec // lib.optionalAttrs namedChild { testScript = childScript; });
in
runTest {
  inherit name;

  nodes = {
    machine = { nodes, ... }: {
      imports = [
        gatewayProxy
        (executionNode 3072)
      ];
      networking.firewall.allowedTCPPorts =
        lib.optionals peerController [
          5432
          20060
          20070
        ]
        ++ lib.optionals routedController [
          20060
          20070
        ]
        ++ lib.optional (planned && peerController) 20081;
      services.postgresql = lib.mkIf (!routed) (
        provisionDatabase
        // {
          enable = true;
          enableTCPIP = peerController;
          package = postgres;
          authentication = lib.mkForce ''
            local ${if namedChild then lib.concatStringsSep "," childDatabases else database} ${database} trust
            local all all peer
            ${lib.optionalString peerController "host ${database} ${database} samenet trust"}
          '';
        }
      );
      systemd = {
        tmpfiles.rules = [ "d ${state} 0700 root root -" ];
        globalEnvironment.TMPDIR = state;
      };
    };
  }
  // lib.optionalAttrs replaceExecution {
    successor = {
      imports = [ gatewayProxy ];
      virtualisation.memorySize = 1536;
      boot.kernel.sysctl."vm.overcommit_memory" = 1;
    };
    execution = {
      imports = [ (executionNode 2304) ];
      networking.firewall.interfaces.eth1.allowedTCPPorts = [ 20070 ] ++ lib.optional (!split) 20060;
    };
  }
  // lib.optionalAttrs split {
    producer = {
      imports = [ (executionNode 1536) ];
      networking.firewall.interfaces.eth1.allowedTCPPorts = [ 20060 ];
    };
    spare = {
      virtualisation.writableStoreUseTmpfs = lib.mkIf builderReboot false;
      imports = [ (executionNode (if roleLoss == "builder" then 2304 else 1536)) ];
      networking.firewall.interfaces.eth1.allowedTCPPorts = [
        (if roleLoss == "builder" then 20070 else 20060)
      ];
    };
  }
  // lib.optionalAttrs browser {
    frontend = frontendNode "frontend" "backup" 150;
  }
  // lib.optionalAttrs redundantBrowser {
    backup = frontendNode "backup" "frontend" 100;
  }
  // lib.optionalAttrs peerController {
    peer.virtualisation.memorySize = 1024;
    # Lean reserves a 1 GiB virtual stack for a worker thread at startup.
    peer.boot.kernel.sysctl."vm.overcommit_memory" = 1;
  }
  // lib.optionalAttrs routedController {
    reconciler = {
      imports = [ ../nixos-modules/reconciler.nix ];
      services.hydra-reconciler = {
        enable = true;
        package = leanPrograms.hydra-web-gateway;
        configFile = "/run/remote-controller.json";
        user = "root";
        startAtBoot = false;
      };
      # Preserve the one launched process up to the charged host cut.
      systemd.services.hydra-reconciler.serviceConfig.Restart = "no";
      virtualisation = {
        memorySize = 1024;
        additionalPaths = [
          (service null)
          postgres
        ];
      };
      boot.kernel.sysctl."vm.overcommit_memory" = 1;
    };
  }
  // lib.optionalAttrs routed {
    primary = writerNode;
    replica = standbyNode;
  }
  // lib.optionalAttrs externalRoute {
    routes = if managedRoute then ({ nodes, ... }: (routeRoles nodes).primary) else writerNode;
    routesreplica = if managedRoute then ({ nodes, ... }: (routeRoles nodes).standby) else standbyNode;
  };

  testScript =
    { nodes, ... }:
    ''
      import shlex
      from datetime import timedelta

    ''
    + (
      if routed then
        ''
          ${
            if replaceExecution then
              "for guest in (machine, frontend, backup, primary, replica, routes, routesreplica):\n    guest.start()"
            else
              "start_all()"
          }
          timeout = timedelta(seconds=45)
          pg = "${postgres}/bin"
          as_postgres = ["${pkgs.util-linux}/bin/runuser", "-u", "postgres", "--"]
          def sql(statement, database="postgres"):
              return shlex.join([
                  *as_postgres, f"{pg}/psql", "--no-psqlrc", "--quiet", "--tuples-only",
                  "--no-align", "--set=ON_ERROR_STOP=1", f"--dbname={database}", "--command", statement,
              ])

          def replicate(primary, replica, host, data):
              primary.wait_for_unit("postgresql-setup.service")
              replica.wait_until_succeeds(f"{pg}/pg_isready --host={host} --timeout=2", timeout=timeout)
              replica.succeed(shlex.join([
                  "${pkgs.coreutils}/bin/install", "-d", "-o", "postgres", "-g", "postgres", "-m", "0700", data,
              ]))
              replica.succeed(shlex.join([
                  *as_postgres, f"{pg}/pg_basebackup", "--pgdata", data, "--wal-method=stream",
                  "--checkpoint=fast", "--write-recovery-conf", "--no-password", "--dbname",
                  f"host={host} user=${replicator} application_name=gateway_standby connect_timeout=5",
              ]), timeout=timeout)
              replica.succeed("systemctl start postgresql.target", timeout=timeout)
              replica.wait_for_unit("postgresql-setup.service", timeout=timeout)
              primary.succeed(sql("ALTER SYSTEM SET synchronous_standby_names = 'FIRST 1 (gateway_standby)'"), timeout=timeout)
              assert primary.succeed(sql("SELECT pg_reload_conf()"), timeout=timeout).strip() == "t"
              sync = sql("SELECT EXISTS (SELECT 1 FROM pg_stat_replication "
                         "WHERE application_name = 'gateway_standby' AND state = 'streaming' AND sync_state = 'sync')")
              primary.wait_until_succeeds(f'test "$({sync})" = t', timeout=timeout)

          replicate(primary, replica, "primary", "${nodes.replica.services.postgresql.dataDir}")
          ${lib.optionalString managedRoute ''
            route_ip = "${nodes.routes.networking.primaryIPAddress}"
            standby_ip = "${nodes.routesreplica.networking.primaryIPAddress}"
            ${builtins.readFile ../examples/nixos-ha/routed/authority.py}
            route_identity, initial_route_boot = start_route_pair()
          ''}
          ${lib.optionalString (externalRoute && !managedRoute) ''
            replicate(routes, routesreplica, "routes", "${nodes.routesreplica.services.postgresql.dataDir}")
          ''}
        ''
      else
        ''
          machine.start()
          machine.wait_for_unit("postgresql-setup.service")
        ''
    )
    + ''
      machine.wait_for_unit("systemd-tmpfiles-setup.service")
      machine.wait_for_unit("nix-daemon.socket")
      ${lib.optionalString replaceExecution ''
        machine.succeed("ip addr add ${executionIP}/32 dev eth1")
        ${lib.optionalString split ''machine.succeed("ip addr add ${evaluatorIP}/32 dev eth1")''}
      ''}
      fixture = shlex.join([
          "${pkgs.coreutils}/bin/env", "TMPDIR=${state}",
          ${lib.optionalString browser ''
            "HYDRA_FIXTURE_BROWSER=http://${browserAddress nodes}:3003",
            "PYTHONPATH=${browserFiles}",
            ${lib.optionalString replaceExecution ''"HYDRA_FIXTURE_EXECUTION_IP=${executionIP}",''}
            ${lib.optionalString split ''
              "HYDRA_FIXTURE_EVALUATOR_IP=${evaluatorIP}",
              "HYDRA_FIXTURE_ROLE_LOSS=${roleLoss}",
            ''}
          ''}
          ${lib.optionalString managedRoute ''
            "HYDRA_FIXTURE_ROUTE_GRANTS=${pkgs.writeText "route-reader.sql" (routeRoles nodes).readerGrants}",
          ''}
          ${lib.optionalString controllerLoss ''"HYDRA_FIXTURE_CONTROLLER_LOSS=1",''}
          ${lib.optionalString routedController ''"HYDRA_FIXTURE_ROUTED_HEADLESS_HOST=${nodes.machine.networking.primaryIPAddress}",''}
          ${lib.optionalString peerController ''"HYDRA_FIXTURE_HEADLESS_HOST=${nodes.machine.networking.primaryIPAddress}",''}
          ${lib.optionalString (planned && evidenced) ''"HYDRA_FIXTURE_HEADLESS_HOST=127.0.0.1",''}
          ${lib.optionalString planned ''
            "HYDRA_FIXTURE_SCHEDULER=${pkgs.lib.getExe leanPrograms.hydra-scheduler}",
            "HYDRA_FIXTURE_ORACLE=${plannerOracle}",
          ''}
          ${lib.optionalString evidenced ''"HYDRA_FIXTURE_POSTGRES_EVIDENCE=1", "PYTHONPATH=${workerControl}",''}
          "${python}/bin/python3", "${driver}",
          "${pkgs.lib.getExe leanPrograms.hydra-web-gateway}", "${pkgs.lib.getExe leanPrograms.hydra-lean-evaluator}",
          "${pkgs.lib.getExe leanPrograms.hydra-worker}", "${pkgs.lib.getExe iets}",
          "${postgres}/bin/psql", "${pkgs.sqlite.bin}/bin/sqlite3",
          "${pkgs.nix}/bin/nix", "${pkgs.nix}/bin/nix-store", "${pkgs.bash}/bin/bash",
          "${pkgs.coreutils}", "${pkgs.systemd}/bin/systemd-run", "${pkgs.systemd}/bin/systemctl",
          "${system}", "${service nodes}",
          ${lib.optionalString routed ''"${pkgs.lib.getExe leanPrograms.hydra-postgres-promote}",''}
          ${lib.optionalString beforeDetachedRead ''"before-detached-read",''}
          ${lib.optionalString externalRoute ''"external-route-authority",''}
      ])
    ''
    + (
      if peerController then
        ''
          peer.start()
          peer.wait_for_unit("multi-user.target")
          unit = "hydra-reconciliation-case.service"
          controller = "hydra-peer.service"
          machine.succeed(f"systemd-run --unit={unit} --remain-after-exit {fixture}")
          try:
              machine.wait_until_succeeds("test -f ${state}/start-peer", timeout=timedelta(seconds=140))
              config = machine.succeed("cat ${state}/${if planned then "controller" else "gateway"}.json")
              peer.succeed(f"printf %s {shlex.quote(config)} > /run/peer.json")
              peer.succeed("test ! -e ${state}/jobs.nix && test ! -e ${state}/trace-iets")
              peer.succeed(f"systemd-run --unit={controller} ${pkgs.lib.getExe leanPrograms.hydra-web-gateway} --reconcile /run/peer.json")
              machine.wait_until_succeeds(f"test x$(systemctl show --property=SubState --value {unit}) = xexited",
                                          timeout=timedelta(seconds=180))
              machine.succeed(f"test x$(systemctl show --property=Result --value {unit}) = xsuccess")
              peer.succeed(f"systemctl is-active {controller}")
          finally:
              print(machine.succeed(f"journalctl -u {unit} --no-pager"))
              print(peer.succeed(f"journalctl -u {controller} --no-pager"))
        ''
      else if externalRoute then
        ''
          ${lib.optionalString browser ''
            ${builtins.readFile ../examples/nixos-ha/browser/wait_for_frontend.py}
            wait_for_frontend(frontend${lib.optionalString redundantBrowser '', "${nodes.frontend.services.keepalived.vrrpScripts.web.script}"''})
            machine.wait_for_unit("haproxy.service")
          ''}
          ${lib.optionalString redundantBrowser ''
            owns = "ip -4 addr show dev eth1 | grep -F 'inet ${browserAddress nodes}/32 '"
            posted = ("journalctl -u haproxy.service -o cat --no-pager "
                      "| grep -Fx 'status=303 method=POST path=/jobset/fixed-writer/managed'")
            wait_for_frontend(backup, "${nodes.backup.services.keepalived.vrrpScripts.web.script}")
            frontend.wait_until_succeeds(owns, timeout=timeout)
            backup.wait_until_fails(owns, timeout=timeout)
          ''}
          routes.wait_for_unit("postgresql-setup.service")
          unit = "hydra-external-route-case.service"
          machine.succeed(f"systemd-run --unit={unit} --remain-after-exit {fixture}")
          ${lib.optionalString routedController ''
            # A detached listener can record a trigger before either controller starts.
            reconciler.wait_for_unit("multi-user.target")
            remote_unit = "hydra-reconciler.service"
            reconciler.succeed(f"test $(systemctl show -P ActiveState {remote_unit}) = inactive")
            machine.wait_until_succeeds("test -f ${state}/start-controller-ready", timeout=timedelta(seconds=100))
            config = machine.succeed("cat ${state}/remote-controller.json")
            reconciler.succeed(f"printf %s {shlex.quote(config)} > /run/remote-controller.json")
            reconciler.succeed("test ! -e ${state}/jobs.nix && test ! -e ${state}/trace-iets")
            reconciler.succeed(f"systemctl start {remote_unit}")
            try:
                reconciler.wait_for_unit(remote_unit, timeout=timeout)
                reconciler.wait_until_succeeds(
                    f"journalctl -u {remote_unit} -o cat --no-pager | grep -Fx 'Hydra reconciliation started'",
                    timeout=timeout,
                )
                machine.succeed("touch ${state}/start-controller-done")
                machine.wait_until_succeeds("test -f ${state}/crash-controller-ready", timeout=timedelta(seconds=90))
                reconciler.succeed(f"systemctl is-active {remote_unit}")
            finally:
                print(reconciler.succeed(f"journalctl --no-pager -u {remote_unit}"))
            ${lib.optionalString controllerLoss (
              builtins.readFile ../examples/nixos-ha/routed/controller_loss.py
            )}
            reconciler.crash()
            machine.succeed("touch ${state}/crash-controller-done")
          ''}
        ''
        + afterControllerCut ''
          def route_sql(statement):
              return sql(statement, "${if managedRoute then "hydra_route" else database}")

          def await_route(statement):
              routesreplica.wait_until_succeeds(f'test "$({route_sql(statement)})" = t', timeout=timeout)

          # Lose the route authority at complementary cuts. With evidence the
          # data writer is already down. Without it data replay stays paused.
          ${
            if evidenced then
              ''
                machine.wait_until_succeeds("test -f ${state}/crash-old-writer-ready", timeout=timedelta(seconds=100))
                primary.crash()
                await_route("SELECT (SELECT receipt IS NULL FROM hydra_promotion_route.operations)")
              ''
            else
              ''
                machine.wait_until_succeeds("test -f ${state}/pause-route-ready", timeout=timedelta(seconds=100))
                ${lib.optionalString redundantBrowser ''
                  # The first gateway has stopped with a real builder still charged.
                  frontend.wait_until_succeeds(posted, timeout=timeout)
                  frontend.succeed(owns)
                  backup.fail(owns)
                  frontend.crash()
                  backup.wait_until_succeeds(owns, timeout=timeout)
                ''}
                await_route("SELECT (SELECT pending_operation IS NULL FROM hydra_promotion_route.routes) "
                            "AND NOT EXISTS (SELECT FROM hydra_promotion_route.operations)")
              ''
          }
          routesreplica.succeed(route_sql("SELECT pg_wal_replay_pause()"))
          await_route("SELECT pg_get_wal_replay_pause_state() = 'paused'")
          machine.succeed("touch ${state}/${if evidenced then "crash-old-writer" else "pause-route"}-done")
          machine.wait_until_succeeds("test -f ${state}/crash-old-route-ready", timeout=timeout)
          identity = routes.succeed(route_sql("SELECT system_identifier FROM pg_control_system()")).strip()
          cutoff = routes.succeed(route_sql("SELECT pg_current_wal_flush_lsn()")).strip()
          await_route(f"SELECT pg_last_wal_receive_lsn() >= '{cutoff}' AND pg_last_wal_replay_lsn() < '{cutoff}'")
          ${
            if managedRoute then
              ''
                pending_before_cut = before_route_cut(identity, cutoff)
              ''
            else
              ''
                routes.crash()
                # Quiescent route ledger, pinned direct standby and known old-host
                # shutdown. A libpq host list alone cannot establish exclusion.
                promote = route_sql(f"""
                    SELECT CASE WHEN pg_is_in_recovery()
                        AND (SELECT system_identifier FROM pg_control_system()) = {identity}
                        AND (SELECT timeline_id FROM pg_control_checkpoint()) = 1
                        AND current_setting('recovery_target_timeline') = 'current'
                        AND pg_last_wal_replay_lsn() >= '{cutoff}'
                      THEN pg_promote(true, 30) ELSE false END
                """)
                assert routesreplica.succeed(promote, timeout=timeout).strip() == "f"
              ''
          }
          routesreplica.succeed(route_sql("SELECT pg_wal_replay_resume()"))
          await_route(f"SELECT pg_last_wal_replay_lsn() >= '{cutoff}' AND pg_is_in_recovery()")
          machine.succeed("touch ${state}/crash-old-route-done")
          machine.wait_until_succeeds("test -f ${state}/promote-route-ready", timeout=timeout)
          ${
            if managedRoute then
              ''
                promote_route(identity, cutoff)
              ''
            else
              ''
                assert routesreplica.succeed(promote, timeout=timeout).strip() == "t"
              ''
          }
          await_route("SELECT NOT pg_is_in_recovery()")
          machine.succeed("touch ${state}/promote-route-done")
          ${lib.optionalString (!evidenced) ''
            machine.wait_until_succeeds("test -f ${state}/crash-old-writer-ready", timeout=timedelta(seconds=100))
            primary.crash()
            machine.succeed("touch ${state}/crash-old-writer-done")
            machine.wait_until_succeeds("test -f ${state}/reboot-candidate-ready", timeout=timeout)
            # The old data and route primaries are both down. Recover the
            # existing standby disk without taking a new base backup.
            boot = replica.succeed("cat /proc/sys/kernel/random/boot_id")
            replica.crash()
            replica.start()
            assert replica.succeed("cat /proc/sys/kernel/random/boot_id") != boot
            replica.succeed("test -f ${nodes.replica.services.postgresql.dataDir}/standby.signal")
            replica.succeed("systemctl start postgresql.target", timeout=timeout)
            recovery = sql("SELECT pg_is_in_recovery()", "${database}")
            replica.wait_until_succeeds(f'test "$({recovery})" = t', timeout=timeout)
            machine.succeed("touch ${state}/reboot-candidate-done")
          ''}
          ${lib.optionalString managedRoute ''
            machine.wait_until_succeeds("test -f ${state}/restart-old-route-ready", timeout=timedelta(seconds=100))
            restart_old_route("${nodes.routes.services.postgresql.dataDir}")
            machine.succeed("touch ${state}/restart-old-route-done")
          ''}
          # Finish and verify settlement on the promoted writer before the old host returns.
          machine.wait_until_succeeds("test -f ${state}/restart-old-writer-ready", timeout=timedelta(seconds=240))
          primary.start()
          primary.wait_for_unit("postgresql.service")
          machine.succeed("touch ${state}/restart-old-writer-done")
          machine.wait_until_succeeds(f"test x$(systemctl show --property=SubState --value {unit}) = xexited",
                                      timeout=timedelta(seconds=40))
          machine.succeed(f"test x$(systemctl show --property=Result --value {unit}) = xsuccess")
          ${lib.optionalString browser ''machine.succeed("test -f ${state}/browser-replayed")''}
          ${lib.optionalString routedController ''machine.succeed("test -f ${state}/replacement-settled")''}
          ${lib.optionalString redundantBrowser ''
            backup.succeed(owns, posted)
          ''}
          ${lib.optionalString replaceExecution ''
            old_ip = "${nodes.machine.networking.primaryIPAddress}"
            execution_ip = "${executionIP}"
            evaluator_ip = "${evaluatorIP}"
            role_loss = "${if split then roleLoss else ""}"
            builder_reboot = ${if builderReboot then "True" else "False"}
            evaluator_guest = ${if split then "producer" else "execution"}
            spare_guest = ${if split then "spare" else "execution"}
            sqlite = "${pkgs.sqlite.bin}/bin/sqlite3"
            detached = "${python}/bin/python3 ${../examples/nixos-ha/routed/DetachedBuilder.py}"
            browser_ip = "${browserAddress nodes}"
            state = "${state}"
            nix_store = "${pkgs.nix}/bin/nix-store"
            gateway = "${lib.getExe leanPrograms.hydra-web-gateway}"
            worker = "${lib.getExe leanPrograms.hydra-worker}"
            evaluator = "${lib.getExe leanPrograms.hydra-lean-evaluator}"
            verify = ("${python}/bin/python3 ${browserFiles}/Replacement.py "
                      "http://${browserAddress nodes}:3003 ${postgres}/bin/psql ${service nodes}")
            driver_path = "${builtins.dirOf driver}"
            arping = "${pkgs.iputils}/bin/arping"
            ${builtins.readFile ../examples/nixos-ha/routed/replace_execution.py}
          ''}
        ''
      else
        ''
          machine.succeed(fixture, timeout=timedelta(seconds=${if beforeDetachedRead then "310" else "220"}))
        ''
    );
}
