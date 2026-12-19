{
  system,
  nixpkgs,
  triggerRegistry,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  name = "hydra-envoy-ingress-recovery";
  unit = "hydra-envoy-registry";
  listenerState = "/run/${unit}";
  clientState = "/run/${name}";
  database = "hydra_envoy_ingress";
  authority = "shared-trigger-history";
  listenerPort = 50080;
  ingressPort = 50081;
  adminPort = 9901;
  registryEndpoint = host: "${host}:${toString listenerPort}";
  ingressEndpoint = "proxy:${toString ingressPort}";
  postgres = pkgs.postgresql;
  serviceFile = pkgs.writeText "hydra-envoy-registry-postgres.conf" ''
    [ingress]
    host=history
    dbname=${database}
    user=${database}
  '';
  cutAfterCommit = pkgs.writeShellScript "hydra-envoy-hold-committed-reply" ''
    set -eu
    output=$(${postgres}/bin/psql "$@")
    case "$output" in
      accepted:*)
        printf '%s\n' "$output" > ${listenerState}/committed
        exec ${pkgs.coreutils}/bin/sleep 120
        ;;
    esac
    printf '%s\n' "$output"
  '';
  listener = executable: {
    virtualisation.memorySize = 768;
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    networking.firewall.allowedTCPPorts = [ listenerPort ];
    systemd.services.${unit}.serviceConfig = {
      DynamicUser = true;
      LimitCORE = 0;
      RuntimeDirectory = unit;
      Type = "exec";
      ExecStart =
        let
          config = pkgs.writeText "hydra-envoy-registry.json" (
            builtins.toJSON {
              inherit authority executable;
              backend = "postgres";
              postgres = {
                service = "ingress";
                inherit serviceFile;
              };
            }
          );
        in
        "${lib.getExe triggerRegistry} ${config} ${registryEndpoint "0.0.0.0"}";
    };
  };
  runtime = pkgs.python3.withPackages (python: [
    python.grpcio
    python.protobuf
  ]);
  generator = pkgs.python3.withPackages (python: [ python.grpcio-tools ]);
  clientSource =
    pkgs.runCommand "hydra-native-ingress-client" { nativeBuildInputs = [ generator ]; }
      ''
        mkdir -p "$out"
        cp ${../packages/control/registry/implementations/grpc/HydraRegistryRpc/JobsetRunRegistry/registry.proto} registry.proto
        python -m grpc_tools.protoc --proto_path=. --python_out="$out" --grpc_python_out="$out" registry.proto
        cp ${./native-ingress-recovery.py} "$out/fixture.py"
      '';
  client = "${runtime}/bin/python ${clientSource}/fixture.py";

  socketAddress = address: port: {
    socket_address = {
      inherit address;
      port_value = port;
    };
  };
  endpoint = priority: host: {
    inherit priority;
    lb_endpoints = [ { endpoint.address = socketAddress host listenerPort; } ];
  };
  envoySettings = nodes: {
    admin.address = socketAddress "127.0.0.1" adminPort;
    static_resources = {
      listeners = [
        {
          name = "registry_ingress";
          address = socketAddress "0.0.0.0" ingressPort;
          filter_chains = [
            {
              filters = [
                {
                  name = "envoy.filters.network.http_connection_manager";
                  typed_config = {
                    "@type" =
                      "type.googleapis.com/envoy.extensions.filters.network.http_connection_manager.v3.HttpConnectionManager";
                    stat_prefix = "trigger_ingress";
                    codec_type = "HTTP2";
                    access_log = [
                      {
                        name = "envoy.access_loggers.stdout";
                        typed_config = {
                          "@type" = "type.googleapis.com/envoy.extensions.access_loggers.stream.v3.StdoutAccessLog";
                          log_format.text_format_source.inline_string = "hydra-ingress %REQ(:PATH)% %UPSTREAM_HOST%\n";
                        };
                      }
                    ];
                    route_config = {
                      name = "registry_routes";
                      virtual_hosts = [
                        {
                          name = "registry";
                          domains = [ "*" ];
                          routes =
                            map
                              (prefix: {
                                match = {
                                  inherit prefix;
                                  grpc = { };
                                };
                                route = {
                                  cluster = "registry";
                                  timeout = "30s";
                                };
                              })
                              [
                                "/hydra.registry.v1.JobsetRunRegistry/"
                                "/grpc.health.v1.Health/"
                              ];
                        }
                      ];
                    };
                    http_filters = [
                      {
                        name = "envoy.filters.http.router";
                        typed_config."@type" = "type.googleapis.com/envoy.extensions.filters.http.router.v3.Router";
                      }
                    ];
                  };
                }
              ];
            }
          ];
        }
      ];
      clusters = [
        {
          name = "registry";
          type = "STATIC";
          connect_timeout = "1s";
          common_lb_config.healthy_panic_threshold.value = 0;
          load_assignment = {
            cluster_name = "registry";
            endpoints = [
              (endpoint 0 nodes.initial.networking.primaryIPAddress)
              (endpoint 1 nodes.replacement.networking.primaryIPAddress)
            ];
          };
          typed_extension_protocol_options."envoy.extensions.upstreams.http.v3.HttpProtocolOptions" = {
            "@type" = "type.googleapis.com/envoy.extensions.upstreams.http.v3.HttpProtocolOptions";
            explicit_http_config.http2_protocol_options = { };
          };
          health_checks = [
            {
              timeout = "1s";
              interval = "0.25s";
              no_traffic_interval = "0.25s";
              healthy_threshold = 1;
              unhealthy_threshold = 1;
              grpc_health_check = { };
            }
          ];
        }
      ];
    };
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;

  nodes = {
    initial = listener cutAfterCommit;
    replacement = listener null;
    proxy = { nodes, ... }: {
      virtualisation.memorySize = 1024;
      networking.firewall.allowedTCPPorts = [ ingressPort ];
      services.envoy = {
        enable = true;
        package = pkgs.envoy-bin;
        settings = envoySettings nodes;
      };
    };
    history = {
      virtualisation.memorySize = 1024;
      networking.firewall.allowedTCPPorts = [ 5432 ];
      services.postgresql = {
        enable = true;
        enableTCPIP = true;
        package = postgres;
        ensureDatabases = [ database ];
        ensureUsers = [
          {
            name = database;
            ensureDBOwnership = true;
          }
        ];
        authentication = lib.mkForce ''
          local all all peer
          host ${database} ${database} samenet trust
        '';
      };
      systemd.tmpfiles.rules = [ "d ${clientState} 0700 root root -" ];
    };
  };

  testScript = { nodes, ... }: ''
    import json
    import shlex
    from datetime import timedelta

    timeout = timedelta(seconds=40)
    ingress = "${ingressEndpoint}"
    preferred = "${registryEndpoint nodes.initial.networking.primaryIPAddress}"
    state = "${clientState}"
    client = "${client}"
    health = "${lib.getExe pkgs.grpc-health-probe} -addr=" + ingress
    jq = "${lib.getExe pkgs.jq}"
    stat = "cluster.registry.membership_healthy"
    stats = "${lib.getExe pkgs.curl} -fsS 'http://127.0.0.1:${toString adminPort}/stats?format=json&filter=" + stat + "'"
    lookup_hosts = "journalctl --no-pager -u envoy.service -o cat | " + shlex.join([
        jq, "-R", 'select(startswith("hydra-ingress /hydra.registry.v1.JobsetRunRegistry/Lookup ")) '
        '| split(" ") | last',
    ])

    def healthy_backends(count):
        match = f'.stats[] | select(.name == "{stat}") | .value == {count}'
        proxy.wait_until_succeeds(stats + " | " + shlex.join([jq, "-e", match]), timeout=timeout)

    def selected_lookup(ordinal, upstream):
        match = f'length > {ordinal} and .[{ordinal}] == {json.dumps(upstream)}'
        proxy.wait_until_succeeds(lookup_hosts + " | " + shlex.join([jq, "-se", match]), timeout=timeout)

    start_all()
    history.wait_for_unit("postgresql-setup.service", timeout=timeout)
    proxy.wait_for_unit("envoy.service", timeout=timeout)
    initial.succeed("systemctl start ${unit}.service")
    healthy_backends(1)
    history.wait_until_succeeds(health, timeout=timeout)

    replacement.succeed("systemctl start ${unit}.service")
    healthy_backends(2)
    history.succeed(f"{client} ready {ingress} {state}", timeout=timeout)
    selected_lookup(0, preferred)

    # Arm the cut with only the verified preferred listener able to accept this Register.
    replacement.succeed("systemctl stop ${unit}.service")
    healthy_backends(1)
    history.wait_until_succeeds(health, timeout=timeout)
    history.succeed(f"{client} ready {ingress} {state}", timeout=timeout)
    selected_lookup(1, preferred)

    with subtest("an accepted registration survives loss of the selected listener guest"):
        history.succeed(f"systemd-run --unit=${name}-client {client} exercise {ingress} {state}")
        try:
            initial.wait_until_succeeds("test -s ${listenerState}/committed", timeout=timeout)
            replacement.succeed("systemctl start ${unit}.service")
            history.wait_until_succeeds(
                f"{client} observe ${registryEndpoint "replacement"} {state}/original", timeout=timeout,
            )
            history.fail(f"test -e {state}/lost-reply")

            initial.crash()
            history.wait_until_succeeds(f"test -e {state}/lost-reply", timeout=timeout)
            healthy_backends(1)
            history.succeed(health)
            history.succeed(f"{client} observe {ingress} {state}/after-switch")
            history.succeed(f"cmp {state}/original {state}/after-switch")
            history.succeed(f"touch {state}/resume")
            history.wait_until_succeeds(f"test -e {state}/passed", timeout=timeout)
        finally:
            history.succeed("journalctl --no-pager -u ${name}-client")

    with subtest("the ingress reports temporary unavailability until a listener returns"):
        replacement.succeed("systemctl kill --signal=SIGKILL --kill-whom=all ${unit}.service")
        healthy_backends(0)
        history.fail(health)
        history.succeed(f"{client} unavailable {ingress} {state}")
        replacement.succeed("systemctl start ${unit}.service")
        healthy_backends(1)
        # The admin gauge can report a healthy listener before ingress routes to it.
        history.wait_until_succeeds(health, timeout=timeout)
        history.succeed(f"{client} observe {ingress} {state}/after-restart")
        history.succeed(f"cmp {state}/original {state}/after-restart")

    with subtest("the trigger record remains readable while the proxy process is stopped"):
        proxy.succeed("systemctl stop envoy.service")
        history.fail(health)
        history.succeed(f"{client} observe ${registryEndpoint "replacement"} {state}/during-proxy-stop")
        history.succeed(f"cmp {state}/original {state}/during-proxy-stop")
        proxy.succeed("systemctl start envoy.service")
        healthy_backends(1)
        history.succeed(health)
        history.succeed(f"{client} observe {ingress} {state}/after-proxy-restart")
        history.succeed(f"cmp {state}/original {state}/after-proxy-restart")
  '';
}
