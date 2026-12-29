# One provisioned grouped role per machine. The installer owns host identity,
# receipts and checkpoints; NixOS owns the lifecycle of their consumers.
{ flakePackages }:
{
  config,
  lib,
  pkgs,
  ...
}:
let
  inherit (lib) mkIf mkOption types;
  cfg = config.services.hydra-grouped-fleet;
  inherit (cfg)
    endpoints
    lanes
    packages
    role
    staging
    ;
  control = role == "control";
  worker = role == "worker";
  evaluator = role == "evaluator";
  dir = "/run/hydra-fleet";
  target = "hydra-fleet.target";
  configUnit = "hydra-fleet-config.service";
  installer = lib.getExe cfg.installer;
  validLane =
    if evaluator then cfg.lane != null && endpoints.evaluators ? ${cfg.lane} else cfg.lane == null;
  laneMessage = "Set services.hydra-grouped-fleet.lane to a physical evaluator endpoint key on evaluators only.";
  evaluatorPort =
    assert lib.assertMsg validLane laneMessage;
    toString endpoints.evaluators.${cfg.lane}.port;

  # Lane names occur verbatim in unit names, filenames and command lines.
  laneName = types.strMatching "[a-zA-Z0-9][a-zA-Z0-9_-]*";
  port = types.ints.between 1 65535;
  endpoint = types.submodule {
    options = {
      host = mkOption {
        type = types.nonEmptyStr;
        description = "Host bound in the deployment inventory.";
      };
      port = mkOption {
        type = port;
        description = "TCP listener port.";
      };
    };
  };
  services =
    if control then
      [
        "hydra-planner"
        "hydra-gateway"
        "hydra-scheduler"
      ]
      ++ map (lane: "hydra-reconcile-${lane}") lanes
    else
      [ (if worker then "hydra-worker" else "hydra-evaluator") ];
  clients = services ++ lib.optional control "hydra-host-group";

  # Starting the target does not imply that every process or listener is ready.
  ready = pkgs.writeShellApplication {
    name = "hydra-fleet-ready";
    runtimeInputs = [
      pkgs.coreutils
      pkgs.systemd
      pkgs.curl
      pkgs.jq
    ];
    text = ''
      for _ in {1..45}; do
        if ${lib.concatMapStringsSep " && " (unit: "systemctl is-active --quiet ${unit}") services} &&
          ${
            if control then
              "curl -fsS --max-time 2 http://localhost:8080/api/v1/ready | jq -e '.ready == true' >/dev/null"
            else
              "timeout 2 bash -c 'exec 3<>/dev/tcp/127.0.0.1/${evaluatorPort}' "
          }; then
          exit 0
        fi
        sleep 1
      done
      exit 1
    '';
  };
  once = exec: {
    Type = "oneshot";
    RemainAfterExit = true;
    ExecStart = exec;
  };
  depends = units: {
    requires = units;
    after = units;
  };
  unit = command: {
    # A spare's supervisor needs the child command, not its own merged ExecStart.
    _module.args.hydraCommand = command;
    after = [ "network-online.target" ];
    wants = [ "network-online.target" ];
    environment.LEAN_NUM_THREADS = "2";
    serviceConfig = {
      Type = "exec";
      User = "hydra-fleet";
      Group = "hydra-fleet";
      NoNewPrivileges = true;
      Restart = "on-failure";
      RestartSec = 3;
      ExecStart = command;
    };
  };
  service =
    command:
    lib.recursiveUpdate (unit command) {
      # Keep the root client's file private. Only the service mount namespace
      # sees its own 0400 copy at the same path used by the checked JSON.
      serviceConfig.BindReadOnlyPaths = [ "${dir}/private/pg.conf:${dir}/pg.conf" ];
    };
  controller =
    file: command:
    lib.recursiveUpdate (service command) {
      environment = {
        HOME = "/tmp";
        TMPDIR = "/tmp";
      };
      preStart = ''
        ${lib.getExe pkgs.jq} -se --arg expected ${dir}/pg.conf '
          length == 1 and ([.. | objects | select(has("serviceFile")) | .serviceFile]
            | length > 0 and all(. == $expected))
        ' ${dir}/${file} >/dev/null 2>&1 || {
          echo 'Expected all serviceFile paths to match the PostgreSQL mount' >&2
          exit 1
        }
      '';
      serviceConfig = {
        PrivateTmp = true;
        ProtectSystem = "strict";
        ProtectHome = true;
        ProtectKernelTunables = true;
        ProtectKernelModules = true;
        ProtectControlGroups = true;
        RestrictSUIDSGID = true;
        LockPersonality = true;
        UMask = "0077";
      };
    };
  # SIGTERM the poller, not an in-flight psql. Keep the normal deadline and
  # final SIGKILL for the entire group.
  poller =
    file: command:
    lib.recursiveUpdate (controller file "${command} ${dir}/${file}") {
      serviceConfig.KillMode = "mixed";
    };
  scheduler = lib.getExe packages.hydra-scheduler-postgres;
  planner = lib.getExe packages.hydra-scheduler-highs;
  gateway = lib.getExe packages.hydra-web-gateway-unwrapped;
  reconciler = lib.getExe packages.hydra-evaluation-reconciler-postgres;
in
{
  options.services.hydra-grouped-fleet = {
    enable = lib.mkEnableOption "a provisioned grouped Hydra host";
    role = mkOption {
      type = types.enum [
        "control"
        "evaluator"
        "worker"
      ];
      description = "Installation role of this machine.";
    };
    lane = mkOption {
      type = types.nullOr laneName;
      default = null;
      description = "Physical journal slot of this evaluator; null on other roles.";
    };
    lanes = mkOption {
      type = types.nonEmptyListOf laneName;
      description = "Ordered source profiles, one reconciler per profile, not one per journal.";
    };
    endpoints = {
      planner = mkOption {
        type = endpoint;
        description = "Local planner endpoint; the listener binds IPv4 loopback.";
      };
      evaluators = mkOption {
        type = types.attrsOf endpoint;
        description = "Evaluator endpoints keyed by physical journal slot.";
      };
      workers = mkOption {
        type = types.attrsOf endpoint;
        description = "Worker routes from inventory. The installed worker JSON selects its slot.";
      };
    };
    staging = {
      port = mkOption {
        type = port;
        description = "Port on which controllers serve signed inputs.";
      };
      hosts = mkOption {
        type = types.nonEmptyListOf (types.strMatching "[a-zA-Z0-9][a-zA-Z0-9.-]*");
        description = "Control DNS names or IPv4 addresses for the worker's staging proxy.";
      };
      url = mkOption {
        type = types.addCheck (types.strMatching "http://127[.]0[.]0[.]1:[1-9][0-9]{0,4}") (
          url: lib.toIntBase10 (lib.removePrefix "http://127.0.0.1:" url) <= 65535
        );
        example = "http://127.0.0.1:18081";
        description = "Worker loopback listener, matching the advertised derivation cache URL.";
      };
    };
    packages = mkOption {
      type = types.lazyAttrsOf types.package;
      default = flakePackages.${pkgs.stdenv.hostPlatform.system};
      defaultText = lib.literalExpression "hydra.packages.\${pkgs.stdenv.hostPlatform.system}";
      description = "Hydra packages for this host, from the same revision as the installer.";
    };
    installer = mkOption {
      type = types.package;
      description = ''
        Host-bound hydra-fleet-install. Its `restore config` revalidates the
        installation snapshot and `autostart` checks the armed host identity
        before requesting hydra-fleet.target. Neither operation provisions a host.
      '';
    };
    prepareCredentials = mkOption {
      type = types.addCheck types.pathInStore (
        path: builtins.match "[a-zA-Z0-9_./+?=-]+" (toString path) != null
      );
      description = ''
        Executable store path, run as root to restore the host's credentials
        and prepare its inputs before `restore config`. Supply code only;
        passwords and signing keys must never enter the Nix store.
      '';
    };
  };

  config = mkIf cfg.enable {
    assertions = [
      {
        assertion = lib.allUnique lanes;
        message = "services.hydra-grouped-fleet.lanes must contain distinct source profiles.";
      }
      {
        assertion = validLane;
        message = laneMessage;
      }
      {
        assertion = lib.allUnique staging.hosts;
        message = "services.hydra-grouped-fleet.staging.hosts must contain distinct backends.";
      }
    ];

    users = mkIf (!worker) {
      groups.hydra-fleet = { };
      users.hydra-fleet = {
        isSystemUser = true;
        group = "hydra-fleet";
        home = "/var/lib/hydra-fleet";
        createHome = true;
      };
    };
    environment.systemPackages = lib.optional (!worker) ready;

    # Only signed inputs belong here, never their signing keys.
    services.nginx = mkIf control {
      enable = true;
      virtualHosts.staging = {
        listen = [
          {
            addr = "0.0.0.0";
            inherit (staging) port;
          }
        ];
        root = "/var/lib/staging";
        extraConfig = "access_log /var/log/nginx/staging.log combined;";
      };
    };
    # Route to healthy replicas. Only the pinned input keys authorize imports.
    services.haproxy = mkIf worker {
      enable = true;
      config = ''
        defaults
          mode http
          timeout connect 2s
          timeout client 60s
          timeout server 60s
        listen hydra-staging
          bind ${lib.removePrefix "http://" staging.url}
          option log-health-checks
          option httpchk GET /nix-cache-info
          http-check expect status 200
          default-server check inter 1s fall 2 rise 1
          ${lib.concatMapStringsSep "\n  " (
            name: "server ${name} ipv4@${name}:${toString staging.port}"
          ) staging.hosts}
      '';
    };

    systemd = {
      tmpfiles.rules = [ "d ${dir} 0755 root root -" ];
      targets.hydra-fleet = mkIf (!worker) (
        depends [ configUnit ]
        // {
          description = "Provisioned Hydra ${role}";
          wants = map (s: "${s}.service") services ++ lib.optional control "hydra-host-group.timer";
        }
      );
      timers.hydra-host-group = mkIf control {
        partOf = [ target ];
        timerConfig = {
          OnActiveSec = "1s";
          OnUnitInactiveSec = "10s";
          AccuracySec = "1s";
        };
      };
      services = lib.mkMerge [
        {
          hydra-fleet-credentials = depends [ "nix-daemon.socket" ] // {
            path = lib.optional (!worker) pkgs.nix;
            serviceConfig = once (toString cfg.prepareCredentials);
          };
          hydra-fleet-config = depends [ "hydra-fleet-credentials.service" ] // {
            serviceConfig = once "${installer} restore config";
          };
          hydra-fleet-autostart = mkIf (!worker) {
            wantedBy = [ "multi-user.target" ];
            unitConfig.ConditionPathExists = "/var/lib/hydra-fleet-install/armed/host";
            serviceConfig = once "${installer} autostart";
          };
        }
        (mkIf control (
          {
            hydra-planner = unit "${planner} 127.0.0.1:${toString endpoints.planner.port}";
            hydra-gateway = service "${gateway} ${dir}/gateway.json 8080";
            hydra-scheduler = poller "shared-schedule.json" "${scheduler} schedule-managed-warm-shared-group";
            hydra-host-group =
              lib.recursiveUpdate
                (controller "host-group.json" "${scheduler} reconcile-managed-host-group ${dir}/host-group.json --once")
                {
                  serviceConfig = {
                    Type = "oneshot";
                    Restart = "no";
                    TimeoutStartSec = "90s";
                  };
                };
          }
          // lib.listToAttrs (
            map (
              lane:
              lib.nameValuePair "hydra-reconcile-${lane}" (
                poller "reconcile-${lane}.json" "${reconciler} --poll-roster"
              )
            ) lanes
          )
        ))
        (mkIf evaluator {
          hydra-evaluator =
            lib.recursiveUpdate
              (service "${lib.getExe packages.hydra-evaluator-worker} --serve-postgres ${dir}/evaluator.json 0.0.0.0:${evaluatorPort}")
              {
                environment.IETS_NIX_FALLBACK = "never";
              };
        })
        (mkIf worker {
          # The manager creates systemd units; Nix builders run separately in
          # sandboxes. No boot activation or automatic re-admission on restart.
          hydra-worker = {
            after = [
              "network-online.target"
              "nix-daemon.socket"
              "haproxy.service"
            ];
            wants = [
              "network-online.target"
              "haproxy.service"
            ];
            serviceConfig = {
              Type = "exec";
              Restart = "no";
              UMask = "0077";
              EnvironmentFile = "${dir}/trust";
            };
            preStart = ''
              if ! test -e /var/lib/execution; then
                ${lib.getExe packages.hydra-managed-warm-executor} --init-managed-nix /var/lib/execution
              fi
            '';
            script = ''
              export HYDRA_WORKER_INSTANCE="$INVOCATION_ID"
              exec ${lib.getExe packages.hydra-managed-warm-worker-postgres} ${dir}/worker.json
            '';
          };
        })
        (lib.genAttrs clients (_: depends [ configUnit ]))
        # Retain the private route through the last database poll. After= alone
        # doesn't start an unused network provider.
        (lib.genAttrs clients (_: {
          after = map (iface: "network-addresses-${iface}.service") (
            builtins.attrNames config.networking.interfaces
          );
        }))
        # A local proxy restart must not stop or restart its clients. Workers
        # already have this ordering for their signed staging route.
        (mkIf (!worker && config.services.haproxy.enable) (
          lib.genAttrs (lib.remove "hydra-planner" clients) (_: {
            after = [ "haproxy.service" ];
            wants = [ "haproxy.service" ];
          })
        ))
        (mkIf control { hydra-scheduler = depends [ "hydra-planner.service" ]; })
        # A controller stop drains the pollers and timer but lets the running
        # one-shot finish. It does not drain evaluator producers.
        (mkIf control (
          lib.genAttrs services (_: {
            partOf = [ target ];
          })
        ))
      ];
    };
  };
}
