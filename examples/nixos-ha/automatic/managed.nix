# A protected LAN of dedicated hosts. Only the database roles from the
# automatic registry deployment are used here. Browser and worker roles
# reach the same elected writer through their own loopback proxies.
{
  hydra,
  db1,
  db2,
  db3,
  first,
  second,
  evaluator,
  worker,
  caller,
  virtualIP,
  interface,
  environmentFiles,
  jobs,
  project,
  cache,
  routerId ? 64,
  startAtBoot ? true,
  logRequests ? false,
  state ? "/var/lib/hydra-managed",
  journalAuthorityFile ? "${state}/journal-authority",
  cacheSecretKeyFile ? "${state}/cache.key",
}:
let
  octet = "(0|[1-9][0-9]?|1[0-9]{2}|2[0-4][0-9]|25[0-5])";
  # Pass only runtime paths to systemd. Keep both inputs separate from
  # each other and from the files replaced during startup.
  credentialPath =
    path:
    builtins.isString path
    && !builtins.hasContext path
    && builtins.match "(/[a-zA-Z0-9._+-]+)+" path != null
    && builtins.match ".*/[.][.]?(/.*)?" path == null
    && builtins.match "/nix/store(/.*)?" path == null
    && builtins.match "${state}/(gateway|reconciler|evaluator)[.]json([.]new)?" path == null;
  members = { inherit db1 db2 db3; };
  databases = import ./. (
    members
    // {
      inherit
        hydra
        first
        second
        virtualIP
        interface
        environmentFiles
        ;
      extraClients = [
        worker
        evaluator
      ];
      authority = "managed";
    }
  );
  role =
    kind:
    {
      pkgs,
      lib,
      utils,
      ...
    }:
    let
      packages = hydra.packages.${pkgs.stdenv.hostPlatform.system};
      programs = packages.hydra-lean-runtime.components;
      profiles = import ./managed-profile.nix {
        inherit
          hydra
          pkgs
          jobs
          project
          evaluator
          worker
          state
          cache
          ;
      };
      coordinator = kind == "first" || kind == "second";
      producer = kind == "evaluator";
      firstHost = kind == "first";
      credential = "journal-authority:${journalAuthorityFile}";
      # Fail closed on a missing or malformed identity. Never provision on boot.
      prepare = name: template: field: ''
        set -eu
        umask 077
        if ! ${pkgs.jq}/bin/jq -e --rawfile pin "$CREDENTIALS_DIRECTORY/journal-authority" '
          ($pin | rtrimstr("\n")) as $id |
          if ($id | test("\\Ahydra-journal-v1:[0-9a-f]{64}\\z")) then
            ${field} = $id
          else error("invalid journal identity") end
        ' ${template} > ${state}/${name}.json.new; then
          rm -f ${state}/${name}.json.new
          exit 1
        fi
        mv -f ${state}/${name}.json.new ${state}/${name}.json
      '';
      gateway = pkgs.writeText "managed-gateway.json" (builtins.toJSON profiles.gateway);
      gatewaySetup = name: prepare name gateway ".remote.evaluator.authority";
      service = args: {
        wantedBy = lib.optional startAtBoot "multi-user.target";
        wants = [ "network-online.target" ];
        after = [
          "network-online.target"
          "haproxy.service"
          "nix-daemon.socket"
        ];
        path = [ pkgs.gzip ];
        serviceConfig = {
          Type = "exec";
          UMask = "0077";
          ExecStart = utils.escapeSystemdExecArgs args;
          LoadCredential = lib.mkIf (coordinator || producer) credential;
          Restart = lib.mkDefault "on-failure";
          RestartSec = "5s";
        };
      };
    in
    {
      imports = lib.optionals coordinator [
        ../../../nixos-modules/reconciler.nix
        (import ../browser/frontend.nix {
          inherit
            lib
            pkgs
            virtualIP
            caller
            interface
            logRequests
            ;
          server = packages.hydra-gateway-server;
          gateway = "http://127.0.0.1:18090";
          election = {
            inherit routerId;
            local = if firstHost then first else second;
            peer = if firstHost then second else first;
            priority = if firstHost then 150 else 100;
          };
          probePath = "/static/css/hydra.css";
          probeGateway = true;
        })
      ];
      config = lib.mkMerge [
        {
          nix.settings.experimental-features = [ "nix-command" ];
          assertions = [
            {
              assertion = builtins.match "${octet}[.]${octet}[.]${octet}[.]${octet}" caller != null;
              message = "Authorize a single trusted IPv4 browser caller.";
            }
            {
              assertion = builtins.match "/var/lib/[a-zA-Z0-9_-]+" state != null;
              message = "Use a private /var/lib subdirectory for each managed host.";
            }
          ];
          systemd.tmpfiles.rules = [
            "d ${state} 0700 root root -"
          ]
          ++ lib.optional producer "d ${state}/capture 0700 root root -";
          environment.etc."hydra-managed/writer.conf".text = ''
            [writer]
            host=127.0.0.1
            dbname=hydra_registry
            user=hydra_registry
            connect_timeout=5
            target_session_attrs=read-write
          '';
          services.haproxy = {
            enable = true;
            config = lib.mkMerge [
              (lib.mkIf (!coordinator) ''
                defaults
                  mode tcp
                  timeout connect 2s
                  timeout client 30s
                  timeout server 30s
              '')
              (import ./writer-proxy.nix { inherit lib members; })
            ];
          };
        }
        (lib.optionalAttrs coordinator {
          services.hydra-reconciler = {
            enable = true;
            inherit startAtBoot;
            package = programs.hydra-web-gateway;
            configFile = "${state}/reconciler.json";
            user = "root";
          };
          systemd.services.hydra-reconciler = {
            after = [ "haproxy.service" ];
            serviceConfig.LoadCredential = credential;
            preStart = gatewaySetup "reconciler";
          };
          systemd.services.hydra-managed-gateway =
            (service [
              (lib.getExe programs.hydra-web-gateway)
              "${state}/gateway.json"
              "18090"
            ])
            // {
              preStart = gatewaySetup "gateway";
            };
        })
        (lib.optionalAttrs producer {
          environment.etc."hydra-managed/provision.json".text = builtins.toJSON profiles.evaluator;
          environment.systemPackages = [ programs.hydra-lean-evaluator ];
          networking.firewall.interfaces.${interface}.allowedTCPPorts = [
            20060
            5000
          ];
          services.nix-serve = {
            enable = true;
            package = pkgs.nix-serve-ng;
            secretKeyFile = cacheSecretKeyFile;
          };
          systemd.services.nix-serve.wantedBy = lib.mkIf (!startAtBoot) (lib.mkForce [ ]);
          systemd.services.hydra-managed-evaluator =
            (service [
              (lib.getExe programs.hydra-lean-evaluator)
              "--serve-postgres"
              "${state}/evaluator.json"
              "0.0.0.0:20060"
            ])
            // {
              preStart = prepare "evaluator" "/etc/hydra-managed/provision.json" ".prelaunchAuthority";
              environment.IETS_CACHE = "false";
            };
        })
        (lib.optionalAttrs (kind == "worker") {
          environment.etc."hydra-managed/worker.json".text = builtins.toJSON profiles.worker;
          environment.systemPackages = [ programs.hydra-worker ];
          networking.firewall.interfaces.${interface}.allowedTCPPorts = [ 20070 ];
          systemd.services.hydra-managed-worker = service [
            (lib.getExe programs.hydra-worker)
            "/etc/hydra-managed/worker.json"
            "0.0.0.0:20070"
          ];
        })
      ];
    };
in
assert credentialPath journalAuthorityFile && credentialPath cacheSecretKeyFile;
assert journalAuthorityFile != cacheSecretKeyFile;
{
  inherit (databases) db1 db2 db3;
  first = role "first";
  second = role "second";
  evaluator = role "evaluator";
  worker = role "worker";
}
