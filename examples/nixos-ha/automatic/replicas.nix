{
  hydra,
  writerLoss ? false,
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
  # Choose a transcript directory at invocation, before opening the session.
  # An in-flight pre-promotion command cannot supply a post-promotion witness.
  selectTrace = lib.optionalString writerLoss ''
    if test -d ${roles.state}/after-promotion; then
      file=${roles.state}/after-promotion/poll-$$
    fi
  '';
  # Only the deployed reconciler uses this client. Preserve stdout, stderr
  # and failures. A completed file witnesses psql returning successfully.
  trace = pkgs.writeShellScript "reconciler-psql" ''
    set -eu
    umask 077
    file=${roles.state}/poll-$$
    ${selectTrace}${roles.tools.psql} --log-file="$file" "$@"
    ${pkgs.coreutils}/bin/mv "$file" "$file.done"
  '';
  tools = roles.tools // {
    inherit jobs;
    services = toString services;
    trace = toString trace;
    client = "${pkgs.python3}/bin/python ${browser}";
  };
  driver = builtins.readFile ./replicas.py;
  # Keep the application-only script intact. Fail at evaluation if any
  # boundary in the shared scenario moves or becomes ambiguous.
  extend =
    anchor: replacement: source:
    assert lib.length (lib.splitString anchor source) == 2;
    builtins.replaceStrings [ anchor ] [ replacement ] source;
  combined = lib.pipe driver [
    # A hot standby can retain a checkpoint from the previous timeline.
    (extend "system_identifier, timeline_id," (
      "system_identifier, CASE WHEN pg_is_in_recovery() THEN "
      + "(SELECT received_tli FROM pg_stat_wal_receiver) ELSE timeline_id END,"
    ))
    (extend "def observed_pending(app, grant):" "def observed_pending(app, grant, state=state):")
    (extend "    cut = query(leader," "    prior = capture_writer()\n    cut = query(leader,")
    (extend "    second.wait_until_succeeds(owns," (
      "    leader, sync_sql = promote(prior, cut)\n"
      + "    lifetime = recovered(lifetime, prior)\n"
      + "    second.wait_until_succeeds(owns,"
    ))
  ];
  virtualIP = "192.168.1.240";
in
pkgs.testers.runNixOSTest (
  { nodes, ... }:
  let
    ip = name: nodes.${name}.networking.primaryIPAddress;
    members = lib.genAttrs [ "db1" "db2" "db3" ] ip;
    clients = lib.genAttrs [ "first" "second" "worker" "evaluator" ] ip;
    fleet = import ./. (
      members
      // {
        inherit hydra virtualIP;
        inherit (clients) first second;
        extraClients = [ clients.worker ];
        interface = "eth1";
        authority = "replicas";
        environmentFiles = {
          PATRONI_REPLICATION_PASSWORD = pkgs.writeText "fixture-replication" "fixture-replication";
          PATRONI_SUPERUSER_PASSWORD = pkgs.writeText "fixture-postgres" "fixture-postgres";
        };
      }
    );
    proxy.services.haproxy.config = import ./writer-proxy.nix { inherit lib members; };
    application = local: peer: priority: {
      imports = [
        roles.controller
        proxy
        (import ../browser/frontend.nix {
          inherit lib pkgs virtualIP;
          server = hydra.packages.${system}.hydra-gateway-server;
          gateway = "http://127.0.0.1:18090";
          caller = clients.evaluator;
          interface = "eth1";
          election = {
            inherit local peer priority;
            routerId = 64;
          };
          probePath = "/static/css/hydra.css";
          logRequests = true;
        })
      ];
      services.hydra-reconciler.configFile = lib.mkForce "${roles.state}/reconciler.json";
    };
  in
  {
    name = "hydra-nixos-ha-patroni-replicas${lib.optionalString writerLoss "-writer-loss"}";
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
        first = application clients.first clients.second 150;
        second = application clients.second clients.first 100;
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
          # Block only the original cold output. Neither command is wrapped.
          systemd.services.hold-output = {
            path = [ pkgs.util-linux ];
            serviceConfig.PrivateMounts = true;
            script = ''
              set -eu
              mount -o remount,rw,bind /nix/store /nix/store
              exec 9>"$(cat /run/original-output).lock"
              flock -x 9
              flock --fcntl -x 9
              touch /run/holding-output
              while [ ! -e /run/release-output ]; do sleep 0.1; done
            '';
          };
        };
      };
    testScript = ''
      import json
      addresses = json.loads(${builtins.toJSON (builtins.toJSON (members // clients))})
      tools = json.loads(${builtins.toJSON (builtins.toJSON tools)})
      browser = "http://${virtualIP}:3003"
      owns = "ip -4 addr show dev eth1 | grep -F 'inet ${virtualIP}/32 '"
      hook = "${nodes.db1.services.patroni.settings.postgresql.pre_promote}"
    ''
    + builtins.readFile ../../../nixos-tests/scheduled-cache.py
    + builtins.readFile ./cluster.py
    + (
      if writerLoss then
        ''
          session = "${import ./stale.nix { inherit pkgs; }}"
          etcdctl = "${pkgs.etcd}/bin/etcdctl"
        ''
        + builtins.readFile ./replicas_writer_loss.py
        + "\n\n"
        + combined
        + "\nrejoin(prior)\n"
      else
        driver
    );
  }
)
