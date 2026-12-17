{
  hydra,
  writerLoss ? false,
  managedJournal ? false,
  workerReboot ? false,
  gatewayStall ? false,
  loseGrantor ? null,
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
  competition = loseGrantor != null;
  # Interleave two real SQL calls before psql opens a connection. Neither
  # branch modifies the batch, the transaction boundaries or its reply.
  interleave = lib.optionalString competition ''
    cd ${roles.state}
    ${pkgs.gnugrep}/bin/grep -Eq '/hydra-reconciler[.]service$' /proc/self/cgroup
    export PGAPPNAME="hydra-reconciler-$(<reconciler-id)"
    if test -d after-cut; then file=${roles.state}/after-cut/poll-$$; fi
    if test -e barrier; then
      ${pkgs.coreutils}/bin/cat > "$file.batch"
      exec < "$file.batch"
      if { test -e delay-reserve &&
           ${pkgs.gnugrep}/bin/grep -Fq 'DO $$ DECLARE applied boolean; BEGIN' "$file.batch" &&
           ${pkgs.gnugrep}/bin/grep -Fq 'INSERT INTO hydra_reserved_evidenced.recoverable_requests' "$file.batch"; } ||
         { test -e delay-grant &&
           ${pkgs.gnugrep}/bin/grep -Fq 'SELECT hydra_reserved_evidenced.reserve_slot_grant(' "$file.batch"; }; then
        : > waiting
        for ((i=0; i<2400; i++)); do
          test -e barrier || break
          ${pkgs.coreutils}/bin/sleep 0.1
        done
        if test -e barrier; then : > timed-out; exit 1; fi
      fi
    fi
  '';
  # Only the deployed reconciler uses this client. Preserve stdout, stderr
  # and failures. A completed file witnesses psql returning successfully.
  trace = pkgs.writeShellScript "reconciler-psql" ''
    set -eu
    umask 077
    file=${roles.state}/poll-$$
    ${interleave}${selectTrace}${roles.tools.psql} --log-file="$file" "$@"
    ${pkgs.coreutils}/bin/mv "$file" "$file.done"
  '';
  # Exercise the default paths under writer loss and independent runtime
  # credentials on hosts that survive the worker reboot.
  credentialFiles = lib.optionalAttrs workerReboot {
    journalAuthorityFile = "/run/hydra-journal-authority";
    cacheSecretKeyFile = "/run/hydra-cache-key";
  };
  tools =
    (if managedJournal then removeAttrs roles.tools [ "sqlite" ] else roles.tools)
    // credentialFiles
    // {
      inherit jobs;
      services = if managedJournal then "/etc/hydra-managed/writer.conf" else toString services;
      trace = toString trace;
      client = "${pkgs.python3}/bin/python ${browser}";
    };
  virtualIP = "192.168.1.240";
in
assert
  !competition
  || (
    builtins.elem loseGrantor [
      "first"
      "second"
    ]
    && managedJournal
  );
assert gatewayStall -> managedJournal;
assert workerReboot -> managedJournal;
assert
  managedJournal
  ->
    lib.count lib.id [
      writerLoss
      workerReboot
      gatewayStall
      competition
    ] == 1;
pkgs.testers.runNixOSTest (
  { nodes, ... }:
  let
    ip = name: nodes.${name}.networking.primaryIPAddress;
    members = lib.genAttrs [ "db1" "db2" "db3" ] ip;
    clients = lib.genAttrs [ "first" "second" "worker" "evaluator" ] ip;
    base = members // {
      inherit hydra virtualIP;
      inherit (clients) first second;
      interface = "eth1";
      environmentFiles = {
        PATRONI_REPLICATION_PASSWORD = pkgs.writeText "fixture-replication" "fixture-replication";
        PATRONI_SUPERUSER_PASSWORD = pkgs.writeText "fixture-postgres" "fixture-postgres";
      };
    };
    fleet =
      if managedJournal then
        import ./managed.nix (
          base
          // credentialFiles
          // {
            inherit (clients) evaluator worker;
            inherit (roles) state;
            caller = clients.evaluator;
            project = "demo";
            jobs = lib.mapAttrs (_: source: {
              inherit source;
              selections = [
                {
                  name = [
                    "ci"
                    "job"
                  ];
                  output = "out";
                }
              ];
            }) jobs;
            startAtBoot = false;
            logRequests = true;
            cache = "http://evaluator:5000";
          }
        )
      else
        import ./. (
          base
          // {
            extraClients = [ clients.worker ];
            authority = "replicas";
          }
        );
    managed = name: memory: {
      imports = [
        (removeAttrs (roles.host memory) [ "systemd" ])
        fleet.${name}
      ];
    };
    managedApp = name: {
      imports = [ (managed name 2304) ];
      systemd.services.hydra-reconciler = {
        serviceConfig.Restart = "no";
        preStart = lib.mkAfter ''
          ${lib.optionalString competition ''printf '%s' "$INVOCATION_ID" > ${roles.state}/reconciler-id''}
          file=${roles.state}/reconciler.json
          ${pkgs.jq}/bin/jq --arg psql ${trace} '.remote.registry.executable = $psql' "$file" > "$file.tmp"
          mv "$file.tmp" "$file"
        '';
      };
    };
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
    name =
      if competition then
        "hydra-nixos-ha-patroni-managed-coordinator-${loseGrantor}"
      else if gatewayStall then
        "hydra-nixos-ha-patroni-managed-gateway-stall"
      else if workerReboot then
        "hydra-nixos-ha-patroni-managed-worker-reboot"
      else if managedJournal then
        "hydra-nixos-ha-patroni-managed"
      else
        "hydra-nixos-ha-patroni-replicas${lib.optionalString writerLoss "-writer-loss"}";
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
        evaluator = if managedJournal then managed "evaluator" 2048 else roles.evaluator;
        first = if managedJournal then managedApp "first" else application clients.first clients.second 150;
        second =
          if managedJournal then managedApp "second" else application clients.second clients.first 100;
        worker = {
          imports =
            if managedJournal then
              [
                (managed "worker" 2304)
              ]
            else
              [
                roles.worker
                proxy
                {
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
                }
              ];
          virtualisation.writableStoreUseTmpfs = lib.mkIf workerReboot false;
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
    + ''
      managed_journal = ${if managedJournal then "True" else "False"}
      lose_grantor = "${if competition then loseGrantor else ""}"
      gateway_stall = ${if gatewayStall then "True" else "False"}
      worker_reboot = ${if workerReboot then "True" else "False"}
      writer_loss = ${if writerLoss then "True" else "False"}
      session = "${lib.optionalString writerLoss (toString (import ./stale.nix { inherit pkgs; }))}"
      etcdctl = "${
        lib.optionalString (writerLoss || workerReboot || competition) "${pkgs.etcd}/bin/etcdctl"
      }"
    ''
    + builtins.readFile ./replicas_writer_loss.py
    + "\n\n"
    + builtins.readFile ./replicas_worker_reboot.py
    + "\n\n"
    + builtins.readFile ./replicas_gateway_stall.py
    + "\n\n"
    + builtins.readFile ./replicas_coordinators.py
    + "\n\n"
    + builtins.readFile ./replicas.py;
  }
)
