{
  system,
  nixpkgs,
  leanRuntime,
  managedWorker,
  detachedWorker,
  iets,
  evaluator,
  publication ? false,
  archive ? false,
  separateEvaluator ? false,
  advertised ? false,
  writerLoss ? false,
  gateways ? false,
  publicationJournal ? false,
  coordinators ? false,
  coordinatorNodeLoss ? false,
}:
assert !coordinatorNodeLoss || coordinators;
assert !coordinators || (gateways && writerLoss);
assert !publicationJournal || (gateways && !writerLoss);
assert !gateways || (advertised && !archive);
assert !archive || (publication && !separateEvaluator);
assert !writerLoss || advertised;
assert !advertised || separateEvaluator;
assert !separateEvaluator || publication;
let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  pg = pkgs.postgresql_17;
  gateway = leanRuntime.programs.hydra-web-gateway;
  replicated = writerLoss || gateways;
  remoteReceiver = archive || gateways;
  remoteArchive = remoteReceiver && !publicationJournal;
  postgresEvaluator = coordinators || publicationJournal;
  # The gateway still serves the real HTTP response. Trace only synthetic test traffic.
  trace = pkgs.writeShellScriptBin "trace-gateway" ''
    exec ${lib.getExe pkgs.socat} -v "$@"
  '';
  image = pkgs.dockerTools.buildLayeredImage {
    name = "hydra-scheduled-gateway";
    tag = "fixture";
    contents = [
      gateway
      pg
      pkgs.curl
      pkgs.socat
      pkgs.gzip
      pkgs.dockerTools.fakeNss
    ]
    ++ lib.optional gateways trace
    ++ lib.optionals coordinators [
      scheduler
      reconciler
    ];
    config.Env = [ "PATH=/bin" ];
  };
  imageRef = "${image.imageName}:${image.imageTag}";
  db = import ./kubernetes-postgres.nix {
    inherit pkgs;
    databaseHosts = [
      "kube3"
      "kube4"
      "kube5"
    ];
  };
  # Dedicated K3s agents keep the coordinator fault independent of database
  # placement, the API quorum, ingress, the evaluator and the worker.
  coordinatorAgents = lib.optionals coordinatorNodeLoss [
    "kube6"
    "kube7"
  ];
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    servers = [
      "kube2"
    ]
    ++ lib.optionals replicated [
      "kube3"
      "kube4"
    ];
    agents = [ "kube1" ] ++ lib.optional replicated "kube5" ++ coordinatorAgents;
    images = [ image ] ++ lib.optionals replicated db.images;
    imageRefs = [ "docker.io/library/${imageRef}" ] ++ lib.optionals replicated db.imageRefs;
    imageImportSeconds = 360;
    nodePorts = lib.optional postgresEvaluator journalPort;
  };
  host = import ./managed-warm-worker/host.nix {
    inherit
      pkgs
      leanRuntime
      managedWorker
      detachedWorker
      ;
    remoteProfile = "/run/hydra/pg_service.conf";
    port = 20070;
  };
  cachePort = 50061;
  journalPort = 30543;
  cacheClient = {
    nix.extraOptions = "!include /var/lib/scheduled/store-trust.conf";
    nix.settings = {
      require-sigs = true;
      substituters = lib.mkForce [ ];
      narinfo-cache-negative-ttl = 0;
    };
  };
  evaluation = {
    networking.firewall.allowedTCPPorts = [ 20060 ];
    virtualisation.additionalPaths = [ jobs ];
    systemd.services.scheduled-evaluator = {
      environment.IETS_CACHE = "false";
      serviceConfig = {
        Type = "exec";
        ExecStart = "${lib.getExe evaluator} ${lib.optionalString postgresEvaluator "--serve-postgres "}/var/lib/scheduled/evaluator.json 0.0.0.0:20060";
      };
    };
  };
  # Interrupt only the controller, after intake suspension and before listener verification.
  probe = pkgs.writeShellScript "scheduled-worker-probe" ''
    set -eu
    if test -f /var/lib/scheduled/pause-probe; then
      echo probing > /var/lib/scheduled/probing
      exec ${pkgs.coreutils}/bin/sleep 240
    fi
    exec ${pkgs.iproute2}/bin/ss "$@"
  '';
  # Keep evaluation open after report zero, independently of the build.
  jobs = pkgs.writeText "managed-scheduled.nix" ''
    {
      ci.job = derivation {
        name = "hydra-managed-scheduled";
        system = "${system}";
        builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
        allowSubstitutes = false;
        ${
          if separateEvaluator then
            ''
              input = builtins.toFile "scheduled-transfer-input" ${
                if gateways then
                  "(builtins.readFile /var/lib/scheduled/revision)"
                else
                  ''"managed scheduled result\n"''
              };
              ${
                if gateways then
                  ''
                    coreutils = builtins.storePath "${pkgs.coreutils}";
                    args = [ "-ec" ${builtins.toJSON ''
                      IFS= read -r text < "$input"
                      if test "$text" = "managed scheduled result"${lib.optionalString coordinators '' || test "$text" = "coordinator interrupted"''}; then
                        "$coreutils/bin/mkfifo" "$PWD/release"
                        exec 4<> "$PWD/release"
                        IFS= read -r -t 360 release <&4
                        test "$release" = release
                      fi
                      printf '%s\n' "$text" > "$out"
                    ''} ];
                  ''
                else
                  ''
                    args = [ "-ec" "IFS= read -r text < \"$input\"; printf '%s\\n' \"$text\" > \"$out\"" ];
                  ''
              }
            ''
          else
            ''args = [ "-ec" "printf 'managed scheduled result\\n' > \"$out\"" ];''
        }
      };
      ci.waitForVerification = assert import /var/lib/scheduled/release.nix == "release"; { };
    }
  '';
  lean = lib.getExe (leanRuntime.interpreterFor [ "nixos-tests/KubernetesManagedWarm.lean" ]);
  setup = pkgs.callPackage leanRuntime.programs.hydra-managed-warm-setup-postgres.wrap { };
  scheduler = pkgs.callPackage leanRuntime.programs.hydra-scheduler-postgres.wrap { };
  reconciler = pkgs.callPackage leanRuntime.programs.hydra-evaluation-reconciler-postgres.wrap { };
  issuer = pkgs.callPackage leanRuntime.programs.hydra-managed-warm-issuer-postgres.wrap { };
  channel = import ../deploy/delivery-channel/package.nix { inherit pkgs; };
  chart = import ./helm/fixture.nix;
  common = {
    virtualisation.diskSize = lib.mkForce 20480;
    # Both hosts explicitly collect garbage after issuing the order.
    system.extraDependencies = lib.optionals publication [
      channel
      detachedWorker
      pkgs.openssl.bin
      pkgs.util-linux
      pkgs.iproute2
      pg
      pkgs.curl
    ];
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name =
    "hydra-kubernetes-managed-warm-"
    + (
      if coordinators then
        "coordinators" + lib.optionalString coordinatorNodeLoss "-node-loss"
      else if gateways then
        "gateways" + lib.optionalString publicationJournal "-journal"
      else if advertised then
        "advertised"
      else if separateEvaluator then
        "transfer"
      else if archive then
        "archive"
      else if publication then
        "publication"
      else
        "scheduled"
    )
    + lib.optionalString (writerLoss && !coordinators) "-writer-loss";
  nodes = {
    kube1 = {
      imports = [
        cluster.nodes.kube1
        common
        host.node
      ]
      ++ lib.optional (!separateEvaluator) evaluation
      ++ lib.optional separateEvaluator cacheClient;

      # Each advertised Start must read current metadata, even after a partial copy.
      nix.settings.narinfo-cache-positive-ttl = lib.mkIf advertised 0;

      # Keep the operator and other scheduled workloads off the sender we power down.
      services.k3s.extraFlags = lib.optional publicationJournal "--node-taint=hydra.io/sender:NoSchedule";
      networking.firewall.allowedTCPPorts = lib.optional remoteArchive 18084;
      system.extraDependencies =
        lib.optionals publication [
          issuer
          pkgs.socat
        ]
        ++ lib.optionals gateways [
          scheduler
          probe
        ]
        ++ lib.optionals remoteArchive [
          leanRuntime.programs.hydra-publication-archive
          pkgs.haproxy
        ];

    };
    kube2 = {
      imports = [
        cluster.nodes.kube2
        common
      ];
      system.extraDependencies =
        lib.optionals remoteReceiver [
          chart
          pkgs.kubernetes-helm
          pkgs.haproxy
          pkgs.socat
        ]
        ++ lib.optional publicationJournal issuer
        ++ lib.optionals gateways [
          # Both controllers must still run after receiver garbage collection.
          scheduler
          reconciler
        ];
      services.postgresql = lib.mkIf (!replicated) {
        enable = true;
        package = pg;
        enableTCPIP = true;
        ensureDatabases = [
          "source"
          "ledger"
          "managed"
        ];
        ensureUsers =
          map
            (name: {
              inherit name;
              ensureDBOwnership = true;
            })
            [
              "source"
              "ledger"
              "managed"
            ];
        authentication = lib.mkForce ''
          local all all peer
          host sameuser all 0.0.0.0/0 scram-sha-256
          host source,ledger,managed web_reader 0.0.0.0/0 scram-sha-256
        '';
      };
      networking.firewall.allowedTCPPorts =
        lib.optional (!replicated) 5432
        ++ lib.optionals publication [
          18081
          18082
        ];
      virtualisation.writableStore = lib.mkIf publication true;
      nix = lib.mkIf publication {
        package = pkgs.nix;
        distributedBuilds = false;
        settings = {
          experimental-features = [ "nix-command" ];
          substitute = false;
          require-sigs = true;
          max-jobs = 0;
          substituters = lib.mkForce [ ];
          keep-derivations = false;
          keep-outputs = false;
        };
      };
    };
  }
  // lib.optionalAttrs replicated (
    lib.genAttrs db.databaseHosts (name: {
      imports = [ cluster.nodes.${name} ];
      virtualisation.diskSize = lib.mkForce 20480;
    })
  )
  // lib.genAttrs coordinatorAgents (name: {
    imports = [ cluster.nodes.${name} ];
    virtualisation.diskSize = lib.mkForce 20480;
    # Keep the offline cluster services and operators on the original hosts.
    services.k3s.extraFlags = [ "--node-taint=hydra.io/coordinator:NoSchedule" ];
  })
  // lib.optionalAttrs separateEvaluator {
    origin = {
      boot.kernel.sysctl."vm.overcommit_memory" = 1;
      imports = [
        evaluation
        cacheClient
      ];
      networking.firewall.allowedTCPPorts = [ cachePort ];
      virtualisation = {
        memorySize = 2048;
        writableStore = true;
        additionalPaths = [
          pkgs.bash
        ]
        ++ lib.optional gateways pkgs.coreutils
        ++ lib.optional postgresEvaluator pg;
      };
      nix.package = pkgs.nix;
      nix.distributedBuilds = false;
      nix.settings = {
        experimental-features = [ "nix-command" ];
        substitute = false;
        max-jobs = 0;
      };
      systemd.services.scheduled-cache.serviceConfig = {
        Type = "exec";
        ExecStart = "${pkgs.python3}/bin/python3 ${./kubernetes-warm-http.py} --bind 0.0.0.0 --directory /var/lib/scheduled/served-cache ${toString cachePort} --log /var/lib/scheduled/http.jsonl";
      };
    };
  };
  testScript =
    { nodes, ... }:
    let
      endpoint = {
        name = "scheduled-builder";
        node = "kube1";
        address = nodes.kube1.networking.primaryIPAddress;
        inherit (host.settings) port;
      };
      tools = {
        inherit endpoint jobs system;
        systemdRun = "${pkgs.systemd}/bin/systemd-run";
        inherit (host) prepareUnit;
        inherit (host.settings) unit directory profile;
        database = nodes.kube2.networking.primaryIPAddress;
        psql = "${pg}/bin/psql";
        runuser = "${pkgs.util-linux}/bin/runuser";
        ss = "${pkgs.iproute2}/bin/ss";
        worker = lib.getExe detachedWorker;
        scheduler = lib.getExe scheduler;
        reconciler = lib.getExe reconciler;
        install = lib.optionals (!gateways) [
          lean
          "-DwarningAsError=true"
          "--run"
          "${./KubernetesManagedWarm.lean}"
        ];
        evaluator = lib.getExe evaluator;
        iets = lib.getExe iets;
        curl = lib.getExe pkgs.curl;
        web = {
          image = imageRef;
          executable = lib.getExe gateway;
          curl = lib.getExe pkgs.curl;
          socat = if gateways then "/bin/trace-gateway" else lib.getExe pkgs.socat;
          secret = "scheduled-gateway";
        }
        // (
          if gateways then
            {
              hostnames = [
                "kube2"
                "kube5"
              ];
            }
          else
            { hostname = "kube2"; }
        );
      }
      // (if postgresEvaluator then { inherit journalPort; } else { sqlite = lib.getExe pkgs.sqlite; })
      // lib.optionalAttrs separateEvaluator {
        inherit cachePort;
        origin = nodes.origin.networking.primaryIPAddress;
        bash = "${pkgs.bash}";
      }
      // lib.optionalAttrs gateways {
        inherit (host.settings) systemctl locateFIFO;
        hostProbe = probe;
        setup = lib.getExe setup;
        setupTemplate = builtins.fromJSON (builtins.readFile ../examples/managed-warm-helm/setup.json);
        renderer = ../examples/managed-warm-helm/render.jq;
        jq = lib.getExe pkgs.jq;
      }
      // lib.optionalAttrs replicated {
        inherit (db) operatorManifest resources;
      }
      // lib.optionalAttrs advertised {
        cacheScript = "${./kubernetes-warm-cache.py}";
      }
      // lib.optionalAttrs (separateEvaluator && !advertised) {
        stage = [
          (lib.getExe (leanRuntime.interpreterFor [ "nixos-tests/KubernetesManagedWarmTransfer.lean" ]))
          "-DwarningAsError=true"
          "--run"
          "${./KubernetesManagedWarmTransfer.lean}"
          "${pkgs.nix}/bin/nix"
          "${pkgs.nix}/bin/nix-store"
        ];
      }
      // lib.optionalAttrs remoteArchive {
        archive = lib.getExe leanRuntime.programs.hydra-publication-archive;
      }
      // lib.optionalAttrs remoteReceiver {
        haproxy = lib.getExe pkgs.haproxy;
      }
      // lib.optionalAttrs publicationJournal {
        publicationDirectory = "/var/lib/scheduled/receiver-pins";
        bridgeClient = lib.getExe pkgs.socat;
      }
      // lib.optionalAttrs publication {
        inherit chart;
        helm = "${pkgs.kubernetes-helm}/bin/helm";
        nix = "${pkgs.nix}/bin/nix";
        store = "${pkgs.nix}/bin/nix-store";
        issuer = lib.getExe issuer;
        openssl = "${pkgs.openssl.bin}/bin/openssl";
        channel = lib.getExe channel;
        flock = "${pkgs.util-linux}/bin/flock";
        coreutils = "${pkgs.coreutils}/bin";
      };
    in
    cluster.setup
    + import ./kubernetes/helm.nix {
      inherit pkgs;
      builders = [ endpoint ];
    }
    + ''
      import json
      import shlex
      tools = json.loads(${builtins.toJSON (builtins.toJSON tools)})
    ''
    + (
      if separateEvaluator then
        builtins.readFile ./scheduled-cache.py + builtins.readFile ./kubernetes-managed-warm-transfer.py
      else
        "transfer = None\n"
    )
    + lib.optionalString advertised (builtins.readFile ./kubernetes-managed-warm-advertised.py)
    + (
      if replicated then
        db.python + builtins.readFile ./kubernetes-managed-warm-advertised-writer-loss.py
      else
        "replication = None\n"
    )
    + (
      if gateways then
        builtins.readFile ./kubernetes-managed-warm-replicas.py
        + builtins.readFile ./kubernetes-managed-warm-lifecycle.py
      else
        "replicas = None\nlifecycle = None\n"
    )
    + lib.optionalString (gateways && writerLoss) (
      builtins.readFile ./kubernetes-managed-warm-gateways-writer-loss.py
    )
    + builtins.readFile ./kubernetes-managed-warm-scheduled.py
    + lib.optionalString publication (builtins.readFile ./kubernetes-managed-warm-publication.py)
    + lib.optionalString remoteReceiver (builtins.readFile ./kubernetes-managed-warm-archive-rpc.py)
    + lib.optionalString archive (builtins.readFile ./kubernetes-managed-warm-archive.py)
    + lib.optionalString gateways (
      builtins.readFile (
        if publicationJournal then
          ./kubernetes-managed-warm-gateways-journal.py
        else
          ./kubernetes-managed-warm-gateways.py
      )
    )
    + lib.optionalString coordinators (
      ''
        coordinator_agents = {${
          lib.concatMapStringsSep ", " (name: "${builtins.toJSON name}: ${name}") coordinatorAgents
        }}
      ''
      + builtins.readFile ./kubernetes-managed-warm-coordinators.py
    )
    + lib.optionalString separateEvaluator ''
      transfer.absent(kube2, transfer.drv, transfer.input)
      transfer.absent(origin, output)
    '';
}
