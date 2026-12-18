{
  system,
  nixpkgs,
  leanRuntime,
  detachedWorker,
  evaluator,
  iets,
  elected ? false,
  promotion ? false,
  publication ? false,
  liveStaging ? false,
  grouped ? false,
  managedWorker ? null,
  routeProbe ? null,
}:
assert !(elected && promotion);
assert !grouped || (!elected && !promotion && managedWorker != null && routeProbe != null);
assert !publication || (!grouped && !elected && !promotion);
assert !liveStaging || (!publication && !grouped && !elected && !promotion);
let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  pg = pkgs.postgresql_17;
  state = "/run/hydra-warm-jobset";
  evaluatorPort = 20060;
  plannerPort = 20080;
  gatewayPort = 18080;
  receiverPort = 18081;
  package = name: pkgs.callPackage leanRuntime.programs.${name}.wrap { };
  command = name: lib.getExe (package name);
  reconciler = package "hydra-evaluation-reconciler-postgres";
  programs = {
    gateway = lib.getExe leanRuntime.programs.hydra-web-gateway;
    evaluator = lib.getExe evaluator;
    setup = command "hydra-managed-warm-setup-postgres";
    scaler = command "hydra-managed-warm-scaler-postgres";
    scheduler = command "hydra-scheduler-postgres";
    reconciler = lib.getExe reconciler;
    planner = command "hydra-scheduler-highs";
  };
  fresh = elected || promotion || grouped;
  host = import ./managed-warm-worker/host.nix {
    inherit
      pkgs
      leanRuntime
      managedWorker
      detachedWorker
      ;
    unit = "grouped-b";
    port = 20071;
    remoteProfile = services;
  };
  promotionSetup = import ./kubernetes-warm-postgres-jobset-promotion.nix { inherit pkgs; };
  pulse = import ./kubernetes/managed-warm-scaler-pulse.nix { inherit pkgs; };
  scalerImage = import ./kubernetes/managed-warm-scaler-image.nix {
    inherit pkgs leanRuntime;
    psql = pulse;
  };
  scalerRef = "${scalerImage.imageName}:${scalerImage.imageTag}";
  garage = import ./kubernetes/private-publication-cache.nix { inherit pkgs state; };
  issuer = pkgs.callPackage leanRuntime.programs.hydra-managed-warm-issuer-postgres.wrap { };
  sender = pkgs.callPackage leanRuntime.programs.hydra-worker.wrap { };
  receiverSource = pkgs.writeText "KubernetesWarmPostgresJobsetPublication.lean" (
    builtins.readFile ./KubernetesWarmPostgresJobsetPublication.lean
  );
  receiver = leanRuntime.interpreterFor [
    "nixos-tests/KubernetesWarmPostgresJobsetPublication.lean"
  ];
  publisher = pkgs.writeShellApplication {
    name = "managed-publication-upload";
    inheritPath = false;
    runtimeInputs = [
      pkgs.nix
      pkgs.coreutils
    ];
    text = builtins.readFile ./kubernetes/managed-publication-upload.sh;
  };
  pod = import ./kubernetes/managed-warm-stock-pod.nix {
    inherit
      pkgs
      leanRuntime
      detachedWorker
      fresh
      ;
    publicationClosure = publication;
    liveInputDirectory = if liveStaging then state else null;
    extraContents = lib.optionals publication [
      issuer
      sender
      publisher
    ];
  };
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    servers = [ "kube1" ];
    agents = lib.optional elected "kube2";
    images = [ pod.workerImage ] ++ lib.optional elected scalerImage;
    imageRefs = [ pod.image ] ++ lib.optional elected "docker.io/library/${scalerRef}";
    imageImportSeconds = 360;
  };
  databases = [
    "source"
    "ledger"
    "managed"
    "evaluator"
  ];
  jobs = pkgs.writeText "managed-warm-pod-jobset.nix" ''
    {
      ci.job = ${lib.optionalString fresh "if builtins.pathExists \"${state}/fresh\" then import ${pod.freshJob} else "}import ${pod.job};
      ci.waitForVerification = assert import ${state}/release.nix == "release"; { };
    }
  '';
  staging = import ./kubernetes-warm-postgres-jobset-staging.nix {
    inherit
      pkgs
      state
      jobs
      programs
      evaluatorPort
      leanRuntime
      pg
      ;
  };
  services = pkgs.writeText "managed-warm-jobset-service.conf" (
    lib.concatMapStrings (database: ''
      [${database}]
      host=/run/postgresql
      dbname=${database}
      user=${database}
    '') (lib.filter (db: !promotion || db != "managed") databases)
    +
      lib.concatMapStrings
        (database: ''
          [${database}_ro]
          host=/run/postgresql
          dbname=${database}
          user=reader
        '')
        (
          [
            "source"
            "ledger"
          ]
          ++ lib.optional (!promotion) "managed"
        )
    + lib.optionalString promotion promotionSetup.services
  );
  kube1 = {
    imports = [ cluster.nodes.kube1 ] ++ lib.optional grouped host.node;
    system.extraDependencies = lib.optionals publication [
      issuer
      reconciler
      jobs
      services
      receiver
      receiverSource
    ];
    virtualisation = {
      memorySize = lib.mkForce 5120;
      diskSize = lib.mkForce 12288;
      writableStore = true;
      additionalPaths = [
        jobs
        pkgs.bash
        pkgs.coreutils
      ];
    };
    # The imported stock host module supplies these settings in grouped mode.
    nix = lib.mkIf (!grouped) {
      package = pkgs.nix;
      distributedBuilds = false;
      settings = {
        substitute = false;
        experimental-features = [ "nix-command" ];
      };
    };
    networking.firewall.allowedTCPPorts = [ 5432 ] ++ lib.optional publication receiverPort;
    services.postgresql = {
      enable = true;
      package = pg;
      enableTCPIP = true;
      ensureDatabases = databases;
      ensureUsers =
        map (name: {
          inherit name;
          ensureDBOwnership = true;
        }) databases
        ++ [ { name = "reader"; } ];
      authentication = lib.mkForce ''
        local all postgres peer
        local all all trust
        host managed managed 10.42.0.0/16 ${if elected then "scram-sha-256" else "trust"}
        ${lib.optionalString elected "host managed managed 192.168.1.0/24 scram-sha-256"}
        ${lib.optionalString publication "host source,ledger,managed reader 10.42.0.0/16 trust"}
      '';
    };
    systemd.services = {
      warm-jobset-evaluator = {
        environment.IETS_CACHE = "false";
        serviceConfig = {
          Type = "exec";
          ExecStart = "${programs.evaluator} --serve-postgres ${state}/evaluator.json 127.0.0.1:${toString evaluatorPort}";
        };
      };
      warm-jobset-gateway = {
        path = [ pkgs.gzip ];
        serviceConfig = {
          Type = "exec";
          ExecStart = "${programs.gateway} ${state}/gateway.json ${toString gatewayPort}";
        };
      };
      warm-jobset-planner = {
        environment.TMPDIR = "${state}/planner";
        serviceConfig = {
          Type = "exec";
          ExecStart = "${programs.planner} 127.0.0.1:${toString plannerPort}";
        };
      };
      warm-jobset-scaler.serviceConfig = {
        Type = "exec";
        ExecStart = "${programs.scaler} ${state}/scaler.json";
      };
    };
  };

in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name =
    "hydra-kubernetes-warm-postgres-jobset"
    + lib.optionalString elected "-election"
    + lib.optionalString promotion "-promotion"
    + lib.optionalString grouped "-grouped"
    + lib.optionalString liveStaging "-live-staging"
    + lib.optionalString publication "-private-cache";
  nodes = {
    inherit kube1;
  }
  // lib.optionalAttrs elected { kube2 = cluster.nodes.kube2; }
  // lib.optionalAttrs promotion promotionSetup.nodes
  // lib.optionalAttrs liveStaging { origin = staging.node; }
  // lib.optionalAttrs publication { cache = garage.node; };
  testScript =
    { nodes, ... }:
    let
      tools =
        programs
        // {
          inherit
            services
            elected
            promotion
            jobs
            state
            system
            evaluatorPort
            plannerPort
            gatewayPort
            ;
          inherit (pod) image contents;
          stage = lib.getExe pod.stage;
          gate = lib.getExe pod.gate;
          database = nodes.kube1.networking.primaryIPAddress;
          k3s = "${nodes.kube1.services.k3s.package}/bin/k3s";
          runuser = "${pkgs.util-linux}/bin/runuser";
          psql = "${pg}/bin/psql";
          nix = "${pkgs.nix}/bin";
          curl = lib.getExe pkgs.curl;
          iets = lib.getExe iets;
          setupTemplate = builtins.fromJSON (builtins.readFile ../examples/managed-warm-helm/setup.json);
        }
        // lib.optionalAttrs elected {
          inherit scalerRef;
          pulse = lib.getExe pulse;
        }
        // lib.optionalAttrs grouped {
          inherit (host) prepareUnit;
          inherit (host.settings)
            unit
            directory
            port
            locateFIFO
            ;
          issuer = command "hydra-managed-warm-issuer-postgres";
          ss = "${pkgs.iproute2}/bin/ss";
          probe = lib.getExe routeProbe;
          authorize = [
            (lib.getExe (leanRuntime.interpreterFor [ "nixos-tests/KubernetesManagedWarm.lean" ]))
            "-DwarningAsError=true"
            "--run"
            "${./KubernetesManagedWarm.lean}"
          ];
        }
        // lib.optionalAttrs promotion (promotionSetup.tools nodes)
        // lib.optionalAttrs liveStaging { staging = staging.tools nodes; }
        // lib.optionalAttrs publication {
          privateCache = garage.tools;
          publication = {
            issuer = lib.getExe issuer;
            sender = lib.getExe sender;
            uploader = lib.getExe publisher;
            cacheHost = nodes.cache.networking.primaryIPAddress;
            inherit receiverPort;
            listener = [
              (lib.getExe receiver)
              "-DwarningAsError=true"
              "--run"
              "${receiverSource}"
            ];
          };
        };
    in
    cluster.setup
    + lib.optionalString elected (
      import ./kubernetes/helm.nix {
        inherit pkgs;
        builders = [ ];
      }
    )
    + ''
      import json
      import shlex
      import secrets

      hooks: dict = {}
      tools = json.loads(${builtins.toJSON (builtins.toJSON tools)})
    ''
    + lib.optionalString elected (builtins.readFile ./kubernetes-warm-postgres-jobset-election.py)
    + lib.optionalString promotion (
      builtins.readFile ./kubernetes-warm-postgres-jobset-promotion.py
      + ''
        hooks.update(before_provision=before_provision, managed_sql=managed_sql, during_build=during_build, after_replay=after_replay)
      ''
    )
    + lib.optionalString publication (
      garage.script
      + builtins.readFile ./kubernetes-warm-postgres-jobset-publication.py
      + ''
        hooks["publication"] = publication
      ''
    )
    + lib.optionalString liveStaging (
      builtins.readFile ./kubernetes-warm-postgres-jobset-staging.py
      + ''
        hooks["staging"] = LiveStaging(tools["staging"])
      ''
    )
    + builtins.readFile ./kubernetes-warm-postgres-jobset.py
    + (
      if grouped then
        builtins.readFile ./kubernetes-warm-postgres-jobset-grouped.py
      else
        builtins.readFile ./kubernetes-warm-postgres-jobset-single.py
        + lib.optionalString fresh (builtins.readFile ./kubernetes-warm-postgres-jobset-fresh.py)
    );
}
