{ flakePackages }:

rec {
  web-app =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./web-app.nix ];
      services.hydra-dev.package = lib.mkDefault flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra;
    };

  notify =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./notify-module.nix ];
      services.hydra-notify-dev.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-notify;
    };

  reconciler =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./reconciler.nix ];
      services.hydra-reconciler.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-lean-runtime.components.hydra-web-gateway;
    };

  lean-gateway =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./lean-gateway.nix ];
      services.hydra-lean-gateway.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-lean-runtime.components.hydra-web-gateway;
    };

  lean-evaluator =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./lean-evaluator.nix ];
      services.hydra-lean-evaluator.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-evaluator-worker;
    };

  lean-worker =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./lean-worker.nix ];
      services.hydra-lean-worker.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-managed-warm-worker-postgres;
    };

  lean-scheduler =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./lean-scheduler.nix ];
      services.hydra-lean-scheduler.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-scheduler-postgres;
    };

  lean-evaluation-reconciler =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./lean-evaluation-reconciler.nix ];
      services.hydra-lean-evaluation-reconciler.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-evaluation-reconciler-postgres;
    };

  lean-warm-scaler =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./lean-warm-scaler.nix ];
      services.hydra-lean-warm-scaler.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-managed-warm-scaler-postgres;
    };

  lean-trigger-registry =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./lean-trigger-registry.nix ];
      services.hydra-lean-trigger-registry.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-trigger-registry;
    };

  lean-build-ingress =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./lean-build-ingress.nix ];
      services.hydra-lean-build-ingress.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-build-ingress;
    };

  grouped-fleet = import ./grouped-fleet.nix { inherit flakePackages; };

  lean-fleet =
    { ... }:
    {
      _file = ./default.nix;
      imports = [
        lean-gateway
        lean-evaluator
        lean-worker
        lean-scheduler
        lean-evaluation-reconciler
        lean-warm-scaler
        lean-trigger-registry
        lean-build-ingress
        ./lean-fleet.nix
      ];
    };

  postgresql = ./postgresql.nix;

  evaluator =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./evaluator-module.nix ];
      services.hydra-evaluator-dev.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-evaluator;
      services.hydra-evaluator-dev.helpersPackage =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-evaluator-helpers;
      services.hydra-evaluator-dev.nixEvalJobsPackage =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.nix-eval-jobs;
    };

  queue-runner =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./queue-runner-module.nix ];
      services.hydra-queue-runner-dev.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-queue-runner;
    };

  builder =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./builder-module.nix ];
      services.hydra-queue-builder-dev.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-builder;
    };

  ws-server =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./ws-server-module.nix ];
      services.hydra-ws-dev.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-ws;
    };

  ad-hoc =
    { pkgs, lib, ... }:
    {
      _file = ./default.nix;
      imports = [ ./ad-hoc-module.nix ];
      services.hydra-ad-hoc-dev.package =
        lib.mkDefault
          flakePackages.${pkgs.stdenv.hostPlatform.system}.hydra-ad-hoc;
    };

  hydra =
    { ... }:
    {
      _file = ./default.nix;
      imports = [
        web-app
        notify
        evaluator
        queue-runner
        builder
        ws-server
        ad-hoc
      ];
    };

  hydraProxy = {
    services.httpd = {
      enable = true;
      adminAddr = "hydra-admin@example.org";
      extraConfig = ''
        <Proxy *>
          Order deny,allow
          Allow from all
        </Proxy>

        ProxyRequests     Off
        ProxyPreserveHost On
        ProxyPass         /apache-errors !
        ErrorDocument 503 /apache-errors/503.html
        ProxyPass         /       http://127.0.0.1:3000/ retry=5 disablereuse=on
        ProxyPassReverse  /       http://127.0.0.1:3000/
      '';
    };
  };
}
