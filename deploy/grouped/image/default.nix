{
  hydra,
  pkgs,
  portable ? false,
  job ? import ./demo-job.nix { inherit pkgs; },
  evaluationArgs ? (import ../model).exampleSpec.evaluationArgs,
}:
let
  inherit (pkgs) lib;
  system = pkgs.stdenv.hostPlatform.system;
  packages = hydra.packages.${system};
  # On an older coordinator the same unflagged argv can fence a live
  # worker. Dispatch only through this new executable in the target Pod;
  # a version read in a different exec would leave a race across rollout.
  replan =
    action:
    pkgs.writeShellScriptBin "hydra-replan-${action}-v2" ''
      exec ${lib.getExe packages.hydra-scheduler-postgres} replan-${action}-managed-warm-group "$@"
    '';
  programs = [
    (replan "unused")
    (replan "lost")
    (replan "quiesced")
    packages.hydra-scheduler-postgres
    packages.hydra-scheduler-highs
    packages.hydra-fleet-initialize
    packages.hydra-evaluator-worker
    packages.hydra-evaluation-reconciler-postgres
    packages.hydra-managed-warm-setup-postgres
    packages.hydra-managed-warm-scaler-postgres
    packages.hydra-managed-warm-issuer-postgres
    packages.hydra-iets
    packages.hydra-web-gateway-unwrapped
    pkgs.nix
    pkgs.nginx
    pkgs.postgresql
    pkgs.kubectl
    pkgs.grpc-health-probe
    pkgs.bash
    pkgs.coreutils
    pkgs.curl
    pkgs.gzip
    pkgs.jq
    pkgs.socat
  ];
  jobs = [
    "a"
    "b"
  ];
  sources = pkgs.linkFarm "hydra-fleet-jobs" (
    builtins.listToAttrs (map (lane: lib.nameValuePair "${lane}.nix" (job lane)) jobs)
  );
  # Only stage the job inputs, not all control-plane programs. closureInfo
  # carries both the trusted registration and its referenced store paths.
  podClosure = pkgs.closureInfo {
    rootPaths = [
      sources
      pkgs.bash
      pkgs.coreutils
    ];
  };
  stagingNginx = pkgs.writeText "hydra-staging-nginx.conf" ''
    daemon off;
    master_process off;
    user root root;
    pid /tmp/nginx.pid;
    error_log stderr;
    events {}
    http {
      access_log off;
      client_body_temp_path /tmp/nginx-body;
      proxy_temp_path /tmp/nginx-proxy;
      fastcgi_temp_path /tmp/nginx-fastcgi;
      uwsgi_temp_path /tmp/nginx-uwsgi;
      scgi_temp_path /tmp/nginx-scgi;
      server {
        listen 8081;
        root /tmp/staging-cache;
        location / {
          try_files $uri =404;
        }
      }
    }
  '';
  run = pkgs.writeShellScriptBin "hydra-fleet" (
    ''
      readonly POD_CLOSURE=${lib.escapeShellArg (if portable then toString podClosure else "")}
      readonly SOURCES_DIR=${lib.escapeShellArg "${sources}"}
      readonly BASH_IN=${lib.escapeShellArg (builtins.unsafeDiscardStringContext (toString pkgs.bash))}
      readonly COREUTILS_IN=${lib.escapeShellArg (builtins.unsafeDiscardStringContext (toString pkgs.coreutils))}
      readonly -a JOBS=(${lib.escapeShellArgs jobs})
      readonly EVALUATION_ARGS=${lib.escapeShellArg (builtins.toJSON evaluationArgs)}
      readonly STAGING_NGINX=${lib.escapeShellArg "${stagingNginx}"}
      readonly FLEET_OBJECT=${./fleet-object.jq}
      export FLEET_OBJECT
      export FLEET_INSPECT=${hydra.lib.fleetObserver}/fleet-inspect.sql
      readonly OBSERVE=${lib.escapeShellArg "${hydra.lib.fleetObservation}"}
    ''
    + builtins.readFile ./entrypoint.sh
  );
  root = pkgs.buildEnv {
    name = "hydra-fleet-root";
    paths =
      programs
      ++ lib.optional portable pkgs.rclone
      ++ [
        run
        (pkgs.dockerTools.fakeNss.override {
          extraPasswdLines = [ "hydra:x:1000:1000:Hydra:/tmp:/bin/sh" ];
          extraGroupLines = [
            "hydra:x:1000:"
            "nogroup:x:65534:"
          ];
        })
        pkgs.dockerTools.caCertificates
      ];
    pathsToLink = [
      "/bin"
      "/etc"
    ];
  };
in
pkgs.dockerTools.buildLayeredImage {
  name = if portable then "hydra-portable-fleet" else "hydra-eks-fleet";
  tag = "example";
  contents = [ root ];
  config = {
    Entrypoint = [ "/bin/hydra-fleet" ];
    Env = [
      "PATH=/bin"
      "HOME=/tmp"
      "NIX_CONFIG=experimental-features = nix-command flakes"
      "SSL_CERT_FILE=/etc/ssl/certs/ca-bundle.crt"
      "NIX_SSL_CERT_FILE=/etc/ssl/certs/ca-bundle.crt"
      "AWS_CA_BUNDLE=/etc/ssl/certs/ca-bundle.crt"
      "IETS_NIX_FALLBACK=never"
    ];
  };
}
