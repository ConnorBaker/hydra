{
  pkgs,
  leanRuntime,
  managedWorker,
  detachedWorker,
  port ? 50070,
  unit ? "hydra-managed-warm-stock",
  remoteProfile ? null,
  releaseTimeout ? 85,
}:

let
  inherit (pkgs) lib;
  postgres = pkgs.postgresql;
  database = "hydra_warm_stock";
  directory = "/var/lib/${unit}";
  systemd = "${pkgs.systemd}/bin";
  worker = lib.getExe managedWorker;
  executor = lib.getExe detachedWorker;
  nix = "${pkgs.nix}/bin";
  lean = lib.getExe (leanRuntime.interpreterFor [ "lean-tests/gateways/ManagedWarmWorkerService.lean" ]);
  localProfile = pkgs.writeText "managed-warm-worker-pg-service.conf" ''
    [fixture]
    host=/run/postgresql
    dbname=${database}
    user=${database}
  '';
  profile = if remoteProfile == null then localProfile else remoteProfile;
  postgresDependency = lib.optional (remoteProfile == null) "postgresql-setup.service";
  prepare = "${unit}-boundary";
  initialize = pkgs.writeShellScript "initialize-${unit}" ''
    if ! test -e ${directory}/execution; then
      exec ${executor} --init-managed-nix ${directory}/execution
    fi
    test -s ${directory}/execution/boundary.json
  '';
  start = pkgs.writeShellScript "start-${unit}" ''
    export HYDRA_WORKER_INSTANCE="$INVOCATION_ID"
    exec ${worker} ${directory}/worker.json
  '';
  contents = "completed by the managed warm stock Nix executor\n";
  job = pkgs.writeText "managed-warm-stock-job.nix" ''
    derivation {
      name = "hydra-managed-warm-stock-output";
      system = "${pkgs.stdenv.hostPlatform.system}";
      builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
      coreutils = builtins.storePath "${pkgs.coreutils}";
      allowSubstitutes = false;
      args = [ "-c" ${builtins.toJSON ''
        set -eu
        "$coreutils/bin/mkfifo" "$PWD/release"
        exec 4<> "$PWD/release"
        IFS= read -r -t ${toString releaseTimeout} release <&4
        test "$release" = release
        printf '%s' ${lib.escapeShellArg contents} > "$out"
      ''} ];
    }
  '';
  locateFIFO = pkgs.writeShellScript "locate-managed-warm-build-fifo" ''
    set -eu
    cgroup=$(${systemd}/systemctl show --property=ControlGroup --value "$1")
    test -n "$cgroup"
    while read -r pid; do
      fifo="/proc/$pid/root/build/release"
      if test -p "$fifo"; then
        printf '%s\n' "$fifo"
        exit 0
      fi
    done < "/sys/fs/cgroup$cgroup/cgroup.procs"
    exit 1
  '';
in
{
  inherit job;
  prepareUnit = "${prepare}.service";
  driver = "${lean} -DwarningAsError=true --run ${../../lean-tests/gateways/ManagedWarmWorkerService.lean}";

  node = {
    virtualisation = {
      memorySize = lib.mkDefault 2048;
      writableStore = true;
      additionalPaths = [
        pkgs.bash
        pkgs.coreutils
      ];
    };
    networking.firewall.allowedTCPPorts = [ port ];
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      sandbox = true;
      sandbox-build-dir = "/build";
      substitute = false;
    };
    systemd.services.${prepare} = {
      serviceConfig = {
        Type = "oneshot";
        RemainAfterExit = true;
        StateDirectory = unit;
        StateDirectoryMode = "0700";
        ExecStart = initialize;
      };
    };
    systemd.services.${unit} = {
      after = postgresDependency ++ [ "${prepare}.service" ];
      requires = postgresDependency ++ [ "${prepare}.service" ];
      environment.TMPDIR = directory;
      serviceConfig = {
        Type = "exec";
        StateDirectory = unit;
        StateDirectoryMode = "0700";
        ExecStart = start;
      };
    };
  }
  // lib.optionalAttrs (remoteProfile == null) {
    services.postgresql = {
      enable = true;
      package = postgres;
      ensureDatabases = [ database ];
      ensureUsers = [
        {
          name = database;
          ensureDBOwnership = true;
        }
      ];
      authentication = lib.mkForce ''
        local ${database} ${database} trust
        local all all peer
      '';
    };
  };

  settings = {
    inherit port directory contents;
    profile = toString profile;
    unit = "${unit}.service";
    psql = "${postgres}/bin/psql";
    systemctl = "${systemd}/systemctl";
    journalctl = "${systemd}/journalctl";
    locateFIFO = toString locateFIFO;
    nix = "${nix}/nix";
    nixStore = "${nix}/nix-store";
    system = pkgs.stdenv.hostPlatform.system;
  };
}
