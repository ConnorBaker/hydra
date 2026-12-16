{ hydra }:
{ pkgs, lib, ... }:
let
  programs = hydra.packages.${pkgs.stdenv.hostPlatform.system};
  start = pkgs.writeShellScript "managed-host-worker" ''
    export HYDRA_WORKER_INSTANCE="$INVOCATION_ID"
    exec ${lib.getExe programs.hydra-managed-warm-worker-postgres} /run/hydra/worker.json
  '';
in
{
  environment.systemPackages = [
    programs.hydra-scheduler-postgres
    programs.hydra-realization-worker
    pkgs.iproute2
  ];
  # Only the protected host actuator starts or stops this unit.
  systemd.services.hydra-managed-worker = {
    environment.TMPDIR = "/var/lib/hydra-managed-worker";
    serviceConfig = {
      Type = "exec";
      ExecStart = start;
      StateDirectory = "hydra-managed-worker";
      StateDirectoryMode = "0700";
      Restart = "no";
    };
  };
}
