# Import once per enrolled claimant on its ledger host. The scheduler
# validates the queue and pool pins on every invocation.
{
  scheduler,
  user,
  queue,
  pool,
  claimant,
  intervalSeconds ? 30,
}:
{ lib, utils, ... }:
let
  unit = "hydra-worker-observer-${claimant}";
in
assert builtins.isString user && builtins.match "[^[:space:]]+" user != null;
assert builtins.isString claimant && builtins.match "0|[1-9][0-9]*" claimant != null;
assert builtins.all (p: builtins.isString p && lib.hasPrefix "/" p) [
  queue
  pool
];
assert builtins.isInt intervalSeconds && intervalSeconds > 0;
{
  systemd.timers.${unit} = {
    wantedBy = [ "timers.target" ];
    timerConfig = {
      OnActiveSec = "1s";
      OnUnitInactiveSec = "${toString intervalSeconds}s";
      AccuracySec = "1s";
    };
  };
  systemd.services.${unit} = {
    description = "Refresh the enrolled Hydra worker for claimant ${claimant}";
    serviceConfig = {
      Type = "oneshot";
      User = user;
      TimeoutStartSec = "90s";
      ExecStart = utils.escapeSystemdExecArgs [
        (lib.getExe scheduler)
        "directory"
        queue
        "refresh-kubernetes"
        pool
        claimant
      ];
    };
  };
}
