# A preassigned worker, not a command for creating a new installation.
# Pass the worker-a installer's and renderer's packages from the same fleet.
{
  hydra,
  installer,
  plan,
}:
{ pkgs, lib, ... }:
let
  endpoint = host: port: { inherit host port; };
  endpoints = {
    planner = endpoint "localhost" 50080;
    evaluators = {
      a = endpoint "eval1" 20060;
      b = endpoint "eval2" 20060;
    };
    workers = {
      worker-a = endpoint "builder1" 20070;
      worker-b = endpoint "builder2" 20070;
    };
  };
in
{
  imports = [ hydra.nixosModules.grouped-fleet ];
  services.hydra-grouped-fleet = {
    enable = true;
    role = "worker";
    inherit endpoints installer;
    lanes = [
      "a"
      "b"
    ];
    staging = {
      hosts = [
        "control1"
        "control2"
      ];
      port = 8081;
      url = "http://127.0.0.1:18081";
    };
    prepareCredentials = pkgs.writeShellScript "hydra-fleet-prepare" ''
      exec ${lib.getExe installer} restore credentials
    '';
  };
  environment.systemPackages = [
    installer
    plan
    pkgs.postgresql
  ];
  # This interface is restricted to the private fleet by the deployment.
  networking.firewall.interfaces.eth1.allowedTCPPorts = [ endpoints.workers.worker-a.port ];
}
