{
  hydra,
  controllerAddress,
  workerAddress,
  controllerInterface ? null,
  workerInterface ? null,
}:
let
  module = import ./module.nix { inherit hydra; };
  node = role: bindAddress: firewallInterface: {
    imports = [ module ];
    services.hydra-fleet = {
      enable = true;
      inherit role bindAddress firewallInterface;
    };
  };
in
{
  controller = node "controller" controllerAddress controllerInterface;
  worker = node "worker" workerAddress workerInterface;
}
