{
  hydra,
  redundantBrowser ? false,
  replaceExecution ? false,
  roleLoss ? null,
  headless ? false,
  managedRoute ? false,
  system ? "x86_64-linux",
}:
import ../../../nixos-tests/postgres-native-worker-gateway.nix {
  inherit
    system
    redundantBrowser
    replaceExecution
    roleLoss
    headless
    managedRoute
    ;
  inherit (hydra.inputs) nixpkgs;
  leanPrograms = hydra.packages.${system}.hydra-lean-runtime.components;
  iets = hydra.inputs.iets.packages.${system}.default;
  browserServer = hydra.packages.${system}.hydra-gateway-server;
  routed = true;
  externalRoute = true;
}
