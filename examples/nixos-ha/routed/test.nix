{
  hydra,
  redundantBrowser ? false,
  replaceExecution ? false,
  headless ? false,
  managedRoute ? false,
  system ? "x86_64-linux",
}:
import ../../../nixos-tests/postgres-native-worker-gateway.nix {
  inherit
    system
    redundantBrowser
    replaceExecution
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
