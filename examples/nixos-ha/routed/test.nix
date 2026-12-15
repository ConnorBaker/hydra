{
  hydra,
  redundantBrowser ? false,
  headless ? false,
  system ? "x86_64-linux",
}:
import ../../../nixos-tests/postgres-native-worker-gateway.nix {
  inherit system redundantBrowser headless;
  inherit (hydra.inputs) nixpkgs;
  leanPrograms = hydra.packages.${system}.hydra-lean-runtime.components;
  iets = hydra.inputs.iets.packages.${system}.default;
  browserServer = hydra.packages.${system}.hydra-gateway-server;
  routed = true;
  externalRoute = true;
}
