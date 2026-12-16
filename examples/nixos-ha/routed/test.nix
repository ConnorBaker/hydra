{
  hydra,
  redundantBrowser ? false,
  replaceExecution ? false,
  roleLoss ? null,
  builderReboot ? false,
  headless ? false,
  controllerLoss ? false,
  managedRoute ? false,
  retained ? false,
  journalLoss ? false,
  sourceLoss ? false,
  retainedWorkerLoss ? false,
  system ? "x86_64-linux",
}:
let
  common = {
    inherit system;
    inherit (hydra.inputs) nixpkgs;
    leanPrograms = hydra.packages.${system}.hydra-lean-runtime.components;
    iets = hydra.inputs.iets.packages.${system}.default;
  };
in
if retained || journalLoss || sourceLoss || retainedWorkerLoss then
  assert
    hydra.inputs.nixpkgs.lib.count (x: x) [
      retained
      journalLoss
      sourceLoss
      retainedWorkerLoss
    ] == 1;
  assert
    !builderReboot
    && !headless
    && !controllerLoss
    && !managedRoute
    && !redundantBrowser
    && !replaceExecution
    && roleLoss == null;
  import ../../../nixos-tests/routed-retained.nix (
    common // { inherit journalLoss sourceLoss retainedWorkerLoss; }
  )
else
  import ../../../nixos-tests/postgres-native-worker-gateway.nix (
    common
    // {
      inherit
        redundantBrowser
        replaceExecution
        roleLoss
        builderReboot
        headless
        controllerLoss
        managedRoute
        ;
      browserServer = hydra.packages.${system}.hydra-gateway-server;
      routed = true;
      externalRoute = true;
    }
  )
