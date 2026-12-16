{
  hydra,
  redundantBrowser ? false,
  replaceExecution ? false,
  roleLoss ? null,
  headless ? false,
  managedRoute ? false,
  retained ? false,
  journalLoss ? false,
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
if retained || journalLoss then
  assert !(retained && journalLoss);
  assert !headless && !managedRoute && !redundantBrowser && !replaceExecution && roleLoss == null;
  import ../../../nixos-tests/routed-retained.nix (common // { inherit journalLoss; })
else
  import ../../../nixos-tests/postgres-native-worker-gateway.nix (
    common
    // {
      inherit
        redundantBrowser
        replaceExecution
        roleLoss
        headless
        managedRoute
        ;
      browserServer = hydra.packages.${system}.hydra-gateway-server;
      routed = true;
      externalRoute = true;
    }
  )
