{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Nix store observations, derivation replicas, transfers and retention";
}
