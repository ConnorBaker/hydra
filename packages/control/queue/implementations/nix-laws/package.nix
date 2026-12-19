{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Queue Nix locality and realization proofs";
}
