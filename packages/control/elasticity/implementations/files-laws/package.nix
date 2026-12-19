{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Filesystem elasticity adapter proofs";
}
