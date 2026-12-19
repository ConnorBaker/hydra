{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Conformance proofs for PostgreSQL warm-pool host launch and capacity admission";
}
