{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Kubernetes elasticity and readiness proofs";
}
