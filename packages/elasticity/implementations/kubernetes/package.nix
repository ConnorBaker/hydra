{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Warm pool scaling and readiness for Kubernetes Deployments";
}
