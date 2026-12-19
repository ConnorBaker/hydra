{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Kubernetes readiness observations for enrolled realization workers";
}
