{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Executor registration, routing and Kubernetes discovery";
}
