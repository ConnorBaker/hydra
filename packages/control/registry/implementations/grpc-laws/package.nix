{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Jobset registry gRPC handler and inventory observation laws";
}
