{ mkLeanProgram }:

mkLeanProgram {
  src = ./.;
  meta.description = "Serve realization and execution observations over gRPC";
}
