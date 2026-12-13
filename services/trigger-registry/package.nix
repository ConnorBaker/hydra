{ mkLeanProgram }:

mkLeanProgram {
  src = ./.;
  meta.description = "Serve the jobset trigger registry over gRPC";
}
