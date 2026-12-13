{ mkLeanProgram }:

mkLeanProgram {
  src = ./.;
  meta.description = "Serve the Lean evaluation gateway over gRPC";
}
