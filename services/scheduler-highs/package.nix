{ mkLeanProgram }:

mkLeanProgram {
  src = ./.;
  meta.description = "Serve HiGHS placement decisions over gRPC";
}
