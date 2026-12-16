{ mkLeanProgram }:

mkLeanProgram {
  src = ./.;
  meta.description = "Read protected Hydra issuance and confirmation records over gRPC";
}
