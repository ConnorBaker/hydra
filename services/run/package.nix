{ mkLeanProgram }:

mkLeanProgram {
  src = ./.;
  meta.description = "Run a Hydra evaluation and realization request";
}
