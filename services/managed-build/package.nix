{ mkLeanProgram }:

mkLeanProgram {
  src = ./.;
  meta.description = "Run an isolated managed Nix build for a worker";
}
