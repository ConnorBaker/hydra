{ mkLeanProgram }:

mkLeanProgram {
  src = ./.;
  meta.description = "Collect Nix build phase observations";
}
