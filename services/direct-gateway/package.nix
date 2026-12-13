{ mkLeanProgram }:

mkLeanProgram {
  src = ./.;
  meta.description = "Serve the direct jobset HTTP gateway";
}
