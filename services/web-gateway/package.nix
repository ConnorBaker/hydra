{ mkLeanProgram }:

mkLeanProgram {
  src = ./.;
  meta.description = "Serve the jobset HTTP gateway with durable and remote backends";
}
