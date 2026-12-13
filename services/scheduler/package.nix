{ mkLeanProgram }:

mkLeanProgram {
  src = ./.;
  meta.description = "Coordinate Hydra queues, placement and execution";
}
