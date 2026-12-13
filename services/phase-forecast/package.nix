{ mkLeanProgram }:

mkLeanProgram {
  src = ./.;
  meta.description = "Forecast resource use from build phase observations";
}
