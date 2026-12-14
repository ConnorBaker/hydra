{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Placement forecasts, phase telemetry and locality";
}
