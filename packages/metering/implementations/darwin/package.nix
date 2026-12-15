{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Darwin libproc telemetry for one supervised process";
}
