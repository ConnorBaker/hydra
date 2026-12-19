{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Provider usage, evaluation cost and metering histories";
}
