{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Jobset gateway choreography, caller traces and handler laws";
}
