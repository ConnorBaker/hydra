{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Jobset gateway trace and handler laws";
}
