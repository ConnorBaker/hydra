{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Direct jobset dispatch and scheduling";
}
