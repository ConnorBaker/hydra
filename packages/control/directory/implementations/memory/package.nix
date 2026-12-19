{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "In-memory executor directory for callers sharing one process";
}
