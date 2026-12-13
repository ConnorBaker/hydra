{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Worker identity and direct launch journal capabilities";
}
