{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Named delivery command and option primitives";
}
