{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Core bounded hex codecs and primitives";
}
