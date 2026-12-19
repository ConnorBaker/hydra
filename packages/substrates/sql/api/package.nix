{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Pure SQL identifier validation and hexadecimal blob codecs";
}
