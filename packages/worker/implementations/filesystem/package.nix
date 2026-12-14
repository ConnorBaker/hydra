{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "File-backed worker admission, completion and recovery";
}
