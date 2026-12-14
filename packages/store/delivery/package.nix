{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Named artifact delivery and managed publication";
}
