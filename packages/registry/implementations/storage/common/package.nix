{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Shared registry row codecs for SQL storage";
}
