{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "HTTP jobset gateway and in-process run history";
}
