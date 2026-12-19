{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Shared SQL completion codecs and route observations";
}
